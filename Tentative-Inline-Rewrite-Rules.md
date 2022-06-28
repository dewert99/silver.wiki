# Description
Currently, an issue with using predicates in Viper is that an `unfold` statement on a predicate with write permission generally gives write permission to a reference. Since Viper enforces no mutable aliases this expands to a potentially large number of "reference not equal reference" assertions. One proposed solution to this problem is to inline predicates and in doing so, turn `fold` and `unfold` statements into assertions. Translating `unfolding` expressions is more difficult since asserts can't currently be used in expressions. This can be solved either by adding `asserting` expressions to Viper (Asserting Inline) to give us this ability or by creating dummy functions and using their pre-conditions as assertions (Default Inline). Another possibility is not to verify that (un)folding is correct, but this gives us a looser approximation of the original program (Approximate Inline). Since predicates can be used in triggers, we create dummy functions that get called during (un)folding and use them to replace the triggers.

# Rewrite Rules
## Shared
* `unfold acc(pred(args...), perm)` => `assert let __dummy__ == (pred_trig(args...)) in unfoldpre(pred(args...), perm)`
* `^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^` => `assert unfoldpre(pred(args...), perm)` if `pred_trig` isn't used
* `fold acc(pred(args...), perm)` => `assert let __dummy__ == (pred_trig(args...)) in foldpre(pred(args...), perm)`
* `^^^^^^^^^^^^^^^^^^^^^^^^^^^^^` => `assert foldpre(pred(args...), perm)` if `pred_trig` isn't used
* `unfolding acc(pred(args...), perm) in e2` => `let __dummy__ == (pred_trig(args...)) in unfoldingwrap(pred(args...), perm, e2)`
* `^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^` => `unfoldingwrap(pred(args...), perm, e2)` if `pred_trig` isn't used
* `acc(pred(args...), perm)` => `perm >= none && (perm > none ==> body(pred(args...), perm))`
* `body(pred(args...), perm)` => The body of `pred` with `args` substituted in and all permissions multiplied by `perm` 
* `predicate pred(args...) { body }` => `function pred_trig(args...): Bool ` (Won't get generated if not used)
* `pred(args...)` in trigger => `pred_trig(args...)`


## Default Inline
* `unfoldpre(pred(args...), perm)` => `perm >= none && (perm > none ==> body(pred(args...), perm))` OR
* `^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^` => `perm > none && body(pred(args...), perm)`
  (Depending on https://github.com/viperproject/silver/issues/444)
* `foldpre(pred(args...), perm)` => `perm >= none && body(pred(args...), perm)` (See https://github.com/viperproject/carbon/issues/43)
* `unfoldingwrap(pred(args...), perm, e2)` => `let __dummy__ == (pred_fn_wildcard(args...)) in e2`
* `unfoldingwrap(pred(args...), perm, e2)` => `let __dummy__ == (pred_fn(perm, args...)) in e2`
* `predicate pred(args...) { body }` => `function pred_fn(__perm__: Perm, args...): Bool requires ufpre(pred(args...), __perm__)`
                                        `function pred_fn_wildcard(args...): Bool requires ufpre(pred(args...), wildcard)` (Won't get generated if not used)


## Asserting Inline
* `unfoldpre(pred(args...), perm)` => `perm >= none && (perm > none ==> body(pred(args...), perm))` OR
* `^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^` => `perm > none && body(pred(args...), perm)`
  (Depending on https://github.com/viperproject/silver/issues/444)
* `foldpre(pred(args...), perm)` => `assert perm >= none && body(pred(args...), perm)` (See https://github.com/viperproject/carbon/issues/43)
* `unfoldingwrap(pred(args...), perm, e2)` => `asserting ufpre(pred(args...), perm) in e2`

## Approximate Inline
* `unfoldpre(pred(args...), perm)` => `true`
* `foldpre(pred(args...), perm)` => `true`
* `unfoldingwrap(pred(args...), perm, e2)` => `e2`

# Examples

## Example 1
```
field f: Int
field inner: Ref

inline predicate outer(r: Ref) {
  acc(r.inner) && has_f(r.inner)
}

inline predicate has_f(r: Ref) {
  acc(r.f) && r.f >= 0
}


method get_inner(x: Ref, p: Perm) returns (res: Ref)
  requires acc(outer(x), p)
  ensures  acc(has_f(res), p)
{
  if (p == none) {
    res := null
  } else {
    unfold acc(outer(x), p)
    res := x.inner
  }
}
```

### Default Inline 
```
field f: Int

field inner: Ref

function has_f(_pi$perm: Perm, r: Ref): Bool
  requires _pi$perm >= none && (_pi$perm > none ==> acc(r.f, _pi$perm) && r.f >= 0)


function outer(_pi$perm: Perm, r: Ref): Bool
  requires _pi$perm >= none && (_pi$perm > none ==> acc(r.inner, _pi$perm) && (acc(r.inner.f, _pi$perm) && r.inner.f >= 0))


method get_inner(x: Ref, p: Perm) returns (res: Ref)
  requires p >= none && (p > none ==> acc(x.inner, p) && (acc(x.inner.f, p) && x.inner.f >= 0))
  ensures p >= none && (p > none ==> acc(res.f, p) && res.f >= 0)
{
  if (p == none) {
    res := null
  } else {
    assert p >= none && (p > none ==> acc(x.inner, p) && (acc(x.inner.f, p) && x.inner.f >= 0))
    res := x.inner
  }
}
```
### Asserting Inline
```
field f: Int

field inner: Ref

method get_inner(x: Ref, p: Perm) returns (res: Ref)
  requires p >= none && (p > none ==> acc(x.inner, p) && (acc(x.inner.f, p) && x.inner.f >= 0))
  ensures p >= none && (p > none ==> acc(res.f, p) && res.f >= 0)
{
  if (p == none) {
    res := null
  } else {
    assert p >= none && (p > none ==> acc(x.inner, p) && (acc(x.inner.f, p) && x.inner.f >= 0))
    res := x.inner
  }
}
```
### Approximate Inline
```
field f: Int

field inner: Ref

method get_inner(x: Ref, p: Perm) returns (res: Ref)
  requires p >= none && (p > none ==> acc(x.inner, p) && (acc(x.inner.f, p) && x.inner.f >= 0))
  ensures p >= none && (p > none ==> acc(res.f, p) && res.f >= 0)
{
  if (p == none) {
    res := null
  } else {
    assert true
    res := x.inner
  }
}
```


## Example 2
```
field x: Int

inline predicate test(r: Ref) {acc(r.x) && r.x > 0}

function foo(r: Ref): Int
  requires acc(r.x, wildcard)
{
  unfolding acc(test(r), wildcard) in r.x
}
```
### Default Inline
```
field x: Int

function foo(r: Ref): Int
  requires acc(r.x, wildcard)
{
  (let _pi$dummy == (_pi$test_wildcard(r)) in r.x)
}

function test(_pi$perm: Perm, r: Ref): Bool
  requires _pi$perm >= none && (_pi$perm > none ==> acc(r.x, _pi$perm) && r.x > 0)


function _pi$test_wildcard(r: Ref): Bool
  requires acc(r.x, wildcard) && r.x > 0
```
### Asserting Inline
```
field x: Int

function foo(r: Ref): Int
  requires acc(r.x, wildcard)
{
  (asserting (acc(r.x, wildcard) && r.x > 0) in r.x)
}
```
### Approximate Inline
```
field x: Int

function foo(r: Ref): Int
  requires acc(r.x, wildcard)
{
  r.x
}
```

## Example 3
Note the precondition isn't self-framing but that doesn't affect the translation and simplifies the example

```
field x: Int

inline predicate test(r: Ref) {acc(r.x)}

method foo(r: Ref)
  requires forall r2: Ref :: {test(r2)} r2.x > 0
  requires test(r)
{
  assert unfolding test(r) in r.x > 0
  unfold test(r)
  assert r.x > 0
  fold test(r)
}
```

### Default Inline
```
domain _pi$PredTriggerDomain {

  function _pi$test(r: Ref): Bool
}

field x: Int

function test(_pi$perm: Perm, r: Ref): Bool
  requires _pi$perm >= none && (_pi$perm > none ==> acc(r.x, _pi$perm))


method foo(r: Ref)
  requires (forall r2: Ref :: { _pi$test(r2) } r2.x > 0)
  requires acc(r.x, write)
{
  assert (let _pi$dummy_1 == (_pi$test(r)) in (let _pi$dummy == (test(write, r)) in r.x > 0))
  assert (let _pi$dummy_2 == (_pi$test(r)) in acc(r.x, write))
  assert r.x > 0
  assert (let _pi$dummy_3 == (_pi$test(r)) in acc(r.x, write))
}
```
### Asserting Inline
```
domain _pi$PredTriggerDomain {

  function _pi$test(r: Ref): Bool
}

field x: Int

method foo(r: Ref)
  requires (forall r2: Ref :: { _pi$test(r2) } r2.x > 0)
  requires acc(r.x, write)
{
  assert (let _pi$dummy == (_pi$test(r)) in (asserting (acc(r.x, write)) in r.x > 0))
  assert (let _pi$dummy_1 == (_pi$test(r)) in acc(r.x, write))
  assert r.x > 0
  assert (let _pi$dummy_2 == (_pi$test(r)) in acc(r.x, write))
}
```
### Approximate Inline
```
domain _pi$PredTriggerDomain {

  function _pi$test(r: Ref): Bool
}

field x: Int

method foo(r: Ref)
  requires (forall r2: Ref :: { _pi$test(r2) } r2.x > 0)
  requires acc(r.x, write)
{
  assert (let _pi$dummy == (_pi$test(r)) in r.x > 0)
  assert (let _pi$dummy_1 == (_pi$test(r)) in true)
  assert r.x > 0
  assert (let _pi$dummy_2 == (_pi$test(r)) in true)
}
```

# Performance comparisons
The tests were generated by using Prusti v-2022-05-27-2150 on the (rust) tests contained in prusti\prusti-tests\tests\verify with a timeout of 5 minutes. In all calculations tests that timed out were assumed to have taken 5 minutes as a best case.  Note: all 4 configurations gave the same number of errors for all the tests except:
* fibonacci.rs_Fib::next
  * Switching to any form of inline "fixes" a folding error
  * This is because some pure information is locked behind a predicate when not inlining, but is freely available afterwards
  * The error can also be fixed by adding an unfold and a fold statement each with the same body
* issue-264.rs_T::sum
  * The resulting Viper is very fragile and even adding/removing an assignment to an unused variable can affect the result, possibly due to non-linear arithmetic.
* issue-701.rs_misbehavior::invariant
  * Switching to any form of inline "fixes" a folding error caused by insufficient access to a predicate
  * This is because we had access to the body of the predicate but not the predicate itself, but after inlining these can't be distinguished.
  * The error can also be fixed by adding an if statement with a fold as its body.
* sum-framing.rs_sum
## Summary
| Configuration     |   Total Time [sec] (of average run) |   Mean [ms] |   Count |   Timeouts |
|:------------------|------------------------------------:|------------:|--------:|-----------:|
| approximateinline |                             7018    |     12645   |     555 |          8 |
| assertinginline   |                             8991.73 |     16201.3 |     555 |         13 |
| defaultinline     |                             8893.77 |     16024.8 |     555 |         12 |
| noinline          |                            11133.4  |     20060.2 |     555 |         21 |

![](./resources/summary.svg)

## Default Inline Comparison Graph
The x-axis is the time taken by the "Default Inline" configuration to make it easier to compare other configurations to it. This creates a perfect linear relation with that configuration. Points above that line are slower than the "Default Inline" and points below it are faster. The error bars go between the faster and slower of the two separate runs of each configuration.

![](./resources/defaultinline_compare.svg)

## Timeout Details
| File                                                |   approximateinline |   assertinginline |   defaultinline |   noinline |
|:----------------------------------------------------|--------------------:|------------------:|----------------:|-----------:|
| Heapsort.rs_shift_down.vpr                          |          >=300000   |        >=300000   |      >=300000   | >=300000   |
| Knights_tour.rs_Point::clone.vpr                    |            179372   |          119748   |         90029   | >=300000   |
| Knights_tour.rs_knights_tour.vpr                    |          >=300000   |        >=300000   |      >=300000   | >=300000   |
| ansi-term-external-call.rs_Style::blink.vpr         |             75454   |        >=300000   |        239304   | >=300000   |
| ansi-term-external-call.rs_Style::bold.vpr          |             88835   |          299609   |        284956   | >=300000   |
| ansi-term-external-call.rs_Style::dimmed.vpr        |             56303.5 |          275122   |      >=300000   | >=300000   |
| ansi-term-external-call.rs_Style::hidden.vpr        |             54351.5 |        >=300000   |        221998   | >=300000   |
| ansi-term-external-call.rs_Style::italic.vpr        |             59702.5 |          268824   |        286282   | >=300000   |
| ansi-term-external-call.rs_Style::reverse.vpr       |             75681   |        >=300000   |        205246   | >=300000   |
| ansi-term-external-call.rs_Style::strikethrough.vpr |             50775   |        >=300000   |      >=300000   | >=300000   |
| ansi-term-external-call.rs_Style::underline.vpr     |             52119   |          193118   |      >=300000   | >=300000   |
| enums.rs_test2.vpr                                  |          >=300000   |        >=300000   |      >=300000   |     6156.5 |
| from_nth.rs_from_nth.vpr                            |          >=300000   |        >=300000   |      >=300000   |   156252   |
| issue-118-1.rs_recursive_get_last.vpr               |            136004   |        >=300000   |      >=300000   |    53491   |
| issue-133.rs_test2_1.vpr                            |          >=300000   |        >=300000   |      >=300000   |     5741   |
| issue-133.rs_test5.vpr                              |              6277.5 |            7342   |          5838   | >=300000   |
| knapsack.rs_knapsack01_dyn.vpr                      |          >=300000   |        >=300000   |      >=300000   | >=300000   |
| merge.rs_merge.vpr                                  |            224908   |          177074   |        169360   | >=300000   |
| nested-loops-3.rs_test.vpr                          |             26224.5 |           33687.5 |         36386   | >=300000   |
| nested-loops-invs-3.rs_test.vpr                     |          >=300000   |        >=300000   |      >=300000   | >=300000   |
| nll-rfc-case1.rs_bar.vpr                            |             94849   |           99381.5 |        121668   | >=300000   |
| routes.rs_borrow_nth.vpr                            |          >=300000   |        >=300000   |      >=300000   | >=300000   |
| slice-elem_eq-umce.rs_slice.vpr                     |             62598.5 |           56297   |         70351.5 | >=300000   |
| slice-len.rs_slice.vpr                              |            110836   |          146180   |        142408   | >=300000   |
| tmp_in_loop_condition.rs_test.vpr                   |             88813.5 |          118825   |        128956   | >=300000   |


