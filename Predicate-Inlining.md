# Description
Currently, an issue with using predicates in Viper is that an `unfold` statement on a predicate with write permission generally gives write permission to a reference. Since Viper enforces no mutable aliases this expands to a potentially large number of "reference not equal reference" assertions. One proposed solution to this problem is to inline predicates and in doing so, turn `fold` and `unfold` statements into assertions. Translating `unfolding` expressions is more difficult since asserts can't currently be used in expressions. This can be solved either by adding `asserting` expressions to Viper (Asserting Inline) to give us this ability or by creating dummy functions and using their pre-conditions as assertions (Default Inline). Another possibility is not to verify that (un)folding is correct, but this gives us a looser approximation of the original program (Approximate Inline). Since predicates can be used in triggers, we create dummy functions that get called during (un)folding and use them to replace the triggers.

# Rewrite Rules
## Shared
* `predicate pred(args...) { body }` => `function pred_trig(args...): Bool ` (Won't get generated if not used)
* `pred(args...)` in trigger => `pred_trig(args...)`
* `unfold acc(pred(args...), perm)` => `assert let __dummy__ == (pred_trig(args...)) in unfoldpre(pred(args...), perm)`
* `^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^` => `assert unfoldpre(pred(args...), perm)` if `pred_trig` isn't used
* `fold acc(pred(args...), perm)` => `assert let __dummy__ == (pred_trig(args...)) in foldpre(pred(args...), perm)`
* `^^^^^^^^^^^^^^^^^^^^^^^^^^^^^` => `assert foldpre(pred(args...), perm)` if `pred_trig` isn't used
* `unfolding acc(pred(args...), perm) in e2` => `let __dummy__ == (pred_trig(args...)) in unfoldingwrap(pred(args...), perm, e2)`
* `^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^` => `unfoldingwrap(pred(args...), perm, e2)` if `pred_trig` isn't used
* `acc(pred(args...), perm)` => `perm >= none && (perm > none ==> body(pred(args...), perm))`
* `body(pred(args...), perm)` => The body of `pred` with `args` substituted in and all permissions multiplied by `perm` 


## Default Inline
* `unfoldpre(pred(args...), perm)` => `perm >= none && (perm > none ==> body(pred(args...), perm))` OR
* `^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^` => `perm > none && body(pred(args...), perm)`
  (Depending on https://github.com/viperproject/silver/issues/444)
* `foldpre(pred(args...), perm)` => `perm >= none && body(pred(args...), perm)` (See https://github.com/viperproject/carbon/issues/43)
* `unfoldingwrap(pred(args...), wildcard, e2)` => `let __dummy__ == (pred_fn_wildcard(args...)) in e2`
* `unfoldingwrap(pred(args...), perm, e2)` => `let __dummy__ == (pred_fn(perm, args...)) in e2`
* `predicate pred(args...) { body }` => `function pred_fn(__perm__: Perm, args...): Bool requires unfoldpre(pred(args...), __perm__)`
                                        `function pred_fn_wildcard(args...): Bool requires unfoldpre(pred(args...), wildcard)` (Won't get generated if not used)


## Asserting Inline
* `unfoldpre(pred(args...), perm)` => `perm >= none && (perm > none ==> body(pred(args...), perm))` OR
* `^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^` => `perm > none && body(pred(args...), perm)`
  (Depending on https://github.com/viperproject/silver/issues/444)
* `foldpre(pred(args...), perm)` => `assert perm >= none && body(pred(args...), perm)` (See https://github.com/viperproject/carbon/issues/43)
* `unfoldingwrap(pred(args...), perm, e2)` => `asserting unfoldpre(pred(args...), perm) in e2`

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
The tests were generated by using Prusti v-2022-05-27-2150 on the (rust) tests contained in prusti\prusti-tests\tests\verify with a timeout of 5 minutes. In all calculations tests that timed out were assumed to have taken 5 minutes as a best case.
Note: The file `const_expr_float.rs_main.vpr` was removed since it had an "identifier not defined" error so it never used Carbon or Silicon anywhays.
Note: all 4 configurations gave the same number of errors for all the tests except:
Note: Silicon doesn't support the `asserting` feature so it couldn't use "assertinginline"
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
| Backend   | Configuration     |   Total Time [sec] (of average run) |   Mean [sec] |   Count |   Timeouts |
|:----------|:------------------|------------------------------------:|-------------:|--------:|-----------:|
| Carbon    | approximateinline |                             7017.4  |     12.644   |     555 |          8 |
| Carbon    | assertinginline   |                             8993.23 |     16.204   |     555 |         13 |
| Carbon    | defaultinline     |                             8893.88 |     16.025   |     555 |         12 |
| Carbon    | noinline          |                            11122.2  |     20.04    |     555 |         21 |
| Silicon   | approximateinline |                             1399.74 |      2.52205 |     555 |          2 |
| Silicon   | defaultinline     |                             1402.76 |      2.5275  |     555 |          2 |
| Silicon   | noinline          |                             1396.16 |      2.5156  |     555 |          2 |




![](./resources/summary.svg)

## Overall Comparison Graphs

### Carbon
The x-axis is the time taken by the "Default Inline" configuration to make it easier to compare other configurations to it. This creates a perfect linear relation with that configuration. Points above that line are slower than the "Default Inline" and points below it are faster. The error bars go between the faster and slower of the two separate runs of each configuration.

![](./resources/defaultinline_compare_carbon.svg)

### Silicon
This time the x-axis is the configuration without inlining.  This graph shows that even on a per-test basis inlining doesn't make a difference when using Silicon
![](./resources/noinline_compare_silicon.svg)


## Pairwise Carbon Comparisons
![](./resources/Carbon-defaultinline_Carbon-noinline.svg)
![](./resources/Carbon-defaultinline_Carbon-noinline_zoom.svg)
![](./resources/Carbon-assertinginline_Carbon-defaultinline.svg)
![](./resources/Carbon-assertinginline_Carbon-defaultinline_zoom.svg)
![](./resources/Carbon-approximateinline_Carbon-defaultinline.svg)
![](./resources/Carbon-approximateinline_Carbon-defaultinline_zoom.svg)
![](./resources/Carbon-approximateinline_Carbon-noinline.svg)
![](./resources/Carbon-approximateinline_Carbon-noinline_zoom.svg)

## Carbon Approximate Inline Vs Silicon
![](./resources/Carbon-approximateinline_Silicon-approximateinline.svg)
![](./resources/Carbon-approximateinline_Silicon-approximateinline_zoom.svg)
![](./resources/Carbon-approximateinline_vs_Silicon-approximateinline.svg)
![](./resources/Carbon-approximateinline_vs_Silicon-approximateinline_zoom.svg)
![](./resources/Carbon-approximateinline_vs_Silicon-approximateinline_zoom2.svg)


## Timeout Details
| File                                                |    Carbon |         Carbon |           Carbon |             Carbon |    Silicon |         Silicon |             Silicon |
|:----------------------------------------------------|----------:|---------------:|-----------------:|-------------------:|-----------:|----------------:|--------------------:|
| File                                                |  noinline |  defaultinline |  assertinginline |  approximateinline |   noinline |   defaultinline |   approximateinline |
| Factorial.rs_factorial_recursive.vpr                |   5.62933 |        6.493   |          9.42067 |            5.52    |   >=300    |        >=300    |            >=300    |
| Heapsort.rs_shift_down.vpr                          | >=300     |      >=300     |        >=300     |          >=300     |     3.231  |          3.3145 |              3.167  |
| Knights_tour.rs_Board::count_degree.vpr             | >=300     |       89.9663  |        119.807   |          179.118   |     3.0685 |          3.115  |              3.115  |
| Knights_tour.rs_knights_tour.vpr                    | >=300     |      >=300     |        >=300     |          >=300     |    59.128  |         60.938  |             62.4605 |
| ansi-term-external-call.rs_Style::blink.vpr         | >=300     |      239.218   |        >=300     |           75.6463  |     2.001  |          2.003  |              2.0635 |
| ansi-term-external-call.rs_Style::bold.vpr          | >=300     |      284.901   |        299.617   |           89.299   |     2.0115 |          2.034  |              2.0635 |
| ansi-term-external-call.rs_Style::dimmed.vpr        | >=300     |      >=300     |        275.328   |           56.5903  |     2.0015 |          2.0145 |              2.042  |
| ansi-term-external-call.rs_Style::hidden.vpr        | >=300     |      221.477   |        >=300     |           54.1407  |     2.006  |          2.005  |              1.983  |
| ansi-term-external-call.rs_Style::italic.vpr        | >=300     |      285.813   |        268.948   |           59.474   |     1.987  |          2.0015 |              2.0085 |
| ansi-term-external-call.rs_Style::reverse.vpr       | >=300     |      204.943   |        >=300     |           75.6493  |     1.955  |          1.977  |              1.9815 |
| ansi-term-external-call.rs_Style::strikethrough.vpr | >=300     |      >=300     |        >=300     |           50.6727  |     1.983  |          2.0065 |              2.0145 |
| ansi-term-external-call.rs_Style::underline.vpr     | >=300     |      >=300     |        193.005   |           52.5093  |     2.0325 |          2.0185 |              2.013  |
| enums.rs_test2.vpr                                  |   6.15267 |      >=300     |        >=300     |          >=300     |     1.4975 |          1.468  |              1.523  |
| from_nth.rs_from_nth.vpr                            | 144.415   |      >=300     |        >=300     |          >=300     |     1.683  |          1.744  |              1.6595 |
| issue-118-1.rs_recursive_get_last.vpr               |  53.4113  |      >=300     |        >=300     |          139.396   |     1.9375 |          1.92   |              1.94   |
| issue-133.rs_test2_1.vpr                            |   5.73233 |      >=300     |        >=300     |          >=300     |     1.387  |          1.381  |              1.357  |
| issue-133.rs_test5.vpr                              | >=300     |        5.84067 |          7.30767 |            6.20467 |     1.8035 |          1.7945 |              1.805  |
| issue-264.rs_T::sum.vpr                             |  27.712   |       29.8273  |         23.454   |           22.4993  |   >=300    |        >=300    |            >=300    |
| knapsack.rs_knapsack01_dyn.vpr                      | >=300     |      >=300     |        >=300     |          >=300     |    14.296  |         14.596  |             14.324  |
| merge.rs_merge.vpr                                  | >=300     |      169.243   |        177.071   |          224.802   |    32.6615 |         34.4525 |             32.4555 |
| nested-loops-3.rs_test.vpr                          | >=300     |       36.1147  |         33.7447  |           26.2657  |     1.8265 |          1.8475 |              1.835  |
| nested-loops-invs-3.rs_test.vpr                     | >=300     |      >=300     |        >=300     |          >=300     |     3.7075 |          3.744  |              3.7005 |
| nll-rfc-case1.rs_bar.vpr                            | >=300     |      121.55    |         99.2527  |           94.7557  |    15.6355 |         15.8615 |             15.809  |
| routes.rs_borrow_nth.vpr                            | >=300     |      >=300     |        >=300     |          >=300     |     2.5665 |          2.5855 |              2.555  |
| slice-elem_eq-umce.rs_slice.vpr                     | >=300     |       70.4003  |         56.2803  |           62.6257  |     6.82   |          6.929  |              6.9675 |
| slice-len.rs_slice.vpr                              | >=300     |      142.529   |        146.163   |          110.995   |     5.6295 |          5.7585 |              5.956  |
| tmp_in_loop_condition.rs_test.vpr                   | >=300     |      128.982   |        118.849   |           88.782   |     4.6425 |          4.86   |              4.687  |



