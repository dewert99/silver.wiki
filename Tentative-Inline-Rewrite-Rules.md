Note
# Default Inline
* `ufpre(pred(args...), perm)` => `perm >= none && (perm > none ==> body(pred(args...), perm))` OR
                               => `perm > none && body(pred(args...), perm)`
  (Depending on https://github.com/viperproject/silver/issues/444)
* `unfold acc(pred(args...), perm)` => `assert ufpre(pred(args...), perm)`
* `fold acc(pred(args...), perm)` => `assert perm >= none && body(pred(args...), perm)` (See https://github.com/viperproject/carbon/issues/43)
* `unfolding acc(pred(args...), wildcard) in e2` => `let __dummy__ == (pred_fn_wildcard(args...)) in e2
* `unfolding acc(pred(args...), perm) in e2` => `let __dummy__ == (pred_fn(perm, args...)) in e2
* `acc(pred(args...), perm)` => `perm >= none && (perm > none ==> body(pred(args...), perm))`
* `body(pred(args...), perm)` => The body of `pred` with `args` substituted in and all permissions multiplied by `perm` 
* `predicate pred(args...) { body }` => `function pred_fn(__perm__: Perm, args...): Bool requires ufpre(pred(args...), __perm__)`
                                        `function pred_fn_wildcard(args...): Bool requires ufpre(pred(args...), wildcard)` (Won't get generated if not used)

# Asserting Inline
* `ufpre(pred(args...), perm)` => `perm >= none && (perm > none ==> body(pred(args...), perm))` OR
                              => `perm > none && body(pred(args...), perm)`
  (Depending on https://github.com/viperproject/silver/issues/444)
* `unfold acc(pred(args...), perm)` => `assert ufpre(pred(args...), perm)`
* `fold acc(pred(args...), perm)` => `assert perm >= none && body(pred(args...), perm)` (See https://github.com/viperproject/carbon/issues/43)
* `unfolding acc(pred(args...), perm) in e2` => `asserting ufpre(pred(args...), perm) in e2`
* `acc(pred(args...), perm)` => `perm >= none && (perm > none ==> body(pred(args...), perm))`
* `body(pred(args...), perm)` => The body of `pred` with `args` substituted in and all permissions multiplied by `perm` 

# Approximate Inline
* `unfold acc(pred(args...), perm)` => `assert true`
* `fold acc(pred(args...), perm)` => `assert true` 
* `unfolding acc(pred(args...), perm) in e2` => `e2`
* `acc(pred(args...), perm)` => `perm >= none && (perm > none ==> body(pred(args...), perm))`
* `body(pred(args...), perm)` => The body of `pred` with `args` substituted in and all permissions multiplied by `perm`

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

### Default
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
### Asserting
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
### Approximate 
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
### Default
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
### Asserting
```
field x: Int

function foo(r: Ref): Int
  requires acc(r.x, wildcard)
{
  (asserting (acc(r.x, wildcard) && r.x > 0) in r.x)
}
```
### Asserting
```
field x: Int

function foo(r: Ref): Int
  requires acc(r.x, wildcard)
{
  (asserting (acc(r.x, wildcard) && r.x > 0) in r.x)
}
```
### Approximate
field x: Int

function foo(r: Ref): Int
  requires acc(r.x, wildcard)
{
  r.x
}