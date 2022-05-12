# Full Inline
* `unfold acc(pred(args...), perm)` => `perm >= none && (perm > none ==> body(pred(args...), perm))` OR
                                    => `assert perm > none && body(pred(args...), perm)`
   (Depending on https://github.com/viperproject/silver/issues/444)
* `fold acc(pred(args...), perm)` => `assert perm >= none && body(pred(args...), perm)` (See https://github.com/viperproject/carbon/issues/43)
* `unfolding acc(pred(args...), perm) in e2` => `asserting (perm >= none && (perm > none ==> body(pred(args...), perm))) in e2` OR
                                             => `asserting (perm > none && body(pred(args...), perm)) in e2`
   (Depending on https://github.com/viperproject/silver/issues/444)
* `acc(pred(args...), perm)` => `perm >= none && (perm > none ==> body(pred(args...), perm))`
* `body(pred(args...), perm)` => The body of `pred` with `args` substituted in and all permissions multiplied by `perm` 
* `asserting a1 in e2` => `let __dummy__ == (<function call with a1 as precondition>) in e2`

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

```
field f: Int

field inner: Ref

function has_f(__perm__: Perm, r: Ref): Bool
  requires __perm__ >= none && (__perm__ > none ==> acc(r.f, write * __perm__) && r.f >= 0)


function outer(__perm__: Perm, r: Ref): Bool
  requires __perm__ >= none && (__perm__ > none ==> acc(r.inner, write * __perm__) && (acc(r.inner.f, write * (write * __perm__)) && r.inner.f >= 0))


method get_inner(x: Ref, p: Perm) returns (res: Ref)
  requires p >= none && (p > none ==> acc(x.inner, write * p) && (acc(x.inner.f, write * (write * p)) && x.inner.f >= 0))
  ensures p >= none && (p > none ==> acc(res.f, write * p) && res.f >= 0)
{
  if (p == none) {
    res := null
  } else {
    assert p >= none && (p > none ==> acc(x.inner, write * p) && (acc(x.inner.f, write * (write * p)) && x.inner.f >= 0))
    res := x.inner
  }
}
```

## Example 2
```
field x: Int

inline predicate test(r: Ref) {acc(r.x) && r.x > 0}

method foo(r: Ref)
  requires acc(r.x, write)
{
  var positive: Int := unfolding acc(test(r), write) in r.x
}
```

```
field x: Int

function test(__perm__: Perm, r: Ref): Bool
  requires __perm__ >= none && (__perm__ > none ==> acc(r.x, write * __perm__) && r.x > 0)


method foo(r: Ref)
  requires acc(r.x, write)
{
  var positive: Int
  positive := (let __dummy__1 == (test(write, r)) in r.x)
}
```

# Approximate Inline
* `unfold acc(pred(args...), perm)` => ``
* `fold acc(pred(args...), perm)` => `` 
* `unfolding acc(pred(args...), perm) in e2` => `e2`
* `acc(pred(args...), perm)` => `perm >= none && (perm > none ==> body(pred(args...), perm))`
* `body(pred(args...), perm)` => The body of `pred` with `args` substituted in and all permissions multiplied by `perm`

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

```
field f: Int

field inner: Ref

method get_inner(x: Ref, p: Perm) returns (res: Ref)
  requires p >= none && (p > none ==> acc(x.inner, write * p) && (acc(x.inner.f, write * (write * p)) && x.inner.f >= 0))
  ensures p >= none && (p > none ==> acc(res.f, write * p) && res.f >= 0)
{
  if (p == none) {
    res := null
  } else {
    res := x.inner
  }
}
```

## Example 2
```
field x: Int

inline predicate test(r: Ref) {acc(r.x) && r.x > 0}

method foo(r: Ref)
  requires acc(r.x, write)
{
  var positive: Int := unfolding acc(test(r), write) in r.x
}
```

```
field x: Int

method foo(r: Ref)
  requires acc(r.x, write)
{
  var positive: Int
  positive := r.x
}
```