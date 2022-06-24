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

