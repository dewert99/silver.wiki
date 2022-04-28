* `unfold acc(pred(args...), perm)` => `assert perm > none && body(pred(args...), perm)`
* `fold acc(pred(args...), perm)` => `assert perm >= none && body(pred(args...), perm)`
* `unfolding acc(pred(args...), perm) in e2` => `asserting (perm > none && body(pred(args...), perm)) in e2`
* `acc(pred(args...), perm)` => `perm >= none && (prem > none ==> body(pred(args...), perm))`
* `body(pred(args...), perm)` => The body of `pred` with `args` substituted in and all permissions multiplied by `perm` 