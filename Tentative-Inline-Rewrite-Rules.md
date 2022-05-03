* `unfold acc(pred(args...), perm)` => `perm >= none && (perm > none ==> body(pred(args...), perm))` OR
                                    => `assert perm > none && body(pred(args...), perm)`
   (Depending on https://github.com/viperproject/silver/issues/444)
* `fold acc(pred(args...), perm)` => `assert perm >= none && body(pred(args...), perm)` (See https://github.com/viperproject/carbon/issues/43)
* `unfolding acc(pred(args...), perm) in e2` => `asserting (perm >= none && (perm > none ==> body(pred(args...), perm))) in e2` OR
                                             => `asserting (perm > none && body(pred(args...), perm)) in e2`
   (Depending on https://github.com/viperproject/silver/issues/444)
* `acc(pred(args...), perm)` => `perm >= none && (perm > none ==> body(pred(args...), perm))`
* `body(pred(args...), perm)` => The body of `pred` with `args` substituted in and all permissions multiplied by `perm` 