# CPSC 513 Project (David Ewert)

## Project Description
This project is to improve the predicate inlining, of the Viper intermediate language.

## Background

### Viper Project

[Viper](https://www.pm.inf.ethz.ch/research/viper.html) is a intermediate verification language that many high level languages can be compiled to, and that can be compiled into SMT using two different backends.
 
![](https://www.pm.inf.ethz.ch/research/viper/_jcr_content/par/fullwidthimage_1429740892/image.imageformat.fullwidth.340108162.png)

The Viper project is made up of many sub-projects that correspond to the various parts of the diagram above for example:


* Prusti (Frontend): Compiles Rust to Viper
* Nagini (Frontend): Compiles Python to Viper
* Silver: Parses, simplifies, and type checks Viper language text
* Carbon (Backend): Compiles Viper to Boogie
* Silicon (Backend): Compiles Viper directly to SMT

### Dependency Graph
![](./resources/dependencies.svg)

### Call Diagram Example
![](./resources/call_graph.svg)

1. Prusti converts Rust code to Viper text and makes a request to the Viper server
1. The Viper server makes a call to Silicon with the Viper text
1. Silicon calls Silver to parse the Viper text into an AST
1. Silicon uses symbolic execution to convert the Viper AST into SMT
1. Silicon uses Z3 to verify the SMT
1. If the SMT is SAT Silicon generates errors from the satisfying assignment, it also uses callbacks from the AST to rewrite the errors if necessary
1. Silicon returns the errors to the Viper sever which sends them on to Prusti
1. Prusti converts these error to errors about the original program


### Viper Language

The viper language has three main types of definitions:
- Methods, that express possibly impure code (mutating references passed to them) as a list of statements, and can only be called as a statement.

- Functions, that express pure codes as a single expression, and can be called in other expressions including preconditions and postconditions.

- Predicates, which are similar to boolean functions but allow you to describe read/write permissions to references and call other predicates which can't be done in functions.  Predicates don't expand to their bodies automatically. Instead, they use `unfold` statements which consume them and produce there bodies, `fold` statements which do the opposite, and `unfolding` expressions which allow you to use an expanded predicate in the inner expression.

### Viper Language Example
```swift
field val: Int //All Refs have an Int field called val

// arr(a) means we have write permissions to all elements of a
// acc(arr(a), perm) means we have perm amount of permission to all elements of a
predicate arr(a: Seq[Ref]) {
    (forall i: Int :: { a[i] } (0 <= i && i < |a| ==> acc(a[i].val)))
}


method find_min(a: Seq[Ref]) returns (res: Int)
requires acc(arr(a), 1/2) // We need read permission to all elements
requires |a| > 0 // We need at least one element
ensures acc(arr(a), 1/2) // We still have read permission afterwards
ensures unfolding acc(arr(a), 1/2) in res >= 0 && res < |a| && 
    (forall i: Int :: { a[i] } (0 <= i && i < |a| ==> (a[res].val <= a[i].val))) 
    // Res is the min element (we needed to using unfolding so we could access a[res].val)
{
    unfold acc(arr(a), 1/2)  // Expand the predicate so we can access a[...].val in later statements
    res := 0
    var i : Int := 1
    while (i < |a|)
    invariant i > 0
    invariant 0 <= res && res < |a|
    invariant (forall j: Int :: { a[j] } (0 <= j && j < |a| ==> acc(a[j].val, 1/2)))
    invariant (forall j: Int :: { a[j] } (0 <= j && j < i && j < |a| ==> (a[res].val <= a[j].val))){
        if (a[i].val < a[res].val) {
            res := i
        }
        i := i + 1
    }
    assert (forall j: Int :: { a[j] } (0 <= j && j < |a| ==> (a[res].val <= a[j].val)))
    fold acc(arr(a), 1/2) // Fold in back up to use in the postcondition
}

method selection_sort(a: Seq[Ref]) returns ()
requires arr(a)
ensures arr(a)
ensures unfolding arr(a) in
    (forall x: Int, y: Int :: { a[x], a[y]} (0 <= x && x < y && y < |a| ==> (a[x].val <= a[y].val)))
{
    unfold arr(a)
    var i: Int := 0;
    while (i < |a|) 
    invariant i >= 0
    invariant (forall j: Int :: { a[j] } (0 <= j && j < |a| ==> acc(a[j].val)))
    invariant (forall x: Int, y: Int :: { a[x], a[y]} (0 <= x && x < y && x < i && y < |a| ==> (a[x].val <= a[y].val))){
        fold acc(arr(a[i..]), 1/2)
        var m: Int;
        m := find_min(a[i..])
        m := m + i
        unfold acc(arr(a[i..]), 1/2)
        var t: Int := a[m].val
        a[m].val := a[i].val
        a[i].val := t
        i := i + 1
    }
    fold arr(a)
}
```



### Silver

In addition to parsing viper code, Silver has an API allowing users to add custom plugins.  These plugins are given hooks into several stages of parsing, allowing them to be able to add new syntax features to the language so long as they can be compiled down to the base Viper AST.  The API also allows plugins to add callbacks to the AST which rewrite the generated error messages into a form that better reflects the original syntax that caused the error. 

### Predicate Inlining

One issue with using predicates is that an `unfold` statement on a predicate with write permission generally gives write permission to a reference, and since viper enforces no mutable aliases this expands to a potentially large number of "reference not equal reference" assertions.  One proposed solution to this problem is to inline predicates to avoid `fold` and `unfold` statements.

### Predicate Inlining Plugin (James Yoo, et al.)

James Yoo, et al. created a [plugin](https://github.com/jyoo980/silver) that got a basic version of this working. It inlined predicates in preconditions and postconditions, replaced `fold` and `unfold` statements with assertions of the predicates body, and replaced `unfolding` expressions with their inner expressions.

### My Additions to the Plugin

The first change I made was to implement an `inline` keyword so that only predicates with `inline` were inlined and optimized the recursion breaking strategy so that some predicates in a mutually recursive group could still be inlined.

One issue with the existing system was applying inlining to the program
#### Example 1
```swift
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
would produce
```swift
field f: Int
field inner: Ref

method get_inner(x: Ref, p: Perm) returns (res: Ref)
  requires acc(x.inner, p) && acc(x.f, p) && x.f >= 0
  ensures  acc(res.f, p) && res.f >= 0
{
  if (p == none) {
    res := null
  } else {
    assert acc(x.inner, p) && acc(x.f, p) && x.f >= 0
    res := x.inner
  }
}
```
In this case the precondition `acc(x.inner, p) && acc(x.f, p) && x.f >= 0` would be considered not well formed since `p` could be `none` in which case `x.f` would be invalid.  I was able to fix this by always expanding predicates access `acc(pred(var), perm)` to `perm >= none && (perm > none ==> ... //expand pred(var))`.  `acc(pred(...),perm)` statements implicitly assert that `perm` is non-negative so we need to add that too.  So this would now produced:
```swift
field f: Int

field inner: Ref

method get_inner(x: Ref, p: Perm) returns (res: Ref)
  requires p >= none && (p > none ==> acc(x.inner, write * p) && (write * p >= none && (write * p > none ==> acc(x.inner.f, write * (write * p)) && x.inner.f >= 0)))
  ensures p >= none && (p > none ==> acc(res.f, write * p) && res.f >= 0)
{
  if (p == none) {
    res := null
  } else {
    assert p > none && (acc(x.inner, write * p) && (write * p >= none && (write * p > none ==> acc(x.inner.f, write * (write * p)) && x.inner.f >= 0)))
    res := x.inner
  }
}
```
###
Another issues was that the code:
#### Example 2
``` swift
field x: Int

inline predicate test(r: Ref) {acc(r.x) && r.x > 0}

method foo(r: Ref)
  requires acc(acc(r.x), write)
{
  var positive: Int := unfolding acc(test(r), write) in r.x
}
```
expanded to:
```swift
field x: Int

method foo(r: Ref)
  requires acc(r.x, write)
{
  var positive: Int := r.x
}
```
where we should have failed since `r.x` might not be more than zero but now don't fail.
I was able to fix this by instead expanding to:
```swift
field x: Int

// this function requires the predicates body so calling it when the body is false causes the verification to fail
function __unfolding_test__(r: Ref, __perm__: Perm): Bool
  requires __perm__ >= none && (__perm__ > none ==> acc(r.x, __perm__) && r.x > 0)
{
  true
}

... // Make __second__ a polymorphic function that always returns its second argument

method foo(r: Ref)
  requires acc(r.x, write)
{
  // We call __unfolding_test__ to make sure the predicates body is true but then discard the results in favour of the unfolding inner expression
  var positive: Int := __second__(__unfolding_test__(r, write), r.x)
}
```

### Error Rewriting

Another type of issue with the existing inliner is that the error messages produced after inlining were produced as if for the rewritten code so they don't properly reflect the original error.  In order to test the error messages I needed to hook my version of silver (with the inlining plugin) to a backend (Carbon/Silicon).  Since both backends were update to use newer versions of dependencies, I needed to merge my version of silver with a newer version and update the inlining plugin to support that.  I was then able to use silver's API to add callbacks to the AST to fix some of the error messages eg:

(Generated from [Example 2](#example-2))

#### Without Inlining
`Assignment might fail. There might be insufficient permission to access test(r) (test.vpr@8.6--9.1)`

#### With Inlining without rewriting
`Precondition of function __unfolding_test__ might not hold. Assertion r.x > 0 might not hold. (test.vpr@8.33--9.1)`

#### With Inlining and rewriting
`Assignment might fail. There might be insufficient permission to access test(r) (test.vpr@8.6--9.1)`


### Known Issues
1. I couldn't find where to put the callback to rewrite other error messages, eg:
```swift
field x: Int

predicate test(r: Ref) {acc(r.x) && r.x > 0}

method foo(r: Ref)
  requires acc(test(r), 1/2)
  ensures acc(test(r), 1/2)
  ensures unfolding acc(test(r), 1/2) in r.x > 10
{}
```

#### Without Inlining
```Postcondition of foo might not hold. Assertion r.x > 10 might not hold. (test.vpr@8.20--9.1)```

#### With Inlining
`Postcondition of foo might not hold. Assertion (__second__(__unfolding_test__(r, 1 / 2), r.x > 10): Bool) might not hold. (test.vpr@8.20--9.1)`

NOTE: These errors should be the same

2. Another unresolved problem I found is that Silicon didn't rewrite any errors at all, which is probably an issue with Silicon.

## Instuctions
1. Follow the instructions on the [ViperServer Github](https://github.com/viperproject/viperserver) to build a fat jar with the following modifications 
    * Clone this version of silver instead of the instructed one and checkout the `inline-pred` branch
    * Checkout the `v.21.07-release` branch on all the other repositories
2. Download the [Viper command line tools](https://www.pm.inf.ethz.ch/research/viper/downloads.html) and replace `<path-to-unzipped-tools>/backends/viperserver.jar` with the fat jar from `<path-to-cloned-viperserver>/target/scala-2.13/viperserver.jar` (generated in step 1)
3. Download the Viper plugin for VSCode
4. In the VSCode settings.json add
```json
  "viperSettings.buildVersion": "Local",
  "viperSettings.paths": {
    "viperToolsPath": {
      "<OS Name>": "<path-to-unzipped-tools>"
    },
  },
```
Example
```json
  "viperSettings.buildVersion": "Local",
  "viperSettings.paths": {
    "viperToolsPath": {
      "windows": "D:\\Users\\dewert\\Documents\\_School\\UBC\\CPSC 513\\ViperToolsWin"
    },
  },
```


## Acknowledgements
Thanks to Alex Summers for his suggestions and guidance.

# THE END



