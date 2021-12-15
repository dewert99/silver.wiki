# CPSC 513 Project (David Ewert)

## Description
My project is to improve the predicate in-lining, of the Viper intermediate language.

## Background

### Viper Project

[Viper](https://www.pm.inf.ethz.ch/research/viper.html) is a intermediate verification language that can be compiled to SMT using two different backends.
 
![](https://www.pm.inf.ethz.ch/research/viper/_jcr_content/par/fullwidthimage_1429740892/image.imageformat.fullwidth.340108162.png)

The Viper project is made up of many sub-projects that correspond to the various parts of the diagram above for example:

* Silver: Parses, Simplifies, and Type checks Viper
* Carbon: Compiles Viper to Boogie
* Silicon: Compiles Viper directly to SMT
* Prusti: Compiles Rust to Viper
* Nagini: Compiles Python to Viper




```
field child: Ref
field rest: Ref

field val: Int
field children: Ref
// Is this a comment
inline predicate tree(this: Ref)
{
  acc(this.val) && acc(this.children) && list(this.children)
}

inline predicate list(this: Ref)
{
  this != null ==> cons(this)
}

inline predicate cons(this: Ref)
{
  acc(this.child) && tree(this.child) && acc(this.rest) && list(this.rest)
}

inline predicate all_trees(t1: Ref, t2: Ref, t3: Ref)
{
  tree(t1) && tree(t2) && tree(t3)
}

function tree_sum(this: Ref): Int
requires tree(this)
{
  unfolding tree(this) in this.val + list_sum(this.children)
}

```