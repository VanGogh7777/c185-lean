# Fixed-pair whole-square experiment

This package formalizes Theorem 1 of *Poisson experiments for complete turn surveys
on random squares*, C185 Pass B2, §3, Eqs. (12)–(15), pp. 3–4.

For two fixed bounded atomless height laws with exact linear lower tails and matched
oriented coefficients through cost three, the full indexed ternary grid experiment has
a product-Poisson limit. One reverse kernel sequence works for the two field laws
and applies to both the product-Poisson variables and the actual collar counts.
The result includes binary total variation convergence of the full field.

The selected declaration is `C185HeadlineReview.fixed_pair_whole_square` in
`Solution.lean`. The stock and independent Challenge layouts passed Lean and NanoDa.
The declaration uses only `propext`, `Classical.choice` and `Quot.sound`.
The compiler inputs match those replays byte for byte.

The Lean source and `paper/C185_PassB2.pdf` are licensed under Apache-2.0.
