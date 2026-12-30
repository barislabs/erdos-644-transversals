# Two transversal bounds from Erdős problem 644

Take a collection of sets with `k` points each. Suppose that for any `r` of the sets, two well chosen
points touch all `r`. Let `f(k, r)` be the number of points that is then always enough to touch every
set. This repository contains complete Lean 4 proofs of two known results:

- **`f(k, 6) = k` for every `k ≥ 2`** (Erdős, Fon-Der-Flaass, Kostochka and Tuza, 1992).
- **`f(4m, 7) ≥ 3m + 1` for every `m ≥ 4`**
  ([Fon-Der-Flaass, Kostochka and Woodall](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf),
  1999).

The open questions of [Erdős problem 644](https://www.erdosproblems.com/644), about how `f(k, r)` grows,
are not settled here. The statements are in [Challenge.lean](Challenge.lean), without proofs.

## The proofs

**`f(k, 6) = k`.** The bound cannot be smaller than `k`: among `2k - 1` points, any six `k`-point sets are
touched by some two points, but no `k - 1` points touch every `k`-point set. For the other direction,
suppose any `k` points are missed by some set. For even `k`, halve two disjoint sets
and take a set that misses each of the four pairs of halves: no two points touch these six sets. For odd
`k` the halves do not fit. There, two sets that share just over half their points force every `k`-point
subset of their union into the collection. Such a union can be enlarged to `2k` points, where a
block design gives six sets that no two points touch.

**`f(4m, 7) ≥ 3m + 1`.** Mark `4m` of `7m + 1` points and take all sets of `4m` points with an odd number
of marked points. Any `3m` points miss one of them. To see that two points touch any seven, record for
each point which of the seven sets miss it. A case tree, found by computer search and checked by Lean's
kernel, rules out every pattern by weighted counts or by a parity argument on the Fano plane.

The 1992 paper could not be obtained. We take its result from the introduction of the 1999 paper and do
not know how close the first proof is to the original. The 1999 paper proves the second result for
`m ≥ 10` and only remarks that it holds for `m ≥ 4`; the collection is theirs. The case tree was computed here; a similar method was used earlier for sets of `4m + 1` points
(see Credits). We claim no new theorem.

## Check it yourself

With Lean 4.36.0 and the Mathlib version pinned here:

```sh
lake exe cache get
lake build Challenge Solution
```

The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- The theorems are due to the authors named above, who were not involved here.
- Earlier Lean work. No code from it is used here. A [Left to Solve proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos644.erdos_644.parts.ii.R1.H1.R2.H3.lean)
  shows `k ≤ f(k, 6) ≤ k + 1`, which settles even `k`;
  [f3rnandomoreno](https://github.com/f3rnandomoreno/erdos-644-transversal-bounds) has the parity count
  for the second result with the Fano pattern assumed, and our proving agent had read that file;
  [Ovidio1988](https://github.com/Ovidio1988/Erdos-644-Transversals) treats the 1999 paper's collection for
  sets of 12 points; [ramuza0113-sketch](https://github.com/ramuza0113-sketch/erdos-644-transversals-lean4) proves
  `f(4m + 1, 7) ≥ 3m + 2` with a different family, by a similar method: a case tree with weight and
  Fano parity leaves, checked by Lean's kernel. It also proves `f(k, 7) ≥ ⌈3k/4⌉`, which gives `3m` for
  `k = 4m`.
- The definitions, the statements and two short lemmas come from Google DeepMind's
  [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/644.lean)
  (Apache-2.0), where the two theorems are stated without a proof.
- Baris Ari directed the project. barislabs's AI agents, running on Claude Opus 5.6, wrote the rest of
  the Lean proofs and this text. Separate agents on the same model reviewed the proofs.

No human mathematician has reviewed the proofs. Details are in
[formalization.yaml](formalization.yaml). Licence: Apache-2.0.
