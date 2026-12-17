# Candidate screen · 16 December 2026

This note records the decision before proof development. See [the search ledger](SEARCH.md) for the follow-up pass, reproducible queries and caveats.

We looked for a result with an elementary statement, a manipulable 3D picture, a substantive proof and an opportunity to extend the mathematics. A negative search is evidence about the search, never a proof of priority.

| Target | Decision | Evidence before starting |
|---|---|---|
| Crelle’s circumradius formula | Exclude | [Existing B-circumquadrance theorem](https://github.com/google-deepmind/formal-papers-2019/blob/cf011601557318cf3ef9a23c3e7eb3cb358668ff/arxiv/1905.12174/Papers/arxiv_1905_12174/Circumquadrance.lean) covers the algebraic core. |
| Four equal faces | Exclude | [Bang](https://github.com/redzwn/bang-lean) already handles it. Related work on disphenoids starts with equal opposite edges. |
| [Klain, Thms 2.1, 3.1](https://arxiv.org/abs/2112.14918) | Select | A direct sequel suggested by Bang’s README. Two equal-area pairs are sufficient. Check actual congruence, the converse and the volume factorization. |
| [Crane & Yetter](https://arxiv.org/abs/1906.12224) | Select | The four faces and three central parallelograms have one relation. Any six should recover the labelled shape. [Havel](https://arxiv.org/abs/2204.08089) already describes the matrix method in ordinary mathematics. |
| [Euclidean Regge transformation](https://arxiv.org/abs/1903.04929) | Select | Changing four lengths gives a genuine new tetrahedron of equal volume. Symbol symmetries in angular momentum and discrete Regge calculus appeared in search, but neither establishes this statement. Focus on existence and volume. |
| Five readings plus volume | Investigate further | A follow-on question prompted by the six-reading theorem. Check the literature and prove a bound and sharpness if possible. No status as a recognized open problem is presumed. |

The initial passes included the pinned and upstream Mathlib trees, the lists in docs, GitHub code and repository search, direct paper-ID checks against DeepMind’s annual collections, arXiv, OpenAlex and grep.app. Issue, pull request and broader extension searches were also launched, with follow-up screening to continue during development. A precise hit supersedes a negative search. Searches for the three chosen targets had no matching Lean proof at the decision point.

The open scissors-congruence question mentioned by Akopyan and Izmestiev concerns non-Euclidean spaces. A Euclidean volume theorem does not answer it. Havel’s Conjecture 11 includes a later note on a proof. Neither is an appropriate open-problem claim here.
