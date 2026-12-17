# Edge Atlas · Five studies of the tetrahedron in Lean 4

What can we recover about a solid from the areas of its faces? Four triangular faces and three central sections give seven readings. Six fix the labelled shape. Five leave just enough freedom that adding the volume can still give two answers.

This is the proof project for **Edge Atlas**, conceived and directed by **redzwn**. The research, Lean formalization and original interactive models were developed with GPT-6. The proofs use Mathlib’s Euclidean simplices and their volume. The browser presentation is maintained separately.

[Read the illustrated mathematics](docs/One-volume-four-roots.pdf) · [Check the claims](docs/CLAIMS.md) · [Browse all modules](docs/PROOF-MAP.md) · [See the verification transcript](scripts/verification.log)

## Five questions

| Question | Answer and entry points |
|---|---|
| Can six measurements determine the solid? | The four squared face areas sum to four times the sum of the three squared medial parallelogram areas. [Yetter’s identity](Atlas/Yetter.lean) recovers the missing reading. [Reconstruction](Atlas/Reconstruction.lean) proves labelled congruence and a feasibility criterion. |
| Can equal areas force equal triangles? | For two equal-area face pairs, [Klain’s theorem](Atlas/Klain.lean) gives a single correspondence realizing both congruences, even when the two common areas differ. |
| What if two readings are missing? | [Five areas and a volume](Atlas/Five.lean) covers all 21 missing pairs. For jointly realizable inputs there are exactly two labelled classes at every lower positive volume and one at the maximum. |
| How can four edge lengths change together? | The Euclidean [Regge transformation](Atlas/Regge.lean) preserves volume and the [interior angles at the two fixed edges](Atlas/Hinges.lean). Applying it twice restores the lengths. |
| Which root gives the largest volume? | [Blue’s quartic](Atlas/Quartic.lean) has a complete [root signature](Atlas/Boundary.lean) and [multiplicity test](Atlas/Multiplicity.lean). For realizable positive face areas its positive root is 81 times the fourth power of the maximum volume. [Existence](Atlas/Attainment.lean) and [rigidity](Atlas/Rigidity.lean) give a unique maximizing labelled shape. |

A labelled shape is a congruence class for the specified vertex order. Reflections are allowed. The [examples](Atlas/Examples.lean) include a particular pair that remains distinct even after arbitrary relabelling. The five-area theorem itself counts labelled classes.

## Why the last question is delicate

In [Blue’s paper](https://daylateanddollarshort.com/mathdocs/Heron-like-Results-for-Tetrahedral-Volume.pdf), §3.1 discusses which root of equation (3.1) to select. With three unit faces and a fourth input W, the polynomial factors as

```text
P(U) = (27U − W²(W² − 9)²) · (U + (W² − 1)²)³.
```

For W = 1 the largest root is 64/27. At W = 3 it is zero. At W = 4 it is 784/27 even though no such tetrahedron exists. The positive root alone cannot establish that the areas are feasible.

[Gerber’s 1975 paper](https://doi.org/10.2140/pjm.1975.56.97) gives classical background for the geometry of the maximizer. The contribution highlighted here resolves the positive-root ambiguity for Blue’s particular polynomial. [The search](docs/SEARCH.md) records related formalizations, including close matches and limits of coverage. Historical priority remains undetermined. This is an AI-assisted research draft.

## Reproduce the checks

Use the pinned [Lean 4.36.0-rc2 toolchain](lean-toolchain), [Mathlib revision](lakefile.toml), [dependency lock](lake-manifest.json), Git, elan, Bash 4+ and GNU tools. The first run downloads the pinned dependencies. From the directory containing [Atlas.lean](Atlas.lean) run

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Atlas
bash scripts/verify.sh --quick
bash scripts/verify.sh
```

The quick run checks the Mathlib revision and tracked source, scans the proof modules, walks their axiom dependencies and compares [37 statements and 13 definitions](scripts/statements.expected). The full check also runs leanchecker, leanexport and nanoda_bin, as supplied by the tested Linux Lean toolchain. It replays every proof module and checks that deliberate failures are rejected. [The full report](scripts/verification.log) includes the source digests.

An optional independent coefficient and resultant check uses Python 3 and SymPy. Run `python3 scripts/check_quartic.py`. [The saved arithmetic report](scripts/quartic.log) includes the difference between Blue’s PDF and a related online expression.

For a new Lean file use `import Atlas` and try `#check Atlas.Five.five_areas` or `#check Atlas.Blue.maximum_volume`. See [NOTICE.md](NOTICE.md) for prior projects and attribution.

## License

[Apache 2.0](LICENSE), the same license as Mathlib and the earlier [Viviani](https://github.com/redzwn/viviani-lean) and [Bang](https://github.com/redzwn/bang-lean) projects. You may use, change and share this work. When you pass it on, include the license, keep the credit in [NOTICE.md](NOTICE.md) and mark the files you changed.
