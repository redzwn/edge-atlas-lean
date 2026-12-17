# A guide to the Lean code

Import [Atlas.lean](../Atlas.lean) for the complete library. Each entry below points to the source file and line in this edition. The [snapshot](../scripts/statements.expected) gives the checked texts for the theorem and definition lists. The [claims guide](CLAIMS.md) describes the scope of each study.

## Modules in dependency order

The import column lists direct project imports. All files also depend transitively on the pinned Mathlib environment.

| File | Subject | Imports |
|---|---|---|
| [Form](../Atlas/Form.lean) | The two Gram matrices | — |
| [Geometry](../Atlas/Geometry.lean) | From a Mathlib simplex to its Gram matrix | Form |
| [Quartic](../Atlas/Quartic.lean) | A discriminant hidden in Blue's Heron quartic | Form |
| [Collision](../Atlas/Collision.lean) | Tilting a real-rooted quartic | Quartic |
| [Root](../Atlas/Root.lean) | Resolving the positive-root ambiguity in Blue §3.1 | Collision |
| [ComplexRoots](../Atlas/ComplexRoots.lean) | Complex collisions occur only at real levels | Root |
| [Signature](../Atlas/Signature.lean) | One positive root and three nonpositive roots, with multiplicity | ComplexRoots |
| [Boundary](../Atlas/Boundary.lean) | Feasible inputs, infeasible inputs, and the flat boundary | Signature |
| [Multiplicity](../Atlas/Multiplicity.lean) | Multiplicities in Blue's quartic | Signature |
| [Volume](../Atlas/Volume.lean) | Squared volume from a Gram determinant, via the altitude to face 012 | Geometry |
| [Klain](../Atlas/Klain.lean) | Klain's reversible tetrahedra | Volume |
| [Realization](../Atlas/Realization.lean) | Constructing genuine tetrahedra from admissible data | Volume |
| [Pencil](../Atlas/Pencil.lean) | Lines in the space of area matrices | Realization |
| [Regge](../Atlas/Regge.lean) | The Euclidean Regge transformation | Realization |
| [Hinges](../Atlas/Hinges.lean) | The two fixed dihedral angles of a Regge pair | Regge |
| [Yetter](../Atlas/Yetter.lean) | Medial sections and Yetter's identity | Geometry |
| [Reconstruction](../Atlas/Reconstruction.lean) | Seven areas, one constraint, six degrees of freedom | Realization, Yetter |
| [Directions](../Atlas/Directions.lean) | Five of seven measurements | Pencil, Reconstruction |
| [Five](../Atlas/Five.lean) | Five areas and the volume | Directions |
| [Orthocentric](../Atlas/Orthocentric.lean) | Why the quartic measures a volume | Root, Reconstruction |
| [Maximum](../Atlas/Maximum.lean) | Sharp volume bound from the positive root | Orthocentric |
| [Attainment](../Atlas/Attainment.lean) | Attaining the bound | Maximum |
| [Examples](../Atlas/Examples.lean) | Exact witnesses for the interactive figures | Attainment, Five, Klain, Hinges |
| [Rigidity](../Atlas/Rigidity.lean) | Uniqueness of the maximizing shape | Attainment |

## 37 selected theorem targets

| Name | Source |
|---|---|
| `Atlas.det_gram` | [`Atlas/Volume.lean:58`](../Atlas/Volume.lean#L58) |
| `Atlas.realizable_iff` | [`Atlas/Realization.lean:74`](../Atlas/Realization.lean#L74) |
| `Atlas.klain` | [`Atlas/Klain.lean:66`](../Atlas/Klain.lean#L66) |
| `Atlas.klain_iff` | [`Atlas/Klain.lean:78`](../Atlas/Klain.lean#L78) |
| `Atlas.klain_defects` | [`Atlas/Klain.lean:35`](../Atlas/Klain.lean#L35) |
| `Atlas.klain_volume` | [`Atlas/Klain.lean:92`](../Atlas/Klain.lean#L92) |
| `Atlas.medial_parallel` | [`Atlas/Yetter.lean:23`](../Atlas/Yetter.lean#L23) |
| `Atlas.medial_edges` | [`Atlas/Yetter.lean:47`](../Atlas/Yetter.lean#L47) |
| `Atlas.yetter` | [`Atlas/Yetter.lean:77`](../Atlas/Yetter.lean#L77) |
| `Atlas.six_areas` | [`Atlas/Reconstruction.lean:94`](../Atlas/Reconstruction.lean#L94) |
| `Atlas.areas_iff` | [`Atlas/Reconstruction.lean:103`](../Atlas/Reconstruction.lean#L103) |
| `Atlas.Five.parabola` | [`Atlas/Five.lean:28`](../Atlas/Five.lean#L28) |
| `Atlas.Five.five_areas` | [`Atlas/Five.lean:96`](../Atlas/Five.lean#L96) |
| `Atlas.regge_with_angles` | [`Atlas/Hinges.lean:83`](../Atlas/Hinges.lean#L83) |
| `Atlas.regge_fixed` | [`Atlas/Regge.lean:95`](../Atlas/Regge.lean#L95) |
| `Atlas.Edges.turn_twice` | [`Atlas/Regge.lean:33`](../Atlas/Regge.lean#L33) |
| `Atlas.Blue.discriminant` | [`Atlas/Quartic.lean:151`](../Atlas/Quartic.lean#L151) |
| `Atlas.Blue.positive_root_unique` | [`Atlas/Root.lean:42`](../Atlas/Root.lean#L42) |
| `Atlas.Blue.unique_positive` | [`Atlas/Root.lean:141`](../Atlas/Root.lean#L141) |
| `Atlas.Blue.root_signature` | [`Atlas/Signature.lean:121`](../Atlas/Signature.lean#L121) |
| `Atlas.Blue.positive_iff` | [`Atlas/Boundary.lean:72`](../Atlas/Boundary.lean#L72) |
| `Atlas.Blue.full_signature` | [`Atlas/Boundary.lean:122`](../Atlas/Boundary.lean#L122) |
| `Atlas.Blue.repeated_iff` | [`Atlas/Multiplicity.lean:157`](../Atlas/Multiplicity.lean#L157) |
| `Atlas.Blue.simple_of_distinct` | [`Atlas/Multiplicity.lean:112`](../Atlas/Multiplicity.lean#L112) |
| `Atlas.Blue.volume_iff` | [`Atlas/Orthocentric.lean:90`](../Atlas/Orthocentric.lean#L90) |
| `Atlas.Blue.sharp_bound` | [`Atlas/Maximum.lean:75`](../Atlas/Maximum.lean#L75) |
| `Atlas.Blue.realize_orthogonal` | [`Atlas/Attainment.lean:64`](../Atlas/Attainment.lean#L64) |
| `Atlas.Blue.maximum_volume` | [`Atlas/Attainment.lean:85`](../Atlas/Attainment.lean#L85) |
| `Atlas.Blue.orthogonal_rigidity` | [`Atlas/Rigidity.lean:69`](../Atlas/Rigidity.lean#L69) |
| `Atlas.Blue.unique_maximum` | [`Atlas/Rigidity.lean:98`](../Atlas/Rigidity.lean#L98) |
| `Atlas.Examples.paired` | [`Atlas/Examples.lean:15`](../Atlas/Examples.lean#L15) |
| `Atlas.Examples.half_integral` | [`Atlas/Examples.lean:28`](../Atlas/Examples.lean#L28) |
| `Atlas.Examples.unit_faces` | [`Atlas/Examples.lean:38`](../Atlas/Examples.lean#L38) |
| `Atlas.Examples.twins` | [`Atlas/Examples.lean:58`](../Atlas/Examples.lean#L58) |
| `Atlas.Examples.three_unit_faces` | [`Atlas/Examples.lean:89`](../Atlas/Examples.lean#L89) |
| `Atlas.Examples.three_unit_range` | [`Atlas/Examples.lean:96`](../Atlas/Examples.lean#L96) |
| `Atlas.Examples.extraneous` | [`Atlas/Examples.lean:112`](../Atlas/Examples.lean#L112) |

## 13 definition snapshots

| Name | Source |
|---|---|
| `Atlas.edges` | [`Atlas/Geometry.lean:52`](../Atlas/Geometry.lean#L52) |
| `Atlas.face` | [`Atlas/Geometry.lean:111`](../Atlas/Geometry.lean#L111) |
| `Atlas.medial` | [`Atlas/Yetter.lean:29`](../Atlas/Yetter.lean#L29) |
| `Atlas.wedgeArea` | [`Atlas/Yetter.lean:27`](../Atlas/Yetter.lean#L27) |
| `Atlas.areas` | [`Atlas/Reconstruction.lean:26`](../Atlas/Reconstruction.lean#L26) |
| `Atlas.signed` | [`Atlas/Reconstruction.lean:37`](../Atlas/Reconstruction.lean#L37) |
| `Atlas.Five.Fits` | [`Atlas/Directions.lean:99`](../Atlas/Directions.lean#L99) |
| `Atlas.Five.ExactlyTwo` | [`Atlas/Five.lean:55`](../Atlas/Five.lean#L55) |
| `Atlas.Edges.turn` | [`Atlas/Regge.lean:26`](../Atlas/Regge.lean#L26) |
| `Atlas.dihedral` | [`Atlas/Hinges.lean:29`](../Atlas/Hinges.lean#L29) |
| `Atlas.Blue.poly` | [`Atlas/Quartic.lean:119`](../Atlas/Quartic.lean#L119) |
| `Atlas.Blue.heronQuartic` | [`Atlas/Quartic.lean:125`](../Atlas/Quartic.lean#L125) |
| `Atlas.Blue.OrthogonalPairs` | [`Atlas/Orthocentric.lean:25`](../Atlas/Orthocentric.lean#L25) |
