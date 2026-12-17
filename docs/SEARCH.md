# Search record · 16 December 2026

**Conclusion.** I found no earlier publicly indexed Lean proof of the five exact targets below. The narrow claim is about the results of this search. The papers, several ingredients and some special cases are already public. The search gives no guarantee of priority, either for a formalization or for a mathematical argument.

## What counted as a match

A match would establish the same mathematical assertion in Lean under comparable hypotheses or a stronger theorem with a direct specialization. I treated proofs expressed as identities of abstract lengths as possible matches too. Shared names, citations, supporting lemmas and unproved statements were leads for inspection. A substantially different conclusion or a result requiring extra symmetry is recorded as adjacent work.

The [selection note](SELECTION.md) records the first decisions. The first targets came from the two reference repositories and the literature. The five-area problem arose from the reconstruction question. Blue’s question emerged in a separate literature pass, and I ran targeted polynomial and extremal-geometry searches before developing that proof. Further searches followed during the work, including a separate pass on multiplicities and real roots. The records combine the initial and follow-up checks. They do not imply that every search predated every proof.

## What was searched

| Source | Coverage | Record |
|---|---|---|
| Mathlib | Both the build pin `7bcc5e95` and an upstream checkout at `b876785b`. Case-insensitive searches of `Mathlib`, `Archive`, `Counterexamples` and `docs`. | [Paths, queries, positive controls and output](search/mathlib.log) |
| GitHub | 237 successful searches, comprising 176 code, 37 repository and 24 issue or pull request queries. Includes variations, controls, alternative proof assistants and unrelated hits. | [Query and URL ledger](search/github.jsonl) · [Issue titles](search/issues.jsonl) |
| Paper collections | Direct contents requests for four arXiv IDs in the matching Google DeepMind annual repositories and one successful control. | [HTTP results](search/paper-index.tsv) |
| Publication and discussion indexes | 43 arXiv, 42 OpenAlex, 7 Crossref, 14 Mathematics Stack Exchange, 9 MathOverflow and 9 grep.app requests. These 124 responses include one repeated service/query pair. | [Requests and returned titles or paths](search/catalogues.jsonl) |
| Primary texts | Definitions, hypotheses, equations and special cases were checked in the source papers. | [SHA-256 fingerprints of the PDFs consulted](search/papers.sha256) |

The GitHub log includes the exact query, search type, API URL, count and returned links. For the two results above 100 hits I requested page two. The count on one changed from 111 to 112 between requests. The ledger records both figures. None of the recorded API responses for the initial pages flagged incomplete results. That flag does not describe the completeness of the underlying index.

Across the code results there were 650 distinct URLs ending in `.lean`. A local keyword screen obtained 631 of these. In a follow-up I inspected five mirrored Mathlib sources and the opening of a further large proof concerning subdivision at the incenter. The 13 remaining URLs were from a Viviani control alone. Files overlap across snapshots and repositories. Reading selected declarations and searching locally is different from auditing all 650 files line by line.

## Findings by study

### 1 · Seven areas and reconstruction

[David Yetter](https://arxiv.org/abs/math/9809007) describes a medial parallelogram. [Crane and Yetter](https://arxiv.org/abs/1906.12224) give the identity and solve recovery from areas. [Havel](https://arxiv.org/abs/2204.08089) describes the seven areas and the relation between the two Gram matrices. Part I, Theorem 11 credits B. D. S. McConnell with the area characterization. Further queries covered both McConnell and Havel, compact Lean spellings and machine-readable paper numbers. This is the ordinary mathematical background of the first study. The formal targets are the exact four-to-three relation for actual Euclidean sections, labelled congruence from any six readings, and a realizability test.

- Searches included the paper identifiers, both spellings of “Tetrahedral” and “Tetrahedal”, medial section, parallelogram, bimedian, pseudoface, reconstruction and seven areas. Neither singular nor plural “medial parallelogram” matched a Lean file in the extension searches. A [Markdown match](https://github.com/veenrek/openwiki/blob/420ae31cf0a48b6b0ba573eb3c845d1c8e18d138/wiki/math/HO/9809007v2.md) describes the paper.
- [DeepMind’s tetrahedron and faces file](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2610.13964/Papers/arxiv_2610_13964/TetrahedronAndFaces.lean) connects a face with Heron’s formula and normals. It imports work about a medial axis. These are different from the three midpoint sections.
- [MO 284119 in Lean](https://github.com/lefttosolve2/open-math-agents/blob/da63bccc184f253b720c017624050a816dede6d5/proofs/mo-284119.lean) includes a four-area existence criterion. That adjacent result matters for the fifth study too. It does not reconstruct the shape from six readings.

### 2 · Two pairs of equal face areas

[Klain](https://arxiv.org/abs/2112.14918) proves the pairwise theorem and volume factorization. [Bang in Lean](https://github.com/redzwn/bang-lean/tree/6a38bb00ec948021b7f8a75e21c81888725a46f9) treats the stronger hypothesis of four equal face areas. That case was excluded from the project list.

The search covered reversible tetrahedra, congruent face pairs, equifacial tetrahedra, disphenoids, equal-area faces, Klain, the paper number and combinations of `faceOpposite`, `volume`, `Congruent` and `dist`. [PaperLib’s disphenoid result](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/Euclidean/Tetrahedron.lean#L619-L658) assumes all three pairs of opposite edges agree and deduces all four face areas agree. This study starts with two area pairs that may have different values. It deduces the corresponding edge equalities and actual triangle congruences, and proves a converse.

### 3 · Any five areas plus the volume

The question here is whether retaining only five readings but adding the volume suffices. The exact result is a two-to-one classification below a unique maximum for each of the 21 choices, modulo labelled congruence. An example also rules out congruence under any relabelling. This is a deduction developed for this project, with substantial existing background in inverse tetrahedral geometry, matrix methods and the literature above. I found no direct match for the classification. I would describe it as a follow-on result pending expert review.

Searches covered five areas, five measurements, pseudofaces, seven readings, fixed face areas, volume and reconstruction, with mathematical-literature searches on the same themes. [One “five” hit](https://github.com/rjwalters/lean-genius/blob/cdf4f0f68af711f82131b4b1a4fa014777870eb8/proofs/Proofs/FeuerbachsTheoremOQ02.lean) involves tetrahedron geometry in the context of a Feuerbach question. The four-area feasibility criterion and disphenoid results above are other near neighbours. [Havel, Part IV, Definition 7 and Proposition 8](https://arxiv.org/abs/2204.08089v12) describes a volume-preserving twinning operation on natural parameters. It preserves all three cut areas. Our initial pair changes one of them, so that construction cannot give this pair. A differently framed theorem on linear sections of a positive definite cone could subsume the argument without using any of these names.

### 4 · Euclidean Regge transformation

[Akopyan and Izmestiev](https://arxiv.org/abs/1903.04929) give a more general theorem. The target here is Euclidean existence, equal volume and the two fixed-edge interior dihedral angles. The full relation for the four moving angles, curved geometries and scissors congruence are beyond the formal claims.

“Regge” has many genuine matches. They include [rational Racah sums and Wigner 6j symmetries](https://github.com/cmbant/reasoner/blob/1821bddf177ae20d467da4ffdab362baca12a860/FormalResearch/Wigner/Regge.lean), [3j symbols](https://github.com/TauCetiProject/TauCeti/blob/9344511afb6d204327e2433f80dda28741d554a7/TauCeti/RepresentationTheory/SU2/ClebschGordan/ThreeJ/Regge.lean), and the [Regge function and Schläfli differentials](https://github.com/cmbant/reasoner/blob/1821bddf177ae20d467da4ffdab362baca12a860/FormalResearch/EuclTet.lean). The finite geometric transformation on arbitrary Euclidean simplices requires a new realization and exact metric comparisons. I did not locate those conclusions in the hits. Searches included Regge symmetry, semiperimeter, Cayley–Menger, volume, dihedral, complementary lengths and the paper number.

### 5 · The positive root and the maximum

[Blue’s PDF](https://daylateanddollarshort.com/mathdocs/Heron-like-Results-for-Tetrahedral-Volume.pdf), Theorem 6, equation (3.1) and §3.1, reports numerical evidence and explicitly leaves the root choice unsettled in that text. [Gerber’s 1975 paper, Theorem 7.1](https://doi.org/10.2140/pjm.1975.56.97) already supplies the geometric extremal characterization in greater dimension. An [online answer](https://math.stackexchange.com/a/2636694) discusses the root issue too. The displayed coefficient on that page differs from the PDF. See the transcription check below. A [later discussion](https://math.stackexchange.com/questions/5142918) refers to the largest real root. Choosing the largest root would by itself leave open how many are positive.

I searched Heron quartic, `heronQuartic`, hedronometry, Hedronometer, the exact paper title, orthocentric and perfect tetrahedra, extremal volume, real roots, the discriminant, Gerber, and spelling variants. In addition to the precise positive-root question, I checked for the assertions about reality, multiplicity and existence with infeasible data.

The final Lean proof includes the entire sign pattern on and off the flat boundary and uniqueness of the maximizing shape. The geometric uniqueness conclusion has classical background. Gerber’s Theorem 6.4 treats orthocentric simplices with specified altitudes. At fixed volume the given face areas determine those altitudes. His auxiliary equation uses a different parameter from Blue’s equation (3.1). The contribution highlighted here concerns the roots of that particular quartic.

- Three Lean-extension hits for “Heron Quartic” include the [three-input triangle expression](https://github.com/google-deepmind/formal-papers-2025/blob/c35046c6f54f42487dcdc813a46d326f771723eb/arxiv/2509.05480/Papers/arxiv_2509_05480/KosinskiZwonekDomain.lean) and [two related files on an inequality](https://github.com/drakestapleton/omega-principia/blob/80067edca5c7b3b72af2f90508b060dc886a6665/proofs/SU3StarCell56DSharp.lean). These concern a different quartic.
- A README led to [an integer Cayley–Menger identity](https://github.com/lluiseriksson/exact-blundon-pedoe-brahmagupta-cayley-menger-simplex-geometry/blob/main/lean/BlundonPedoeCayleyMengerGeometry.lean), file blob `a23ccf5a7b913f1001a4c54f5a0740f14aa94604`. I checked `orthocentric_tetrahedron_cayley_menger`. Its variables are integers representing edge data. It does not select the root of a polynomial in the face areas.
- [Orthocentric tetrahedra](https://github.com/facebookresearch/atlas-lean/blob/e8884ae5045dacf2ab52d19970d20e041c492a06/MathlibExt/Geometry/Euclidean/OrthocentricTetrahedron.lean) and [PaperLib on orthocentric simplices](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/Euclidean/OrthocentricSimplex/Basic.lean) provide relevant geometry. A [Gerber citation](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Geometry/Euclidean/OrthocentricSimplex/HausdorffCentroid.lean) is in a file about centroids and integration. I found no corresponding full volume quartic proof.
- The [OpenAlex abstract](https://openalex.org/W7223206407) for *Five Theorems on the Orthocentric Tetrahedron* concerns named points, spheres and incidence. I could inspect the indexed abstract but could not read the full text through Zenodo.

**Transcription check.** The PDF has 40 σ★² σ₁ σ₄ in the coefficient of U. The linked answer as retrieved has 40 σ★ σ₁ σ₄. The former gives zero for W = X = Y = Z = 1 and U = 64/27. The latter gives −573440/27. [The independent script](../scripts/check_quartic.py) also checks the Lean expression against the PDF transcription and computes a symbolic resultant. The positive-root statement concerns the PDF polynomial throughout.

## What the search can miss

A control for Viviani returned 27 results with `language:Lean` and 88 with `extension:lean`. For disphenoids the counts were 10 and 48. A search of the README index recovered the reference Bang project even though it was absent in broad code results. The old paper on medial parallelograms has several identifiers and spellings. Search service coverage, file sizes, mirrors, default branches, language detection, mathematical notation, other languages and publication delays all matter. The annual paper paths were checked at individual locations. A 404 there says nothing about a proof under another name.

General-purpose web searches were noisy or challenged and were excluded from the counts. I also do not count a blocked Zenodo request as evidence. Most literature APIs return ranked shortlists, limited here to 10–20 entries. There was no semantic search of all proof objects, private repositories or paywalled texts. Prior work could use dual Gram matrices, quadrilateral spaces or angular momentum terminology with none of the search phrases. A novel-looking corollary can be immediate to a specialist.

Before a public priority claim, rerun the searches, inspect any new results, and invite review by people working on tetrahedral geometry and formalization. A defensible description at this stage is “AI-assisted Lean 4 proofs including a resolution of the positive-root ambiguity stated in Blue §3.1”.
