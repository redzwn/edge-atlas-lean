# Credits and scope

Copyright 2026 redzwn. Released under the [Apache License 2.0](LICENSE).

Edge Atlas was conceived and directed by redzwn. The research, Lean formalization and original interactive models were developed with GPT-6. This is an AI-assisted research draft. It assigns no scholarly author list or version of record to the new work.

## Prior projects

[Bang’s theorem](https://github.com/redzwn/bang-lean/tree/6a38bb00ec948021b7f8a75e21c81888725a46f9) and [Viviani’s theorem](https://github.com/redzwn/viviani-lean/tree/10be5e437de27908deb7c96e15bc5a685d9987ae) informed the verification workflow. Their own citation files and license notices apply to those projects.

The declaration audit in `scripts/Audit.lean` is adapted from Bang’s audit. The workflow in `scripts/verify.sh` follows Bang’s verification script with Edge Atlas targets, snapshots, replay order, independent export checks and deliberate rejection tests. Both adaptations are identified in the files. Bang’s project is under the same [Apache License 2.0](LICENSE).

## Mathematical and software sources

The [research note](docs/One-volume-four-roots.pdf) and [search record](docs/SEARCH.md) credit Blue, Gerber, Yetter, Crane, McConnell, Havel, Klain, Akopyan and Izmestiev and link to source papers and related formal work. Recorded public searches retain bibliographic metadata, short search excerpts and source links. The license above covers the work made for this project. Recorded excerpts, titles and other people’s text stay with their owners. Lean, Lake, Mathlib and their dependencies retain their respective licenses. The [build guide](README.md) lists the tools used for verification.
