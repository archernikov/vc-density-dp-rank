# Verification notes

The two targets are `VC.main` and `VC.home`. The check compares their
elaborated statements against [Challenge.lean](Challenge.lean). Reading
that file is the separate mathematical check that these statements
express the intended result. See the [definitions guide](README.md#how-to-audit-the-statement)
and the [proof guide](PROOF.md).

## Reproduce the checks

Run the following in a fresh checkout with an unmodified manifest, Git
and Elan. The build with no explicit target is equivalent to building
`Solution`. The second line below uses Bash and requests the Mathlib
cache only for the modules imported by this project and their dependencies.
The cache is optional. For a machine with limited memory one can first
run `export LEAN_NUM_THREADS=2`.

```bash
set -eo pipefail
lake exe cache get $(find VCdensity -name '*.lean' -exec awk '/^public import Mathlib\./ {print $NF}' {} + | sort -u)
lake build Solution
lake build Examples
lake env lean Audit.lean | diff -u AXIOMS.txt -
lake build Challenge
```

The final build should give exactly two placeholder warnings in the
Challenge. In the other direction, importing `Solution` does not import
`Challenge`. The two modules declare the same names in separate
environments. The configuration's empty `definition_names` list is
intentional. All eight definitions have bodies on both sides. The only
omitted proofs are the two named theorems in the Challenge.

On Linux with a working Bubblewrap sandbox run

```sh
lake comparator --config=comparator.json
```

The toolchain also offers `--paranoid` for additional checkers. See
`lake comparator --help` for details. Palomar has its own procedure for
building, isolating and replaying the two exports.

## What was checked locally

The checks below used macOS on Apple silicon. They used
[Lean 4.36.0](https://github.com/leanprover/lean4/commit/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)
and the corresponding
[Mathlib release](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
The project uses `autoImplicit = false`.
The local registry checks used functions and scripts from
[PalomarSubmission at e6254ae](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8).

| Check | Local result |
|---|---|
| Source files | All 71 Lean files passed the source scan and Lean header parser. The Solution depends on 67 other local modules, counting direct and transitive imports. The 68 files together contain 27,705 lines. |
| Statement | 104 lines, 4,315 bytes, three direct Mathlib imports. The two statements printed by Palomar's core notation audit agreed across modules. |
| Pins | Checked the Mathlib release tag, the toolchain, the exact manifest closure of eight additional packages and the revisions of the nine local checkouts. |
| Metadata | The Palomar metadata loader accepted the record. The license detector matched Apache-2.0. Human credit and distribution terms should be confirmed before publication. |
| Axiom audit | [Audit.lean](Audit.lean) requests reports for 2,302 named declarations, including examples. [AXIOMS.txt](AXIOMS.txt) contains the output. Both targets use exactly `propext`, `Classical.choice` and `Quot.sound`. All other entries use subsets of these. |
| Independent statement extraction | Compiled the Challenge without any project proof objects on its Lean search path. A second extraction using a fresh canonical module alias from Palomar's protected configuration gave the same export digest. |
| Statement rendering | Built `Challenge:literate` with [Palomar's pinned Verso](https://github.com/PalomarRegistry/verso/commit/6674cf83c82a2c260bf5827d44e58f26568f7cbe), ran `verso-html`, and passed the result through the Palomar sanitizer. Both targets appeared in the rendered file and the core notation audit still matched. |
| Comparison | Lake Comparator accepted both targets from the separate exports. In a negative control it rejected a temporary Challenge changing $r$ to $r+1$ in the conclusion of `VC.main`. |
| Definition mismatch test | A second temporary Challenge kept the theorem signatures and changed the universal quantifier in `VC.Realizes` to an existential. Comparator, con-ron and con-leche rejected the changed definition. |
| Kernel checks | Lean's kernel, con-ron, con-leche, NanoDa, leanchecker-paranoid and Lean4Lean accepted the main proof export. The additional checkers also accepted an export targeting all 2,302 audit names. Both con-ron and con-leche separately compared the Challenge and Solution exports. |

The local Comparator run used precomputed exports with sandboxing disabled
on macOS. Bubblewrap is Linux-specific. The local scripts checked the
pinned package revisions and their source paths against the release and
the repository policy. Palomar performs its own trusted dependency
resolution, isolation and verification. These local checks confer no
registration or independent editorial review.

## Export details for reviewers

The following are SHA-256 digests from the local run of `leanexport`
3.1.0. The counts in the third column are the accepted declaration
counts printed by con-ron. The files serve as inputs for the checkers and are omitted from Git.

| Export | Bytes | Declarations | SHA-256 |
|---|---:|---:|---|
| Challenge | 72,719,452 | 16,193 | `a4b763f3740bb8d65431d4996d8a1401c09b7509d77fbf698a89e1b43b3801f8` |
| Solution | 208,307,165 | 32,064 | `d0e628936aecc40a032b1d725bcaaafb49157982e067961b6f4e544ce6bccae2` |
| All audit names | 212,296,325 | 32,582 | `c82af5e9313264d34c584c83a4061863c0b8ad87e9c1ee1779f12d07797835c0` |

The Solution export contains 2,134 of the 2,302 names in the audit,
including both theorems and all eight definitions from the Challenge.
The larger replay includes all 2,302 names. In both proof exports
the only axiom records were the three listed above. The Challenge
also contains `sorryAx`, as intended.

To reconstruct the inputs after the builds above, these are the target
names in order. Run in Bash from the project root.

```bash
set -eo pipefail
targets=(
  Quot Quot.mk Quot.lift Quot.ind VC.main VC.home
  propext Classical.choice Quot.sound
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList Char.ofNat List eagerReduce Nat String String.mk
  Char optParam autoParam semiOutParam outParam
)
out=$(mktemp -d)
printf 'Writing exports in %s\n' "$out"
lake env leanexport Challenge -- "${targets[@]}" > "$out/Challenge.ndjson"
lake env leanexport Solution -- "${targets[@]}" > "$out/Solution.ndjson"
all=("${targets[@]}")
while read -r name; do
  all+=("$name")
done < <(awk '$1=="#print" && $2=="axioms" && $3!="VC.main" && $3!="VC.home" {print $3}' Audit.lean)
lake env leanexport Examples -- "${all[@]}" > "$out/All.ndjson"
shasum -a 256 "$out"/*.ndjson
```

These digests identify the observed exports. The validity test is
checking the declarations and comparing the statements. For example,
a change in exporter or ordering can change a digest.

For additional kernel checks against a proof export, run
`lake env leanchecker-paranoid --silent --from-export "$out/Solution.ndjson"`
or `lake env lean4lean --import "$out/Solution.ndjson"`. For NanoDa
the local check used a hard error on every axiom outside the permitted
three. The con-ron binary came from the
[release chosen by Palomar](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/checker-revisions.json)
for Lean 4.36.0, Lean 4.37.0-rc2 at
[97c12b4](https://github.com/leanprover/lean4/commit/97c12b4b3a30da846df0acb6ea9bedffa21428ea).
The supplementary con-leche comparison used the same release.
Both programs ran with `--verified`, and in a second pass with
`--verified --compare "$out/Challenge.ndjson" "$out/Solution.ndjson"`.
The project itself uses only the Lean version in `lean-toolchain`.
