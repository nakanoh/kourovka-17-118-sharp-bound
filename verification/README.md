# Local verification record

These files describe local checks on 2026-12-26. No registry review or hosted CI run is implied.

| Record | What was checked |
| --- | --- |
| [lean.log](lean.log) | Clean project build, sequential replay of six compiled modules, eight axiom reports and source scan |
| [comparison.log](comparison.log) | Local comparison of the Challenge and Solution exports, plus NanoDa and con-ron checks of Solution |
| [dependencies.log](dependencies.log) | Archive commit IDs and file contents of Mathlib and its eight pinned dependencies |
| [metadata.log](metadata.log) | v0.4 schema, Palomar metadata and source checks, consistency with Comparator and statement alignment |
| [SHA256SUMS](SHA256SUMS) | SHA-256 of the packaged sources, configuration, documentation and logs |

## Lean build and replay

The project used the Lean 4.36.0 Linux distribution and Mathlib v4.36.0.
Lake's package overrides pointed to locally unpacked GitHub source archives and
their matching compiled dependency caches. Every regular archive member was
compared with the corresponding local file, and the Git archive commit IDs were
matched against the manifest. New project artifacts were rebuilt in an empty
build directory with `-DwarningAsError=true`. The [Lake configuration](../lakefile.toml)
disables the `sorry` warning only for Challenge. A normal checkout uses the pinned
Git dependencies. No machine-specific path or compiled module is shipped.

The [verification script](../scripts/verify.sh) checks all seven Lean source files.
Only [Challenge.lean](../Challenge.lean) contains `sorry`, once for each of its
four statements. [Solution.lean](../Solution.lean) imports the proof modules
independently of Challenge. The script runs one `leanchecker -v` process per
compiled module. [Audit.lean](../Audit.lean) checks the Solution side by printing
the axiom dependencies of the four main results and four implementation lemmas.
For each of these eight declarations the expected list consists of `propext`,
`Classical.choice` and `Quot.sound`.

Run `bash scripts/verify.sh` from the repository root for both stages.
To run them separately, use `bash scripts/verify.sh build` and then
`bash scripts/verify.sh replay`.

## Statement and comparison checks

The upstream [file](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/Kourovka/17_118.lean)
has Git blob ID `03c0512cec62be5604766d55638d84f89353cf1f`. For the upper
statement the initial existential function binder was removed, a natural
number c was bound before G, the class hypothesis was inserted after the
p-group hypothesis, and the final bound was changed from f p to p^c.
The resulting whitespace-normalized token sequence agreed in both modules.

The two NDJSON exports use the four names in [comparator.json](../comparator.json).
Challenge supplies the statements and Solution supplies the proofs. Comparator
checks the agreement of the statements and applies the permitted axiom list to
the Solution proofs. The host rejected bubblewrap's request to create a
NETLINK_ROUTE socket. The local comparison
therefore used Lake's two from-export options and its no-sandbox mode, which
prints an explicit warning. This local run does not establish sandbox isolation.
The [comparison log](comparison.log) records the Comparator result and the
independent checks of the Solution export by NanoDa and con-ron.

For the standard comparison use `lake comparator` at the repository root on a
host that supports bubblewrap and user namespaces. The [GitHub Actions
workflow](../.github/workflows/lean.yml) covers the build, replay and axiom audit,
Comparator, NanoDa and con-ron. See the [workflow instructions](../README.md#github-actions).
Running it leaves submission to Palomar as a separate step.

## Palomar packaging

The metadata passed the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml)
v0.4 schema. The local [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission)
checks used `load_formalization_metadata` and `inspect_lean_sources`.
The statement-only Challenge fits within the 300-line and 32 KiB advisory
thresholds of the [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).
The [v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json)
excludes deliberate Comparator placeholders from the proof counts.
Accordingly, [formalization.yaml](../formalization.yaml) records zero unresolved
proofs and zero placeholders in proof-development definitions.
The hosted render, full intake and editorial review have not been run.
