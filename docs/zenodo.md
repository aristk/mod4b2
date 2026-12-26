# Zenodo deposit

The preprint and its Lean formalization belong to one record. The sole author is **Arist Kojevnikov**.

## Prepare the files

From a Git checkout of the version to deposit, run the [verification commands](../README.md#verify-the-proof) and then run the following.

```sh
sh scripts/package.sh
(cd dist && shasum -a 256 -c SHA256SUMS)
```

The script takes both files from the same commit at `HEAD` and prints the commit hash. It ignores uncommitted changes. The ZIP file contains the tracked sources, build configuration, metadata and license. The PDF is provided separately. The script runs entirely locally.

| File in `dist/` | Purpose |
| --- | --- |
| `mod4b2-0.1.0.pdf` | Main preprint, nine pages |
| `mod4b2-0.1.0-source.zip` | Lean project and LaTeX source |
| `SHA256SUMS` | SHA-256 checksums for both files |

## Create a preprint record

1. Start a [new upload on Zenodo](https://help.zenodo.org/docs/deposit/create-new-upload/). Upload the PDF and the source ZIP. Select the PDF for the preview.
2. Select **Publication → Preprint**. Use the title, description, creator, keywords and related identifiers in [`.zenodo.json`](../.zenodo.json). Enter the family name **Kojevnikov** and given name **Arist**. Use English, version **0.1.0**, open access and the **Apache License 2.0**. The preprint is dated 26 December 2026.
3. Review the draft, its file preview and its citation before publishing. Use one DOI for this version of the preprint and accompanying sources. The DOI **10.5281/zenodo.25651784** was reserved with the draft and is already in the PDF, [`CITATION.cff`](../CITATION.cff) and the README. It resolves only after publication. If the draft is deleted and recreated, the DOI changes: update these three files and rebuild with `scripts/package.sh`.

This procedure uses the manual upload form. Zenodo also supports [metadata for GitHub archives](https://help.zenodo.org/docs/vcs/describe-software/zenodo-json/). Avoid a second record for the same version through GitHub release archiving.
