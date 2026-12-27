# Third-party code

## `LowDensity/Int/Kneser.lean` — Kneser's addition theorem

- Source repository: https://github.com/YaelDillies/MiscYD
- Upstream commit of the local copy the file was taken from: `f2f1d413b681dfd7a0f0e8481aee3ab7e0bae7ba`
- Original files: `MiscYD/AddCombi/Kneser/MulStab.lean` and `MiscYD/AddCombi/Kneser/Kneser.lean`
- Authors and copyright: © 2023 Mantas Bakšys, Yaël Dillies (header kept in the file)
- Licence: Apache License 2.0 (a copy of the licence text must accompany any redistribution)
- Changes: the two files are concatenated into one; the `module` / `public import` / `public section`
  header lines are replaced by ordinary imports and the second file's import of the first is dropped.
  In the copy in this folder the stabilizer and the theorem are also renamed throughout, with the suffix
  `Lib` (`mulStab` to `mulStabLib`, `addStab` to `addStabLib`, `mul_kneser` to `mul_kneserLib`,
  `add_kneser` to `add_kneserLib`, and the lemma names built from them), so that the names do not clash
  with other imports of this project. The header comment of the file writes the first original file
  name with that suffix; the original name is `MulStab.lean`. Apart from these renamings no statement
  or proof is modified. Adaptations used by this project are in `LowDensity/Int/Stab.lean`, not in the
  vendored file.

Everything else under `LowDensity/` was written for this project.
The Apache-2.0 licence text is in `LICENSE-APACHE-2.0.txt` (copied from the source repository).
