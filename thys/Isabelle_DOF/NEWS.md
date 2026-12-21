# NEWS

## Isabelle/DOF 2026 (for Isabelle 2026)

### Installation

* Requires Isabelle 2026, the AFP for Isabelle 2026, and TeX Live 2022 or newer.
  See [README.md](README.md) for the installation steps.
* The document of the session `Isabelle_DOF` is now the new user manual. The
  reference manual is the separate session `Isabelle_DOF-RefMan`.
* Documents are previewed with the *Document* panel of Isabelle/jEdit.

### Major Changes

* Substantially improved performance through deeper use of Isabelle's
  parallelization. The core has been revised and split into several theories,
  and is now closer to modern Isabelle versions.
* The document commands (`text*`, `Theorem*`, ...) accept a local theory target,
  as in `text* (in L) [...] \<open>...\<close>`, so that the text can refer to the
  facts of a locale.
* The standard library `Isa_COL` has native grid tables: the antiquotation
  `\<^gridtbl>` typesets tables drawn in the style of reStructuredText. The text
  of a cell is document text, so all antiquotations can be used in it. The
  options `indent` and `margin` shift the table and limit its width.
* `Isa_COL` provides more macros and shortcuts, such as `\<^eg>`, `\<^ie>`,
  `\<^etc>`, `\<^center>` and `\<^isabelle>`.
* A new user manual complements the revised reference manual.

### Minor Changes

* Instances created by commands with a target, such as `text* (in L)`, are
  global. Their names do not get the locale as a prefix.
* A grid table cell may consist of a single symbol such as `\<checkmark>`.

### Add-Ons

The following is distributed via Zenodo and the Git repository, not the AFP:

* A new ontology for exercise sheets and exams. One source can be typeset for
  students, professors and examiners.
* Revised examples, including a new paper on an operational semantics of CSP
  that uses local theory targets.
