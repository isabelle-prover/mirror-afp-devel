# Isabelle/DOF

Isabelle/DOF is a Document Ontology Framework on top of Isabelle/HOL. It allows
for defining ontologies, and for enforcing them while a document is written and
evolves. The documents are checked by Isabelle and typeset with LaTeX.

This directory is the Isabelle/DOF entry of the
[Archive of Formal Proofs (AFP)](https://www.isa-afp.org/). Changes with respect
to earlier versions are listed in [NEWS.md](NEWS.md).

## Prerequisites

* **Isabelle 2026**, from <https://isabelle.in.tum.de/>.
* **The AFP** that belongs to your Isabelle version. Isabelle/DOF needs the
  entries `Regular-Sets` and `Functional-Automata`.
* **LaTeX**: [TeX Live](https://www.tug.org/texlive/) 2022 or newer, with all
  updates applied. Documents are built with `lualatex`. A full installation
  (`texlive-full` on Debian and Ubuntu, MacTeX on macOS) is the easiest choice.

Isabelle and Isabelle/DOF evolve together, so always use matching versions.

In the commands below, `isabelle` is the tool in the `bin` directory of your
Isabelle installation. On macOS this is, for example,
`/Applications/Isabelle2026.app/bin/isabelle`.

## Installation

1. Install Isabelle and LaTeX.
2. Download the AFP from <https://www.isa-afp.org/download/>, unpack it, and
   register it as an Isabelle component:

   ```console
   isabelle components -u /path/to/afp/thys
   ```

3. Build Isabelle/DOF once. This takes a few minutes:

   ```console
   isabelle build -b Isabelle_DOF
   ```

## The Manuals

The **user manual**, which shows how to write documents, is the document of the
session `Isabelle_DOF`; it is available on the AFP website. To generate it
yourself:

```console
isabelle build -o document=pdf -o document_output=output Isabelle_DOF
```

The result is `output/document.pdf` in the directory of this entry.

For expert users, there is also the **reference manual** (concepts, commands, the
ontology definition language and the implementation), a session of its own:

```console
isabelle build -o document=pdf -o document_output=output Isabelle_DOF-RefMan
```

The result is `thys/refman/output/document.pdf`.

## A First Document

Create a directory `MyPaper` with three files.

`MyPaper/ROOT`:

```
session MyPaper = Isabelle_DOF +
  options [document = pdf, document_output = "output", document_build = dof]
  theories
    MyPaper
  document_files
    "preamble.tex"
```

`MyPaper/MyPaper.thy`:

```isabelle
theory MyPaper
  imports Isabelle_DOF.scholarly_paper
begin

use_template "scrartcl"
use_ontology "scholarly_paper"

title*[title::title]\<open>My First Document\<close>

text\<open>The formula \<^term>\<open>x + y = y + (x::nat)\<close> is checked by Isabelle.\<close>

end
```

`MyPaper/document/preamble.tex`: an empty file, for your own LaTeX packages and
settings.

Build the PDF, which is written to `MyPaper/output/document.pdf`:

```console
isabelle build -D MyPaper
```

To edit the document in Isabelle/jEdit:

```console
isabelle jedit -d MyPaper -l Isabelle_DOF MyPaper/MyPaper.thy
```

The *Document* panel of Isabelle/jEdit builds the PDF while you are writing.

The entry provides the ontologies `scholarly_paper` and `technical_report`, and
the document templates `lncs`, `scrartcl`, `scrreprt` and `scrreprt-modern`.

## Add-Ons

Further ontologies, document templates, examples, and the tool `dof_mkroot`,
which creates new document projects, are not part of the AFP. They are
distributed via [Zenodo](https://doi.org/10.5281/zenodo.3370482). The
development version is in the
[Git repository](https://git.logicalhacking.com/Isabelle_DOF/Isabelle_DOF).

## Troubleshooting

* **`Bad document_build engine "dof"`**: the engine is available to sessions
  whose parent chain contains `Isabelle_DOF`. Listing `Isabelle_DOF` under
  `sessions` only is not enough. For a session with another parent, see
  `README_DEVELOPMENT.md` in the Git repository.
* **`Missing export "dof/use_template"`** (or `"dof/use_ontology"`): the
  document needs the commands `use_template` and `use_ontology`, as in the
  example above.
* **Duplicate session `Isabelle_DOF`**: you have both the AFP and the Git
  version registered. Delete the line `Isabelle_DOF` in the file `thys/ROOTS`
  of your AFP installation.
* **LaTeX errors about missing files**: update your TeX Live installation, or
  install the full distribution.

## License

2-clause BSD license (SPDX-License-Identifier: BSD-2-Clause).
