# Formalization of Argumentation Frameworks

In this folder, an encoding of Dung-style abstract argumentation frameworks (AFs) into higher-order logic (HOL)
(aka. extensional type theory) is presented.

## File structure

```
.
├── Argumentation_Adequacy.thy   --- Proves some exemplary theorems to demonstrate the adequacy of the encoding
├── Argumentation_Base.thy       --- Basic definitions on arguments, extensions, labellings, etc.
├── Correspondence.thy           --- Correspondences between labellings and extensions
├── Extensions.thy               --- Extension-based argumentation semantics
├── Ext_Properties.thy           --- Proves some properties of extensions and refutes others
├── Ext_Relationships.thy        --- Proves inclusion relationships among extensions
├── Labellings.thy               --- Labelling-based argumentation semantics
├── Lab_Order.thy                --- Commitment order for labellings
├── Lab_Properties.thy           --- Proves some properties of labellings and refutes others
├── Lab_Relationships.thy        --- Proves inclusion relationships among labellings
├── Argumentation_Misc.thy       --- Miscellaneous basic definition (sets, relations, orderings, etc.)
├── README.md                    --- This README file
├── ROOT                         --- Isabelle session root
├── simplified                   --- Contains simplified AF definitions (analogous naming scheme)
└── Zorn_Lemma.thy               --- Useful lemmas concerning orderings (incl. Zorn's)
```

