# CenteredMaximal

These seven Lean files come from [Yongxi Lin's recursive proof](https://github.com/CoolRmal/centered-maximal-constant/tree/82c71aca752f479625b0bce9d70b84c80ebc34fc/CenteredMaximal)
at commit `82c71aca752f479625b0bce9d70b84c80ebc34fc`, supplied with the construction.
They retain the author's notices and [Apache 2.0 license](LICENSE).
The only local edits update deprecated `Real.enorm_` lemma names in
`Recursive/Local.lean` and `Recursive/Assembly.lean` for Mathlib 4.36.

The [two-column proof](../../SquarePacking/HardyLittlewood.lean) uses
`Recursive.lift_win` and `Recursive.periodic_bound`. The finite example, cut
checker and original bound from the upstream project are unnecessary here.
