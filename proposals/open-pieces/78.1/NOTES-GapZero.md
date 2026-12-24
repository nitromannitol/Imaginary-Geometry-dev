# Thirteen files of 78.1 and the clause `GapZero` in `Base`

`Base` in `N78_1FinWrd.lean` ends with the clause `GapZero e x γ` after the clause for both `j`. Thirteen files of `leo/78-80-11-pieces` still read the last part of `Base` as the clause for both `j` alone (`hj j` in place of `hj.1 j`), so they do not compile over the present `N78_1FinWrd.lean`:

`N78_1FinCutA`, `N78_1FinCutF`, `N78_1FinCutS`, `N78_BaxEnd`, `N78_BaxSmp`, `N78_BdsFin`, `N78_Bon`, `N78_BtlEnd`, `N78_BtlTim`, `N78_DecWrd`, `N78_RcvArc`, `N78_RcvArr`, `N78_RcvGood`.

`GapZero.patch` beside this note repairs them (`patch -p1` in the root of the branch; it applies to `afb3b06c`; since 24 December, 01:43 UTC, with one hunk more, `N78_BdsFin` line 146, which was missing). Only this is changed, no statement. With it the files up to `N78_RcvDec` have been compiled.

Forty files are among these thirteen or above them; the uppermost are `N78_1FinHdt`, `N78_InsLif`, `N78_InsMac`, `N78_RcvDec`. So `cuts`, `trueDec_measurable`, `decor_exists`, `first_lift_ae` and `second_exists_ae` need the patch. By the import lines, `N81_2Zjp`, `N79_1DmfNod`, `N78_MtoFin`, `N78_MhgFin`, `N78_MhqFin`, `N78_MopFin`, `N78_KerFin` and `N78_TrlFin` do not use any of the forty.
