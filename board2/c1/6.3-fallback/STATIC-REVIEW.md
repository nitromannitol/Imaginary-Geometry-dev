# Static review of the never-compiled 6.3 chain (ticket b-1221-0551 sources, immutable)

Recorded 2026-12-21T11:45:49Z by igc-c1. Sources reviewed as they stand in the ticket (sha-checked by run-batch.sh);
no source was changed. Review = every cross-module call checked against the callee's header,
every Mathlib/toolchain name checked in the pinned .lake tree, every defeq-dependent step traced.

| Module | Lines | Result |
|---|---|---|
| N6_3MeetEvent | 130 | earlier whnf timeout at measurable_merge_time (b-1221-0457); restructured; probe p1..p10 isolates it; variants A/B/C in MergeTimeVariants.lean |
| N6_3LandMerge | 76 | OK: translate = atInfinity = OnePoint.map, map_some rfl; disjoint_of_merge argument order matches |
| N6_3LandCore | 166 | OK: ConfinedLanding gives realPt j = l.run t (rewrites valid); prefix_transfer_trace_pre order/result match |
| N6_3LandSet | 162 | OK: openTrace_part set-builder form matches destructuring; embedAt_zero, translate_closure, mem_closure_half, abs_re_le_norm exist |
| N6_3CondCore | 115 | OK: right_pocket_ready / local_records_of_gff / corridor_pos shapes; ae lemmas reachable via PocketRecords -> ConditionalBank -> FiniteSimple |
| N6_3CondAll | 84 | OK: subst on v-u=y; Measure.fst defeq map Prod.fst; secondLine unfolds to graphPath form |
| N6_3PieceCoupling | 269 | OK: paired_fst stated with map Prod.fst (rw matches); MergeCouplingAC tuple order; unop% makes translate (-y) = -(y:C) as in DomOpen/Line; norm_word has include hk hw |
| N6_3CoverAll | 291 | OK: height_real = 1 - 1/(x^2+1) (inequality direction right); Rec gives abs a < abs b; push_neg still defined (Mathlib/Tactic/Push.lean:283); IsInducing.closure_eq_preimage_closure_image, isCompact_preimage_iff, IsClosed.csSup_mem, exists_nat_one_div_lt, Complex.norm_real present as lemmas |
| N6_3Root | 35 | OK: termRef abbrev = inChart exchange (adjLaw ..), backwards = map Curve.rev, so (h32 ..).1 has the hrev type |

Cross-check with the 8.2 extraction: the extraction moves N6_6Pocket.exists_ispec into N6_6PocketSpec under the
same namespace and N6_6Pocket imports it, so CoverAll's N6_6Pocket.exists_ispec resolves in either tree.

Toolchain facts used: Meta.Config.zetaDelta default true (Lean/Meta/Basic.lean:196), so set-variables unfold
in unification and instance search; anonymous constructor and numeric projections unfold defs via whnf.

Residual risk (only compile can settle): elaboration time in MeetEvent (fallbacks ready), and the
defeq-heavy exact steps in CondAll/PieceCoupling (all traced, none needs more than delta/beta/zeta/proj).
No fix is pending; next ticket needs no 6.3 source change unless b-1221-0551 reports one.

## 2026-12-21T11:46:24Z addendum: N23_1Strict (same ticket)
OK. Its conclusion is token-identical (whitespace-normalized diff) to the conclusion of the tracked
N23_1.n23_1_of_exitWitness; N22_1.exitWitness has exactly the hW1 type; opens are identical
(IGBlueprint IGBlueprint.Lib N21_2 N20_0) and no def in namespace IGBlueprint.Lib.N23_1 shadows a name
of the conclusion, so the strict namespace elaborates the same statement.
