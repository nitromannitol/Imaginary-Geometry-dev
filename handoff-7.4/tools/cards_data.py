card('01','AmbientGeom','AmbientGeom',['TerminalAt','AmbGeom','terminal_connect','terminal_active','ambCursor_geom','ambCursor_terminal_geom'],
 'the 32 accepted modules (WallAlgebra to AmbientFresh, on team/c6)','Compiles without errors since 22 Dec 01:08 UTC. Acceptance: see PLAN.md, table of modules.',
 ['Nothing to prove. `AmbGeom p k s h c` is the invariant of the ambient cursor; `ambCursor_terminal_geom` gives, almost surely, a step m with the terminal description `TerminalAt` of the completed arc.'],
 ['- none'],['- `levelAt_pull` needs explicit `(φ := …) (f := …) (g := …)`.'])
card('02','AmbientTerminal','AmbientTerminal',['given_push','given_mix_along','terminalAt_law','fiber_connect','fiber_active','ambient_terminal_kernel','ambient_terminal_pocket_fresh'],
 '7.4/01, PocketReader','Last recheck: one real error (a unification timeout in `measurable_affField_comp`), repaired. Acceptance: see PLAN.md, table of modules.',
 ['Fresh proof (not n2\'s): the completing step is fibered over the state before it. On a fiber the arc and the pocket field are a fixed measurable function of the current field (`fiber_connect`, `fiber_active`), whose law is the kernel `afterUpKernel` of the arc; `given_mix_along` mixes over the fibers and `given_sum` adds the steps m.'],
 ['- `affField`, `measurable_affField_comp`, `afterUpKernel_eq` (PocketReader).'],
 ['- `(measurable_affField _).comp …` times out in unification: use `measurable_affField_comp`.'])

GT=['- General traps are in PLAN.md, section "Recurring errors". Read them once before the first repair.']
R='n2\'s proof is kept; it was drafted without a compiler, so the errors are elaboration errors, not gaps in the mathematics, unless noted here.'

card('03','RandomLocality-bridge','RandomLocality',['pocket_int_bridge'],
 'increment 2 (PLAN.md)','Statement fixed. 12 errors at the compile of 01:04 UTC (names `WangWu.*` are repaired since; recheck first).',
 ['Interior bridge between the bank pieces `polyBankB v₀ q cs` (pocket side, stage b, time Q) and `polyBankA w₀ cs` (ambient side, stage a, time T_t).',
  '1. `V₁`, `V₂` are the centred drivers; `ψ := fwdMap V₂ T_t ∘ localCoord q.chart ∘ fwdMapInv V₁ Q` maps H to H, is holomorphic and injective (the traces correspond by `heq_tr`).',
  '2. `ψ` extends continuously to the real line near 0 and is real there, so it extends by Schwarz reflection; `N6_4.anchored_turn` fixes the argument at one real point and gives `Tendsto μ → 0`.',
  '3. Both tips are fresh, so `ψ` tends to 0 at 0. The three claims are then read off for `χ := ψ`.',
  '4. The last block needs that the two physical bank pieces agree: use `pocketBank_physical` (already in the proof text).'],
 ['- `pocketBank_physical hq_of hA hmaps hp : (pocketBank v q A).f p ∈ closure half ∧ q.chart ((pocketBank v q A).f p) = A.f p`; `hmaps` is stated on `points stdCap.inside`: `rw [N6_4.points_stdCap] at hz`.',
  '- `N4_5J.pocket_facts hq` = ⟨diff, maps, inj, image = points dom, ContinuousOn arg⟩; the lift is `hq.2.2.2.2.2.2.2.2.2.1 : Lift H (localCoord q.chart) q.arg` (named `hqL`).',
  '- `InteractingSLE.WangWu.extendFrom_fwdMap hW hW0 ht hz`, `InteractingSLE.WangWu.extendFrom_fwdMapInv_eq` (Prop418Side, imported).',
  '- `N4_5X.argOf_mul/argOf_pos/argOf_exp`, `QuantumZipper.CA.exists_reflection_extension`, `N6_4.anchored_turn`.'],
 ['- `H` is ambiguous between `IGBlueprint.H` and `QuantumZipper.H`: inside this proof everything is written with `QuantumZipper.H`. Keep it so.',
  '- `hz.le` fails for `z ∈ H`; use the local `hle : ∀ z ∈ QuantumZipper.H, z ∈ Hbar`.',
  '- `hτ : b.path.run t = pt (b.η τ)` has the run on the left.']+GT)

card('04','RandomLocality-prefix','RandomLocality',['tail_above','piece_of_physical','pocket_prefix_continue','given_unique_of_fst_eq'],
 '7.4/03','One error left at 01:04 UTC (the name `WangWu.exists_ratPt_dist_lt`, repaired since with the full namespace and `import InteractingSLE.WangWu.Prop420Ext`). `given_unique_of_fst_eq` has the proof of `joint_eq_of_fst_and_given` (Assembly) and must work for finite measures.',
 ['`pocket_prefix_continue`: take the longest common prefix of `b.path.map q.chart` and `a.path`. If it is proper, its tip is either interior (use `N6_4.compare_interior_pieces` with the polynomial bank through `exists_ratPoly_bank`), or real on `sd.ray` (use the capped affine bank `bankB_inv`, the lemma `tail_above`, and `piece_of_physical`), or one of the excluded cases of the conclusion.',
  'Both lemmas before it are proved. Only recheck; repair what the compiler still reports.'],
 ['- `exists_ratPoly_bank hq_of hq_s hM_fin hz₀` (RatPoly), `polyBankA_good`, `polyBankB_good`, `polyBank_read_eq`, `bankB_inv_good_and_read` (PocketBank).',
  '- `N6_4.exists_map_clock`, `N6_4.int_visit_of_not_alive`, `int_visit_of_not_alive_left` (this file).'],
 ['- `rw` with an equality of subtypes such as `φ t = ⟨u, _⟩` fails: use `congrArg Subtype.val`.']+GT)

card('05','RandomLocality-launchgraph','RandomLocality',['universal_launch_graph'],
 'none beyond increment 2; independent of 7.4/03 and 7.4/04','6 errors, all in the 35 lines of the proof.',
 ['1. `IGBlueprint.n4_1` applied once to the pair `(idLaunch w_ref, idLaunch w_ref)` on `N = semiNest η` gives the Borel graph `G₀`.',
  '2. For a launch `B` with `(idLaunch w_ref).matchesOn N k B`, `n4_1` gives mutual absolute continuity (or equality after change of measure) of the laws of `(segment, localField)`, so the almost sure identity `G₀ (localField) = segment` transfers from `w_ref` to `B`.',
  '3. The event is `{p | G₀ p.2 = p.1}`, Borel because `Curve` is standard Borel.'],
 ['- `N37_3.idLaunch_valid hN hw`, `N37_3.idLaunch_matches N q w`, `N6_3Nest.semiNest_valid hη`.',
  '- Joint measurability of `(segment, localField)`: `N4_1Seg.lean:335` and `:352` (both AEMeasurable for `paired q A.word`).'],
 ['- `N42_1StageCurve.measurable_segment` is the WRONG lemma (stage segments, not launches).',
  '- `deriv (localCoord id) z = 1`: write `show deriv (fun x : ℂ => x) z = 1; exact deriv_id _`.',
  '- `Measure.map_apply` needs the set in the form `{p | G₀ p.2 ≠ p.1}`; state it with `show` before rewriting.']+GT)

card('06','RandomLocality-radial','RandomLocality',['radialRayRaw','radialExtend','radialExtend_geom'],
 'none beyond increment 2','28 errors (2 in `radialRayRaw`, 26 in `radialExtend_geom`). Largest remaining piece of this file.',
 ['`γ₀ := U.through N.inner.edge.trace` ends at the first point `z_e` of `U` on the half circle of radius η. `radialExtend γ₀` joins the ray `{t z_e : t ≥ 1} ∪ {∞}`.',
  '1. `z_e` has norm η, lies in `Hbar`, and `γ₀.trace \\ {z_e}` lies in the open half disc (first hit).',
  '2. The ray has norm ≥ η, so the two traces meet only at `z_e`.',
  '3. Replace n2\'s 75-line hand-made concatenation (`hconc_inj`, `hU\'_s`, `hU\'_tr`, `hU\'_st`, `hU\'_fn`) by the library: `N1_1J.joinC_eq_join h`, `N42_1JoinGeometry.trace_join h`, `N42_1JoinGeometry.simple_join ha hb h hcross`, `N31_6.start_join`, `N31_6.finish_join`, with `h : γ₀.finish = ray.start` and `hcross : ∀ z ∈ a.trace ∩ b.trace, z = a.finish`.',
  '4. Half-chord and disjointness from `sd.ray`: from the trace union; if `z_e` is real it is on `sd.opp.ray` because `U` avoids `sd.ray`, and the ray then stays there.',
  '5. `η₁`: `U` after its first hit is compact and does not contain `pt 0`, so it has positive distance from 0. Take `η₁` below that distance and below η.'],
 ['- `radialRayRaw` continuity at 1: `N6_4Pow.lean:185` shows the pattern with `OnePoint.tendsto_nhds_infty\'`; or compose `OnePoint.tendsto_coe_infty` (source filter `coclosedCompact ℂ`) with the statement that `f u` leaves every ball as u → 1.',
  '- `N6_3Nest.arc_eq`, `N19_2.trace_ofRaw`, `N6_3Nest.closure_semi hη : closure (pt \'\' halfDisk η) = pt \'\' cdisk η`.',
  '- First hitting times: `N17_2Step.firstTime_spec`, `N15_3G1Cut.firstTime_mem`.'],
 ['- `rw [Curve.through]` fails (no equation lemma applies): use `show` with `Curve.part 0 (firstTime …)`; `N1_1J.part_start c a b : (c.part a b).start = c.run a`.',
  '- `IsClosed.preimage_continuousOn` does not exist: `ContinuousOn.preimage_isClosed_of_isClosed`.',
  '- `OnePoint.tendsto_nhds_infty_iff` does not exist.',
  '- In `radialRayRaw`, `1 - u ≠ 0` for `u < 1`: `(sub_pos.2 hu).ne\'`, then `field_simp`.']+GT)

card('07','RandomLocality-chartlaunch','RandomLocality',['exists_intermediate_chart_launch'],
 '7.4/06 (statement only)','700 lines. Three errors at the start (the side convention) stop the elaboration, so more will appear.',
 ['`q_γ` is the pocket of the extended opening arc and `q_U` the pocket of `U`, both on the side `sd`; near 0 the two domains agree by `radialExtend_geom`. So `Ψ = q_U⁻¹ ∘ q_γ` is defined on a small half disc.',
  '1. Repair the start: `incident_side_of_free (s := t) hMs hMh hMfree` needs `Disjoint M.realTrace t.ray` and gives the pocket `incident M t.sign` with `.side = t`. Here `U` avoids `sd.ray`, so use `s := sd` (not `sd.opp`), and rewrite the few places which then have the wrong side.',
  '2. Component arguments: `obtain ⟨z₁, -, hdom⟩ := hqU.2.2.2.1; rw [hdom] at hw2 ⊢; exact (connectedComponentIn_eq hw2).symm`.',
  '3. `Ψ` is continuous and injective on the closed half disc, holomorphic inside and real on the diameter; `Ψ_arg` tends to 0 at every real point by `N6_4.anchored_turn` from one point of `sd.ray`.',
  '4. Validity and matching: small η₀ below all nonzero marks of `v_U`. The heights agree because `cum` is constant before the first nonzero mark.',
  '5. The field, segment and trace clauses follow from `q_U.chart ∘ Ψ = q_γ.chart`.'],
 ['- `N5_3.heights_left hw k hx hm`, `N5_3.heights_right hw k hx`, `N6_3Nest.adj_heights`/`N6_3Match.adj_heights` for `Word.adjacent`.',
  '- `N6_4.launch_restore`, `N4_1.segment_trace_subset`, `N17_2Chart.map_map`, `N17_2Chart.map_congr`, `N6_4.exists_map_clock`.',
  '- `N6_6Branch.closed_image hq`, `N6_6Branch.inverse_at hq hz`, `N14_1.continuousOn_inverseOn hK hc hi`.',
  '- `N14_1.lift_comp_on` and `N4_5X.argOf_mul` instead of the hand-made lift computation if it fails.'],
 ['- `SphereRiemann.continuousAt_value hne` → `N4_5.continuousAt_value hne`.',
  '- `hq_pc.comp_continuousWithinAt` does not exist → `ContinuousWithinAt.comp (t := closure half)`.',
  '- `hpfU.2.2.2.2` is `ContinuousOn q.arg H`; the lift is a different component (see 7.4/03).',
  '- `ContinuousOn.strictMonoOn_of_injOn_Icc` needs `f a ≤ f b`; the disjunction version is `ContinuousOn.strictMonoOn_of_injOn_Icc\'`.',
  '- `ContinuousOn.image_closure_subset_closure_image` does not exist → `ContinuousOn.image_closure`.',
  '- If elaboration passes 200 s, split off steps 3 and 4 as lemmas about `Ψ`.']+GT)

card('08','SampleStage','SampleStage',['coupled_eq_map_sampleStage','ae_sampleStage_of_coupled','PocketCarrier','ae_pocketCarrier'],
 '7.4/03 to 7.4/07 for acceptance (it imports RandomLocality)','Compiles without errors against the current RandomLocality (22 Dec, 01:08 UTC). Nothing left but acceptance.',
 ['Nothing to prove.'],['- none'],['- none'])

card('09','CurveTools','CurveTools',['map_join_eq','stripChart_comp_translate_right','linePiece_trace','eq_of_simple_trace_ends','isOpen_traceIn','alongRay_simple'],
 'none beyond increment 2','Split off from the unsplit AmbientCoupling. About 50 errors in the old census, 20 of them in `map_join_eq`.',
 ['Elementary curve facts. Replace long proofs by accepted lemmas and keep the statements:',
  '- `start_map_of_continuousOn`, `finish_map_of_continuousOn` ← `ends_map_on hK hf hc` (PassDilLaw).',
  '- `map_join_eq` ← `join_map_on hK hf ha hb hab` (PassDilLaw). This removes 20 errors at once.',
  '- `alongRay_simple`, `alongRay_trace_sub_closure_half` ← `ZipConj.alongRay_simple`, `ZipConj.alongRay_sub`.',
  '- `homeo_of_simple` must be a `def`, not a theorem: `unitInterval ≃ₜ Y.trace` is data.',
  '- The others: repair as reported.'],
 ['- `N1_1J.joinC_eq_join h`, `N42_1JoinGeometry.trace_join`, `N4_1.isCompact_trace c`, `N30_2.translate_pt z u : translate z (pt u) = pt (u + z)`.',
  '- `translate_realPt` is in AmbientGeom (the duplicate was removed here).'],
 ['- The names must not clash with other N7_4 modules: run `dupcheck.py` before the commit.']+GT)

card('10','RootMarks','RootMarks',['cum_same_atNewRoot','cum_same_zero_atNewRoot','cum_opp_zero_atNewRoot_of_noMarks','mem_marks_atNewRoot_iff_jump','through_part_eq_of_hits','const_of_continuous_int_mul'],
 '7.4/09','About 30 errors in the old census.',
 [R,'`atNewRoot` moves the root of a word to a real point y; its marks are the jumps of the heights. The `cum` lemmas compare weights through jumps of `heights`: rewrite `heights` by `N5_3.heights_left/right` on each side of the point and cancel `lam k ≠ 0`.'],
 ['- `N42_1HeightInvariant.exists_side_ray hx`, `N42_1ConnectorRead.mem_sites_of_mem_marks hw hs hx`, `heights_side hw k hs hx`.','- `N4_1.marks_finite w`, `N6_4.cum_const_of_noMarks`.','- `const_of_continuous_int_mul`: `IsPreconnected.eqOn_const_of_mapsTo` with the discrete range.'],
 GT)

card('11','SideAvoid','SideAvoid',['exists_chordal_reader','ae_avoid_side_marks_chord','ae_avoid_open_reading_ge','run_Ioo_eq_eta_alive','finite_life_endpoint_on_side','ae_trace_ne_bad_and_marks'],
 '7.4/09, 7.4/10','About 60 errors in the old census, 28 of them in `exists_newRecord_of_finite_life`.',
 [R,'1. `ae_avoid_side_marks_chord`: a chordal path a.s. avoids each mark whose heights allow avoiding, countable intersection over the finite marks.',
  '2. Do NOT repair `exists_newRecord_of_finite_life` (245 lines, 28 errors) before trying this: the accepted `ZipConj.recStage_of_gen`, `ZipConj.endpoint_of_gen` and `ZipConj.path_simple_of_gen` give the record, the end point `x₀ ∈ s.ray` with `w.cum s |x₀| ≤ -2`, and simplicity of the path, from `a ∈ N4_6Gen.Gen`, `a ∈ N2_8Transfer.G8`, `0 < a.life`, disjointness from `s.opp.ray`, `w.ordered`, `∀ r ≥ 0, -2 < w.cum s.opp r`, `Lands a w`. All of these are supplied by `ambGood_active` where Compare1 and StepMatch use the lemma. If so, `finite_life_endpoint_on_side`, `stage_path_simple_of_sle`, `injOn_eta_le_life` and `exists_newRecord_of_finite_life` can go and the users call ZipConj.',
  '3. `reword_cum_at_newRecord`: the `frontImg` lemmas of ZipConj.'],
 ['- `N2_8Transfer.simpleStage_of_mem`, `N4_6Gen.generated_of_mem`, `injOn_of_G8`.','- `life_pos_of_path hw hp`, `ae_coupled_regular hk hw` (ActiveFresh).'],
 ['- `IsForwardSol` needs `QuantumZipper.IsForwardSol`.','- `linarith` does not see through `set` variables.']+GT)

card('12','PrefixTower','PrefixTower',['prefix_of_trace_sub','exists_measurable_factor_of_ae_det','ae_of_tower_disintegrate','ae_condKernel_ac_of_ac'],
 '7.4/09','About 35 errors in the old census (15 in `prefix_of_trace_sub`, 14 in `ae_condKernel_ac_of_ac`). Pure topology and measure theory; good first task.',
 ['`prefix_of_trace_sub`: rational times are dense and traces are compact, so `X.trace ⊆ Y.trace`. `Y` is a homeomorphism of [0,1] onto its trace; pull `X` back to an injective continuous path φ in [0,1] with φ 0 = 0, so φ is strictly monotone with image [0,s], and `X = Y.part 0 s` by `eq_of_simple_trace_ends`.',
  '`ae_condKernel_ac_of_ac`: replace the 120-line proof. With `ρ_μ = μ.map (fun ω => (Z ω, ω))` one has `ρ_μ = (μ.map Z) ⊗ₘ ρ_μ.condKernel` (disintegration, `ρ_μ.fst = μ.map Z`), the same for ν, and `ρ_μ ≪ ρ_ν` from `hac.map`. Mathlib has `Measure.AbsolutelyContinuous.kernel_of_compProd : μ ⊗ₘ κ ≪ ν ⊗ₘ η → ∀ᵐ a ∂μ, κ a ≪ η a` (file `Mathlib/Probability/Kernel/Composition/AbsolutelyContinuous.lean`; check its namespace). That is the second claim; the first is `hac.map hZm`.',
  '`exists_measurable_factor_of_ae_det`: only 2 errors, keep the proof. `ae_of_tower_disintegrate`: 4 errors, keep the proof.'],
 ['- `Measure.ae_ae_of_ae_compProd`, `Measure.ae_compProd_of_ae_ae hset h`, `N1_1.map_pair_eq_compProd hG`, `measurableSet_toMeasurable`.','- `N6_4.exists_map_clock`, `N14_1.continuousOn_inverseOn` for the inverse of a simple curve.'],
 ['- `Measure.withDensity_absolutelyContinuous` has another name: `MeasureTheory.withDensity_absolutelyContinuous`.','- `ContinuousOn.strictMonoOn_or_strictAntiOn_of_injOn` does not exist: `ContinuousOn.strictMonoOn_of_injOn_Icc\'`.','- `≪` goals: `refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_`.']+GT)

card('13','OpenGeom','OpenGeom',['ambCursor_step1_connector_geom','afterUp_opp_marks_and_cum','exists_measurable_inPocket_mid','ambCursor_past_mono','pocket_inPocket_eq_of_chart_eq'],
 '7.4/09, 7.4/10','About 90 errors in the old census (43 in `exists_measurable_inPocket_mid`, 32 in `afterUp_opp_marks_and_cum`).',
 ['`exists_measurable_inPocket_mid`: do not repair line by line. Rebuild it on `N4_6FieldRandom.measurable_pullAdd_family` as `exists_measurable_inPocket` in PocketReader does (lines 540 to 680 there): same `argCode`, same `chartInv`, with target window `N\'.middle.inside` and source window `N.middle.inside`. The mapping clause supplies `MapsTo` into the smaller window.',
  '`afterUp_opp_marks_and_cum`: part 1 is `Profile.afterUp_valid`, `Profile.afterUp_endsOK` (PassChart) and `Profile.actual_ready`. Parts 2 and 3 are `afterUp_good` and `inSide_val_of_free`/`inSide_valid_of_free` (RemainingBridge, TwoSideUp). Part 4 is `Profile.actual_cum_required`.',
  '`ambCursor_step1_connector_geom`: near 0 the curve U is the segment [0, x₁] of `s.physicalRay`, so the pocket domain contains a half disc at 0, and `q_U` is real on a full interval at 0. The argument clause is then the accepted `ZipConj.arg_tendsto_near_zero hq hq1 hr hreal`; only the real interval has to be proved.'],
 ['- `twoSide_facts`, `afterUp_good hp he hs hUp` (TwoSideUp); `Wall.inSide_top_eq` (SideKernel); `Profile.actual_cum_free`.','- `measurableSet_isHalfChord` (SideKernel) replaces the dropped `measurableSet_halfChord`; `N15_6R.measurableSet_simple` replaces `measurableSet_simple_curve`.'],
 ['- `physRemaining` has bottom = top = 0 only under `u.endsOK`.','- `Profile.afterUp_required_iff` has explicit arguments: `(Profile.afterUp_required_iff _ _ _ _ _).2 h`.']+GT)

card('14','OpenTwoAngle','OpenTwoAngle',['opening_two_angle_trace_sub'],
 '7.4/05, 7.4/06, 7.4/07, 7.4/09 to 7.4/13','37 errors in the old census. 760 lines in one theorem.',
 [R,'Before repairing, cut the theorem at its comments 1 to 6 into lemmas in the same file (each 100 to 200 lines); the elaboration time and the hidden errors both drop.'],
 ['- `universal_launch_graph`, `exists_intermediate_chart_launch`, `radialExtend_geom`, `prefix_of_trace_sub`, `exists_measurable_inPocket_mid`.','- `IGBlueprint.n5_3` for the pair of angles; `N5_3.exists_word_field_kernel k hk`.','- Measurability of `radialExtend`: `N1_1J.measurable_joinC` and `CurveBorel.continuous_ofRaw`.'],
 ['- The comment in step 4 uses `given_unique_of_fst_eq`; its types are now `Type`, not `Type*`.']+GT,outl=['opening_two_angle_trace_sub'])

card('15','OpenInv','OpenInv',['opening_prefix_match_at_zero_inv'],
 '7.4/09','46 errors in the old census. The same construction as step 3 to 5 of 7.4/07 for a single chart.',
 ['The launch is `L_inv = ⟨v₀, Ψ, -q.arg ∘ Ψ⟩` with `Ψ = InverseOn q.chart (closure half)`. As `q` is conformal at 0 with positive derivative there, `Ψ` maps a small half disc at 0 into H, is real and increasing on the diameter, and its lift tends to 0.',
  'Repair 7.4/07 first and reuse the pieces: continuity and injectivity of the inverse chart, the lift of the inverse (`pocketInv_hasDerivAt`, `pocketInv_differentiableOn`, `pocketInv_lift` in PocketBank do exactly this), the choice of η below all nonzero marks.'],
 ['- `pocketInv q`, `pocketInv_chart`, `inverse_pt hq hu`, `inverse_injOn`, `exists_atReal hq hs hb hx` (PocketBank).','- `N37_3.localField_id hN q w h`, `N37_3.segment_id hN w h0 hc`, `N37_3.idLaunch_valid`, `N4_6.pullAdd_congr_on`.'],
 GT)

card('16','Compare1','Compare1',['comparison1'],
 '7.4/03 to 7.4/15 and AmbientTerminal','Only 2 errors were reported in the old census because the first ones stop the 1250-line proof; expect many more.',
 [R,'Input: `ambient_terminal_pocket_fresh` gives the conditional law of the terminal pocket field given the ambient arc U. Reading the chordal curve in that field and in the ambient field gives the same curve (steps 3 and 4), so the middle curve in the pocket is the chordal curve of the new profile; conditioning on avoidance gives the restricted law (step 5).',
  'Cut the proof first into lemmas: (a) steps 1 and 2; (b) opening prefix when `(p.wall s).bottom ≤ 0`; (c) opening prefix when `0 < (p.wall s).bottom`; (d) the fiber match; (e) step 5.'],
 ['- `ambient_terminal_pocket_fresh hk hp hend hreq hopp hsamp` (new argument `hend`).','- `pocket_prefix_continue (sd := s.opp)`, `opening_prefix_match_at_zero_inv`, `opening_two_angle_trace_sub`, `ae_fixedPolySamples`, `ae_pocketPolySamples`.','- `given_normalize_restrict` (BayesRestrict), `afterUp_avoids_iff_map`, `inChart_normalize_restrict` (SinglePassCore).','- `ae_sampleStage_of_coupled`, `ae_sampleStage_of_paired` (SampleStage).'],
 ['- `polyBankA_good hw cs.2.1` → `polyBankA_good hw cs.2.choose_spec` (`GoodPolyIndex` is an existential).','- `condKernel` blocks: do not rebuild uniqueness; use `given_unique_of_fst_eq`, `N4_5K.given_condKernel`, `given_push`, `given_mix_along` (AmbientTerminal).']+GT,outl=['comparison1'])

card('17','PocketCursor','PocketCursor',['pocCodeN','pocHistCode','pocStep_fresh_and_terminates'],
 '7.4/09, 7.4/10','One reported error hides the rest of a 540-line proof. The first half should be REPLACED, not repaired.',
 ['Freshness (first conjunct): use the accepted `iterate_fresh hk s hsamp hZ hX hd hord hK hG n` (AmbientFresh) with `Z := Prod.fst`, `X z := ((idCode, passWordCode k s (inSideCode s (p.wall s, z.1)), false, .const (pt 0)), H_poc z)`; the kernel `K` comes from the base law `hG0_base` (`Given μ Prod.fst H_poc (fun M => (passWord k s ((p.wall s).inSide (incident M s.sign))).field k)`), which n2\'s proof already derives. This replaces the induction `hfresh_all` (about 180 lines).',
  'Deterministic part: copy the proof of `ambCursor_terminates` (AmbientFresh): `codeMatch_step hm hg` for one step, `ambStep_word hk hd hwo hopp hg` for the word, `ambGood_active` for the 5 facts of an active step.'],
 ['- `ambHistCode`, `ambCursor_terminates` and `ambStep_fresh` in AmbientFresh are the templates.','- `passWord_ordered hv_v` takes no `k s`.','- `pocket_shifted_fieldLaw_eq_passWord` (SideFieldLaw) for the base law.'],
 ['- `measurable_pocHistCode`: 2 small errors, copy `measurable_ambHistCode`.']+GT,outl=['pocStep_fresh_and_terminates'])

card('18','PocketConj','PocketConj',['pocket_ofChord_translate_conj','ambCursor_chart_injOn_all','reword_cum_opp_zero_of_newRecord','reword_marks_iff_of_zip_conj','reword_cum_eq_of_zip_conj','passWord_inSide_marks_iff_ambientWord'],
 '7.4/09, 7.4/10','About 65 errors in the old census (28 in `pocket_ofChord_translate_conj`).',
 [R,'`pocket_ofChord_translate_conj`: `q_next` is `q_n` conjugated by two translations; every clause of `ofChord` transports along the homeomorphism `translate`. Use `pocketTransport`-type lemmas of Assembly if they fit, else clause by clause.',
  'The three `reword_*` lemmas: ZipConj proves the same statements for the step it needs (`Lands`, the `frontImg` lemmas, `factor_of_component`). Compare the statements first; if ZipConj gives them, call it.'],
 ['- ZipConj: `alongRay_trace_cases`, `openTrace_of_simple`; `N42_1InverseOrder.inverse_live(_outward)`.','- `Wall.val_change_eq`, `passWord_cum_side/opp`, `ambientWord_cum_side hp k s hr`, `ambientWord_cum_opp hp k s hr`.'],
 GT)

card('19','StepCoupling','StepCoupling',['condKernel_map_eq_of_ambStep_fresh','condKernel_map_eq_of_pocStep_fresh','StepPocketCoupling','stepCoupling_connect','stepCoupling_active','stepCoupling_det_next'],
 '7.4/17, 7.4/18','About 60 errors in the old census (35 in `stepCoupling_connect`; `stepCoupling_active` hides more).',
 ['The two `condKernel` lemmas: `Given` with a kernel K determines the disintegration, so `given_unique_of_fst_eq` applied to `μ.map (Z, X)` gives `condKernel = K` a.e. Prove ONE general lemma `condKernel_map_of_given (hF hG : Measurable _) (h : Given μ F G K) : ∀ᵐ z ∂μ.map F, ((μ.map fun ω => (F ω, ω)).condKernel z).map G = K z` and use it twice.',
  '`stepCoupling_connect`: both words have their first site at x_P and x_A = q_n.atReal x_P; both cursors translate; the new pocket is `pocket_ofChord_translate_conj`; marks and weights by RootMarks.',
  '`stepCoupling_active`: both lives are finite or both infinite (the paths correspond, `life_top_of_finish_pole`). Infinite: both cursors are done, only the past clause. Finite: `ZipConj.recStage_of_gen` for each stage gives `RecStage`, and the accepted `ZipConj.exists_conj_pocket hq hqs hqb hq0 hq1 ha hb hab` gives the whole new pocket: curve, chart commutation, field identity, the boundary correspondence (exactly the hypothesis `hreal_step` of the `reword_*` lemmas of 7.4/18) and conformality near 0. What remains is the past clause (`join_map_on`) and the word clauses.'],
 ['- `N14_1.lift_comp_on`, `ends_map_on`, `join_map_on`, `N14_1.given_map hmeas hF hG h`, `given_transport`.','- `N4_5CapacityRead.stage_eq_of_path_eq` for `stepCoupling_det_next`.'],
 ['- `active_path_simple_finite` does not exist: use `injOn_of_G8`.','- The encoding `CursorCodeSB` is there only to have a standard Borel space.']+GT,outl=['stepCoupling_connect','stepCoupling_active'])

card('20','StepMatch','StepMatch',['ae_match_step_of_tower_disintegrate'],
 '7.4/14, 7.4/15, 7.4/19','5 errors reported, more hidden. 990 lines in one theorem.',
 [R,'Cut first at the case split n = 0 / n = m + 1 into two lemmas with the same hypotheses; then the choice of the fiberwise carriers into a third.'],
 ['- `ae_of_tower_disintegrate`, `pocket_prefix_continue (sd := s)`, `ae_fixedPolySamples`, `ae_pocketPolySamples`, `ae_trace_ne_bad_and_marks`, `finite_life_endpoint_on_side`.'],
 ['- `polyBankA_good … cs.2.1` → `cs.2.choose_spec` (4 places).']+GT,outl=['ae_match_step_of_tower_disintegrate'])

card('21','AmbientCoupling','AmbientCoupling',['comparison2','upExchangeOppPos_of_n7_2_n7_3','upPassExchange_of_n7_2_n7_3'],
 '7.4/16 to 7.4/20','About 10 errors reported, more hidden in `comparison2`.',
 ['`comparison2`: induction on n of `StepPocketCoupling` together with a Borel map `Φ_n` from (M, pocket history) to the ambient history (outline below); at `n = ambTermBound p s` the two arcs agree, and the pocket arc has the wanted law by `upWalkCode_eq`.',
  '`upExchangeOppPos_of_n7_2_n7_3`: `UpExchangeOppPosAt` now concludes only the reverse disintegration. So: `intro p s hp hend hreq hopp J_up hJ_up hJ_fst hJ_given` (no `u_rem`, no `qU`), and drop `refine ⟨hJamb_snd ▸ hU_ae, ?_⟩`; keep the last block.',
  '`upPassExchange_of_n7_2_n7_3`: `UpExchangeAt` already contains bottom = 0, top = 0 and the nonnegative case. Replace everything after `hUpAt` by the four fields, the second being `fun p s hp he hs J hJ hf hG => hUpAt p s hp he hs J hJ hf hG`; delete the "Upgrade" block (60 lines).'],
 ['- `sideKernel_ok_of_n7_2_n7_3` (SideKernel), `down_fiber_oneWall_of_n7_2_n7_3` (DownFiber), `twoWall_orderB_of_up_exchange` (TwoWallOrderB), `upExchange_of_oppPos` (OppFactor): grep the current names and argument order, three of them were rewritten.','- `joint_eq_of_fst_and_given` (Assembly).'],
 GT,outl=['comparison2'])

card('22','Root','Root',['n7_4_root'],
 '7.4/21','The only error is repaired (`IGBlueprint.n3_2 q l r hq hl hr` is the whole `AdjacentReversal`; the `.1` was wrong). Not compiled since.',
 ['1. Compile Root and accept it.',
  '2. Merge 7.3 at safe idle: `git fetch github`; if `github/main` already contains `Lib.N7_3.n7_3_strict`, merge `github/main`, else merge `7bb2a99e` (branch team/c1-73). Merge, never rebase. Rebuild, rerun the gates.',
  '3. `N7_2At k` and `N7_3At k` are the frozen statements of 7.2 and 7.3 word for word. Compose for the probe: `n7_4_root k p hk hp he (fun q hq => <7.2>) (fun s u hu => <7.3>)`.',
  '4. The S07 patch is NOT applied by us (`IGBlueprint/S07.lean` belongs to N1): add `import IGBlueprint.Lib.N7_4Root`, and replace the `sorry` of `n7_4` by',
  '```lean','  exact IGBlueprint.Lib.N7_4.n7_4_root k p hk hp he','    (fun q hq => n7_2 k q hk hq) (fun s u hu => n7_3 k s u hk hu)','```',
  'Quote it in the READY entry. If 7.2 is still a `sorry` on main, say so: then 7.4 is proved relative to the frozen 7.2.'],
 ['- `n7_4_of_exchange hk hp he h72 hEx h32 h71` (Assembly).'],
 ['- `IGBlueprint.Lib.N7_1.n7_1_of` and `core_reversal_four`: check that the axioms of `n7_4_root` are the three standard ones.'],
 done='`n7_4_root` accepted with the three standard axioms, pushed to team/c6, READY FOR LEAD REVIEW on the board with SHA, log and patch, one line to ig-general. Then stop.')
