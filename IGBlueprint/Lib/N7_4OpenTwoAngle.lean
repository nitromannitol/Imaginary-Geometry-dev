import IGBlueprint.Lib.N7_4RandomLocality
import IGBlueprint.Lib.N7_4OppFactor
import IGBlueprint.Lib.N7_4DownFiber
import IGBlueprint.Lib.N7_4TwoWallOrderB
import IGBlueprint.Lib.N7_4ZipConj
import IGBlueprint.Lib.N7_4SampleStage
import IGBlueprint.Lib.N7_4PocketReader
import IGBlueprint.Lib.N42_1StrandGeometry
import IGBlueprint.Lib.N42_1OutwardCode
import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N6_1Thr
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Close
import IGBlueprint.Lib.N14_3Strict
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N5_3FieldShift
import IGBlueprint.Lib.N5_3EquivalentInput
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N6_4Bank
import IGBlueprint.Lib.N42_1UpdateExact
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N42_1StageCurve
import IGBlueprint.Lib.LiftedFuture
import IGBlueprint.Lib.N4_5E
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N14_1InitialCoupling
import IGBlueprint.Lib.N14_1InitialPair
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N6_4Tip
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1PhysicalMarks
import IGBlueprint.Lib.N42_1SurvivingMarks
import InteractingSLE.Spec.Supplement.GB7aB
import IGBlueprint.S05
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N7_4RootMarks
import IGBlueprint.Lib.N7_4SideAvoid
import IGBlueprint.Lib.N7_4PrefixTower
import IGBlueprint.Lib.N7_4OpenGeom

/-!
# Node 7.4: The opening prefix with two angles
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2
open QuantumZipper (H Hbar)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-- **Unified two-angle opening prefix theorem (`opening_two_angle_trace_sub`)**:
works for ALL 4 cases (`Comparison 1` left/right AND `Comparison 2 n = 0` left/right)!
Given `wL, wR` legal & raywise with `DiffBy k (2 * lp k) wL wR`, and ambient ready words `w_A, w_B`
matching `(w_1, w_2)` (where `(w_1, w_2) = (wL, wR)` if `sd = .right`, `(wR, wL)` if `sd = .left`)
on `N = semiNest η`, produces a Borel event `GoodR_code` on `Fld N.middle.inside` holding
`w_A.field k`-a.s. that unpacks on ANY fixed `U`-fiber (with `q_U = incident U sd.sign` and
`v_U` matching `v_q` at `0`) into an explicit nontrivial agreeing prefix
`(M'.part 0 t₀).map q_U.chart = C_B.part 0 s₀` (`t₀, s₀ ∈ Ioo 0 1`)! -/
theorem opening_two_angle_trace_sub {k η : ℝ} (hk : ordinary k) (hη : 0 < η) (sd : Side)
    {wL wR w_A w_B : Word} (hL : wL.legal) (hR : wR.legal) (hRL : Raywise wL) (hRR : Raywise wR)
    (hdiff : DiffBy k (2 * lp k) wL wR) (hwA : w_A.ready) (hwB : w_B.ready)
    (hA_match : (N37_3.idLaunch (if sd = .right then wL else wR)).matchesOn (N6_3Nest.semiNest η) k (N37_3.idLaunch w_A))
    (hB_match : (N37_3.idLaunch (if sd = .right then wR else wL)).matchesOn (N6_3Nest.semiNest η) k (N37_3.idLaunch w_B))
    (hshift_law : (w_A.field k).map (fun h => shift h (-sd.sign * (2 * lp k))) = w_B.field k) :
    let N := N6_3Nest.semiNest η
    let w_1 := if sd = .right then wL else wR
    let w_2 := if sd = .right then wR else wL
    let w_ref := Word.adjacent (if sd = .left then w_2.cum .left 0 else avoid k)
      (if sd = .right then w_2.cum .right 0 else avoid k)
    ∃ (G_1 G_2 : Fld N.middle.inside → Curve)
      (G₀ : ∀ η' : ℚ, 0 < η' → Fld (N6_3Nest.semiNest (η' : ℝ)).middle.inside → Curve)
      (GoodR : Set (Fld N.middle.inside)),
      Measurable G_1 ∧ Measurable G_2 ∧ MeasurableSet GoodR ∧
      (∀ (η' : ℚ) (hη' : 0 < η'), Measurable (G₀ η' hη') ∧
        ∀ (B : Launch), B.valid (N6_3Nest.semiNest (η' : ℝ)) →
          (N37_3.idLaunch w_ref).matchesOn (N6_3Nest.semiNest (η' : ℝ)) k B →
          ∀ᵐ z ∂paired k B.word, G₀ η' hη' (B.localField (N6_3Nest.semiNest (η' : ℝ)) k z.2) =
            B.segment (N6_3Nest.semiNest (η' : ℝ)) z.1) ∧
      (∀ᵐ z ∂paired k w_A, G_1 ((N37_3.idLaunch w_A).localField N k z.2) = z.1.through N.inner.edge.trace) ∧
      (∀ᵐ z ∂paired k w_B, G_2 ((N37_3.idLaunch w_B).localField N k z.2) = z.1.through N.inner.edge.trace) ∧
      (∀ᵐ h ∂w_A.field k, (N37_3.idLaunch w_A).localField N k h ∈ GoodR) ∧
      (∀ (h : HField) (U C_B M' : Curve) (v_U : Word),
        (N37_3.idLaunch w_A).localField N k h ∈ GoodR →
        U.Simple → halfChord U → Disjoint U.realTrace sd.ray →
        U.through N.inner.edge.trace = G_1 ((N37_3.idLaunch w_A).localField N k h) →
        C_B.Simple → C_B.start = pt 0 →
        C_B.through N.inner.edge.trace = G_2 ((N37_3.idLaunch w_B).localField N k (shift h (-sd.sign * (2 * lp k)))) →
        M'.Simple → M'.start = pt 0 → M'.trace ⊆ closure half → M'.finish ≠ pt 0 → v_U.ready →
        v_U.cum sd 0 = w_2.cum sd 0 → v_U.cum sd.opp 0 = avoid k →
        (∀ (η' : ℚ) (hη' : 0 < η'),
          let N' := N6_3Nest.semiNest (η' : ℝ)
          let q_U := incident U sd.sign
          let q_γ := incident (radialExtend (U.through N.inner.edge.trace)) sd.sign
          let Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
          let L : Launch := ⟨v_U, Ψ, fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)⟩
          L.valid N' → (N37_3.idLaunch w_ref).matchesOn N' k L →
          G₀ η' hη' (L.localField N' k (q_U.inPocket k (shift h (-sd.sign * (2 * lp k))))) =
            L.segment N' M') →
        ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∃ s₀ ∈ Ioo (0 : ℝ) 1,
          (M'.part 0 t₀).map (incident U sd.sign).chart = C_B.part 0 s₀) := by
  intro N w_1 w_2 w_ref
  have hN : N.valid := N6_3Nest.semiNest_valid hη
  have h2lp : 0 < 2 * lp k := by
    rw [two_lp_eq_half_k_lam hk.1]; exact mul_pos (half_pos hk.1) (N5_3.lam_pos hk.1)
  have hshm : ∀ c : ℝ, Measurable (fun h : HField => shift h c) := fun c => N25_2.measurable_add_fld _
  have h2lp_lam : (2 * lp k) / lam k - 2 = avoid k := by
    rw [two_lp_eq_half_k_lam hk.1, mul_div_cancel_right₀ _ (N5_3.lam_pos hk.1).ne']; rfl
  have hw1_leg : w_1.legal := by cases sd <;> simp [w_1, hL, hR]
  have hw2_leg : w_2.legal := by cases sd <;> simp [w_2, hL, hR]
  have hw1_rdy : w_1.ready := N5_2.ready_of_legal hw1_leg
  have hw2_rdy : w_2.ready := N5_2.ready_of_legal hw2_leg
  have hwref_rdy : w_ref.ready := by
    refine N5_2.ready_of_legal (legal_adjacent ?_ ?_)
    · cases sd with
      | left => simpa [w_2] using hw2_leg.2 .left 0 le_rfl
      | right => show -2 < k / 2 - 2; linarith [hk.1]
    · cases sd with
      | right => simpa [w_2] using hw2_leg.2 .right 0 le_rfl
      | left => show -2 < k / 2 - 2; linarith [hk.1]
  -- Valid `idLaunch` helper on `N`:
  have hid_valid : ∀ w : Word, w.ready → (N37_3.idLaunch w).valid N := fun w hw => by
    refine ⟨hw, rfl, continuousOn_id, injOn_id _, fun _ h => N6_4.onSphere_sub_half hN.2.2.1 h,
      fun ⟨y, hy, hp⟩ => hN.2.2.1.2.2.2.2.2.2.2 (hp ▸ hy), differentiableOn_id.congr (fun _ _ => rfl),
      ⟨continuousOn_const, fun z hz => by
        have hd : deriv (localCoord (N37_3.idLaunch w).embed) z = 1 := by
          have he : localCoord (N37_3.idLaunch w).embed = (fun z => z) := by
            show localCoord id = _
            exact funext fun _ => rfl
          rw [he]; exact deriv_id z
        rw [hd]; exact N4_6.argOf_zero_one⟩, strictMonoOn_id, fun _ _ => rfl⟩
  -- 1. `IGBlueprint.n4_1` on `N`: local equivalence `(w_1 ↔ w_A)` AND `(w_2 ↔ w_B)` with common graphs `G_1, G_2`!
  obtain ⟨hEq_1, G_1, hG1_m, hG1_loc, hG1_A⟩ :=
    (IGBlueprint.n4_1 k hk.1).1 N (N37_3.idLaunch w_1) (N37_3.idLaunch w_A)
      hN (hid_valid w_1 hw1_rdy) (hid_valid w_A hwA) hA_match
  obtain ⟨-, G_2, hG2_m, hG2_loc, hG2_B⟩ :=
    (IGBlueprint.n4_1 k hk.1).1 N (N37_3.idLaunch w_2) (N37_3.idLaunch w_B)
      hN (hid_valid w_2 hw2_rdy) (hid_valid w_B hwB) hB_match
  -- 2. Universal `n4_1` graphs `G₀ η' hη'` for `w_ref` and Borel sub-window pullbacks `R_mid η' hη'`!
  choose G₀ hG₀_m hG₀_ag using fun (η' : ℚ) (hη' : 0 < η') =>
    universal_launch_graph hk.1 (show (0 : ℝ) < (η' : ℝ) by exact_mod_cast hη') hwref_rdy
  choose R_mid hRmid_m hRmid_eq using fun (η' : ℚ) (hη' : 0 < η') =>
    exists_measurable_inPocket_mid k sd hη (show (0 : ℝ) < (η' : ℝ) by exact_mod_cast hη')
  -- Constant-shift map on `Fld N.middle.inside`!
  let shiftMid (c : ℝ) : Fld N.middle.inside → Fld N.middle.inside := fun R => shift R c
  have hshiftMid_m : ∀ c : ℝ, Measurable (shiftMid c) := fun c =>
    N25_2.measurable_add_fld _
  have hshiftMid_eq : ∀ (c : ℝ) (h : HField) (w : Word),
      (N37_3.idLaunch w).localField N k (shift h c) = shiftMid c ((N37_3.idLaunch w).localField N k h) := fun c h w => by
    have hV : N.middle.inside ≤ hWin := N4_1.inside_le_hWin hN.2.1
    have hl : ∀ h' : HField, (N37_3.idLaunch w).localField N k h' = restrictField N.middle.inside h' := fun h' => by
      have e1 : localCoord (N37_3.idLaunch w).embed = fun z => z := funext fun _ => rfl
      have e2 : (fun z => -chi k * (N37_3.idLaunch w).arg z) = fun _ => (0 : ℝ) := funext fun z => by
        show -chi k * 0 = 0; ring
      show pullAdd N.middle.inside (localCoord (N37_3.idLaunch w).embed)
          (fun z => -chi k * (N37_3.idLaunch w).arg z) h' = _
      rw [e1, e2]; exact N4_6.pullAdd_id hV _ (fun _ => rfl) h'
    rw [hl, hl]
    exact N14_1.restrictField_shift_H hV h c
  -- Measurability of `radialExtend` (built by `N1_1J.joinC` of `c` and the radial segment from `c.finish` to `pole`)!
  have hrad_m : Measurable radialExtend := by
    unfold radialExtend
    have hv : Measurable (fun c : Curve => value c.finish) :=
      measurable_sph_value.comp (N1_1.measurable_run 1)
    refine Measurable.dite (s := {γ : Curve | value γ.finish = 0}) (f := fun y => y.1)
      (g := fun y => N1_1J.joinC (y.1, Curve.ofRaw (radialRayRaw (value y.1.finish) y.2)))
      measurable_subtype_coe ?_ (measurableSet_eq_fun hv measurable_const)
    refine N1_1J.measurable_joinC.comp (measurable_subtype_coe.prodMk ?_)
    refine CurveBorel.continuous_ofRaw.measurable.comp ?_
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    by_cases hu : (u : ℝ) < 1
    · have e : (fun x : ↥({γ : Curve | value γ.finish = 0}ᶜ) =>
          (radialRayRaw (value (x : Curve).finish) x.2) u) =
          fun x : ↥({γ : Curve | value γ.finish = 0}ᶜ) =>
            pt (((1 / (1 - (u : ℝ)) : ℝ) : ℂ) * value (x : Curve).finish) :=
        funext fun x => if_pos hu
      show Measurable (fun x : ↥({γ : Curve | value γ.finish = 0}ᶜ) =>
          (radialRayRaw (value (x : Curve).finish) x.2) u)
      rw [e]
      exact OnePoint.continuous_coe.measurable.comp (measurable_const.mul (hv.comp measurable_subtype_coe))
    · have e : (fun x : ↥({γ : Curve | value γ.finish = 0}ᶜ) =>
          (radialRayRaw (value (x : Curve).finish) x.2) u) = fun _ => pole :=
        funext fun x => if_neg hu
      show Measurable (fun x : ↥({γ : Curve | value γ.finish = 0}ᶜ) =>
          (radialRayRaw (value (x : Curve).finish) x.2) u)
      rw [e]; exact measurable_const
  -- 3. Define the Borel set `GoodR ⊆ Fld N.middle.inside`!
  let X_code (η' : ℚ) (hη' : 0 < η') (R : Fld N.middle.inside) : Curve :=
    let U' := radialExtend (G_1 R)
    N42_1RecordOperations.mapCurve (wallChart sd U')
      (G₀ η' hη' (R_mid η' hη' (U', shiftMid (-sd.sign * (2 * lp k)) R)))
  have hXcode_m : ∀ (η' : ℚ) (hη' : 0 < η'), Measurable (X_code η' hη') := fun η' hη' =>
    N42_1RecordOperations.measurable_mapCurve.comp
      (((N3_2.measurable_wallChart sd).comp (hrad_m.comp hG1_m)).prodMk
        ((hG₀_m η' hη').comp ((hRmid_m η' hη').comp
          ((hrad_m.comp hG1_m).prodMk (hshiftMid_m _)))))
  let Y_code (R : Fld N.middle.inside) : Curve := G_2 (shiftMid (-sd.sign * (2 * lp k)) R)
  have hYcode_m : Measurable Y_code := hG2_m.comp (hshiftMid_m _)
  let GoodR : Set (Fld N.middle.inside) :=
    {R | ∃ η₀ : ℚ, 0 < η₀ ∧ ∀ (η' : ℚ) (hη' : 0 < η'), η' < η₀ →
      (X_code η' hη' R).finish ≠ pt 0 ∧ (X_code η' hη' R).finish ≠ (Y_code R).finish ∧
      ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ 1 → (X_code η' hη' R).run q ∈ (Y_code R).trace}
  have hGoodR_m : MeasurableSet GoodR := by
    have he : GoodR = ⋃ (η₀ : ℚ) (_ : 0 < η₀), ⋂ (η' : ℚ) (hη' : 0 < η') (_ : η' < η₀),
        ({R | (X_code η' hη' R).finish ≠ pt 0} ∩ {R | (X_code η' hη' R).finish ≠ (Y_code R).finish} ∩
          ⋂ (q : ℚ) (_ : 0 ≤ (q : ℝ)) (_ : (q : ℝ) ≤ 1), {R | (X_code η' hη' R).run q ∈ (Y_code R).trace}) := by
      ext R; simp [GoodR, and_assoc]
    rw [he]
    refine MeasurableSet.iUnion fun η₀ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun η' => MeasurableSet.iInter fun hη' => MeasurableSet.iInter fun _ => ?_
    have h1 : MeasurableSet {R | (X_code η' hη' R).finish ≠ pt 0} :=
      (measurableSet_eq_fun ((N1_1.measurable_run 1).comp (hXcode_m η' hη')) measurable_const).compl
    have h2 : MeasurableSet {R | (X_code η' hη' R).finish ≠ (Y_code R).finish} :=
      (measurableSet_eq_fun ((N1_1.measurable_run 1).comp (hXcode_m η' hη'))
        ((N1_1.measurable_run 1).comp hYcode_m)).compl
    have h3 : MeasurableSet (⋂ (q : ℚ) (_ : 0 ≤ (q : ℝ)) (_ : (q : ℝ) ≤ 1),
        {R | (X_code η' hη' R).run q ∈ (Y_code R).trace}) :=
      MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => by
        have hm := N15_3.measurableSet_mem_trace (X := Fld N.middle.inside)
          (g := fun R => (X_code η' hη' R).run q) ((N1_1.measurable_run q).comp (hXcode_m η' hη'))
        exact (measurable_id.prodMk hYcode_m) hm
    exact (h1.inter h2).inter h3
  -- 4. Prove `∀ᵐ h ∂w_1.field k, (idLaunch w_1).localField N k h ∈ GoodR` via `IGBlueprint.n5_3`!
  have hGoodR_loc : ∀ᵐ h ∂w_1.field k, (N37_3.idLaunch w_1).localField N k h ∈ GoodR := by
    haveI : IsProbabilityMeasure (wL.field k) := N7_1F.isProb_word k wL
    obtain ⟨G_L, hGLm, hGLlaw, -⟩ := exists_chordal_reader hk (N5_2.ready_of_legal hL)
    obtain ⟨G_R, hGRm, hGRlaw, -⟩ := exists_chordal_reader hk (N5_2.ready_of_legal hR)
    have hshift_LR : (wL.field k).map (fun h => shift h (-(2 * lp k))) = wR.field k :=
      (N5_3.field_shift_of_diffBy hdiff).symm
    have hpathL : PathOf k wL (wL.field k) id G_L := by
      unfold PathOf HasLawOn; exact ⟨(hGLm.prodMk measurable_id).aemeasurable, hGLlaw⟩
    have hpathR : PathOf k wR (wL.field k) (fun h => shift h (-(2 * lp k))) (fun h => G_R (shift h (-(2 * lp k)))) := by
      unfold PathOf HasLawOn
      refine ⟨((hGRm.comp (N25_2.measurable_add_fld _)).prodMk (N25_2.measurable_add_fld _)).aemeasurable, ?_⟩
      have hm : Measurable (fun h : HField => (G_R h, h)) := hGRm.prodMk measurable_id
      rw [← hshift_LR, Measure.map_map hm (hshm _)] at hGRlaw
      exact hGRlaw
    have h53 := IGBlueprint.n5_3 (wL.field k) inferInstance k (2 * lp k) hk h2lp wL wR hL hR hdiff
      (fun _ => ⟨hRL, hRR⟩) id G_L (fun h => G_R (shift h (-(2 * lp k)))) hpathL hpathR
    -- Unify the `sd = .right` (Clause 1) and `sd = .left` (Clause 2) cases into `P_1 = w_1.field k`!
    have hcond_sd : ∃ (C₁ C₂ : HField → Curve), Measurable C₁ ∧ Measurable C₂ ∧
        (w_1.field k).map (fun h => (C₁ h, h)) = paired k w_1 ∧
        (w_1.field k).map (fun h => (C₂ h, shift h (-sd.sign * (2 * lp k)))) = paired k w_2 ∧
        Conditional (w_1.field k) C₁ (fun h => (C₂ h, shift h (-sd.sign * (2 * lp k))))
          (ReadsSecond k sd w_2 (avoid k)) := by
      cases sd with
      | right =>
        refine ⟨G_L, fun h => G_R (shift h (-(2 * lp k))), hGLm, hGRm.comp (hshm _),
          hGLlaw, ?_, ?_⟩
        · simpa [Side.sign, w_1, w_2] using hpathR.2
        · simpa [Side.sign, w_1, w_2, h2lp_lam] using h53.1
      | left =>
        have hshift_inv : (wL.field k).map (fun h => shift h (-(2 * lp k))) = wR.field k := hshift_LR
        have hshift_RL : (wR.field k).map (fun h => shift h (2 * lp k)) = wL.field k := by
          rw [← hshift_inv, Measure.map_map (hshm _) (hshm _)]
          have heq : (fun h : HField => shift h (2 * lp k)) ∘ (fun h => shift h (-(2 * lp k))) = id :=
            funext fun h => by
              show shift (shift h (-(2 * lp k))) (2 * lp k) = h
              rw [N25_2Pin.shift_shift, neg_add_cancel, N25_2Pin.shift_zero]
          rw [heq, Measure.map_id]
        refine ⟨G_R, fun h => G_L (shift h (2 * lp k)), hGRm, hGLm.comp (hshm _),
          hGRlaw, ?_, ?_⟩
        · simp only [Side.sign, neg_neg, one_mul, w_1, w_2]
          have hm1 : Measurable (fun h : HField => (G_L h, h)) := hGLm.prodMk measurable_id
          have hLL := hGLlaw
          rw [← hshift_RL, Measure.map_map hm1 (hshm _)] at hLL
          exact hLL
        · simp only [Side.sign, neg_neg, one_mul, w_1, w_2]
          obtain ⟨K, hG_53, hReads⟩ := h53.2
          have hG_push : Given (wR.field k) G_R (fun h => (G_L (shift h (2 * lp k)), shift h (2 * lp k))) K := by
            have hB : Measurable (fun h : HField => (G_L (shift h (2 * lp k)), shift h (2 * lp k))) :=
              (hGLm.comp (hshm _)).prodMk (hshm _)
            have hcancel : ∀ h : HField, shift (shift h (-(2 * lp k))) (2 * lp k) = h := fun h => by
              rw [N25_2Pin.shift_shift, neg_add_cancel, N25_2Pin.shift_zero]
            have hcomp : (fun h : HField => (G_L (shift h (2 * lp k)), shift h (2 * lp k))) ∘
                (fun h => shift h (-(2 * lp k))) = fun ω => (G_L ω, id ω) := funext fun h => by
              show (G_L (shift (shift h (-(2 * lp k))) (2 * lp k)), shift (shift h (-(2 * lp k))) (2 * lp k)) = _
              rw [hcancel]; rfl
            rw [← hshift_inv]
            exact N14_1.given_map (hshm _) hGRm hB (by rw [hcomp]; exact hG_53)
          exact ⟨K, hG_push, by
            have hmap_eq : (wR.field k).map G_R = (wL.field k).map (fun h => G_R (shift h (-(2 * lp k)))) := by
              rw [← hshift_inv, Measure.map_map hGRm (hshm _)]; rfl
            simp only [reduceCtorEq, if_false]
            rw [hmap_eq]; simpa [h2lp_lam] using hReads⟩
    obtain ⟨C₁, C₂, hC1m, hC2m, hlaw1, hlaw2, K, hGK, hReads⟩ := hcond_sd
    -- Disintegrate `w_1.field k` along `C₁` using `hGK`: for a.e. `U = C₁ h`, `(C₂ h, shift h ...) ~ K U` satisfies `ReadsSecond k sd w_2 (avoid k)`!
    haveI : IsProbabilityMeasure (w_1.field k) := N7_1F.isProb_word k w_1
    let π₁ : Measure (Curve × HField) := (w_1.field k).map (fun h => (C₁ h, h))
    haveI : IsProbabilityMeasure π₁ := (Measure.isProbabilityMeasure_map_iff (hC1m.prodMk measurable_id).aemeasurable).2 inferInstance
    let κ₁ : Kernel Curve HField := π₁.condKernel
    have hm1 : Measurable (fun h : HField => (C₁ h, h)) := hC1m.prodMk measurable_id
    have hfst1 : π₁.fst = (w_1.field k).map C₁ := by
      show ((w_1.field k).map (fun h => (C₁ h, h))).map Prod.fst = _
      rw [Measure.map_map measurable_fst hm1]; rfl
    have hK_eq_push : ∀ᵐ U ∂(w_1.field k).map C₁,
        (κ₁ U).map (fun h => (C₂ h, shift h (-sd.sign * (2 * lp k)))) = K U := by
      have hG_id : Given (w_1.field k) C₁ id (fun U => κ₁ U) := by
        refine ⟨hC1m.aemeasurable, measurable_id.aemeasurable, κ₁.measurable.aemeasurable,
          Eventually.of_forall fun _ => inferInstance, fun A B hA hB => ?_⟩
        have h1 : (w_1.field k) {h | C₁ h ∈ A ∧ h ∈ B} = π₁ (A ×ˢ B) := by
          show _ = ((w_1.field k).map (fun h => (C₁ h, h))) (A ×ˢ B)
          rw [Measure.map_apply hm1 (hA.prod hB)]; rfl
        show (w_1.field k) {h | C₁ h ∈ A ∧ h ∈ B} = _
        rw [h1, ← π₁.disintegrate κ₁, Measure.compProd_apply_prod hA hB, hfst1,
          ← setLIntegral_map hA (κ₁.measurable_coe hB) hC1m]
      have hgm := given_map_snd (φ := fun h : HField => (C₂ h, shift h (-sd.sign * (2 * lp k))))
        (hC2m.prodMk (hshm _)) hG_id
      exact N5_3.given_kernel_unique hgm hGK
    -- Also `C₁` is a.s. a simple `halfChord` avoiding `sd.ray` (since `w_1.legal` and `avoid k ≤ w_1.cum sd r`!)!
    have hC1_good : ∀ᵐ U ∂(w_1.field k).map C₁, U.Simple ∧ halfChord U ∧ Disjoint U.realTrace sd.ray := by
      have hmap_ch : (w_1.field k).map C₁ = chordal k w_1 := by
        rw [← N4_5ZT.paired_fst hk.1 hw1_rdy.1, ← hlaw1, Measure.map_map measurable_fst hm1]; rfl
      rw [hmap_ch]
      have hcum_ge : ∀ r : ℝ, 0 ≤ r → avoid k ≤ w_1.cum sd r := fun r hr => by
        -- From `hdiff` (`wL` vs `wR` differ by `2 * lp k`): on `sd`, `w_1` has weight `≥ avoid k`!
        have hfinM : (wL.marks ∪ wR.marks ∪ (fun x => -x) '' (wL.marks ∪ wR.marks)).Finite := by
          have h0 := (N4_1.marks_finite wL).union (N4_1.marks_finite wR)
          exact h0.union (h0.image _)
        obtain ⟨t, ht, htm⟩ := ((Set.Ioi_infinite (0 : ℝ)).diff hfinM).nonempty
        have ht0 : (0 : ℝ) < t := ht
        have htp : t ∉ wL.marks ∪ wR.marks := fun h => htm (Or.inl h)
        have htn : -t ∉ wL.marks ∪ wR.marks := fun h => htm (Or.inr ⟨-t, h, neg_neg t⟩)
        have hlpos := N5_3.lam_pos hk.1
        have h1 : wL.cum .right 0 = wR.cum .right 0 + k / 2 := by
          have h3 := hdiff t htp
          rw [N5_3.heights_right hL.1 k ht0.le, N5_3.heights_right hR.1 k ht0.le,
            two_lp_eq_half_k_lam hk.1, hRL .right t ht0.le, hRR .right t ht0.le] at h3
          have h4 : lam k * wL.cum .right 0 = lam k * (wR.cum .right 0 + k / 2) := by linear_combination h3
          exact mul_left_cancel₀ hlpos.ne' h4
        have h2 : wR.cum .left 0 = wL.cum .left 0 + k / 2 := by
          have h3 := hdiff (-t) htn
          rw [N5_3.heights_left hL.1 k (neg_lt_zero.2 ht0)
              (fun i hi => htn (Or.inl (Set.mem_insert_of_mem _ (Or.inl ⟨i, hi⟩)))),
            N5_3.heights_left hR.1 k (neg_lt_zero.2 ht0)
              (fun i hi => htn (Or.inr (Set.mem_insert_of_mem _ (Or.inl ⟨i, hi⟩)))),
            two_lp_eq_half_k_lam hk.1, abs_neg, abs_of_pos ht0, hRL .left t ht0.le,
            hRR .left t ht0.le] at h3
          have h4 : lam k * wR.cum .left 0 = lam k * (wL.cum .left 0 + k / 2) := by linear_combination h3
          exact mul_left_cancel₀ hlpos.ne' h4
        cases sd with
        | right =>
          have : w_1.cum .right r = wL.cum .right 0 := by
            show wL.cum .right r = _; exact hRL _ _ hr
          rw [this, h1]; show k / 2 - 2 ≤ _; linarith [hR.2 .right 0 le_rfl]
        | left =>
          have : w_1.cum .left r = wR.cum .left 0 := by
            show wR.cum .left r = _; exact hRR _ _ hr
          rw [this, h2]; show k / 2 - 2 ≤ _; linarith [hL.2 .left 0 le_rfl]
      filter_upwards [ae_simple_halfChord_legal hk hw1_leg,
        ae_avoid_open_reading_ge hk hw1_rdy sd (N14_1.isOpen_ray sd) subset_rfl
          (fun x _ => hcum_ge |x| (abs_nonneg x))] with U ⟨hUs, hUh⟩ hUopp
      exact ⟨hUs, hUh, hUopp⟩
    -- Push `G_1`, `G_2`, and `C₂` simple `halfChord` onto `κ₁ U`!
    have hcs1 : ∀ᵐ z ∂paired k w_1, z.1.start = pt 0 ∧ z.1.trace ⊆ closure half := by
      have hfst1' : (paired k w_1).map Prod.fst = chordal k w_1 := N4_5ZT.paired_fst hk.1 hw1_rdy.1
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
        (hfst1'.symm ▸ ae_simple_halfChord_legal hk hw1_leg)] with z hz
      exact ⟨hz.2.1, hz.2.2.2⟩
    have hG1_ae_w1 : ∀ᵐ h ∂w_1.field k, G_1 ((N37_3.idLaunch w_1).localField N k h) = (C₁ h).through N.inner.edge.trace := by
      have hall : ∀ᵐ z ∂paired k w_1,
          G_1 ((N37_3.idLaunch w_1).localField N k z.2) = z.1.through N.inner.edge.trace := by
        have h0 : ∀ᵐ x ∂paired k w_1, G_1 ((N37_3.idLaunch w_1).localField N k x.2) =
            (N37_3.idLaunch w_1).segment N x.1 := hG1_loc.1
        filter_upwards [h0, hcs1] with z hz hz2
        rw [hz]; exact N37_3.segment_id hN w_1 hz2.1 hz2.2
      rw [← hlaw1] at hall
      exact ae_of_ae_map (hC1m.prodMk measurable_id).aemeasurable hall
    have hG2_ae_w1 : ∀ᵐ h ∂w_1.field k,
        G_2 ((N37_3.idLaunch w_2).localField N k (shift h (-sd.sign * (2 * lp k)))) = (C₂ h).through N.inner.edge.trace ∧
        (C₂ h).Simple ∧ halfChord (C₂ h) := by
      have h2 : ∀ᵐ z ∂paired k w_2, z.1.Simple ∧ halfChord z.1 := by
        have hfst2 : (paired k w_2).map Prod.fst = chordal k w_2 := N4_5ZT.paired_fst hk.1 hw2_rdy.1
        exact ae_of_ae_map measurable_fst.aemeasurable (hfst2.symm ▸ ae_simple_halfChord_legal hk hw2_leg)
      have hall : ∀ᵐ z ∂paired k w_2,
          G_2 ((N37_3.idLaunch w_2).localField N k z.2) = z.1.through N.inner.edge.trace ∧
          z.1.Simple ∧ halfChord z.1 := by
        have h0 : ∀ᵐ x ∂paired k w_2, G_2 ((N37_3.idLaunch w_2).localField N k x.2) =
            (N37_3.idLaunch w_2).segment N x.1 := hG2_loc.1
        filter_upwards [h0, h2] with z hz hz2
        refine ⟨?_, hz2.1, hz2.2⟩
        rw [hz]; exact N37_3.segment_id hN w_2 hz2.2.1 hz2.2.2.2
      rw [← hlaw2] at hall
      exact ae_of_ae_map (hC2m.prodMk (hshm _)).aemeasurable hall
    -- Disintegrate `(w_1.field k) (loc ⁻¹' GoodRᶜ)` via `κ₁`!
    have hloc_m : Measurable (fun h : HField => (N37_3.idLaunch w_1).localField N k h) := by
      rw [show (fun h : HField => (N37_3.idLaunch w_1).localField N k h) = restrictField N.middle.inside from
        funext fun h => N37_3.localField_id hN k w_1 h]
      exact N37_3.measurable_restrictField (N4_1.inside_le_hWin hN.2.1)
    rw [ae_iff]
    have h1 : (w_1.field k) ((fun h => (N37_3.idLaunch w_1).localField N k h) ⁻¹' GoodRᶜ) =
        ∫⁻ U, κ₁ U ((fun h => (N37_3.idLaunch w_1).localField N k h) ⁻¹' GoodRᶜ) ∂(w_1.field k).map C₁ := by
      have h2 : (w_1.field k) ((fun h => (N37_3.idLaunch w_1).localField N k h) ⁻¹' GoodRᶜ) =
          π₁ (univ ×ˢ ((fun h => (N37_3.idLaunch w_1).localField N k h) ⁻¹' GoodRᶜ)) := by
        show _ = ((w_1.field k).map (fun h => (C₁ h, h)))
          (univ ×ˢ ((fun h => (N37_3.idLaunch w_1).localField N k h) ⁻¹' GoodRᶜ))
        have hmC : Measurable (fun h : HField => (C₁ h, h)) := hC1m.prodMk measurable_id
        rw [Measure.map_apply hmC (MeasurableSet.univ.prod (hloc_m hGoodR_m.compl))]
        congr 1; ext h; simp
      rw [h2, show π₁ (univ ×ˢ ((fun h => (N37_3.idLaunch w_1).localField N k h) ⁻¹' GoodRᶜ)) =
          (π₁.fst ⊗ₘ κ₁) (univ ×ˢ ((fun h => (N37_3.idLaunch w_1).localField N k h) ⁻¹' GoodRᶜ)) from by
            rw [π₁.disintegrate κ₁],
        Measure.compProd_apply_prod MeasurableSet.univ (hloc_m hGoodR_m.compl), hfst1, setLIntegral_univ]
    show (w_1.field k) ((fun h => (N37_3.idLaunch w_1).localField N k h) ⁻¹' GoodRᶜ) = 0
    rw [h1]
    refine (lintegral_eq_zero_iff (κ₁.measurable_coe (hloc_m hGoodR_m.compl))).2 ?_
    have hfib_ae : ∀ᵐ U ∂(w_1.field k).map C₁, ∀ᵐ h ∂κ₁ U,
        C₁ h = U ∧ G_1 ((N37_3.idLaunch w_1).localField N k h) = U.through N.inner.edge.trace ∧
        G_2 ((N37_3.idLaunch w_2).localField N k (shift h (-sd.sign * (2 * lp k)))) = (C₂ h).through N.inner.edge.trace ∧
        (C₂ h).Simple ∧ halfChord (C₂ h) := by
      have hAll_w1 : ∀ᵐ h ∂w_1.field k,
          G_1 ((N37_3.idLaunch w_1).localField N k h) = (C₁ h).through N.inner.edge.trace ∧
          G_2 ((N37_3.idLaunch w_2).localField N k (shift h (-sd.sign * (2 * lp k)))) = (C₂ h).through N.inner.edge.trace ∧
          (C₂ h).Simple ∧ halfChord (C₂ h) := by
        filter_upwards [hG1_ae_w1, hG2_ae_w1] with h h1 h2; exact ⟨h1, h2⟩
      obtain ⟨N₀, hN0_sub, hN0_m, hN0_0⟩ := exists_measurable_superset_of_null (ae_iff.1 hAll_w1)
      have hN0_fib : ∀ᵐ U ∂(w_1.field k).map C₁, κ₁ U N₀ = 0 := by
        have hint : ∫⁻ U, κ₁ U N₀ ∂(w_1.field k).map C₁ = 0 := by
          rw [← hfst1]
          have : ∫⁻ U, κ₁ U N₀ ∂π₁.fst = π₁ (univ ×ˢ N₀) := by
            rw [show π₁ (univ ×ˢ N₀) = (π₁.fst ⊗ₘ κ₁) (univ ×ˢ N₀) from by rw [π₁.disintegrate κ₁],
              Measure.compProd_apply_prod MeasurableSet.univ hN0_m, setLIntegral_univ]
          rw [this]
          have hmC : Measurable (fun h : HField => (C₁ h, h)) := hC1m.prodMk measurable_id
          show ((w_1.field k).map (fun h => (C₁ h, h))) (univ ×ˢ N₀) = 0
          rw [Measure.map_apply hmC (MeasurableSet.univ.prod hN0_m)]
          refine measure_mono_null (fun h hh => ?_) hN0_0
          exact hh.2
        exact (lintegral_eq_zero_iff (κ₁.measurable_coe hN0_m)).1 hint
      have hC1_fib : ∀ᵐ U ∂(w_1.field k).map C₁, ∀ᵐ h ∂κ₁ U, C₁ h = U := by
        have hm : MeasurableSet {p : Curve × HField | C₁ p.2 = p.1} :=
          measurableSet_eq_fun (hC1m.comp measurable_snd) measurable_fst
        have h1 : ∀ᵐ p ∂π₁, C₁ p.2 = p.1 := (ae_map_iff (hC1m.prodMk measurable_id).aemeasurable hm).2
          (Eventually.of_forall fun _ => rfl)
        rw [← π₁.disintegrate κ₁] at h1
        simpa [hfst1] using Measure.ae_ae_of_ae_compProd h1
      filter_upwards [hN0_fib, hC1_fib] with U hNU hCU
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hNU, hCU] with h hhN hhC
      have hA := mt (@hN0_sub h) hhN
      simp only [mem_setOf_eq, not_not] at hA
      exact ⟨hhC, hhC ▸ hA.1, hA.2⟩
    filter_upwards [hC1_good, hReads, hK_eq_push, hfib_ae] with U ⟨hUs, hUh, hUopp⟩ hR_U hKU hfib
    obtain ⟨-, hqU, hqU_s, hqf, hql, hqU0, hqU1, hqU_b, -⟩ := incident_side_of_free hUs hUh hUopp
    obtain ⟨v_q, hreads_q, hpath_q, -⟩ := hR_U.2.1 (incident U sd.sign) hqU hqU_s
    have hrq1 := hreads_q.2.1; rw [hqU_s] at hrq1
    have hrq2 := hreads_q.2.2; rw [hqU_s] at hrq2
    -- `v_q` is ready and `w_ref = Word.adjacent (v_q.cum .left 0) (v_q.cum .right 0)`!
    have hvq_rdy : v_q.ready := by
      refine N61_1.ready_of hreads_q.1 fun d => ?_
      by_cases hds : d = sd
      · subst d
        have hc : v_q.cum sd 0 = w_2.cum sd 0 := by
          have h1 := hrq2 (sd.sign * 1) (by show 0 < sd.sign * (sd.sign * 1); rw [← mul_assoc, N4_5G.sign_sq]; norm_num)
          -- By right-continuity at `0` (`w_2` is `Raywise`, so `w_2.cum sd |y| = w_2.cum sd 0` for all `y`!):
          have hw2_const : ∀ x ∈ sd.ray, v_q.cum sd |x| = w_2.cum sd 0 := fun x hx => by
            rw [hrq2 x hx]
            unfold Pocket.read
            rw [hqU_s]
            have hray_y : (incident U sd.sign).atReal x ∈ sd.ray :=
              (atReal_realInv_props hqU hqU_s hqU_b hqU0 hqU1).1 x hx |>.1
            cases sd with
            | right => show wR.cum _ _ = wR.cum _ 0; exact hRR _ _ (abs_nonneg _)
            | left => show wL.cum _ _ = wL.cum _ 0; exact hRL _ _ (abs_nonneg _)
          -- Pick small `r > 0` below all positive marks of `v_q`!
          let S_m : Set ℝ := v_q.marks
          have hfin_m : S_m.Finite := N4_1.marks_finite v_q
          let S_gt : Finset ℝ := (hfin_m.toFinset.image abs).filter (0 < ·)
          obtain ⟨r', hr'0, hr'_lt⟩ : ∃ r' : ℝ, 0 < r' ∧ ∀ m ∈ S_m, 0 < |m| → r' < |m| := by
            by_cases hne : S_gt.Nonempty
            · set b := S_gt.min' hne
              refine ⟨b / 2, half_pos (Finset.mem_filter.1 (Finset.min'_mem S_gt hne)).2, fun m hm hrm => ?_⟩
              linarith [Finset.min'_le S_gt |m| (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, hfin_m.mem_toFinset.2 hm, rfl⟩, hrm⟩)]
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              refine ⟨1, one_pos, fun m hm hrm => ?_⟩
              have : |m| ∈ S_gt := Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, hfin_m.mem_toFinset.2 hm, rfl⟩, hrm⟩
              rw [hne] at this; exact (Finset.notMem_empty _ this).elim
          have hcum0 : v_q.cum sd r' = v_q.cum sd 0 := by
            unfold Word.cum; refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans hr'0.le⟩ rfl rfl
            by_contra hgt; push_neg at hgt
            have hmem : ((v_q.atSide sd).get i).1 ∈ S_m := by
              cases sd with | left => exact N6_4.mem_marks_left _ | right => exact N6_4.mem_marks_right _
            linarith [hr'_lt _ hmem hgt]
          have hxr : sd.sign * r' ∈ sd.ray := by
            show 0 < sd.sign * (sd.sign * r'); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr'0
          have habs : |sd.sign * r'| = r' := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr'0]
          rw [← hcum0, ← habs, hw2_const _ hxr]
        rw [hc]; exact hw2_leg.2 sd 0 le_rfl
      · have hdo : d = sd.opp := by cases sd <;> cases d <;> simp_all [Side.opp]
        subst hdo; rw [hrq1 0 le_rfl]; unfold avoid; linarith [hk.1]
    have hwref_eq : w_ref = Word.adjacent (v_q.cum .left 0) (v_q.cum .right 0) := by
      have hvq_sd : v_q.cum sd 0 = w_2.cum sd 0 := by
        let S_m : Set ℝ := v_q.marks
        have hfin_m : S_m.Finite := N4_1.marks_finite v_q
        let S_gt : Finset ℝ := (hfin_m.toFinset.image abs).filter (0 < ·)
        obtain ⟨r', hr'0, hr'_lt⟩ : ∃ r' : ℝ, 0 < r' ∧ ∀ m ∈ S_m, 0 < |m| → r' < |m| := by
          by_cases hne : S_gt.Nonempty
          · set b := S_gt.min' hne
            refine ⟨b / 2, half_pos (Finset.mem_filter.1 (Finset.min'_mem S_gt hne)).2, fun m hm hrm => ?_⟩
            linarith [Finset.min'_le S_gt |m| (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, hfin_m.mem_toFinset.2 hm, rfl⟩, hrm⟩)]
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            refine ⟨1, one_pos, fun m hm hrm => ?_⟩
            have : |m| ∈ S_gt := Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, hfin_m.mem_toFinset.2 hm, rfl⟩, hrm⟩
            rw [hne] at this; exact (Finset.notMem_empty _ this).elim
        have hcum0 : v_q.cum sd r' = v_q.cum sd 0 := by
          unfold Word.cum; refine Finset.sum_congr rfl fun i _ => if_congr ⟨fun hle => ?_, fun hle => hle.trans hr'0.le⟩ rfl rfl
          by_contra hgt; push_neg at hgt
          have hmem : ((v_q.atSide sd).get i).1 ∈ S_m := by
            cases sd with | left => exact N6_4.mem_marks_left _ | right => exact N6_4.mem_marks_right _
          linarith [hr'_lt _ hmem hgt]
        have hxr : sd.sign * r' ∈ sd.ray := by
          show 0 < sd.sign * (sd.sign * r'); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr'0
        have habs : |sd.sign * r'| = r' := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hr'0]
        rw [← hcum0, ← habs, hrq2 _ hxr]
        unfold Pocket.read
        rw [hqU_s]
        cases sd with
        | right => show wR.cum _ _ = wR.cum _ 0; exact hRR _ _ (abs_nonneg _)
        | left => show wL.cum _ _ = wL.cum _ 0; exact hRL _ _ (abs_nonneg _)
      have hvq_opp : v_q.cum sd.opp 0 = avoid k := hrq1 0 le_rfl
      cases sd <;> simp [w_ref, hvq_sd, hvq_opp, Side.opp] <;>
        first
        | exact congrArg _ hvq_opp.symm
        | exact congrArg (fun a => Word.adjacent a _) hvq_opp.symm
    -- Apply `exists_intermediate_chart_launch` to `U` and `v_q`!
    obtain ⟨η₀_r, hη₀_r, hlaunch⟩ := exists_intermediate_chart_launch (sd := sd) hk.1 hη hUs hUh hUopp hvq_rdy hwref_eq
    obtain ⟨η₀, hη₀_pos, hη₀_lt⟩ := exists_rat_btwn hη₀_r
    -- On `κ₁ U`, `(q_U.branch (C₂ h), q_U.inPocket k (shift h ...))` has law `paired k v_q`!
    have hpair_q : (κ₁ U).map (fun h => ((incident U sd.sign).branch (C₂ h),
        (incident U sd.sign).inPocket k (shift h (-sd.sign * (2 * lp k))))) = paired k v_q := by
      have h1 : (K U).map (fun x : Curve × HField => ((incident U sd.sign).branch x.1, (incident U sd.sign).inPocket k x.2)) =
          paired k v_q := hpath_q.2
      rw [← hKU] at h1
      have h2 := AEMeasurable.map_map_of_aemeasurable (μ := κ₁ U)
        (f := fun h => (C₂ h, shift h (-sd.sign * (2 * lp k))))
        (g := fun x : Curve × HField => ((incident U sd.sign).branch x.1, (incident U sd.sign).inPocket k x.2))
        (hKU.symm ▸ hpath_q.1)
        (hC2m.prodMk (N25_2.measurable_add_fld _)).aemeasurable
      exact h2.symm.trans h1
    -- For every rational `0 < η' < η₀`, `G₀ η' hη'` matches `L.segment` on `κ₁ U`-a.e. `h`!
    have hG0_fib : ∀ (η' : ℚ) (hη' : 0 < η'), (η' : ℝ) < η₀_r →
        ∀ᵐ h ∂κ₁ U,
          let N' := N6_3Nest.semiNest (η' : ℝ)
          let q_U := incident U sd.sign
          let q_γ := incident (radialExtend (U.through N.inner.edge.trace)) sd.sign
          let Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
          let L : Launch := ⟨v_q, Ψ, fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)⟩
          G₀ η' hη' (L.localField N' k (q_U.inPocket k (shift h (-sd.sign * (2 * lp k))))) =
            L.segment N' (q_U.branch (C₂ h)) := fun η' hη' hlt => by
      obtain ⟨-, hLv, hLm, -, -, -, -⟩ := hlaunch (η' : ℝ) (by exact_mod_cast hη') hlt
      have h1 := hG₀_ag η' hη' _ hLv hLm
      rw [← hpair_q] at h1
      have hbm : AEMeasurable (fun h => ((incident U sd.sign).branch (C₂ h),
          (incident U sd.sign).inPocket k (shift h (-sd.sign * (2 * lp k))))) (κ₁ U) :=
        (hKU.symm ▸ hpath_q.1).comp_measurable (hC2m.prodMk (N25_2.measurable_add_fld _))
      exact ae_of_ae_map hbm h1
    -- Also `q_U.branch (C₂ h)` is a.s. a simple `halfChord` with `(q_U.branch (C₂ h)).map q_U.chart = C₂ h`!
    have hbr_fib : ∀ᵐ h ∂κ₁ U,
        let M' := (incident U sd.sign).branch (C₂ h)
        M'.Simple ∧ halfChord M' ∧ M'.map (incident U sd.sign).chart = C₂ h := by
      have h1 : ∀ᵐ z ∂paired k v_q, z.1.Simple ∧ halfChord z.1 := by
        have hfst_q : (paired k v_q).map Prod.fst = chordal k v_q := N4_5ZT.paired_fst hk.1 hvq_rdy.1
        have hq_leg : v_q.legal := by
          refine ⟨hvq_rdy.1, fun d r hr => ?_⟩
          by_cases hds : d = sd
          · subst d
            rcases hr.eq_or_lt with rfl | hpos
            · exact hvq_rdy.2 |> fun h => by
                by_contra hle; push_neg at hle; exact h ((N15_1.threshold_iff_cum v_q).2 (by cases sd <;> [exact Or.inl hle; exact Or.inr hle]))
            · have hxr : sd.sign * r ∈ sd.ray := by show 0 < sd.sign * (sd.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hpos
              have habs : |sd.sign * r| = r := by rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hpos]
              rw [← habs, hrq2 _ hxr]
              unfold Pocket.read; rw [hqU_s]; exact hw2_leg.2 sd _ (abs_nonneg _)
          · have hdo : d = sd.opp := by cases sd <;> cases d <;> simp_all [Side.opp]
            subst hdo; rw [hrq1 r hr]; unfold avoid; linarith [hk.1]
        exact ae_of_ae_map measurable_fst.aemeasurable (hfst_q.symm ▸ ae_simple_halfChord_legal hk hq_leg)
      have hbm : AEMeasurable (fun h => ((incident U sd.sign).branch (C₂ h),
          (incident U sd.sign).inPocket k (shift h (-sd.sign * (2 * lp k))))) (κ₁ U) :=
        (hKU.symm ▸ hpath_q.1).comp_measurable (hC2m.prodMk (N25_2.measurable_add_fld _))
      have h1' := ae_of_ae_map hbm (hpair_q.symm ▸ h1)
      have hhold : ∀ᵐ h ∂κ₁ U, ((incident U sd.sign).branch (C₂ h)).map (incident U sd.sign).chart = C₂ h := by
        have hfol : ∀ᵐ h ∂κ₁ U, (incident U sd.sign).follows (C₂ h) := by
          have h2 : ∀ᵐ x ∂K U, (incident U sd.sign).follows x.1 :=
            (ae_of_ae_map measurable_fst.aemeasurable hR_U.1.2.1).mono fun x hx => hx.2.2.2.1 _ hqU hqU_s
          rw [← hKU] at h2
          exact ae_of_ae_map (hC2m.prodMk (N25_2.measurable_add_fld _)).aemeasurable h2
        filter_upwards [hfib, hfol] with h hfb hf
        obtain ⟨-, -, -, hC2s, hC2h⟩ := hfb
        exact N14_1.map_branch hqU ⟨hqf, hql⟩ hUh.1 hUh.2.1 hC2s hC2h.1 hC2h.2.1 hf
      filter_upwards [h1', hhold] with h ⟨hs, hh⟩ hmap; exact ⟨hs, hh, hmap⟩
    -- Assemble `GoodR` for `κ₁ U`-a.e. `h`!
    obtain ⟨hU's, hU'h, hU'opp, -, -, -, -, -⟩ := radialExtend_geom hη hUs hUh hUopp
    have hspγ := N9_8.incident_spec (N6_6Pocket.exists_ispec hU's hU'h.1 hU'h.2.1 hU'h.2.2
      (fun hm' => Set.disjoint_left.1 hU'opp hm' (by show 0 < sd.sign * sd.sign; rw [N4_5G.sign_sq]; norm_num)))
    have hwc_γ : ∀ z : N42_1ChartRead.K, wallChart sd (radialExtend (U.through N.inner.edge.trace)) z =
        (incident (radialExtend (U.through N.inner.edge.trace)) sd.sign).chart z := fun z => by
      have := N3_2.wallChart_spec hspγ z.2; rwa [N3_2.fill_at _ z.2] at this
    refine ae_iff.1 ?_
    have hall_η' : ∀ᵐ h ∂κ₁ U, ∀ (η' : ℚ) (hη' : 0 < η'), η' < η₀ →
        let N' := N6_3Nest.semiNest (η' : ℝ)
        let q_U := incident U sd.sign
        let q_γ := incident (radialExtend (U.through N.inner.edge.trace)) sd.sign
        let Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
        let L : Launch := ⟨v_q, Ψ, fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)⟩
        G₀ η' hη' (L.localField N' k (q_U.inPocket k (shift h (-sd.sign * (2 * lp k))))) =
          L.segment N' (q_U.branch (C₂ h)) := by
      refine ae_all_iff.2 fun η' => ?_
      by_cases hcond : 0 < η' ∧ η' < η₀
      · filter_upwards [hG0_fib η' hcond.1 ((by exact_mod_cast hcond.2 : (η' : ℝ) < η₀).trans hη₀_lt)] with h hh _ _
        exact hh
      · exact Eventually.of_forall fun _ h1 h2 => (hcond ⟨h1, h2⟩).elim
    filter_upwards [hfib, hbr_fib, hall_η'] with h ⟨_, hG1h, hG2h, hC2s, hC2h⟩ ⟨hM's, hM'h, hM'map⟩ hG0h
    refine ⟨η₀, by exact_mod_cast hη₀_pos, fun η' hη' hlt => ?_⟩
    set N' := N6_3Nest.semiNest (η' : ℝ)
    set U' := radialExtend (U.through N.inner.edge.trace)
    set q_U := incident U sd.sign
    set q_γ := incident U' sd.sign
    obtain ⟨hball_im, hLv, hLm, hfld_eq, hseg_eq1, hseg_eq2, -⟩ :=
      hlaunch (η' : ℝ) (by exact_mod_cast hη') ((by exact_mod_cast hlt : (η' : ℝ) < η₀).trans hη₀_lt)
    have hX_eq : X_code η' hη' ((N37_3.idLaunch w_1).localField N k h) =
        (C₂ h).through (q_γ.chart '' N'.inner.edge.trace) := by
      dsimp only [X_code]
      rw [hG1h]
      have hloc_same : (N37_3.idLaunch w_1).localField N k h = (N37_3.idLaunch (Word.adjacent 0 0)).localField N k h := rfl
      rw [hloc_same, ← hshiftMid_eq (-sd.sign * (2 * lp k)) h (Word.adjacent 0 0),
        hRmid_eq η' hη' U' (shift h (-sd.sign * (2 * lp k))) hU's hU'h hU'opp hball_im,
        ← hfld_eq (shift h (-sd.sign * (2 * lp k))), hG0h η' hη' hlt]
      have hseg_tr : ((Launch.mk v_q (InverseOn q_U.chart (closure half) ∘ q_γ.chart)
          (fun z => q_γ.arg z - q_U.arg (localCoord (InverseOn q_U.chart (closure half) ∘ q_γ.chart) z))).segment N' (q_U.branch (C₂ h))).trace ⊆ closure half := by
        have h1 := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη')) hLv hM'h.1 hM'h.2.2
        unfold Launch.segment
        have hK_cl : IsCompact (closure (onSphere N'.outer.inside)) := isClosed_closure.isCompact
        have hK_im : IsCompact ((InverseOn q_U.chart (closure half) ∘ q_γ.chart) '' closure (onSphere N'.outer.inside)) :=
          hK_cl.image_of_continuousOn hLv.2.2.1
        rw [N4_1.trace_map_compact hK_im (h1.trans (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη')))))
          (N14_1.continuousOn_inverseOn hK_cl hLv.2.2.1 hLv.2.2.2.1)]
        rintro _ ⟨y, hy, rfl⟩
        exact closure_mono (N6_4.onSphere_sub_half (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).2.2.1)
          (N14_1.inverseOn_spec ((h1.trans (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη'))))) hy)).1
      rw [N42_1RecordOperations.mapCurve_eq hspγ.1.2.2.2.2.1.1.1.2 hwc_γ hseg_tr,
        hseg_eq1 _ hM'h.1 hM'h.2.2, ← hseg_eq2 _ hM'h hM's, hM'map]
    have hY_eq : Y_code ((N37_3.idLaunch w_1).localField N k h) = (C₂ h).through N.inner.edge.trace := by
      dsimp only [Y_code]
      have hloc_same : (N37_3.idLaunch w_1).localField N k h = (N37_3.idLaunch w_2).localField N k h := rfl
      rw [hloc_same, ← hshiftMid_eq (-sd.sign * (2 * lp k)) h w_2, hG2h]
    rw [hX_eq, hY_eq]
    -- `q_γ.chart '' N'.inner.edge.trace ⊆ pt '' (ball 0 η ∩ Hbar)` is strictly inside `N.inner.edge.trace = pt '' (sphere 0 η ∩ Hbar)`!
    have hE'_sub_ball : q_γ.chart '' N'.inner.edge.trace ⊆ pt '' (ball (0 : ℂ) η ∩ Hbar) :=
      (image_mono ((N37_3Ed.edge_subset_closure (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).1).trans
        (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη'))))).trans hball_im
    have h0_not_E' : pt 0 ∉ q_γ.chart '' N'.inner.edge.trace := by
      rintro ⟨y, hy, hy0⟩
      have hqγ0 : q_γ.chart (pt 0) = pt 0 := (free_ends (s := sd) hU'opp hU's hU'h hspγ.1
        (N6_6.side_eq_of_sign (N6_6.ispec_sign hspγ) (by cases sd <;> simp [Side.sign]))).1
      have hy_cl : y ∈ closure half := closure_mono (N6_4.onSphere_sub_half (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).2.2.1)
        (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη'))
          (N37_3Ed.edge_subset_closure (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).1 hy))
      have hy_eq0 : y = pt 0 := hspγ.1.2.2.2.2.1.2 hy_cl N6_6.pt_zero_mem_closure_half (hy0.trans hqγ0.symm)
      rw [hy_eq0] at hy
      have h0_edge : pt 0 ∉ N'.inner.edge.trace := by
        intro hmem
        have h1 : (0 : ℝ) < (η' : ℝ) := by exact_mod_cast hη'
        have h2 := norm_eq_of_mem_semiCap_edge h1 hmem
        rw [norm_zero] at h2; linarith
      exact h0_edge hy
    -- Because `C₂ h` starts at `pt 0` and ends at `pole`, it hits `q_γ '' N'.inner.edge.trace` strictly before `N.inner.edge.trace`!
    set t₁ := (C₂ h).firstTime (q_γ.chart '' N'.inner.edge.trace)
    set t₂ := (C₂ h).firstTime N.inner.edge.trace
    have hcl_E' : IsClosed (q_γ.chart '' N'.inner.edge.trace) :=
      ((N9_8.isClosed_trace _).isCompact.image_of_continuousOn
        (hspγ.1.2.2.2.2.1.1.1.2.mono (closure_mono (N6_4.onSphere_sub_half (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).2.2.1) |>.trans'
          ((N37_3Ed.edge_subset_closure (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).1).trans
            (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη'))))))).isClosed
    have hcl_E : IsClosed N.inner.edge.trace := N9_8.isClosed_trace _
    have hhit_E' : (C₂ h).run t₁ ∈ q_γ.chart '' N'.inner.edge.trace ∧ t₁ ∈ Ioo (0 : ℝ) 1 := by
      -- Since `C₂ h = M'.map q_U.chart`, `t₁` is `φ (M'.firstTime (Ψ '' N'.inner.edge.trace))`, strictly in `(0, 1)`!
      have htr_sub := hseg_eq2 _ hM'h hM's
      have hne1 : t₁ < 1 := by
        by_contra hge; push_neg at hge
        have ht1 : t₁ = 1 := le_antisymm (N15_3G1Cut.firstTime_mem _ _).2 hge
        have hfin : ((C₂ h).through (q_γ.chart '' N'.inner.edge.trace)).finish = pole := by
          show ((C₂ h).part 0 t₁).finish = pole
          rw [ht1, N1_1.part_zero_one]; exact hC2h.2.1
        rw [← hM'map, htr_sub, ← hseg_eq1 _ hM'h.1 hM'h.2.2] at hfin
        have hseg_tr : ((Launch.mk v_q (InverseOn q_U.chart (closure half) ∘ q_γ.chart)
            (fun z => q_γ.arg z - q_U.arg (localCoord (InverseOn q_U.chart (closure half) ∘ q_γ.chart) z))).segment N' (q_U.branch (C₂ h))).trace ⊆
            closure (onSphere N'.outer.inside) := by
          have h1 := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη')) hLv hM'h.1 hM'h.2.2
          have hK_cl : IsCompact (closure (onSphere N'.outer.inside)) := isClosed_closure.isCompact
          have hK_im : IsCompact ((InverseOn q_U.chart (closure half) ∘ q_γ.chart) '' closure (onSphere N'.outer.inside)) :=
            hK_cl.image_of_continuousOn hLv.2.2.1
          unfold Launch.segment
          rw [N4_1.trace_map_compact hK_im (h1.trans (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη')))))
            (N14_1.continuousOn_inverseOn hK_cl hLv.2.2.1 hLv.2.2.2.1)]
          rintro _ ⟨y, hy, rfl⟩
          exact (N14_1.inverseOn_spec ((h1.trans (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη'))))) hy)).1
        have hmem_f : pole ∈ (((Launch.mk v_q (InverseOn q_U.chart (closure half) ∘ q_γ.chart)
            (fun z => q_γ.arg z - q_U.arg (localCoord (InverseOn q_U.chart (closure half) ∘ q_γ.chart) z))).segment N' (q_U.branch (C₂ h))).map q_γ.chart).trace :=
          hfin ▸ ⟨1, unitInterval.one_mem, rfl⟩
        rw [N17_2Chart.map_eq isClosed_closure.isCompact (hseg_tr.trans (closure_mono (N6_4.onSphere_sub_half (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).2.2.1)))
          hspγ.1.2.2.2.2.1.1.1.2, N4_1.trace_ofRaw] at hmem_f
        obtain ⟨u, hu⟩ := hmem_f
        obtain ⟨w, -, hw⟩ := hball_im ⟨_, hseg_tr (N17_2Chart.rep_mem_trace _ u), hu⟩
        exact OnePoint.coe_ne_infty w hw
      have hne_S : {t : ℝ | t ∈ unitInterval ∧ (C₂ h).run t ∈ q_γ.chart '' N'.inner.edge.trace}.Nonempty := by
        by_contra hem
        have : t₁ = 1 := by
          show sInf (insert 1 {t : ℝ | t ∈ unitInterval ∧ (C₂ h).run t ∈ q_γ.chart '' N'.inner.edge.trace}) = 1
          rw [Set.not_nonempty_iff_eq_empty.1 hem]; simp
        exact hne1.ne this
      have hm : (C₂ h).run t₁ ∈ q_γ.chart '' N'.inner.edge.trace := by
        have : t₁ = sInf {t : ℝ | t ∈ unitInterval ∧ (C₂ h).run t ∈ q_γ.chart '' N'.inner.edge.trace} := by
          show sInf (insert 1 {t : ℝ | t ∈ unitInterval ∧ (C₂ h).run t ∈ q_γ.chart '' N'.inner.edge.trace}) = _
          have hx := hne_S.choose_spec
          rw [csInf_insert ⟨0, fun _ h => h.1.1⟩ hne_S]
          exact inf_eq_right.2 ((csInf_le ⟨0, fun _ h => h.1.1⟩ hx).trans hx.1.2)
        rw [this]
        exact ((ContinuousOn.preimage_isClosed_of_isClosed (N1_2.continuousOn_run _) isClosed_Icc hcl_E').csInf_mem hne_S ⟨0, fun _ h => h.1.1⟩).2
      have ht₁_pos : 0 < t₁ := (N15_3G1Cut.firstTime_mem _ _).1.lt_of_ne fun h0 =>
        h0_not_E' (by rwa [← hC2h.1, curve_start_eq_run_zero, h0])
      exact ⟨hm, ht₁_pos, hne1⟩
    have ht1_lt_t2 : t₁ < t₂ := by
      -- On `[0, t₁]`, `(C₂ h).run t` stays inside `q_γ.chart '' closure (onSphere N'.outer.inside) ⊆ pt '' (ball 0 η ∩ Hbar)`,
      -- which is DISJOINT from `N.inner.edge.trace ⊆ pt '' (sphere 0 η)`!
      have hdisj_t1 : ∀ t ∈ Icc (0 : ℝ) t₁, (C₂ h).run t ∉ N.inner.edge.trace := fun t ht hm => by
        have hmem_X : (C₂ h).run t ∈ ((C₂ h).through (q_γ.chart '' N'.inner.edge.trace)).trace := by
          rw [Curve.through, N15_1.trace_part _ le_rfl (N15_3G1Cut.firstTime_mem _ _).1 (N15_3G1Cut.firstTime_mem _ _).2]
          exact ⟨t, ht, rfl⟩
        rw [← hM'map, hseg_eq2 _ hM'h hM's, ← hseg_eq1 _ hM'h.1 hM'h.2.2] at hmem_X
        have hseg_tr : ((Launch.mk v_q (InverseOn q_U.chart (closure half) ∘ q_γ.chart)
            (fun z => q_γ.arg z - q_U.arg (localCoord (InverseOn q_U.chart (closure half) ∘ q_γ.chart) z))).segment N' (q_U.branch (C₂ h))).trace ⊆
            closure (onSphere N'.outer.inside) := by
          have h1 := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη')) hLv hM'h.1 hM'h.2.2
          have hK_cl : IsCompact (closure (onSphere N'.outer.inside)) := isClosed_closure.isCompact
          have hK_im : IsCompact ((InverseOn q_U.chart (closure half) ∘ q_γ.chart) '' closure (onSphere N'.outer.inside)) :=
            hK_cl.image_of_continuousOn hLv.2.2.1
          unfold Launch.segment
          rw [N4_1.trace_map_compact hK_im (h1.trans (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη')))))
            (N14_1.continuousOn_inverseOn hK_cl hLv.2.2.1 hLv.2.2.2.1)]
          rintro _ ⟨y, hy, rfl⟩
          exact (N14_1.inverseOn_spec ((h1.trans (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid (by exact_mod_cast hη'))))) hy)).1
        rw [N17_2Chart.map_eq isClosed_closure.isCompact (hseg_tr.trans (closure_mono (N6_4.onSphere_sub_half (N6_3Nest.semiNest_valid (by exact_mod_cast hη')).2.2.1)))
          hspγ.1.2.2.2.2.1.1.1.2, N4_1.trace_ofRaw] at hmem_X
        obtain ⟨u, hu⟩ := hmem_X
        obtain ⟨w, ⟨hwB, -⟩, hwq⟩ := hball_im ⟨_, hseg_tr (N17_2Chart.rep_mem_trace _ u), hu⟩
        have hw_sph : ‖w‖ = η := by
          have h1 : pt w ∈ N.inner.edge.trace := hwq.symm ▸ (by rw [hM'map]; exact hm)
          exact norm_eq_of_mem_semiCap_edge hη h1
        linarith [mem_ball_zero_iff.1 hwB]
      by_contra hle; push_neg at hle
      have hne_S2 : {t : ℝ | t ∈ unitInterval ∧ (C₂ h).run t ∈ N.inner.edge.trace}.Nonempty := by
        by_contra hem
        have ht2 : t₂ = 1 := by
          show sInf (insert 1 {t : ℝ | t ∈ unitInterval ∧ (C₂ h).run t ∈ N.inner.edge.trace}) = 1
          rw [Set.not_nonempty_iff_eq_empty.1 hem]; simp
        linarith [hhit_E'.2.2]
      have hm2 : (C₂ h).run t₂ ∈ N.inner.edge.trace := by
        have : t₂ = sInf {t : ℝ | t ∈ unitInterval ∧ (C₂ h).run t ∈ N.inner.edge.trace} := by
          show sInf (insert 1 {t : ℝ | t ∈ unitInterval ∧ (C₂ h).run t ∈ N.inner.edge.trace}) = _
          have hx := hne_S2.choose_spec
          rw [csInf_insert ⟨0, fun _ h => h.1.1⟩ hne_S2]
          exact inf_eq_right.2 ((csInf_le ⟨0, fun _ h => h.1.1⟩ hx).trans hx.1.2)
        rw [this]
        exact ((ContinuousOn.preimage_isClosed_of_isClosed (N1_2.continuousOn_run _) isClosed_Icc hcl_E).csInf_mem hne_S2 ⟨0, fun _ h => h.1.1⟩).2
      exact hdisj_t1 t₂ ⟨(N15_3G1Cut.firstTime_mem _ _).1, hle⟩ hm2
    refine ⟨?_, ?_, fun q hq0 hq1 => ?_⟩
    · rw [Curve.through, N31_6.finish_part]
      intro h0; exact h0_not_E' (h0 ▸ hhit_E'.1)
    · rw [Curve.through, Curve.through,
        N31_6.finish_part,
        N31_6.finish_part]
      intro heq
      exact ht1_lt_t2.ne (hC2s (N15_3G1Cut.firstTime_mem _ _) (N15_3G1Cut.firstTime_mem _ _) heq)
    · have hmem : ((C₂ h).through (q_γ.chart '' N'.inner.edge.trace)).run q ∈ ((C₂ h).through (q_γ.chart '' N'.inner.edge.trace)).trace :=
        ⟨(q : ℝ), ⟨hq0, hq1⟩, rfl⟩
      rw [Curve.through, N15_1.trace_part _ le_rfl (N15_3G1Cut.firstTime_mem _ _).1 (N15_3G1Cut.firstTime_mem _ _).2] at hmem
      obtain ⟨t, ht, hteq⟩ := hmem
      rw [Curve.through, N15_1.trace_part _ le_rfl (N15_3G1Cut.firstTime_mem _ _).1 (N15_3G1Cut.firstTime_mem _ _).2]
      exact ⟨t, ⟨ht.1, ht.2.trans ht1_lt_t2.le⟩, hteq⟩
  -- 5. Transfer `GoodR` from `w_1.field k` to `w_A.field k` via `hEq_1 : Equivalent`!
  have hGoodR_A : ∀ᵐ h ∂w_A.field k, (N37_3.idLaunch w_A).localField N k h ∈ GoodR := by
    have hmap_eq1 : ((N37_3.idLaunch w_1).experiment N k).map Prod.snd =
        (w_1.field k).map (fun h => (N37_3.idLaunch w_1).localField N k h) := by
      rw [N14_1.identity_launch_field_marginal hN hk.1 hw1_rdy]
      congr 1; funext h; exact (N37_3.localField_id hN k w_1 h).symm
    have hmap_eqA : ((N37_3.idLaunch w_A).experiment N k).map Prod.snd =
        (w_A.field k).map (fun h => (N37_3.idLaunch w_A).localField N k h) := by
      rw [N14_1.identity_launch_field_marginal hN hk.1 hwA]
      congr 1; funext h; exact (N37_3.localField_id hN k w_A h).symm
    have hac : (w_A.field k).map (fun h => (N37_3.idLaunch w_A).localField N k h) ≪
        (w_1.field k).map (fun h => (N37_3.idLaunch w_1).localField N k h) := by
      rw [← hmap_eqA, ← hmap_eq1]; exact hEq_1.2.map measurable_snd
    have h0 : ((w_1.field k).map (fun h => (N37_3.idLaunch w_1).localField N k h)) GoodRᶜ = 0 := by
      have hloc_m : Measurable (fun h : HField => (N37_3.idLaunch w_1).localField N k h) := by
        rw [show (fun h : HField => (N37_3.idLaunch w_1).localField N k h) = restrictField N.middle.inside from
          funext fun h => N37_3.localField_id hN k w_1 h]
        exact N37_3.measurable_restrictField (N4_1.inside_le_hWin hN.2.1)
      rw [Measure.map_apply hloc_m hGoodR_m.compl]; exact ae_iff.1 hGoodR_loc
    have h0A := hac h0
    have hloc_mA : Measurable (fun h : HField => (N37_3.idLaunch w_A).localField N k h) :=
      by
        rw [show (fun h : HField => (N37_3.idLaunch w_A).localField N k h) = restrictField N.middle.inside from
          funext fun h => N37_3.localField_id hN k w_A h]
        exact N37_3.measurable_restrictField (N4_1.inside_le_hWin hN.2.1)
    rw [Measure.map_apply hloc_mA hGoodR_m.compl] at h0A
    exact ae_iff.2 h0A
  have hcsW : ∀ w : Word, w.ready → ∀ᵐ z ∂paired k w, z.1.start = pt 0 ∧ z.1.trace ⊆ closure half := fun w hw => by
    exact N37_3.ae_paired_geom hk.1 hw.1
  have hG1_A' : ∀ᵐ z ∂paired k w_A, G_1 ((N37_3.idLaunch w_A).localField N k z.2) = z.1.through N.inner.edge.trace := by
    have h0 : ∀ᵐ x ∂paired k w_A, G_1 ((N37_3.idLaunch w_A).localField N k x.2) =
        (N37_3.idLaunch w_A).segment N x.1 := hG1_A.1
    filter_upwards [h0, hcsW w_A hwA] with z hz hz2
    rw [hz]; exact N37_3.segment_id hN w_A hz2.1 hz2.2
  have hG2_B' : ∀ᵐ z ∂paired k w_B, G_2 ((N37_3.idLaunch w_B).localField N k z.2) = z.1.through N.inner.edge.trace := by
    have h0 : ∀ᵐ x ∂paired k w_B, G_2 ((N37_3.idLaunch w_B).localField N k x.2) =
        (N37_3.idLaunch w_B).segment N x.1 := hG2_B.1
    filter_upwards [h0, hcsW w_B hwB] with z hz hz2
    rw [hz]; exact N37_3.segment_id hN w_B hz2.1 hz2.2
  -- 6. Deterministic unpacking of `GoodR` via `exists_intermediate_chart_launch` + `prefix_of_trace_sub`!
  refine ⟨G_1, G_2, G₀, GoodR, hG1_m, hG2_m, hGoodR_m, fun η' hη' => ⟨hG₀_m η' hη', hG₀_ag η' hη'⟩,
    hG1_A', hG2_B', hGoodR_A, fun h U C_B M' v_U hR_in hUs hUh hUopp hU_tr hCBs hCB0 hCB_tr hM's hM'0 hM'tr hM'fin hvU hvU_sd hvU_opp hG0_U => ?_⟩
  obtain ⟨η₀_g, hη₀_g, hGood_all⟩ := hR_in
  have hwref_vU : w_ref = Word.adjacent (v_U.cum .left 0) (v_U.cum .right 0) := by
    cases sd <;> simp only [Side.opp] at hvU_opp <;> simp [w_ref, hvU_sd, hvU_opp]
  obtain ⟨η₀_U, hη₀_U, hlaunch_U⟩ := exists_intermediate_chart_launch (sd := sd) hk.1 hη hUs hUh hUopp hvU hwref_vU
  obtain ⟨η_p, hη_p, havoid_fin⟩ := (hlaunch_U (η₀_U / 2) (half_pos hη₀_U) (half_lt_self hη₀_U)).2.2.2.2.2.2 M'.finish hM'fin
  obtain ⟨η', hη'_pos, hη'_lt⟩ := exists_rat_btwn (lt_min (lt_min (show (0 : ℝ) < (η₀_g : ℝ) by exact_mod_cast hη₀_g) hη₀_U) hη_p)
  have hη'_q : (0 : ℚ) < η' := by exact_mod_cast hη'_pos
  have hη'_g : η' < η₀_g := by exact_mod_cast lt_of_lt_of_le (lt_of_lt_of_le hη'_lt (min_le_left _ _)) (min_le_left _ _)
  have hη'_U : (η' : ℝ) < η₀_U := lt_of_lt_of_le (lt_of_lt_of_le hη'_lt (min_le_left _ _)) (min_le_right _ _)
  have hη'_p : (η' : ℝ) < min η₀_U η_p := lt_min hη'_U (lt_of_lt_of_le hη'_lt (min_le_right _ _))
  obtain ⟨hfn0, hfnY, hsub_q⟩ := hGood_all η' hη'_q hη'_g
  set N' := N6_3Nest.semiNest (η' : ℝ)
  set U' := radialExtend (U.through N.inner.edge.trace)
  set q_U := incident U sd.sign
  set q_γ := incident U' sd.sign
  set Ψ : SphereMap := InverseOn q_U.chart (closure half) ∘ q_γ.chart
  set L : Launch := ⟨v_U, Ψ, fun z => q_γ.arg z - q_U.arg (localCoord Ψ z)⟩
  obtain ⟨hball_im, hLv, hLm, hfld_eq, hseg_eq1, -, -⟩ := hlaunch_U (η' : ℝ) hη'_pos hη'_U
  obtain ⟨hU's, hU'h, hU'opp, -, -, -, -, -⟩ := radialExtend_geom hη hUs hUh hUopp
  have hspγ := N9_8.incident_spec (N6_6Pocket.exists_ispec hU's hU'h.1 hU'h.2.1 hU'h.2.2
    (fun hm' => Set.disjoint_left.1 hU'opp hm' (by show 0 < sd.sign * sd.sign; rw [N4_5G.sign_sq]; norm_num)))
  have hwc_γ : ∀ z : N42_1ChartRead.K, wallChart sd U' z = q_γ.chart z := fun z => by
    have := N3_2.wallChart_spec hspγ z.2; rwa [N3_2.fill_at _ z.2] at this
  have hX_eq : X_code η' hη'_q ((N37_3.idLaunch w_A).localField N k h) =
      (M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart := by
    dsimp only [X_code]
    rw [← hU_tr]
    have hloc_same : (N37_3.idLaunch w_A).localField N k h = (N37_3.idLaunch (Word.adjacent 0 0)).localField N k h := rfl
    rw [hloc_same, ← hshiftMid_eq (-sd.sign * (2 * lp k)) h (Word.adjacent 0 0),
      hRmid_eq η' hη'_q U' (shift h (-sd.sign * (2 * lp k))) hU's hU'h hU'opp hball_im,
      ← hfld_eq (shift h (-sd.sign * (2 * lp k))), hG0_U η' hη'_q hLv hLm]
    have hseg_tr : (L.segment N' M').trace ⊆ closure half := by
      have h1 := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid hη'_pos) hLv hM'0 hM'tr
      have hK_cl : IsCompact (closure (onSphere N'.outer.inside)) := isClosed_closure.isCompact
      have hK_im : IsCompact (Ψ '' closure (onSphere N'.outer.inside)) := hK_cl.image_of_continuousOn hLv.2.2.1
      unfold Launch.segment
      rw [N4_1.trace_map_compact hK_im (h1.trans (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid hη'_pos))))
        (N14_1.continuousOn_inverseOn hK_cl hLv.2.2.1 hLv.2.2.2.1)]
      rintro _ ⟨y, hy, rfl⟩
      exact closure_mono (N6_4.onSphere_sub_half (N6_3Nest.semiNest_valid hη'_pos).2.2.1)
        (N14_1.inverseOn_spec ((h1.trans (image_mono (N4_1.closure_inner_subset (N6_3Nest.semiNest_valid hη'_pos)))) hy)).1
    rw [N42_1RecordOperations.mapCurve_eq hspγ.1.2.2.2.2.1.1.1.2 hwc_γ hseg_tr, hseg_eq1 M' hM'0 hM'tr]
  have hY_eq : Y_code ((N37_3.idLaunch w_A).localField N k h) = C_B.through N.inner.edge.trace := by
    dsimp only [Y_code]
    have hloc_same : (N37_3.idLaunch w_A).localField N k h = (N37_3.idLaunch w_B).localField N k h := rfl
    rw [hloc_same, ← hshiftMid_eq (-sd.sign * (2 * lp k)) h w_B, ← hCB_tr]
  rw [hX_eq] at hfn0 hfnY hsub_q
  rw [hY_eq] at hfnY hsub_q
  -- `t₀ := M'.firstTime (Ψ '' N'.inner.edge.trace)` lies in `Ioo 0 1`, and `X = (M'.part 0 t₀).map q_U.chart` is simple!
  set t₀ := M'.firstTime (Ψ '' N'.inner.edge.trace)
  have ht0_lt1 : t₀ < 1 := by
    by_contra hge; push_neg at hge
    have ht1 : t₀ = 1 := le_antisymm (N15_3G1Cut.firstTime_mem _ _).2 hge
    have htr := N4_1.segment_trace_subset (N6_3Nest.semiNest_valid hη'_pos) hLv hM'0 hM'tr
    rw [Curve.through, show M'.firstTime (L.embed '' N'.inner.edge.trace) = 1 from ht1, N1_1.part_zero_one] at htr
    exact havoid_fin (η' : ℝ) hη'_pos hη'_p (htr ⟨1, unitInterval.one_mem, curve_finish_eq_run_one M'⟩)
  have ht0_pos : 0 < t₀ := (N15_3G1Cut.firstTime_mem _ _).1.lt_of_ne fun h0 => by
    obtain ⟨-, hqU, hqU_s, -, -, hqU0, -, -, -⟩ := incident_side_of_free hUs hUh hUopp
    have hfin0 : ((M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart).finish = pt 0 := by
      have hpart0 : M'.part 0 t₀ = Curve.const (pt 0) := by
        rw [show t₀ = 0 from h0.symm, part_self_eq_const]
        exact congrArg Curve.const hM'0
      rw [show M'.through (Ψ '' N'.inner.edge.trace) = M'.part 0 t₀ from rfl, hpart0, map_const_eq]
      rw [curve_finish_const]; exact hqU0
    exact hfn0 hfin0
  obtain ⟨-, hqU, hqU_s, -, -, hqU0, -, -, -⟩ := incident_side_of_free hUs hUh hUopp
  have hpart_s : (M'.part 0 t₀).Simple := N4_5B.simple_part hM's le_rfl ht0_pos (N15_3G1Cut.firstTime_mem _ _).2
  have hpart_tr : (M'.part 0 t₀).trace ⊆ closure half :=
    (N30_1Subparts.trace_part_subset le_rfl ht0_pos.le (N15_3G1Cut.firstTime_mem _ _).2).trans hM'tr
  obtain ⟨hXs, hX0, -⟩ := N6_4.map_simple_ends isClosed_closure.isCompact hpart_tr hqU.2.2.2.2.1.1.1.2 hqU.2.2.2.2.1.2 hpart_s
  have hX0' : ((M'.part 0 t₀).map q_U.chart).start = pt 0 := by
    rw [hX0, N31_6.start_part M' 0 t₀, show M'.run 0 = pt 0 from hM'0]; exact hqU0
  -- `Y = C_B.part 0 t_Y` is simple (`0 < t_Y ≤ 1`), so `prefix_of_trace_sub` gives `s_rel ∈ Ioo 0 1` with `X = Y.part 0 s_rel = C_B.part 0 s₀`!
  set t_Y := C_B.firstTime N.inner.edge.trace
  have htY_pos : 0 < t_Y := (N15_3G1Cut.firstTime_mem _ _).1.lt_of_ne fun h0 => by
    have h0_tr : (C_B.through N.inner.edge.trace).trace = {pt 0} := by
      rw [Curve.through, ← h0, part_self_eq_const, ← curve_start_eq_run_zero, hCB0]; exact curve_trace_const _
    have hmem : ((M'.through (Ψ '' N'.inner.edge.trace)).map q_U.chart).finish ∈ (C_B.through N.inner.edge.trace).trace := by
      simpa [curve_finish_eq_run_one, Rat.cast_one] using hsub_q 1 (by norm_num) (by norm_num)
    rw [h0_tr, mem_singleton_iff] at hmem; exact hfn0 hmem
  have hYs : (C_B.through N.inner.edge.trace).Simple :=
    N4_5B.simple_part hCBs le_rfl htY_pos (N15_3G1Cut.firstTime_mem _ _).2
  have hY0 : (C_B.through N.inner.edge.trace).start = pt 0 := by
    rw [Curve.through, N31_6.start_part C_B 0]; exact hCB0
  obtain ⟨s_rel, hs_rel, heq_rel⟩ := prefix_of_trace_sub hXs hYs hX0' hY0 hfn0 hfnY hsub_q
  -- Re-express `(C_B.part 0 t_Y).part 0 s_rel = C_B.part 0 s₀` with `s₀ ∈ Ioo 0 1`!
  have htr_sub : ((C_B.part 0 t_Y).part 0 s_rel).trace ⊆ C_B.trace :=
    (N30_1Subparts.trace_part_subset le_rfl hs_rel.1.le hs_rel.2.le).trans
      (N30_1Subparts.trace_part_subset le_rfl htY_pos.le (N15_3G1Cut.firstTime_mem _ _).2)
  have hYfn_ne : ((C_B.part 0 t_Y).part 0 s_rel).finish ≠ C_B.finish := by
    rw [N31_6.finish_part]
    intro h1
    have hmem_tY : (C_B.part 0 t_Y).run s_rel ∈ (C_B.part 0 t_Y).trace := ⟨s_rel, Ioo_subset_Icc_self hs_rel, rfl⟩
    rw [N15_1.trace_part C_B le_rfl htY_pos.le (N15_3G1Cut.firstTime_mem _ _).2] at hmem_tY
    obtain ⟨u, hu, hueq⟩ := hmem_tY
    have hu1 : u = 1 := hCBs ⟨hu.1, hu.2.trans (N15_3G1Cut.firstTime_mem _ _).2⟩ unitInterval.one_mem (hueq.trans h1)
    have htY1 : t_Y = 1 := le_antisymm (N15_3G1Cut.firstTime_mem _ _).2 (hu1 ▸ hu.2)
    rw [htY1, N1_1.part_zero_one] at h1
    exact hs_rel.2.ne (hCBs (Ioo_subset_Icc_self hs_rel) unitInterval.one_mem h1)
  obtain ⟨s₀, hs₀, heq_s₀⟩ := prefix_of_trace_sub (N4_5B.simple_part hYs le_rfl hs_rel.1 hs_rel.2.le) hCBs
    (by rw [N31_6.start_part _ 0 s_rel]; exact hY0) hCB0 (by rw [← heq_rel]; exact hfn0) hYfn_ne
    (fun q hq0 hq1 => htr_sub ⟨(q : ℝ), ⟨hq0, hq1⟩, rfl⟩)
  exact ⟨t₀, ⟨ht0_pos, ht0_lt1⟩, s₀, hs₀, heq_rel.trans heq_s₀⟩

end IGBlueprint.Lib.N7_4
