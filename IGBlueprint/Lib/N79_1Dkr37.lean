import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1CrossSets
import IGBlueprint.Lib.N79_1DkfCrs
import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr02
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N79_1Dkr16
import IGBlueprint.Lib.N79_1Dkr33
import IGBlueprint.Lib.N79_1Dkr34
import IGBlueprint.Lib.N79_1Dkr35

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 36974 to 37328. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from CutRefLine.lean -/
section
set_option autoImplicit false

/-! CutRef, the line half of `RefRest`: the line of the reference in the grown cut is a first part of what is left of the
line of the old cut after the grown cut. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.CutRoute IGBlueprint.CutRefDriver IGBlueprint.RefRoot IGBlueprint.Root79Transport
open IGBlueprint.Lib.RadGen

namespace IGBlueprint.CutRefLine

/-- the times at which the tip is inside the disk are dense -/
theorem dense_inside {W : Angle} (hW : Continuous W) (hgen : ∀ u : ℝ≥0, diskGenerated W u) {t : ℝ≥0} (ht0 : 0 < t) :
    Icc 0 t ⊆ closure {u | u ∈ Icc 0 t ∧ ‖radialTip W u‖ < 1} := by
  intro u hu
  by_contra hc
  rw [Metric.mem_closure_iff] at hc
  push Not at hc
  obtain ⟨ε, hε, hfar⟩ := hc
  obtain ⟨a, b, hab, hbt, hnear⟩ : ∃ a b : ℝ≥0, a < b ∧ b ≤ t ∧ ∀ v ∈ Ioc a b, dist u v < ε := by
    have hdist : ∀ v : ℝ≥0, dist u v = |(u : ℝ) - v| := fun v => rfl
    have hε2 : ((ε / 2).toNNReal : ℝ) = ε / 2 := Real.coe_toNNReal _ (by linarith)
    have hpos : 0 < (ε / 2).toNNReal := Real.toNNReal_pos.2 (by linarith)
    rcases hu.2.lt_or_eq with h | h
    · refine ⟨u, min t (u + (ε / 2).toNNReal), lt_min h (lt_add_of_pos_right _ hpos), min_le_left _ _,
        fun v hv => ?_⟩
      have h1 : (u : ℝ) < v := by exact_mod_cast hv.1
      have h2 : (v : ℝ) ≤ u + ε / 2 := by
        have := hv.2.trans (min_le_right _ _)
        rw [← hε2]; exact_mod_cast this
      rw [hdist, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · refine ⟨t - (ε / 2).toNNReal, t, tsub_lt_self ht0 hpos, le_rfl, fun v hv => ?_⟩
      have h1 : (t : ℝ) - ε / 2 < v := by
        have h3 : t < v + (ε / 2).toNNReal := lt_add_of_tsub_lt_right hv.1
        have h4 : (t : ℝ) < v + ε / 2 := by rw [← hε2]; exact_mod_cast h3
        linarith
      have h2 : (v : ℝ) ≤ t := by exact_mod_cast hv.2
      rw [hdist, h, abs_of_nonneg (by linarith)]
      linarith
  refine tip_leaves_circle hab hW (hgen a) (hgen b) fun v hv => ?_
  have hvt : v ∈ Icc 0 t := ⟨bot_le, hv.2.trans hbt⟩
  by_contra hlt
  exact absurd (hfar v ⟨hvt, not_le.1 hlt⟩) (not_le.2 (hnear v hv))

/-- A radial path read in the strip is the ray. -/
theorem tip_point (I : AnnularCut) (hI : I.marked) {e : PlaneRay} (he : e.generated)
    (hse : I.stub = e.prefixTo I.time)
    (r : Radial) (hW : Continuous r.W) (hin : (e.inward I.time).W = r.W) (t : ℝ≥0) (ht0 : 0 < t) (Pt : ℝ≥0 → ℂ)
    (hPc : ContinuousOn Pt (Icc 0 t))
    (hPu : ∀ u ≤ t, (Pt u).re ∈ Ico 0 I.modulus ∧ (0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧
      refArg I (Pt u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re))
    (hPint : ∀ u ≤ t, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re) :
    EqOn (fun u => I.logPoint (Pt u)) (fun u : ℝ≥0 => pt (e.η (I.time + u))) (Icc 0 t) := by
  have hTI : IGBlueprint.QLines.TipRead I := hI.2.2.2.2.2.2.2.1
  obtain ⟨hf, hsf, -⟩ : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec hTI
  set f := refRay I with hfr
  have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
  have htr : f.trace I.time = e.trace I.time := by
    rw [← N26_1.prefixTo_finiteTrace_eq (hf I.time), ← N26_1.prefixTo_finiteTrace_eq (he I.time), ← hsf, ← hse]
  have hinv : f.inv I.time = e.inv I.time := by unfold PlaneRay.inv; rw [htr]
  have hstep : ∀ u : ℝ≥0, e.step I.time u := fun u =>
    ((he (I.time + u)).2.2.2 I.time (le_add_of_nonneg_right u.2)).2.2.2 u le_rfl
  have hgen : ∀ u : ℝ≥0, diskGenerated r.W u := fun u => hin ▸ (hstep u).1
  have key : ∀ u ∈ Icc 0 t, 0 < (Pt u).re → I.logPoint (Pt u) = pt (e.η (I.time + u)) := by
    intro u hu hpos
    obtain ⟨h1, h2, -⟩ := (hPu u hu.2).2 hpos
    have hdom := logPoint_domainJ I hI hf hsf _ h1
    have hrd : reciprocalDisk (f.trace I.time) I.time (f.inv I.time) :=
      ((hf I.time).2.2.2 I.time le_rfl).2.1.1
    have hx : ∃ q ∈ disc, f.inv I.time q = I.logPoint (Pt u) := hrd.1.1.2.2.1.surjOn hdom
    have hj : f.j I.time (I.logPoint (Pt u)) ∈ disc ∧ f.inv I.time (f.j I.time (I.logPoint (Pt u))) =
        I.logPoint (Pt u) := Classical.epsilon_spec hx
    obtain ⟨z, -, hz⟩ := hj.1
    have hv : value (f.j I.time (I.logPoint (Pt u))) = radialTip r.W u := by
      rw [← h2]; rfl
    rw [← hz] at hv
    have hz' : z = radialTip r.W u := hv
    have h3 := (hstep u).2.1
    have h4 : (e.inward I.time).tip u = radialTip r.W u := by
      change radialTip (e.inward I.time).W u = _
      rw [hin]
    rw [h4, ← hinv, ← hz', hz, hj.2] at h3
    exact h3
  have hdense : Icc 0 t ⊆ closure {u | u ∈ Icc 0 t ∧ 0 < (Pt u).re} := by
    intro u hu
    have h := CutRefLine.dense_inside hW hgen ht0 hu
    refine closure_mono ?_ h
    intro v hv
    exact ⟨hv.1, hPint v hv.1.2 hv.2⟩
  have hη := (IGBlueprint.Lib.N20_0.continuous_of_generated he).2
  have hPm : MapsTo Pt (Icc 0 t) {w : ℂ | w.re ∈ Icc 0 I.modulus} := fun u hu =>
    Ico_subset_Icc_self (hPu u hu.2).1
  exact EqOn.of_subset_closure (fun u hu => key u hu.1 hu.2) ((logPoint_contJ I hI).comp hPc hPm)
    (OnePoint.continuous_coe.comp (hη.comp (continuous_const.add NNReal.continuous_coe))).continuousOn
    (fun u hu => hu.1) hdense

/-- the driver of the glued ray, seen from `I.time`, is the radial driver -/
theorem glued_form (I : AnnularCut) (r : Radial) (u : ℝ≥0) :
    glued I r (I.time + u) = (refRay I).U I.time - (r.W u - r.W 0) := by
  have hat : glued I r I.time = (refRay I).U I.time := if_pos le_rfl
  by_cases h : I.time + (u : ℝ) ≤ I.time
  · have hu0 : u = 0 := by
      have : (u : ℝ) ≤ 0 := by linarith
      exact le_antisymm (by exact_mod_cast this) bot_le
    subst hu0
    simp [hat]
  · change (if I.time + (u : ℝ) ≤ I.time then (refRay I).U (I.time + u) else
      (refRay I).U I.time - (r.W (I.time + (u : ℝ) - I.time).toNNReal - r.W 0)) = _
    rw [if_neg h, add_sub_cancel_left, Real.toNNReal_coe]

theorem inward_glued (I : AnnularCut) (r : Radial) (hr0 : r.W 0 = (refRay I).w I.time) :
    ((gluedRayJ I r).inward I.time).W = r.W := by
  have hat : glued I r I.time = (refRay I).U I.time := if_pos le_rfl
  funext u
  have hw : (gluedRayJ I r).w I.time = r.W 0 := by
    rw [hr0]
    change -fracTurn (glued I r I.time) = -fracTurn ((refRay I).U I.time)
    rw [hat]
  change (gluedRayJ I r).w I.time - (glued I r (I.time + u) - glued I r I.time) = r.W u
  rw [hw, glued_form I r u, hat]
  ring

/-- a first part of a function, in its own clock, is a first part of its curve -/
theorem ofFun_part_exists {H : ℝ → Sph} (hH : ContinuousOn H (Icc 0 1)) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (Curve.ofFun fun s => H (y * s)).Prefix (Curve.ofFun H) := by
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hH
  have hs : Icc (0 : ℝ) y ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hy.2
  have e := IGBlueprint.Lib.N47_2Fin.part_of (d := Curve.ofFun H) (G := H) (σ := φ) hy.1 (hφ.toClk.cont.mono hs)
    (hφ.mono.mono hs) (fun t ht => hφ.run t (hs ht))
  rw [hφ.toClk.zero] at e
  refine ⟨φ y, hφ.toClk.maps hy, e.trans ?_⟩
  refine IGBlueprint.Lib.N27_1.CurveSplit.ofFun_congr_I fun s => ?_
  change H _ = H _
  congr 1; ring

lemma clock_mem (t : ℝ≥0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s.toNNReal * t ∈ Icc 0 t :=
  ⟨bot_le, mul_le_of_le_one_left bot_le (Real.toNNReal_le_one.2 hs.2)⟩

/-- the image of a line of the strip, as a curve of its clock -/
theorem phys_ofFunJ (I : AnnularCut) (hI : I.marked) {P : ℝ → ℂ} (hP : ContinuousOn P (Icc 0 1))
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, (P s).re ∈ Icc 0 I.modulus) :
    phys I (Curve.ofFun fun s => pt (P s)) = Curve.ofFun fun s => I.logPoint (P s) := by
  have hFc : ContinuousOn (fun s => pt (P s)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn hP
  have h1 : ContinuousOn (I.logPoint ∘ value) (pt '' {w : ℂ | w.re ∈ Icc 0 I.modulus}) :=
    (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2
      ((logPoint_contJ I hI).congr fun w _ => rfl)
  have hΦ : ContinuousOn (I.logPoint ∘ value) ((fun s => pt (P s)) '' Icc 0 1) := by
    refine h1.mono ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, hm s hs, rfl⟩
  unfold phys
  rw [N47_2Fin.map_ofFun hFc hΦ]
  rfl

/-- **The line half.** The line `B` of the grown cut is a first part of the line `C` of `I` after the time `σ` at which
`C` makes the grown cut. -/
theorem line_prefix (I J : AnnularCut) (hI : I.marked) (hJ : J.marked) (r : Radial) (hW : Continuous r.W)
    (hr0 : r.W 0 = (refRay I).w I.time) (hgen : (gluedRayJ I r).generated)
    (hst : I.stub = (gluedRayJ I r).prefixTo I.time) (t : ℝ≥0) (A : Curve) (hA : RadialArc I r t A)
    (hout : J.outer = I.outer) (hstub : J.stub = I.stub.join (A.map (I.logPoint ∘ value))) (hgrown : I.grownAlong A J)
    (m : ℤ) (hword : (refRay J).w J.time = r.W t + turn m)
    (s x xB c δ : ℝ) (hs : J.modulus = s) (hx : x ∈ Ioo 0 I.modulus) (hxB : xB < s) (hxBδ : xB ≤ s - δ) (hδ : 0 < δ)
    (hdepth : ∀ (J : AnnularCut) (A : Curve) (Φ : ℂ → ℂ), J.marked → J.outer = I.outer → J.modulus = s →
      Reads I A J Φ → ∀ y ∈ I.openStrip,
        (∀ w ∈ J.openStrip, s - δ / 2 < w.re → I.logPoint y ≠ J.logPoint w) → y.re ≤ I.modulus - c)
    (hxc : I.modulus - c < x) (C B : Curve) (hC : RefLine I x r C)
    (hB : RefLine J xB (shiftRadial m (r.rest t)) B) (σ : ℝ) (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (hJσ : J.stub = I.stub.join (phys I (C.part 0 σ))) :
    (phys J B).Prefix (phys I (C.part σ 1)) := by
  set e := gluedRayJ I r with he
  obtain ⟨-, -, -, -, hlevC, -, -, tC, htC, Q, hQc, hQinj, hQr, hQi, hcov, hCe⟩ := hC
  obtain ⟨-, -, -, -, -, -, -, tB, htB, P, hPc, -, hPr, hPi, -, hBe⟩ := hB
  have htC' : (0 : ℝ) < tC := by exact_mod_cast htC
  have htB' : (0 : ℝ) < tB := by exact_mod_cast htB
  have hQu : ∀ u ≤ tC, (Q u).re ∈ Ico 0 I.modulus ∧ (0 < (Q u).re → Q u ∈ I.openStrip ∧
      stubMap I (Q u) = radialTip r.W u ∧ refArg I (Q u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re) :=
    fun u hu => ⟨⟨(hQr u hu).1.1, lt_of_le_of_lt (hQr u hu).1.2 hx.2⟩, (hQr u hu).2⟩
  have hJs0 : xB < J.modulus := hs.symm ▸ hxB
  have hPu : ∀ u ≤ tB, (P u).re ∈ Ico 0 J.modulus ∧ (0 < (P u).re → P u ∈ J.openStrip ∧
      stubMap J (P u) = radialTip (shiftRadial m (r.rest t)).W u ∧
      refArg J (P u) = (IGBlueprint.Lib.N23_1.radialCoverTip (shiftRadial m (r.rest t)).W u).re) :=
    fun u hu => ⟨⟨(hPr u hu).1.1, lt_of_le_of_lt (hPr u hu).1.2 hJs0⟩, (hPr u hu).2⟩
  -- the time of `J`
  obtain ⟨htime, -⟩ := word_driver I J hI hJ r hW hr0 hgen hst t A hA hstub
  -- the ray of `J`
  have hin : (e.inward I.time).W = r.W := inward_glued I r hr0
  have hTI : IGBlueprint.QLines.TipRead I := hI.2.2.2.2.2.2.2.1
  have hTJ : IGBlueprint.QLines.TipRead J := hJ.2.2.2.2.2.2.2.1
  obtain ⟨hgI, hsI, -⟩ : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec hTI
  obtain ⟨hgJ, hsJ, -⟩ : (refRay J).generated ∧ J.stub = (refRay J).prefixTo J.time ∧ ReadsTip J (refRay J) :=
    Classical.epsilon_spec hTJ
  have hJe : J.stub = e.prefixTo J.time := by
    rw [htime, hstub]
    exact stub_join_arc I hI hgen hgI hst hsI rfl r hW hin t A hA
  have hwJ : e.w J.time = r.W t + turn m := by
    obtain ⟨-, hcis⟩ := drivers_of_prefix hgJ hgen (hsJ.symm.trans hJe)
    rw [← hword]
    change -(cis (e.U J.time)).arg = -(cis ((refRay J).U J.time)).arg
    rw [hcis]
  have hinJ : (e.inward J.time).W = (shiftRadial m (r.rest t)).W := by
    funext u
    change e.w J.time - (glued I r (J.time + u) - glued I r J.time) = r.W (t + u) + turn m
    have h1 : J.time + (u : ℝ) = I.time + ((t + u : ℝ≥0) : ℝ) := by rw [htime, NNReal.coe_add, add_assoc]
    rw [hwJ, h1, htime, glued_form I r (t + u), glued_form I r t]
    ring
  have hWB : Continuous (shiftRadial m (r.rest t)).W := by
    change Continuous fun u => r.W (t + u) + turn m
    exact (hW.comp (continuous_const.add continuous_id)).add continuous_const
  -- both lines are the ray
  have hQη := tip_point I hI hgen hst r hW hin tC htC Q hQc hQu hQi
  have hPη := tip_point J hJ hgen hJe _ hWB hinJ tB htB P hPc hPu hPi
  -- the part of `C` up to `σ`
  have hFc : ContinuousOn (fun s : ℝ => pt (Q (s.toNNReal * tC))) (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn
      (hQc.comp (continuous_real_toNNReal.mul continuous_const).continuousOn fun s hs => clock_mem tC hs)
  have hFi : InjOn (fun s : ℝ => pt (Q (s.toNNReal * tC))) (Icc 0 1) := by
    intro a ha b hb h
    have h1 := hQinj (clock_mem tC ha) (clock_mem tC hb) (OnePoint.coe_injective h)
    have h2 := mul_right_cancel₀ htC.ne' h1
    have h3 := congrArg (fun q : ℝ≥0 => (q : ℝ)) h2
    simpa [Real.coe_toNNReal _ ha.1, Real.coe_toNNReal _ hb.1] using h3
  obtain ⟨φ, hφ⟩ := N27_5.run_param hFc hFi
  have hCF : C = Curve.ofFun (fun s : ℝ => pt (Q (s.toNNReal * tC))) := hCe
  let σ' : unitInterval := ⟨σ, hσ.1.le, hσ.2.le⟩
  have h0σ : (0 : unitInterval) < σ' := hσ.1
  have hσ1 : σ' < (1 : unitInterval) := hσ.2
  have hφ0 : φ 0 = 0 := φ.map_bot
  have hφ1 : φ 1 = 1 := φ.map_top
  set v : ℝ := (φ σ' : ℝ) with hv
  have hv0 : 0 < v := by
    have := φ.strictMono h0σ
    rw [hφ0] at this
    exact this
  have hv1 : v < 1 := by
    have := φ.strictMono hσ1
    rw [hφ1] at this
    exact this
  set τ' : ℝ≥0 := v.toNNReal * tC with hτ'
  have hτ'0 : 0 < τ' := mul_pos (Real.toNNReal_pos.2 hv0) htC
  have hτ'C : τ' < tC := by
    have h1 : v.toNNReal < 1 := by rw [Real.toNNReal_lt_one]; exact hv1
    calc τ' < 1 * tC := mul_lt_mul_of_pos_right h1 htC
      _ = tC := one_mul _
  have hτ'r : (τ' : ℝ) = v * tC := by rw [hτ', NNReal.coe_mul, Real.coe_toNNReal _ hv0.le]
  have hpart0 : C.part 0 σ = Curve.ofFun (fun s : ℝ => pt (Q (s.toNNReal * τ'))) := by
    have h := N27_5.part_ofFun_param hFc hφ (r := 0) (s := σ') h0σ
    rw [hφ0] at h
    rw [hCF]
    refine h.trans (N5_2.ofFun_congr fun u hu => ?_)
    change pt (Q ((0 + (v - 0) * u).toNNReal * tC)) = pt (Q (u.toNNReal * τ'))
    rw [zero_add, sub_zero, Real.toNNReal_mul hv0.le, hτ']
    congr 2; ring
  have hArc : RadialArc I r τ' (C.part 0 σ) :=
    ⟨hτ'0, Q, hQc.mono (Icc_subset_Icc_right hτ'C.le), hQinj.mono (Icc_subset_Icc_right hτ'C.le),
      fun u hu => hQu u (hu.trans hτ'C.le), fun u hu => hQi u (hu.trans hτ'C.le), hcov,
      hpart0⟩
  have hτ : τ' = t := by
    have h1 : J.stub = e.prefixTo (I.time + τ') := by
      rw [hJσ]
      exact stub_join_arc I hI hgen hgI hst hsI rfl r hW hin τ' _ hArc
    obtain ⟨h2, -⟩ := drivers_of_prefix hgJ hgen (hsJ.symm.trans h1)
    rw [htime] at h2
    exact_mod_cast (add_left_cancel h2).symm
  -- the line of `J` ends before the line of `I`
  have hle : t + tB ≤ tC := by
    by_contra hcon
    rw [not_le] at hcon
    have htC2 : t ≤ tC := hτ ▸ hτ'C.le
    set u := tC - t with hu
    have htu : t + u = tC := add_tsub_cancel_of_le htC2
    have huB : u ≤ tB := by
      have : t + u ≤ t + tB := by rw [htu]; exact hcon.le
      exact le_of_add_le_add_left this
    have hB1 := hPη ⟨bot_le, huB⟩
    have hC1 := hQη ⟨bot_le, le_rfl⟩
    have heq : I.logPoint (Q tC) = J.logPoint (P u) := by
      dsimp only at hB1 hC1
      rw [hB1, hC1]
      have : J.time + (u : ℝ) = I.time + (tC : ℝ) := by
        rw [htime, add_assoc, ← NNReal.coe_add, htu]
      rw [this]
    have hre : (Q tC).re = x := by
      have hfin : C.finish = pt (Q tC) := by
        rw [hCF, ofFun_finish hFc]
        simp
      obtain ⟨z, hz, h⟩ := hlevC
      have h' : pt z = pt (Q tC) := h.trans hfin
      rw [← OnePoint.coe_injective h']
      exact hz
    have hy : Q tC ∈ I.openStrip := by
      show (Q tC).re ∈ Ioo 0 I.modulus
      rw [hre]; exact hx
    obtain ⟨Φ, hΦ⟩ := (grownAlong_iff I A J).1 hgrown
    have hbound := hdepth J A Φ hJ hout hs hΦ _ hy (by
      intro w hw hwre h
      have h' : J.logPoint (P u) = J.logPoint w := heq.symm.trans h
      have hPle : (P u).re ≤ s - δ := ((hPr u huB).1.2).trans hxBδ
      rcases ((hPr u huB).1.1).eq_or_lt with h0 | h0
      · have h1 := (IGBlueprint.QGrow.strip_facts J hJ).edge (P u) h0.symm
        rw [h'] at h1
        exact region_off_stub J hJ w hw h1
      · have hPs : P u ∈ J.openStrip := ((hPr u huB).2 h0).1
        obtain ⟨n, hn⟩ := CutRefDepth.inj_shift J hJ hPs hw h'
        have : w.re = (P u).re := by rw [hn]; simp
        linarith)
    rw [hre] at hbound
    linarith
  -- the two curves
  set D : ℝ → ℂ := fun z => Q (t + z.toNNReal * (tC - t)) with hD
  have htC3 : t < tC := hτ ▸ hτ'C
  have hDmem : ∀ z ∈ Icc (0 : ℝ) 1, t + z.toNNReal * (tC - t) ∈ Icc 0 tC := by
    intro z hz
    refine ⟨bot_le, ?_⟩
    calc t + z.toNNReal * (tC - t) ≤ t + (tC - t) := by
          gcongr; exact mul_le_of_le_one_left bot_le (Real.toNNReal_le_one.2 hz.2)
      _ = tC := add_tsub_cancel_of_le htC3.le
  have hDc : ContinuousOn D (Icc 0 1) :=
    hQc.comp (continuous_const.add (continuous_real_toNNReal.mul continuous_const)).continuousOn hDmem
  have hDm : ∀ z ∈ Icc (0 : ℝ) 1, (D z).re ∈ Icc 0 I.modulus := fun z hz =>
    Ico_subset_Icc_self (hQu _ (hDmem z hz).2).1
  have hpart1 : C.part σ 1 = Curve.ofFun (fun z => pt (D z)) := by
    have h := N27_5.part_ofFun_param hFc hφ (r := σ') (s := 1) hσ1
    rw [hφ1] at h
    rw [hCF]
    refine h.trans (N5_2.ofFun_congr fun u hu => ?_)
    change pt (Q ((v + (1 - v) * u).toNNReal * tC)) = pt (Q (t + u.toNNReal * (tC - t)))
    congr 2
    apply NNReal.coe_injective
    have h0 : 0 ≤ v + (1 - v) * u := add_nonneg hv0.le (mul_nonneg (by linarith) hu.1)
    have htr : (t : ℝ) = v * tC := by rw [← hτ]; exact hτ'r
    rw [NNReal.coe_mul, Real.coe_toNNReal _ h0, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hu.1,
      NNReal.coe_sub htC3.le, htr]
    ring
  set H : ℝ → Sph := fun z => I.logPoint (D z) with hH
  have hHc : ContinuousOn H (Icc 0 1) := (logPoint_contJ I hI).comp hDc hDm
  have hCσ : phys I (C.part σ 1) = Curve.ofFun H := by
    rw [hpart1]
    exact phys_ofFunJ I hI hDc hDm
  set y : ℝ := (tB : ℝ) / ((tC - t : ℝ≥0) : ℝ) with hy
  have hden : (0 : ℝ) < ((tC - t : ℝ≥0) : ℝ) := by exact_mod_cast tsub_pos_of_lt htC3
  have hy01 : y ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg htB'.le hden.le, (div_le_one hden).2 ?_⟩
    have h1 : tB ≤ tC - t := le_tsub_of_add_le_left hle
    exact_mod_cast h1
  have hBH : phys J B = Curve.ofFun (fun z => H (y * z)) := by
    have hPc' : ContinuousOn (fun z : ℝ => P (z.toNNReal * tB)) (Icc 0 1) :=
      hPc.comp (continuous_real_toNNReal.mul continuous_const).continuousOn fun z hz => clock_mem tB hz
    have hBe' : B = Curve.ofFun (fun z : ℝ => pt (P (z.toNNReal * tB))) := hBe
    rw [hBe', phys_ofFunJ J hJ hPc' fun z hz => Ico_subset_Icc_self (hPu _ (clock_mem tB hz).2).1]
    refine N5_2.ofFun_congr fun z hz => ?_
    have h1 := hPη (clock_mem tB hz)
    have h2 := hQη (hDmem (y * z) ⟨mul_nonneg hy01.1 hz.1, mul_le_one₀ hy01.2 hz.1 hz.2⟩)
    dsimp only at h1 h2
    change J.logPoint (P (z.toNNReal * tB)) = I.logPoint (Q (t + (y * z).toNNReal * (tC - t)))
    have h3 : (y * z).toNNReal * (tC - t) = z.toNNReal * tB := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg hy01.1 hz.1), Real.coe_toNNReal _ hz.1, hy]
      field_simp
    rw [h3] at h2 ⊢
    rw [h1, h2, htime, NNReal.coe_add, add_assoc]
  rw [hBH, hCσ]
  exact ofFun_part_exists hHc hy01

end IGBlueprint.CutRefLine

end

end
