import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N79_1Dkr33
import IGBlueprint.Lib.N79_1Dkr34
import IGBlueprint.Lib.N79_1Dkr37

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 38319 to 38605. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from CutRefStub.lean -/
section
set_option autoImplicit false

/-! CutRef, part `RefStub`: a late enough line of the reference passes through the grown cut. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.CutRoute IGBlueprint.CutRefDriver IGBlueprint.RefRoot IGBlueprint.Root79Transport

namespace IGBlueprint.CutRefStub

/-! ### the pieces (words of res-w16's `CutStopRoot.lean`) -/
def LineData (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
    ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

def Grown (I : AnnularCut) (A : Curve) (s : ℝ) (J : AnnularCut) : Prop :=
  J.outer = I.outer ∧ J.marked ∧ J.modulus = s ∧ J.time > I.time ∧
    I.stub.StrictPrefix J.stub ∧ J.stub = I.stub.join (A.map (I.logPoint ∘ value)) ∧ I.grownAlong A J

/-- res-w16 `ReachAll`: a line which comes near enough to the outer edge passes every modulus -/
def ReachAll (I : AnnularCut) : Prop := ∀ s ∈ Ioo 0 I.modulus, ∃ x ∈ Ioo 0 I.modulus, ∀ A : Curve,
  LineData I A → Driven I A → (∃ t ∈ unitInterval, x ≤ (value (A.run t)).re) →
    ∃ v ∈ Ioo (0 : ℝ) 1, ∃ J, Grown I (A.part 0 v) s J

/-- the modulus does not rise along a line, up to the whole line (weaker than res-w14 `modulus_fall_to_end`, but with
no hypothesis on the end of the line) -/
def GrownFall (I : AnnularCut) : Prop := ∀ A : Curve, A.Simple → A.start = I.start false →
  A.trace ⊆ I.strip ∪ I.base → ∀ v ∈ Ioo (0 : ℝ) 1, ∀ s s' : ℝ,
  ∀ J J' : AnnularCut, Grown I A s J → Grown I (A.part 0 v) s' J' → s ≤ s'

/-- the value and the argument of the reference ray name one point of the strip (part of res-w16 `StripChart`) -/
def StripInj (I : AnnularCut) : Prop := InjOn (fun w => (stubMap I w, refArg I w)) I.openStrip

/-! ### arcs -/
def arcOf (Pt : ℝ≥0 → ℂ) (u : ℝ≥0) : Curve := Curve.ofFun fun s => pt (Pt (s.toNNReal * u))

theorem mul_mem_Icc (u : ℝ≥0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s.toNNReal * u ∈ Icc 0 u :=
  ⟨bot_le, mul_le_of_le_one_left bot_le (Real.toNNReal_le_one.2 hs.2)⟩

theorem arc_param {Pt : ℝ≥0 → ℂ} {T : ℝ≥0} (hT : 0 < T) (hc : ContinuousOn Pt (Icc 0 T))
    (hi : InjOn Pt (Icc 0 T)) : ∃ φ : unitInterval ≃o unitInterval, (arcOf Pt T).Simple ∧
      ∀ v : unitInterval, 0 < (v : ℝ) →
        (arcOf Pt T).part 0 v = arcOf Pt ((φ v : ℝ).toNNReal * T) := by
  set F : ℝ → Sph := fun s => pt (Pt (s.toNNReal * T)) with hF
  have hFc : ContinuousOn F unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn
      (hc.comp (continuous_real_toNNReal.mul continuous_const).continuousOn fun s hs => mul_mem_Icc T hs)
  have hFi : InjOn F unitInterval := fun a ha b hb h => by
    have h1 := hi (mul_mem_Icc T ha) (mul_mem_Icc T hb) (OnePoint.coe_injective h)
    have h2 := mul_right_cancel₀ hT.ne' h1
    have h3 := congrArg NNReal.toReal h2
    rwa [Real.coe_toNNReal _ ha.1, Real.coe_toNNReal _ hb.1] at h3
  obtain ⟨φ, hφ⟩ := N27_5.run_param hFc hFi
  refine ⟨φ, ?_, fun v hv => ?_⟩
  · intro a ha b hb h
    change (Curve.ofFun F).run a = (Curve.ofFun F).run b at h
    rw [hφ ⟨a, ha⟩, hφ ⟨b, hb⟩] at h
    exact congrArg Subtype.val (φ.injective (Subtype.ext (hFi (φ ⟨a, ha⟩).2 (φ ⟨b, hb⟩).2 h)))
  · have h0 : (0 : unitInterval) < v := hv
    have hφ0 : φ 0 = 0 := φ.map_bot
    have h := N27_5.part_ofFun_param hFc hφ h0
    rw [hφ0] at h
    refine h.trans (N5_2.ofFun_congr fun t ht => ?_)
    change pt (Pt ((((0 : unitInterval) : ℝ) + ((φ v : ℝ) - ((0 : unitInterval) : ℝ)) * t).toNNReal * T)) =
      pt (Pt (t.toNNReal * ((φ v : ℝ).toNNReal * T)))
    rw [Set.Icc.coe_zero, zero_add, sub_zero, Real.toNNReal_mul (φ v).2.1, mul_comm (φ v : ℝ).toNNReal,
      mul_assoc]

/-- an arc starts where its parametrisation does, and stays on it -/
theorem arc_ends {Pt : ℝ≥0 → ℂ} {T : ℝ≥0} (hT : 0 < T) (hc : ContinuousOn Pt (Icc 0 T))
    (hi : InjOn Pt (Icc 0 T)) :
    (arcOf Pt T).start = pt (Pt 0) ∧ ∀ x ∈ (arcOf Pt T).trace, ∃ u ∈ Icc 0 T, x = pt (Pt u) := by
  set F : ℝ → Sph := fun s => pt (Pt (s.toNNReal * T)) with hF
  have hFc : ContinuousOn F unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn
      (hc.comp (continuous_real_toNNReal.mul continuous_const).continuousOn fun s hs => mul_mem_Icc T hs)
  have hFi : InjOn F unitInterval := fun a ha b hb h => by
    have h1 := hi (mul_mem_Icc T ha) (mul_mem_Icc T hb) (OnePoint.coe_injective h)
    have h2 := mul_right_cancel₀ hT.ne' h1
    have h3 := congrArg NNReal.toReal h2
    rwa [Real.coe_toNNReal _ ha.1, Real.coe_toNNReal _ hb.1] at h3
  obtain ⟨φ, hφ⟩ := N27_5.run_param hFc hFi
  refine ⟨?_, ?_⟩
  · have hφ0 : φ 0 = 0 := φ.map_bot
    change (Curve.ofFun F).run ((0 : unitInterval) : ℝ) = pt (Pt 0)
    rw [hφ 0, hφ0]
    simp [F]
  · rintro x ⟨a, ha, rfl⟩
    refine ⟨(φ ⟨a, ha⟩ : ℝ).toNNReal * T, mul_mem_Icc T (φ ⟨a, ha⟩).2, ?_⟩
    exact hφ ⟨a, ha⟩

/-- every shorter arc is an initial part -/
theorem arc_part_of {Pt : ℝ≥0 → ℂ} {T u : ℝ≥0} (hc : ContinuousOn Pt (Icc 0 T)) (hi : InjOn Pt (Icc 0 T))
    (hu : 0 < u) (huT : u < T) : ∃ v ∈ Ioo (0 : ℝ) 1, (arcOf Pt T).part 0 v = arcOf Pt u := by
  have hT : 0 < T := hu.trans huT
  obtain ⟨φ, -, h⟩ := arc_param hT hc hi
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have huT' : (u : ℝ) < T := by exact_mod_cast huT
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  let w : unitInterval := ⟨(u : ℝ) / T, (div_pos hu' hT').le, (div_le_one hT').2 huT'.le⟩
  have hw0 : (0 : unitInterval) < w := div_pos hu' hT'
  have hw1 : w < 1 := (div_lt_one hT').2 huT'
  have h0 : (0 : unitInterval) < φ.symm w := by
    have := φ.symm.strictMono hw0
    rwa [show φ.symm 0 = 0 from φ.symm.map_bot] at this
  have h1 : φ.symm w < 1 := by
    have := φ.symm.strictMono hw1
    rwa [show φ.symm 1 = 1 from φ.symm.map_top] at this
  refine ⟨(φ.symm w : ℝ), ⟨h0, h1⟩, ?_⟩
  rw [h _ h0, φ.apply_symm_apply]
  have e : ((w : ℝ)).toNNReal * T = u := by
    change (((u : ℝ) / T).toNNReal) * T = u
    rw [← NNReal.coe_div, Real.toNNReal_coe, div_mul_cancel₀ _ hT.ne']
  rw [e]

/-- every initial part is a shorter arc -/
theorem arc_of_part {Pt : ℝ≥0 → ℂ} {T : ℝ≥0} (hT : 0 < T) (hc : ContinuousOn Pt (Icc 0 T))
    (hi : InjOn Pt (Icc 0 T)) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∃ u : ℝ≥0, 0 < u ∧ u < T ∧ (arcOf Pt T).part 0 v = arcOf Pt u := by
  obtain ⟨φ, -, h⟩ := arc_param hT hc hi
  let w : unitInterval := ⟨v, hv.1.le, hv.2.le⟩
  have hw0 : (0 : unitInterval) < w := hv.1
  have hw1 : w < 1 := hv.2
  have h0 : (0 : unitInterval) < φ w := by
    have := φ.strictMono hw0
    rwa [show φ 0 = 0 from φ.map_bot] at this
  have h1 : φ w < 1 := by
    have := φ.strictMono hw1
    rwa [show φ 1 = 1 from φ.map_top] at this
  have h0' : (0 : ℝ) < φ w := h0
  have h1' : (φ w : ℝ) < 1 := h1
  refine ⟨(φ w : ℝ).toNNReal * T, mul_pos (Real.toNNReal_pos.2 h0') hT, ?_, h w hw0⟩
  exact mul_lt_of_lt_one_left hT (Real.toNNReal_lt_one.2 h1')

theorem arc_congr {P Q : ℝ≥0 → ℂ} {u : ℝ≥0} (h : EqOn P Q (Icc 0 u)) : arcOf P u = arcOf Q u :=
  N5_2.ofFun_congr fun _ hs => congrArg pt (h (mul_mem_Icc u hs))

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
  by_contra hlt
  exact absurd (hfar v ⟨⟨bot_le, hv.2.trans hbt⟩, not_le.1 hlt⟩) (not_le.2 (hnear v hv))

/-- **Two readings of one radial path in the strip agree.** -/
theorem arcs_agree (I : AnnularCut) (hinj : StripInj I) (r : Radial) (hW : Continuous r.W)
    (hgen : ∀ u : ℝ≥0, diskGenerated r.W u) {t : ℝ≥0} (ht : 0 < t) {P Q : ℝ≥0 → ℂ}
    (hP : ContinuousOn P (Icc 0 t)) (hQ : ContinuousOn Q (Icc 0 t))
    (hPr : ∀ u ≤ t, (0 < (P u).re → P u ∈ I.openStrip ∧ stubMap I (P u) = radialTip r.W u ∧
      refArg I (P u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re))
    (hQr : ∀ u ≤ t, (0 < (Q u).re → Q u ∈ I.openStrip ∧ stubMap I (Q u) = radialTip r.W u ∧
      refArg I (Q u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re))
    (hPi : ∀ u ≤ t, ‖radialTip r.W u‖ < 1 → 0 < (P u).re)
    (hQi : ∀ u ≤ t, ‖radialTip r.W u‖ < 1 → 0 < (Q u).re) : EqOn P Q (Icc 0 t) := by
  refine EqOn.of_subset_closure (s := {u | u ∈ Icc 0 t ∧ ‖radialTip r.W u‖ < 1}) (fun u hu => ?_) hP hQ
    (fun u hu => hu.1) (dense_inside hW hgen ht)
  obtain ⟨a1, a2, a3⟩ := hPr u hu.1.2 (hPi u hu.1.2 hu.2)
  obtain ⟨b1, b2, b3⟩ := hQr u hu.1.2 (hQi u hu.1.2 hu.2)
  exact hinj a1 b1 (Prod.ext (a2.trans b2.symm) (a3.trans b3.symm))

/-- along the glued ray the driver is generated -/
theorem generated_W (I : AnnularCut) (r : Radial) (hr0 : r.W 0 = (refRay I).w I.time)
    (hgen : (gluedRayJ I r).generated) (u : ℝ≥0) : diskGenerated r.W u := by
  have hat : glued I r I.time = (refRay I).U I.time := if_pos le_rfl
  have hform : ∀ u : ℝ≥0, glued I r (I.time + u) = (refRay I).U I.time - (r.W u - r.W 0) := by
    intro u
    by_cases h : I.time + (u : ℝ) ≤ I.time
    · have hu0 : u = 0 := by
        have : (u : ℝ) ≤ 0 := by linarith
        exact le_antisymm (by exact_mod_cast this) bot_le
      subst hu0
      simp [hat]
    · change (if I.time + (u : ℝ) ≤ I.time then (refRay I).U (I.time + u) else
        (refRay I).U I.time - (r.W (I.time + (u : ℝ) - I.time).toNNReal - r.W 0)) = _
      rw [if_neg h, add_sub_cancel_left, Real.toNNReal_coe]
  have hin : ((gluedRayJ I r).inward I.time).W = r.W := by
    funext u
    have hw : (gluedRayJ I r).w I.time = r.W 0 := by
      rw [hr0]
      change -fracTurn (glued I r I.time) = -fracTurn ((refRay I).U I.time)
      rw [hat]
    change (gluedRayJ I r).w I.time - (glued I r (I.time + u) - glued I r I.time) = r.W u
    rw [hw, hform u, hat]
    ring
  have h := ((hgen (I.time + u)).2.2.2 I.time (le_add_of_nonneg_right u.2)).2.2.2 u le_rfl
  exact hin ▸ h.1

/-- **RefStub**, one path -/
theorem stub_one (I J : AnnularCut) (hinj : StripInj I) (hfall : GrownFall I) (r : Radial) (hW : Continuous r.W)
    (hgen : ∀ u : ℝ≥0, diskGenerated r.W u) (s s' x y : ℝ) (hss : s' < s) (hxy : x ≤ y)
    (hreach : ∀ A : Curve, LineData I A → Driven I A → (∃ t ∈ unitInterval, x ≤ (value (A.run t)).re) →
      ∃ v ∈ Ioo (0 : ℝ) 1, ∃ J, Grown I (A.part 0 v) s' J)
    (t : ℝ≥0) (A : Curve) (hA : RadialArc I r t A) (hJ : Grown I A s J) (C : Curve) (hC : RefLine I y r C) :
    ∃ σ ∈ Ioo (0 : ℝ) 1, J.stub = I.stub.join (phys I (C.part 0 σ)) ∧ I.grownAlong (C.part 0 σ) J := by
  obtain ⟨ht0, P, hPc, hPinj, hPr, hPi, -, hAe⟩ := hA
  obtain ⟨hs1, hs2, hs3, hs4, hlev, -, hdr, T, hT0, Q, hQc, hQinj, hQr, hQi, -, hCe⟩ := hC
  have hAe' : A = arcOf P t := hAe
  have hCe' : C = arcOf Q T := hCe
  have hagree : ∀ u : ℝ≥0, 0 < u → u ≤ t → u ≤ T → EqOn P Q (Icc 0 u) := fun u hu hut huT =>
    arcs_agree I hinj r hW hgen hu (hPc.mono (Icc_subset_Icc_right hut)) (hQc.mono (Icc_subset_Icc_right huT))
      (fun v hv => (hPr v (hv.trans hut)).2) (fun v hv => (hQr v (hv.trans huT)).2)
      (fun v hv => hPi v (hv.trans hut)) (fun v hv => hQi v (hv.trans huT))
  rcases lt_or_ge t T with htT | hTt
  · obtain ⟨σ, hσ, h⟩ := arc_part_of hQc hQinj ht0 htT
    have e : C.part 0 σ = A := by
      rw [hCe', h, hAe']
      exact (arc_congr (hagree t ht0 le_rfl htT.le)).symm
    exact ⟨σ, hσ, by rw [e]; exact hJ.2.2.2.2.2.1, by rw [e]; exact hJ.2.2.2.2.2.2⟩
  · exfalso
    have hdr' : Driven I C := by
      obtain ⟨e, -, he, hst, hex⟩ := hdr
      exact ⟨e, he, hst, hex⟩
    have hfin : ∃ u ∈ unitInterval, x ≤ (value (C.run u)).re := by
      refine ⟨1, unitInterval.one_mem, ?_⟩
      obtain ⟨z, hz, h⟩ := hlev
      have h' : C.run 1 = pt z := h.symm
      rw [h']
      change x ≤ z.re
      rw [show z.re = y from hz]
      exact hxy
    obtain ⟨v, hv, J', hJ'⟩ := hreach C ⟨hs1, hs2, hs3, hs4⟩ hdr' hfin
    obtain ⟨u, hu0, huT, hu⟩ := arc_of_part hT0 hQc hQinj hv
    rw [← hCe'] at hu
    have hut : u < t := huT.trans_le hTt
    obtain ⟨w, hw, h⟩ := arc_part_of hPc hPinj hu0 hut
    have e : A.part 0 w = C.part 0 v := by
      rw [hAe', h, hu]
      exact arc_congr (hagree u hu0 hut.le huT.le)
    have hsimple : A.Simple := by
      obtain ⟨φ, h, -⟩ := arc_param ht0 hPc hPinj
      rw [hAe']; exact h
    have hstart : A.start = I.start false := by
      have h0 : (0 : ℝ≥0) < min t T := lt_min ht0 hT0
      have e0 : P 0 = Q 0 := hagree (min t T) h0 (min_le_left _ _) (min_le_right _ _) ⟨le_rfl, h0.le⟩
      have hC0 : C.start = I.start false := hs2
      rw [hAe', (arc_ends ht0 hPc hPinj).1, e0, ← (arc_ends hT0 hQc hQinj).1, ← hCe']
      exact hC0
    have htr : A.trace ⊆ I.strip ∪ I.base := by
      intro x hx
      rw [hAe'] at hx
      obtain ⟨u, hu, rfl⟩ := (arc_ends ht0 hPc hPinj).2 x hx
      have h := (hPr u hu.2).1
      rcases h.1.lt_or_eq with hpos | h0
      · exact Or.inl ⟨P u, ⟨hpos, h.2⟩, rfl⟩
      · exact Or.inr ⟨P u, h0.symm, rfl⟩
    exact absurd (hfall A hsimple hstart htr w hw s s' J J' hJ (e ▸ hJ')) (not_le.2 hss)

/-- **CutRef, part `RefStub`.** -/
theorem refStub (p : PairParameters) (hρ : -2 < p.ρ) (hgl : RefGlue p) (I : AnnularCut) (hI : I.marked)
    (hsep : I.separated) (hx : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π))
    (hinj : StripInj I) (hreach : ReachAll I) (hfall : GrownFall I) (s : ℝ) (hs : s ∈ Ioo 0 I.modulus)
    (τ : Radial → ℝ≥0) (G : StateRec → AnnularCut)
    (hJ : ∀ᵐ r ∂radial p.q 0 (refWord p I), CutAt I s r (τ r) (cutOf p I G τ r)) : RefStub p I G τ := by
  have hs' : s / 2 ∈ Ioo 0 I.modulus := ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩
  obtain ⟨x, hx', hR⟩ := hreach (s / 2) hs'
  obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt (show 0 < I.modulus - x by linarith [hx'.2])
  refine ⟨M₁, fun M hM => ?_⟩
  have h0 := IGBlueprint.Lib.N21_2Fin.ae_recip (q := p.q) (μ := 0) hρ hx
  filter_upwards [hJ, hgl I hI hsep, h0] with r hJr hr h0
  intro C hC
  obtain ⟨A, hA, hG⟩ := hJr
  refine stub_one I _ hinj hfall r h0.2.1 (generated_W I r h0.2.2.2.2.1 hr.1) s (s / 2) x _
    (by linarith [hs.1]) ?_ hR (τ r) A hA hG C hC
  unfold xl
  have : 1 / ((M : ℝ) + 1) ≤ 1 / ((M₁ : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hM)
  linarith

end IGBlueprint.CutRefStub

end

end
