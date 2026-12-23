import IGBlueprint.Lib.N79_1RulLauTwo
import IGBlueprint.Lib.N79_1RulLauTop
import IGBlueprint.Lib.N79_1RulRsdAsm
import IGBlueprint.Lib.N79_1RulCryCmp
import IGBlueprint.Lib.N79_1RulCalClk

/-!
# `HeightsStep` and `LaunchStep` from the two open parts

`heightsStep_of : EdgeFieldStep → EdgeMeanStep → HeightsStep`. The conditional law of the field given the window and the mean: almost every field of this law
has the same window, so its line of the edge is the given one up to the clock, and it has the heights there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Lau

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai IGBlueprint.Lib.N79_1Rul.Ray
open IGBlueprint.Lib.N79_1Edge (halfD)
open IGBlueprint.Lib.N79_1Clo (InHalf lineIn edgeLine_rot half_mem half_ne)
open IGBlueprint.Lib.N79_1Rul.Gro (ringW ringField ring_meas ringW_sub)

attribute [-instance] curveTopology
attribute [local instance] LQGMetric.standardBorelSpace_distOn

variable {p : PairParameters} {I : AnnularCut} {s : Bool}

/-- **A line of the edge has no arc on the inner edge.** -/
theorem ae_thin (hp : p.good) (hI : I.marked) {D : Seat} (hD : D.ok p I s) : ∀ᵐ h ∂I.gaussian p, Thin (D.line p I s h) := by
  obtain ⟨h0, h1, h2, h3⟩ := hD
  filter_upwards [N79_1RulCal.ae_edge hp hI h0 h1 h2 h3] with h hE a b ha hab hb
  obtain ⟨g, Y, -, hY, hl, hin⟩ := hE
  set P := Y.path.map (translate ((-D.y I s : ℝ) : ℂ)) with hPd
  set K := lineIn p I s D.c D.ε (D.y I s) (I.edgeField p h D.c D.ε) with hK
  have hm := N37_3.firstTime_mem P (halfD D.c D.ε)ᶜ
  set σ := P.firstTime (halfD D.c D.ε)ᶜ with hσ
  have hKr : ∀ t ∈ Icc (0 : ℝ) 1, K.run t = P.run (σ * t) := fun t ht => by rw [hl]; exact N1_1.part_run P hm ht
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hσ0 : 0 < σ := by
    refine lt_of_le_of_ne hm.1 fun e => ?_
    have h4 := hin.simple z0 z1 (by rw [hKr 0 z0, hKr 1 z1, ← e]; simp)
    norm_num at h4
  obtain ⟨g₁, -, p1, pc, pm, pt', pr⟩ := N79_1RulCal.image_clock hin.simple N79_1Edge.continuous_rot N79_1Edge.injective_rot
  obtain ⟨g₂, -, q1, qc, qm, qt, qr⟩ := N79_1RulCal.image_clock hY.simple (N30_2Trace.continuous_translate ((-D.y I s : ℝ) : ℂ))
    (HalfDiscLine.translate_injective _)
  -- the common clock
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, σ * g₁ t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨mul_nonneg hm.1 (pt' ht).1, (mul_le_of_le_one_right hm.1 (pt' ht).2).trans hm.2⟩
  set ψ : ℝ → ℝ := fun t => g₂ (σ * g₁ t) with hψ
  have ψc : ContinuousOn ψ (Icc 0 1) := qc.comp (continuousOn_const.mul pc) hu
  have ψm : StrictMonoOn ψ (Icc 0 1) := fun x hx y hy hxy => qm (hu x hx) (hu y hy) (mul_lt_mul_of_pos_left (pm hx hy hxy) hσ0)
  have ψr : ∀ t ∈ Icc (0 : ℝ) 1, (K.map N79_1Edge.rot).run t = N79_1Edge.rot (translate ((-D.y I s : ℝ) : ℂ) (Y.path.run (ψ t))) := fun t ht => by
    rw [pr t ht, hKr _ (pt' ht), qr _ (hu t ht)]
  set b' := (a + b) / 2 with hb'
  have ma : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.le.trans hb⟩
  have mb : b' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hab' : a < b' := by linarith
  have h5 : ψ b' < 1 := by
    have h6 : g₁ b' < 1 := by have := pm mb z1 (by linarith); rwa [p1] at this
    have h7 : σ * g₁ b' < 1 := (mul_lt_mul_of_pos_left h6 hσ0).trans_le (by rw [mul_one]; exact hm.2)
    have := qm (hu b' mb) z1 h7
    rwa [q1] at this
  obtain ⟨r, hr, hrh⟩ := hY.leaves (ψ a) (ψ b') (qt (hu a ma)).1 (ψm ma mb hab') h5
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo hab'.le (ψc.mono (Icc_subset_Icc ma.1 mb.2)) hr
  refine ⟨t, ⟨ht.1, by linarith [ht.2]⟩, ?_⟩
  have e : D.line p I s h = K.map N79_1Edge.rot := edgeLine_rot hin
  obtain ⟨z, hz, ez⟩ := hrh
  have hz : 0 < z.im := hz
  rw [e, ψr t ⟨ma.1.trans ht.1.le, ht.2.le.trans mb.2⟩, ← ez]
  show 0 < (value (N79_1Edge.rot (pt (z + ((-D.y I s : ℝ) : ℂ))))).re
  rw [N79_1Edge.rot_pt]
  show 0 < (-Complex.I * (z + ((-D.y I s : ℝ) : ℂ))).re
  simpa using hz

/-- Under the conditional law a window which is read from the label is known. -/
theorem known_window {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → X} {h : Ω → Y} (hZ : Measurable Z) (hh : AEMeasurable h P) {f : X → Window} (hf : Measurable f)
    {B : Y → Window} (hB : Measurable B) (e : ∀ᵐ x ∂P, B (h x) = f (Z x)) : ∀ᵐ x ∂P, ∀ᵐ y ∂condDistrib h Z P (Z x), B y = f (Z x) := by
  have h1 : MeasurableSet {q : X × Y | B q.2 = f q.1} := Cry.measurableSet_eq (hB.comp measurable_snd) (hf.comp measurable_fst)
  have h2 : ∀ᵐ q ∂(P.map Z) ⊗ₘ condDistrib h Z P, B q.2 = f q.1 := by
    rw [compProd_map_condDistrib hZ.aemeasurable hh]
    exact (ae_map_iff (hZ.aemeasurable.prodMk hh) h1).2 e
  exact ae_of_ae_map hZ.aemeasurable (Measure.ae_ae_of_ae_compProd h2)

/-- **`HeightsStep` from its two parts.** -/
theorem heightsStep_of (hF : EdgeFieldStep) (hM : EdgeMeanStep) : HeightsStep := by
  intro p hp hL I hI hs hm second D hD
  obtain ⟨N, hN⟩ := hM p hp hL I hI hs hm second D hD
  refine ⟨N, ⟨_, N21_3.readSigma_le _ _, hN⟩, ?_⟩
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hne : Nonempty (Fld I.window) := ⟨0⟩
  set Λ : Fld I.window → Curve := D.line p I (!second) with hΛ
  have hA : AEMeasurable (fun h => off I (Λ h)) (I.gaussian p) := hN.1.1
  have hZ : AEMeasurable (fun h => (off I (Λ h), N h)) (I.gaussian p) := hA.prodMk hN.2.1
  set Z := hZ.mk _ with hZd
  have hZm : Measurable Z := hZ.measurable_mk
  have hN' : SplitMean (bg p I) (I.gaussian p) (readSigma (I.gaussian p) Z) (fun h => h) (fun h => off I (Λ h)) N := by
    rw [hZd, ← N42_1Fin.readSigma_congr hZ.ae_eq_mk]; exact hN
  have hlaw := Rsd.cond_label (N79_1PosSta.greenian_window hI).2 hZm aemeasurable_id (fun h => off_le I (Λ h)) hN'
  have hK := N22_1Fin.given_condDistrib (P := I.gaussian p) hZm.aemeasurable (aemeasurable_id (μ := I.gaussian p))
  have hid : (I.gaussian p).map id = I.gaussian p := Measure.map_id
  -- the good fields
  let T : Fld I.window → Prop := fun h => (Hug I (Λ h) D.c D.ε ∧ (Λ h).run 0 = pt ((D.y I (!second) : ℂ) * Complex.I)) ∧ Thin (Λ h) ∧ FieldAt p I (!second) (Λ h) h
  have hT : ∀ᵐ h ∂I.gaussian p, T h := by
    filter_upwards [ae_hug hp hI hD, ae_thin hp hI hD, hF p hp hL I hI hs hm second D hD] with h a b c
    exact ⟨a, b, c⟩
  have hT' := ae_of_ae_map hK.1 (Edg.given_ae hK (T := T) (by rw [hid]; exact hT))
  -- the window is known
  have k1 := known_window (P := I.gaussian p) (h := id) hZm aemeasurable_id measurable_fst hA.measurable_mk (by
    filter_upwards [hA.ae_eq_mk, hZ.ae_eq_mk] with h h1 h2
    show hA.mk _ h = (Z h).1
    rw [← h1, hZd, ← h2])
  have k2 := ae_of_ae_map hK.1 (Edg.given_ae hK (T := fun h => off I (Λ h) = hA.mk _ h) (by rw [hid]; exact hA.ae_eq_mk))
  -- the weight
  obtain ⟨W, hW, hW1, hW2⟩ := Gro.exists_weight (Gro.ring_green hI) ((ringW_sub I).trans ball_subset_closedBall)
  have hr := ring_meas p hI
  have h1 : ∫⁻ h, W (ringField p I (id h)) ∂I.gaussian p < ⊤ := by
    show ∫⁻ h, W (ringField p I h) ∂I.gaussian p < ⊤
    rw [← lintegral_map hW hr, Gro.ring_law p hI]
    exact hW1
  filter_upwards [hlaw, hT, hT', k1, k2, hZ.ae_eq_mk, ae_of_ae_map hK.1 (Gro.given_fin hK (hW.comp hr) h1)] with h a1 a2 a3 a4 a4' aZ a5
  obtain ⟨b1, b2⟩ := a1
  have hZh : (Z h).1 = off I (Λ h) := by rw [hZd, ← aZ]
  have b0 := a5.1
  refine heights_of_fibre hI b1 ?_ b0 b2 ?_
  · exact hW2 _ ((Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 b0) (by rw [lintegral_map hW hr]; exact a5.2) _ _ (Egz.ringOf_le I _)
      (Egz.ringOf_adm I _) (Egz.rest_harm hI (off_le I _) b1) (Egz.ring_part hI (off_le I _) b1 b2)
  · filter_upwards [a3, a4, a4'] with k k1 k2 k3
    have k4 : off I (Λ h) = off I (Λ k) := by rw [k3, k2, hZh]
    obtain ⟨σ, s1, s2, s3, s4, s5⟩ := clock_of hI a2.1.1 k1.1.1 a2.2.1 (a2.1.2.trans k1.1.2.symm) k4
    exact field_clock k1.1.1 k4 s1 s2 s3 s4 s5 k1.2.2

/-- **`LaunchStep` from the two open parts.** -/
theorem launchStep_of_parts (hF : EdgeFieldStep) (hM : EdgeMeanStep) : Rai.LaunchStep := launchStep_of (heightsStep_of hF hM)

end IGBlueprint.Lib.N79_1Rul.Lau
