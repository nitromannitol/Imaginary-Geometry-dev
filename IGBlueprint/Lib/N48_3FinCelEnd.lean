import IGBlueprint.Lib.N48_3FinCelScl
import IGBlueprint.Lib.N48_3FinUst

/-!
# Node 48.3, the last clause at the labels

`scale_law`: the field in another scale, which depends on the condition, has the same conditional law. `scale_crv`: the filling of the field in the
other scale is the filling in the other scale. `cell_of`: `Chd K G ℓ w` gives the last clause `cellG K G ℓ w`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical ENNReal

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_2Fin
open IGBlueprint.Lib.N36_2Fin.Scl (smul_H bij_scale)

attribute [-instance] IGBlueprint.curveTopology

theorem scale_meas {X : Type} [MeasurableSpace X] {σ : X → ℝ} (hσ : Measurable σ) (hp : ∀ x, 0 < σ x) :
    Measurable fun p : X × HField => scaleField (σ p.1) p.2 :=
  (N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) (fun x z => (σ x : ℂ) * z) (fun _ => 0) (fun x => (bij_scale (hp x)).1)
    (fun x => (bij_scale (hp x)).2.injOn) (fun x => (bij_scale (hp x)).2.mapsTo) (fun z _ => (Complex.measurable_ofReal.comp hσ).mul_const z)
    (fun _ => continuousOn_const) (fun _ _ => measurable_const)).comp measurable_swap

theorem eq_set {X : Type} [MeasurableSpace X] {f g : X → Curve} (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | f x = g x} :=
  measurableSet_eq_fun hf hg

theorem crv_meas {X : Type} [MeasurableSpace X] {σ : X → ℝ} (hσ : Measurable σ) (hp : ∀ x, 0 < σ x) {G : HGraph} (hG : Measurable G) :
    Measurable fun p : X × HField => (G (scaleField (σ p.1) p.2)).map (dilation (σ p.1)) := by
  have h1 : Measurable fun p : X × HField => (-Real.log (σ p.1), G (scaleField (σ p.1) p.2)) :=
    (Real.measurable_log.comp (hσ.comp measurable_fst)).neg.prodMk (hG.comp (scale_meas hσ hp))
  have h2 := Measurable.comp (g := fun p : ℝ × Curve => p.2.map (dilation (Real.exp (-p.1)))) ExtWangWuLevel.measurable_map_dilation_exp h1
  have e : (fun p : X × HField => (G (scaleField (σ p.1) p.2)).map (dilation (σ p.1))) =
      (fun p : ℝ × Curve => p.2.map (dilation (Real.exp (-p.1)))) ∘ fun p : X × HField => (-Real.log (σ p.1), G (scaleField (σ p.1) p.2)) := funext fun p => by
    show _ = (G (scaleField (σ p.1) p.2)).map (dilation (Real.exp (- -Real.log (σ p.1))))
    rw [neg_neg, Real.exp_log (hp p.1)]
  rw [e]; exact h2

section
variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P] {B : Ω → X} {F : Ω → HField} {K : ℝ} {σ : X → ℝ}
  (h : Given P B F fun _ => Word.bare.field K) (hσ : Measurable σ) (hp : ∀ x, 0 < σ x)
include h hσ hp

theorem scale_law : Given P B (fun ω => scaleField (σ (B ω)) (F ω)) fun _ => Word.bare.field K := by
  have : IsProbabilityMeasure (Word.bare.field K) := N7_1F.isProb_word K _
  have h1 := N36_2Fin.given_push' h (H := fun x g => scaleField (σ x) g) (scale_meas hσ hp).aemeasurable
  have e : (fun x => (Word.bare.field K).map (scaleField (σ x))) = fun _ => Word.bare.field K := funext fun x => (N36_2Fin.Scl.law_scale K (hp x)).2
  exact e ▸ h1

theorem scale_crv {G : HGraph} (hG : Fill K G) : ∀ᵐ ω ∂P, (G (scaleField (σ (B ω)) (F ω))).map (dilation (σ (B ω))) = G (F ω) := by
  have : IsProbabilityMeasure (Word.bare.field K) := N7_1F.isProb_word K _
  have hl := N36_2Fin.law_const h
  have m1 := crv_meas hσ hp hG.meas
  have hS := eq_set m1 (hG.meas.comp measurable_snd)
  have h3 : ∀ᵐ p ∂(P.map B).prod (Word.bare.field K), (G (scaleField (σ p.1) p.2)).map (dilation (σ p.1)) = G p.2 := by
    refine ae_iff.2 ((Measure.measure_prod_null hS.compl).2 (ae_of_all _ fun x => ?_))
    have h4 := hG.scale (σ x) (hp x)
    exact ae_iff.1 h4
  rw [← hl] at h3
  exact ae_of_ae_map (h.1.prodMk h.2.1) h3
end

variable {K : ℝ} {G : HGraph} {ℓ w : ℂ}

/-- The field in the chart in another scale. -/
theorem xw_scale {f : Curve → SphereMap} {α : Curve → ℂ → ℝ} {φ : Curve → SphereMap} {χ : Curve → ℂ → ℝ} {g : HField} {s : ℝ} (hs : 0 < s) {U : Set Sph}
    (C : Cht (f (Ap K G ℓ g)) (α (Ap K G ℓ g)) U w) (h1 : φ (Ap K G ℓ g) = f (Ap K G ℓ g) ∘ dilation s)
    (h2 : χ (Ap K G ℓ g) = fun z => α (Ap K G ℓ g) (s * z)) : Xw K G ℓ φ χ g = scaleField s (Xw K G ℓ f α g) := by
  unfold Xw scaleField coordField
  rw [h1, h2]
  have hc : ∀ z ∈ H, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  refine Eq.trans ?_ (N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) C.conf.1 C.conf.2.injOn (fun z hz => ?_)
    (continuousOn_const.mul C.lift.1) (bij_scale hs).1 (bij_scale hs).2.injOn (bij_scale hs).2.mapsTo continuousOn_const g).symm
  · congr 1
    funext z
    show _ = -chi K * α (Ap K G ℓ g) (s * z) + (0 : ℝ)
    rw [add_zero]
  · have h3 : localCoord (f (Ap K G ℓ g)) z ∈ pt ⁻¹' U := C.conf.2.mapsTo hz
    obtain ⟨v, hv, e⟩ := C.sub h3
    exact OnePoint.coe_injective e ▸ hv

/-- A component of the rest is visited in one block. -/
theorem single_of {A : Curve} (h : A.blocks half) {w : ℂ} (hw : pt w ∈ half \ (A.byLabel ℓ).trace) : A.singleBlock ((A.byLabel ℓ).offCell w) :=
  (h (A.firstTime {pt ℓ}) (N37_3.firstTime_mem _ _) _ ⟨pt w, hw, rfl⟩).1

/-- **The last clause.** -/
theorem cell_of (hG : Fill K G) (hb : ∀ᵐ g ∂JJ K, (pairG K G g).blocks half)
    (hm : ∀ᵐ g ∂JJ K, (pairG K G g).firstTime {pt ℓ} < (pairG K G g).firstTime {pole}) (h : Chd K G ℓ w) : cellG K G ℓ w := by
  have : IsProbabilityMeasure (JJ K) := N7_1F.isProb_word K _
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨f, α, hf, hα, hD, hL, hC⟩ := h
  have e0 : markedAt (pairG K G) (JJ K) ℓ = JJ K := Measure.restrict_eq_self_of_ae_mem hm
  have hA : Measurable (Ap K G ℓ) := ap_meas hG.meas
  set D := {g | (Ap K G ℓ g).detachedAt w} with hDd
  have hC' := (ae_restrict_iff'₀ hD).2 hC
  have hCh : ∀ᵐ g ∂(JJ K).restrict D, Cht (f (Ap K G ℓ g)) (α (Ap K G ℓ g)) ((Ap K G ℓ g).offCell w) w := by
    filter_upwards [hC', ae_restrict_mem₀ hD] with g h1 h2
    exact ⟨h1.1.1, h1.2.1, h1.2.2.2.1, h1.2.2.2.2, (connectedComponentIn_subset _ _).trans sdiff_subset, mem_connectedComponentIn h2.1⟩
  have hν : ∀ᵐ c ∂((JJ K).restrict D).map (Ap K G ℓ), Cht (f c) (α c) (c.offCell w) w :=
    ae_back hA.aemeasurable Measure.AbsolutelyContinuous.rfl hCh
  obtain ⟨σ, φ, χ, σm, σp, φm, χm, hs⟩ := scl hf hα hν
  have hs' := ae_of_ae_map hA.aemeasurable hs
  have hX : ∀ᵐ g ∂(JJ K).restrict D, scaleField (σ (Ap K G ℓ g)) (Xw K G ℓ f α g) = Xw K G ℓ φ χ g := by
    filter_upwards [hCh, hs'] with g h1 h2 using (xw_scale (σp _) h1 h2.2.1 h2.2.2).symm
  have k1 := scale_law hL (σ := fun b : Curve × Patch => σ b.1) (σm.comp measurable_fst) (fun b => σp _)
  have k2 := scale_crv hL (σ := fun b : Curve × Patch => σ b.1) (σm.comp measurable_fst) (fun b => σp _) hG
  have k3 := RMk.given_congr k1 (ae_of_all _ fun _ => rfl) hX
  have k4 := N48_4Fin.ae_given k3 hG.shape
  show ∃ (f : Curve → SphereMap) (α : Curve → ℂ → ℝ), _
  refine ⟨φ, χ, ?_⟩
  show Recovers ((markedAt (pairG K G) (JJ K) ℓ).restrict D) (Ap K G ℓ) (fun g => (φ (Ap K G ℓ g), χ (Ap K G ℓ g))) ∧
    Given ((markedAt (pairG K G) (JJ K) ℓ).restrict D) (fun g => (Ap K G ℓ g, Pw K G ℓ w g)) (Xw K G ℓ φ χ) (fun _ => Word.bare.field K) ∧ _
  rw [e0]
  refine ⟨⟨hA.aemeasurable, fun c => (φ c, χ c), φm.prodMk χm, ae_of_all _ fun _ => rfl⟩, k3, ?_⟩
  filter_upwards [hC', hCh, hs', hX, k2, k4, ae_restrict_of_ae hb, ae_restrict_mem₀ hD] with g h1 h2 h3 h4 h5 h6 h7 h8
  have h9 := h2.dil (σp (Ap K G ℓ g))
  have hc : Continuous (dilation (σ (Ap K G ℓ g))) := ExtWangWuLevel.continuous_dilation' (σp _)
  show ChordChart (φ (Ap K G ℓ g)) _ _ _ ∧ Lift H (localCoord (φ (Ap K G ℓ g))) (χ (Ap K G ℓ g)) ∧ (∃ t ∈ H, ‖t‖ = 1 ∧ φ (Ap K G ℓ g) (pt t) = pt w) ∧ _ ∧
    (pairG K G g).inBlock ((Ap K G ℓ g).offCell w) = (G (Xw K G ℓ φ χ g)).map (φ (Ap K G ℓ g))
  rw [h3.2.1, h3.2.2]
  refine ⟨⟨h9.ext, ?_, h1.1.2.2⟩, h9.lift, h2.unit h3.1, single_of h7 h8.1, ?_⟩
  · refine Eq.trans ?_ h1.1.2.1
    show f _ (pt ((σ (Ap K G ℓ g) : ℂ) * 0)) = _
    rw [mul_zero]
  · rw [h1.2.2.1, ← h5]
    have h10 : scaleField (σ (Ap K G ℓ g)) (Xw K G ℓ f α g) = Xw K G ℓ φ χ g := h4
    show ((G (scaleField (σ (Ap K G ℓ g)) (Xw K G ℓ f α g))).map (dilation (σ (Ap K G ℓ g)))).map _ = _
    rw [h10]
    refine N60_4Fin.map_comp hc.continuousOn (h2.ext.2.mono ?_)
    rintro _ ⟨p, hp, rfl⟩
    exact N47_2FinLaw.dil_half (σp _) (h6.2.2.2.1 ▸ hp)

end IGBlueprint.Lib.N48_3Fin
