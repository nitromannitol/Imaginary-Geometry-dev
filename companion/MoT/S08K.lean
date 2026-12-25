import MoT.S08KD
import MoT.Anc_8_2Def
import MoT.S08KA

/-!
# Pieces 8k1, 8k2, 8k3

Text: `paper/parts/11-geometry.tex`, lines 412 to 420 and 430 to 447.

* `S08K.n8k1`: the curves have Lebesgue area zero (proof in `S08KA`).
* `S08K.n8k2`: the quantum areas of the ambient fields: the curves are null, bounded sets have finite area, the plane has infinite area.
* `S08K.n8k3`: for `w < k/2` the target domains of the ray are bounded (proof in `S08KA`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S08K

open Anc6 Anc7 Anc8 Sk08

variable {γ w : ℝ}

/-- **8k1, the curves have area zero**, for Lebesgue measure: the ray, its image under `1/z`, and the chord. -/
theorem n8k1 {k : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) :
    (∀ᵐ a ∂wpLaw k (w - 2) 0, volume (range a.η) = 0 ∧ volume (inTrace a) = 0) ∧
    ∀ᵐ a ∂stageLaw k (.one .right 0 (w - 2)), volume (range a.η) = 0 := curves_null hk0 hk hw

/-- **8k3, the target domains are bounded** in the colliding case: "by earlier enclosing loops". -/
theorem n8k3 {k : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) (hw' : w < k / 2) :
    ∀ᵐ a ∂wpLaw k (w - 2) 0, ∀ t : ℝ, Bornology.IsBounded (rayChart a t '' D) := bounded_domains hk0 hk hw hw'

/-- Almost surely the measurable random sets of part A are the ray and its image under `1/z`, and they are null. -/
theorem ray_sets {k : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) : ∀ᵐ a ∂wpLaw k (w - 2) 0,
    raySet a = range a.η ∧ {z | z⁻¹ ∈ raySet a} = inTrace a ∧ volume (raySet a) = 0 ∧ volume {z | z⁻¹ ∈ raySet a} = 0 := by
  have hp : (⟨k, w - 2, 0⟩ : Seed).good := ⟨hk0, by show -2 < w - 2; linarith⟩
  have h2 : PlaneLaw k (w - 2) 0 (wpLaw k (w - 2) 0) := by
    have := Lib.N24_5.planeLaw_rayLaw hp
    simpa [Seed.rayLaw, Seed.μ] using this
  filter_upwards [(curves_null hk0 hk hw).1, h2.2.1] with a h0 hg
  have hU : Continuous a.U := continuous_iff_continuousAt.2 fun t =>
    (hg.1 (t + 1)).2.1.continuousAt (Iic_mem_nhds (by linarith))
  have e1 : raySet a = range a.η := Set.ext fun z => and_iff_right ⟨hU, Lib.N24_5Ray.continuous_eta hg.1⟩
  have e2 : {z | z⁻¹ ∈ raySet a} = inTrace a := by rw [e1]; exact Set.ext fun z => inTrace_iff.symm
  exact ⟨e1, e2, e1 ▸ h0.1, e2 ▸ h0.2⟩

/-- **8k2, the area of the ambient fields.** For the chord and its field on `ℍ`, for the ray and its field on `ℂ` (each `w > 0`), with
any additive constants, and for an independent cone: the curve has quantum area zero, bounded sets have finite area, and the plane has
infinite area. -/
theorem n8k2 (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) :
    (w < γ ^ 2 / 2 → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → Stage) (ℓ : Ω → ℝ≥0 → ℝ≥0) (h : Ω → HField),
      ChordPair γ w P a ℓ h → ∀ᵐ ω ∂P, ∀ c : ℝ,
        qArea γ (shift (h ω) c) (range (a ω).η) = 0 ∧ ∀ r : ℝ, qArea γ (shift (h ω) c) (Metric.ball 0 r) < ⊤) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → PlaneRay) (h : Ω → PlaneField),
      InwardPair γ w P a h → ∀ᵐ ω ∂P, ∀ c : ℝ,
        planeArea γ (shift (h ω) c) (inTrace (a ω)) = 0 ∧
        (∀ r : ℝ, planeArea γ (shift (h ω) c) (Metric.ball 0 r) < ⊤) ∧ planeArea γ (shift (h ω) c) univ = ⊤) ∧
    ∀ᵐ p ∂(coneField γ w).prod (wpLaw (γ ^ 2) (w - 2) 0),
      planeArea γ p.1 (inTrace p.2) = 0 ∧ planeArea γ p.1 (range p.2.η) = 0 := by
  have hk0 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hk : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hR := ray_sets hk0 hk hw
  refine ⟨fun hw' Ω _ P a ℓ h E => ?_, fun Ω _ P a h E => ?_, ?_⟩
  · have hθ : w / γ < Q γ := by
      have h1 : w / γ < γ / 2 := by rw [div_lt_iff₀ hγ.1]; nlinarith
      have h2 : Q γ = 2 / γ + γ / 2 := rfl
      have h3 : 0 < 2 / γ := div_pos two_pos hγ.1
      linarith
    have hS : ∀ᵐ a ∂stageLaw (γ ^ 2) (.one .right 0 (w - 2)), chordSet a = range a.η ∧ volume (chordSet a) = 0 := by
      filter_upwards [(curves_null hk0 hk hw).2, S08A.ae_chord hk0 hk hw] with a h0 hc
      have e : chordSet a = range a.η := Set.ext fun z => and_iff_right hc.cont
      exact ⟨e, e ▸ h0⟩
    rw [← E.law] at hS
    have hS' := ae_of_ae_map E.meas.aemeasurable hS
    filter_upwards [hS', given_null (A := chordSet) .half hγ hθ E.field measurableSet_chord (hS'.mono fun _ h => h.2),
      given_fin .half hγ hθ E.field] with ω h1 h2 h3 c
    have h2 := h2 c
    have h3 := h3 c
    rw [ar_half] at h2
    simp only [ar_half] at h3
    exact ⟨h1.1 ▸ h2, h3⟩
  · have hθ : Q γ - w / (2 * γ) < Q γ := by have := div_pos hw (mul_pos two_pos hγ.1); linarith
    rw [← E.law] at hR
    have hR' := ae_of_ae_map E.meas.aemeasurable hR
    filter_upwards [hR', given_null (A := fun a : PlaneRay => {z | z⁻¹ ∈ raySet a}) .plane hγ hθ E.field
        measurableSet_inray (hR'.mono fun _ h => h.2.2.2),
      given_fin .plane hγ hθ E.field, given_inf hγ hw E.field] with ω h1 h2 h3 h4 c
    exact ⟨h1.2.1 ▸ h2 c, h3 c, h4 c⟩
  · have hp : IsProbabilityMeasure (wpLaw (γ ^ 2) (w - 2) 0) := (Lib.N73_1Fin.wp_law (ρ := w - 2) 0 hk0 (by linarith)).1
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hR,
      cone_null_prod (A := fun a : PlaneRay => {z | z⁻¹ ∈ raySet a}) hγ w measurableSet_inray (hR.mono fun _ h => h.2.2.2),
      cone_null_prod (A := raySet) hγ w measurableSet_ray (hR.mono fun _ h => h.2.2.1)] with p h1 h2 h3
    exact ⟨h1.2.1 ▸ h2, h1.1 ▸ h3⟩

end MoT.S08K
