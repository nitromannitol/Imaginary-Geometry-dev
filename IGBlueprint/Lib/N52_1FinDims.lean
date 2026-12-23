import IGBlueprint.Lib.N52_1FinThick
import IGBlueprint.Lib.N27_4FinTime
import IGBlueprint.Lib.N27_4FinScene
import InteractingSLE.Spec.Dimension.Transfer

/-!
# Node 52.1: the common points of two flow lines

`dims_of_front`: the dimensions behind the first contact, carried to the two lines by the chart. `ae_dims`: they hold for two
lines whose data are constant outside their roots.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N27_4Fin InteractingSLE InteractingSLE.Restart
open InteractingSLE.Supp9B
open QuantumZipper (Hbar)

/-- The common points of `Γ` and `Δ` have dimension `d`, also near the first one. -/
structure Dims (Γ Δ : ℝ≥0 → ℂ) (s₀ t₀ : ℝ≥0) (d : ℝ) : Prop where
  meet : Γ s₀ = Δ t₀
  first : ∀ s t, Γ s = Δ t → s₀ ≤ s ∧ t₀ ≤ t
  up : dimH {z | ∃ s t, Γ s = z ∧ Δ t = z} ≤ ENNReal.ofReal d
  low : ∀ ε > 0, ENNReal.ofReal d ≤ dimH {z | ∃ s t, s < s₀ + ε ∧ t < t₀ + ε ∧ Γ s = z ∧ Δ t = z}

theorem Dims.symm {Γ Δ : ℝ≥0 → ℂ} {s₀ t₀ : ℝ≥0} {d : ℝ} (h : Dims Γ Δ s₀ t₀ d) : Dims Δ Γ t₀ s₀ d := by
  refine ⟨h.meet.symm, fun s t e => (h.first t s e.symm).symm, ?_, fun ε hε => ?_⟩
  · refine (dimH_mono ?_).trans h.up
    rintro z ⟨s, t, h1, h2⟩; exact ⟨t, s, h2, h1⟩
  · refine (h.low ε hε).trans (dimH_mono ?_)
    rintro z ⟨s, t, h1, h2, h3, h4⟩; exact ⟨t, s, h2, h1, h4, h3⟩

/-- A proper simple curve comes back near `Γ s₀` only near the time `s₀`. -/
theorem proper_near {Γ : ℝ≥0 → ℂ} (h : IsProperCurve Γ) (s₀ : ℝ≥0) {N : Set ℝ≥0} (hN : N ∈ 𝓝 s₀) :
    ∃ r > 0, ∀ s, dist (Γ s) (Γ s₀) < r → s ∈ N := by
  have h1 := far_embedding h.1 h.2.1 h.2.2.2
  rw [h1.isInducing.nhds_eq_comap, Filter.mem_comap] at hN
  obtain ⟨V, hV, h2⟩ := hN
  obtain ⟨r, hr, h3⟩ := Metric.mem_nhds_iff.1 hV
  exact ⟨r, hr, fun s hs => h2 (h3 hs)⟩

theorem trace_inner {A : Curve} (hA : halfChord A) (hm : ∀ x : ℝ, x ≠ 0 → realPt x ∉ A.trace) {z : ℂ}
    (hz : z ∈ A.finiteTrace) (h0 : z ≠ 0) : z ∈ QuantumZipper.H := by
  refine lt_of_le_of_ne (show (0 : ℝ) ≤ z.im from finite_bar hA hz) fun h1 => ?_
  have h2 : z = (z.re : ℂ) := Complex.ext (Complex.ofReal_re _).symm (h1.symm.trans (Complex.ofReal_im _).symm)
  refine hm z.re (fun h3 => h0 (by rw [h2, h3, Complex.ofReal_zero])) ?_
  show pt ((z.re : ℝ) : ℂ) ∈ A.trace
  rw [← h2]; exact hz

theorem dims_of_front {e : Side} {Γ Δ : ℝ≥0 → ℂ} {xa xb : ℝ} {ψ : ℂ → ℂ} {α : ℂ → ℝ} {s₀ t₀ : ℝ≥0} {K : Set ℂ}
    {A B : Curve} {d : ℝ} (hF : Front e Γ Δ xa xb ψ s₀ t₀ K A B) (hP : Plate ψ α) (hT : Thick A B d) :
    Dims Γ Δ s₀ t₀ d := by
  have hoH : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  refine ⟨hF.meet, hF.first, ?_, fun ε hε => ?_⟩
  · have h1 : {z | ∃ s t, Γ s = z ∧ Δ t = z} ⊆
        {Γ s₀} ∪ ψ '' (A.finiteTrace ∩ B.finiteTrace ∩ QuantumZipper.H) := by
      rintro z ⟨s, t, rfl, h2⟩
      obtain ⟨h3, h4⟩ := hF.first s t h2.symm
      obtain ⟨a, ha, ea⟩ := hF.A.2 s h3
      obtain ⟨b, hb, eb⟩ := hF.B.2 t h4
      by_cases ha0 : a = 0
      · left; rw [← ea, ha0, hF.zero]; rfl
      by_cases hb0 : b = 0
      · left; rw [← h2, ← eb, hb0, hF.zero]; rfl
      have h5 := trace_inner hT.halfA hT.missA ha ha0
      have h6 := trace_inner hT.halfB hT.missB hb hb0
      have h7 := hP.inj h5 h6 (by rw [ea, eb, h2])
      exact Or.inr ⟨a, ⟨⟨ha, h7 ▸ hb⟩, h5⟩, ea⟩
    refine (dimH_mono h1).trans ?_
    rw [dimH_union, dimH_singleton, max_eq_right zero_le]
    exact (Dimension.dimH_image_le_of_differentiableOn hoH hP.hol inter_subset_right).trans hT.up
  · have hsn : {s : ℝ≥0 | s < s₀ + ε} ∈ 𝓝 s₀ := isOpen_Iio.mem_nhds (lt_add_of_pos_right _ hε)
    have htn : {t : ℝ≥0 | t < t₀ + ε} ∈ 𝓝 t₀ := isOpen_Iio.mem_nhds (lt_add_of_pos_right _ hε)
    obtain ⟨r₁, hr₁, h1⟩ := proper_near hF.Γp s₀ hsn
    obtain ⟨r₂, hr₂, h2⟩ := proper_near hF.Δp t₀ htn
    have h0 : (0 : ℂ) ∈ Hbar := by show (0 : ℝ) ≤ (0 : ℂ).im; simp
    obtain ⟨r, hr, h3⟩ := Metric.continuousWithinAt_iff.1 (hP.cont 0 h0) (min r₁ r₂) (lt_min hr₁ hr₂)
    set S := A.finiteTrace ∩ B.finiteTrace ∩ (QuantumZipper.H ∩ ball 0 r) with hS
    have hSH : S ⊆ QuantumZipper.H := fun z hz => hz.2.1
    have h4 : ψ '' S ⊆ {z | ∃ s t, s < s₀ + ε ∧ t < t₀ + ε ∧ Γ s = z ∧ Δ t = z} := by
      rintro _ ⟨z, ⟨⟨ha, hb⟩, hz, hzr⟩, rfl⟩
      obtain ⟨s, -, es⟩ := hF.A.1 z ha
      obtain ⟨t, -, et⟩ := hF.B.1 z hb
      have h5 := h3 (show z ∈ Hbar from le_of_lt (α := ℝ) hz) hzr
      rw [hF.zero] at h5
      refine ⟨s, t, h1 s ?_, h2 t ?_, es.symm, et.symm⟩
      · rw [← es]; exact h5.trans_le (min_le_left _ _)
      · rw [← et, ← hF.meet]; exact h5.trans_le (min_le_right _ _)
    refine (hT.low r hr).trans (le_trans ?_ (dimH_mono h4))
    have hU : IsOpen (ψ '' QuantumZipper.H) := N3_2.open_upper_image hP.hol hP.inj
    have h5 := Dimension.dimH_image_le_of_differentiableOn hU
      (QuantumZipper.CA.differentiableOn_univalentOPH_symm hoH hP.hol hP.inj) (image_mono hSH)
    rw [image_image] at h5
    refine le_trans (le_of_eq (congrArg dimH ?_)) h5
    symm
    exact (image_congr fun z hz => QuantumZipper.CA.univalentOPH_symm_apply_apply hoH hP.hol hP.inj (hSH hz)).trans
      (image_id S)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ae_dims {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {x₂ x₁ θ₁ θ₂ : ℝ} (hx : x₂ < x₁)
    (hθ : θ₁ < θ₂) (hc : (θ₂ - θ₁) * chi k / lam k - 2 < k / 2 - 2) (hl : ∀ y < x₂, b.value y = -lam k - θ₂ * chi k)
    (hr : ∀ y > x₁, b.value y = lam k - θ₁ * chi k) (w₂ : (b.word k x₂ θ₂).legal)
    (w₁ : (b.word k x₁ θ₁).legal) {h : Ω → HField} (hh : IsGFFWithBoundaryData P h b.value b.changes)
    {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞} (hη₁ : IsFlowLine k b.value b.changes x₁ θ₁ P h η₁ ζ₁)
    (hη₂ : IsFlowLine k b.value b.changes x₂ θ₂ P h η₂ ζ₂) :
    ∀ᵐ ω ∂P, (∃ s t, η₁ ω s = η₂ ω t) → ∃ s₀ t₀, Dims (η₁ ω) (η₂ ω) s₀ t₀
      (ExtMillerWu.dI k ((θ₂ - θ₁) * chi k / lam k - 2)) := by
  obtain ⟨d, hd, γ₁, γ₂, U₁, U₂, e1, e2, hae, -, -, -, -, c1, c2, mE, hclock, hlaw⟩ :=
    exists_contact_pair hk.1 hk.2 hb hx (by linarith [Real.pi_pos]) hl hr hh hη₁ hη₂
  have n₂ := ae_nice hk hb hh (N5_2.ready_of_legal w₂) hη₂
  have n₁ := ae_nice hk hb hh (N5_2.ready_of_legal w₁) hη₁
  have f₂ := ae_full hk hb hh w₂ hη₂
  have f₁ := ae_full hk hb hh w₁ hη₁
  have key := ae_of_cond (P := P) mE fun h0 => by
    have : IsProbabilityMeasure (P[|meetSet d]) := cond_isProbabilityMeasure h0
    exact ae_thick hk hθ hc (hlaw h0).1 (hlaw h0).2
  filter_upwards [hae, hclock, f₁, f₂, n₁, n₂, key] with ω h1 h2 h3 h4 g3 g4 h9 ⟨s, t, hst⟩
  have a1 : d.η₁ ω = η₁ ω := funext fun s => h1.2.1 s (by rw [h3.1]; exact le_top)
  have a2 : d.η₂ ω = η₂ ω := funext fun s => h1.2.2 s (by rw [h4.1]; exact le_top)
  have h6 : ω ∈ d.E := ⟨h1.1, s, t, by rw [e1, e2, h3.1, h4.1, a1, a2]; exact ⟨le_top, le_top, hst⟩⟩
  have h7 := hd.isFirstContact h6
  rw [a1, a2, e1, e2] at h7
  have h8 := h2 _ _ h7 (by rw [h3.1]; exact ENNReal.coe_lt_top) (by rw [h4.1]; exact ENNReal.coe_lt_top)
  rw [h3.1, h4.1] at h7 h8
  obtain ⟨h5, hfc⟩ := h8
  obtain ⟨c, c', q1, q2, q3, q4, q5, q6, q7, q8⟩ := id hfc
  have hO := contact_outer' hd h6
  obtain ⟨-, hC⟩ := hd.isFirstContactChart h6
  have hF : Front .left (η₁ ω) (η₂ ω) x₁ x₂ (d.inv ω) (d.s₀ ω) (d.t₀ ω) (d.K ω) (completedTrace (γ₁ ω) (U₁ ω))
      (completedTrace (γ₂ ω) (U₂ ω)) :=
    { Γ0 := g3.zero, Δ0 := g4.zero, Γp := h3.2.1, Δp := h4.2.1
      pre := by rw [PairData.K_of_mem h6, a1, a2]; rfl
      zero := by rw [← a1]; exact hC.2.2.2.2.2.2.2.2.1
      meet := h7.2.2.1
      first := fun s t hst => h7.2.2.2 s t le_top le_top hst
      A := clock_trace (c1 ω) q1 q2 q5 q7 h3.2.1.2.2.2 hO.near
      B := clock_trace (c2 ω) q3 q4 q6 q8 h4.2.1.2.2.2 hO.near }
  exact ⟨_, _, dims_of_front hF (contact_plate hd h6) (h9 h5)⟩

end IGBlueprint.Lib.N52_1Fin
