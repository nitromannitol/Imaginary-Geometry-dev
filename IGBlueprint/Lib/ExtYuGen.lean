import IGBlueprint.Lib.ExtYuRigid
import IGBlueprint.Lib.ExtYuTwoMeans
import IGBlueprint.Lib.ExtYuOrder
import IGBlueprint.Lib.ExtYuArm
import IGBlueprint.Lib.N5_2FinL
import IGBlueprint.Lib.N5_3FinArms
import InteractingSLE.Spec.Seal.Final
import InteractingSLE.Spec.Supplement.S9DCuts

/-!
# Two flow lines from the origin with different angles

They are ordered and the right one is off the left one on a dense set of times.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (chiC)
open LQGMetric (DistOn)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint
open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField

theorem legal_between {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) {b : Steps} (hb : b.valid) {θ₁ θ₂ θ : ℝ}
    (h1 : (b.word κ 0 θ₁).legal) (h2 : (b.word κ 0 θ₂).legal) (l1 : θ₁ ≤ θ) (l2 : θ ≤ θ₂) :
    (b.word κ 0 θ).legal := by
  have hχ : 0 < chi κ := Sec4.chiC_pos hκ hκ4
  have hl : 0 < lam κ := Sec4.sleLambda_pos hκ
  refine ⟨N5_2.word_ordered b κ 0 θ, fun s r hr => ?_⟩
  have e0 := N5_2Fin.cum_out hκ hb 0 θ s hr
  have e1 := N5_2Fin.cum_out hκ hb 0 θ₁ s hr
  have e2 := N5_2Fin.cum_out hκ hb 0 θ₂ s hr
  have g1 := h1.2 s r hr
  have g2 := h2.2 s r hr
  have m1 : θ₁ * chi κ ≤ θ * chi κ := mul_le_mul_of_nonneg_right l1 hχ.le
  have m2 : θ * chi κ ≤ θ₂ * chi κ := mul_le_mul_of_nonneg_right l2 hχ.le
  cases s
  · simp only [Side.sign] at e0 e1 e2
    have : lam κ * (b.word κ 0 θ₂).cum .left r ≤ lam κ * (b.word κ 0 θ).cum .left r := by nlinarith
    exact g2.trans_le (le_of_mul_le_mul_left this hl)
  · simp only [Side.sign] at e0 e1 e2
    have : lam κ * (b.word κ 0 θ₁).cum .right r ≤ lam κ * (b.word κ 0 θ).cum .right r := by nlinarith
    exact g1.trans_le (le_of_mul_le_mul_left this hl)

/-- The angles at which two lines may share an arc are exceptional. -/
theorem exists_good_angle {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) {θ₁ θ₂ : ℝ} (h : θ₁ < θ₂) :
    ∃ θ ∈ Ioo θ₁ θ₂, ∀ (e₁ e₂ : Side) (n : ℤ),
      (e₁.sign - e₂.sign) * lam κ + chi κ * (2 * π * n) ≠ (θ₁ - θ) * chiC κ := by
  have hχ : 0 < chiC κ := Sec4.chiC_pos hκ hκ4
  set F : Side × Side × ℤ → ℝ := fun x =>
    θ₁ - ((x.1.sign - x.2.1.sign) * lam κ + chi κ * (2 * π * x.2.2)) / chiC κ with hF
  have : Countable Side := by
    have : Finite Side := Finite.of_injective (fun s : Side => s.select true false) (by
      intro a b h; cases a <;> cases b <;> simp_all [Side.select])
    infer_instance
  have hc : (range F).Countable := countable_range F
  obtain ⟨θ, hn, hθ⟩ := (hc.dense_compl ℝ).exists_between h
  refine ⟨θ, hθ, fun e₁ e₂ n he => hn ⟨(e₁, e₂, n), ?_⟩⟩
  simp only [hF]
  rw [he, mul_div_cancel_right₀ _ hχ.ne']; ring

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Two lines of generic angles do not share an arc. -/
theorem ae_generic {κ θ₁ θ₂ : ℝ} {b : Steps} {h : Ω → HField} {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}
    (hκ : 0 < κ) (hκ4 : κ < 4) (hb : b.valid) (hleg₁ : (b.word κ 0 θ₁).legal) (hleg₂ : (b.word κ 0 θ₂).legal)
    (hh : IsGFFWithBoundaryData P h b.value b.changes) (hη₁ : IsFlowLine κ b.value b.changes 0 θ₁ P h η₁ ζ₁)
    (hη₂ : IsFlowLine κ b.value b.changes 0 θ₂ P h η₂ ζ₂)
    {u₀ : ℂ → ℝ} (hu₀ : IsBoundedHarmonicExtension b.value b.changes u₀)
    (hgen : ∀ (e₁ e₂ : Side) (n : ℤ),
      (e₁.sign - e₂.sign) * lam κ + chi κ * (2 * π * n) ≠ (θ₁ - θ₂) * chiC κ) :
    ∀ᵐ ω ∂P, ∀ (z₀ : ℂ) (r : ℝ), z₀ ∈ QuantumZipper.H → 0 < r → z₀ ∈ range (η₁ ω) →
      range (η₁ ω) ∩ ball z₀ r = range (η₂ ω) ∩ ball z₀ r → False := by
  have hX0 := Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu₀
  obtain ⟨α₁, M₁, c₁, m₁, g₁, s₁, i₁, p₁, l₁⟩ := exists_arm hκ hκ4 hb hleg₁ hh hη₁ hu₀
  obtain ⟨α₂, M₂, c₂, m₂, g₂, s₂, i₂, p₂, l₂⟩ := exists_arm hκ hκ4 hb hleg₂ hh hη₂ hu₀
  have hord : ordinary κ := ⟨hκ, hκ4.le⟩
  have q₁ := ae_of_ae_map l₁.1 (by rw [l₁.2]; exact p₁)
  have q₂ := ae_of_ae_map l₂.1 (by rw [l₂.2]; exact p₂)
  have q₃ := ae_of_ae_map l₁.1 (by rw [l₁.2]; exact N5_3Fin.legal_good hord hleg₁)
  have q₄ := ae_of_ae_map l₂.1 (by rw [l₂.2]; exact (n4_5 κ _ hord (N5_2.ready_of_legal hleg₂)).2.2 hleg₂)
  filter_upwards [g₁, g₂, q₁, q₂, q₃, q₄, two_means hX0 s₁ s₂ hu₀.1 i₁ i₂] with ω a₁ a₂ r₁ r₂ r₃ r₄ r₅ z₀ r hz hr hzR hag
  obtain ⟨t1, e1, k1, -, w1⟩ := a₁
  obtain ⟨t2, e2, k2, -, w2⟩ := a₂
  have f1 : (codeCurve (α₁ ω)).finiteTrace = range (η₁ ω) := by rw [w1, t1, finiteTrace_ct k1]
  have f2 : (codeCurve (α₂ ω)).finiteTrace = range (η₂ ω) := by rw [w2, t2, finiteTrace_ct k2]
  have v1 : traceH α₁ ω = range (η₁ ω) ∩ QuantumZipper.H := by unfold traceH; rw [e1]; rfl
  have v2 : traceH α₂ ω = range (η₂ ω) ∩ QuantumZipper.H := by unfold traceH; rw [e2]; rfl
  have hlim := r₅ z₀ r hr (by rw [v1]; exact ⟨hzR, hz⟩) (by
    rw [v1, v2, inter_right_comm, hag, inter_right_comm])
  have hset : QuantumZipper.H \ (traceH α₁ ω ∪ traceH α₂ ω) =
      QuantumZipper.H \ ((codeCurve (α₁ ω)).finiteTrace ∪ (codeCurve (α₂ ω)).finiteTrace) := by
    rw [v1, v2, f1, f2]; ext z
    simp only [Set.mem_sdiff, mem_union, mem_inter_iff]; tauto
  rw [hset] at hlim
  have hlim' : Tendsto (fun z => M₁ (codeCurve (α₁ ω)) z - M₂ (codeCurve (α₂ ω)) z)
      (𝓝[QuantumZipper.H \ ((codeCurve (α₁ ω)).finiteTrace ∪ (codeCurve (α₂ ω)).finiteTrace)] z₀) (𝓝 ((θ₁ - θ₂) * chiC κ)) := by
    have := hlim.add_const ((θ₁ - θ₂) * chiC κ)
    rw [zero_add] at this
    refine this.congr fun z => ?_
    ring
  obtain ⟨d₁, d₂, n, hn⟩ := angle_rigid r₃ r₄ hz (by
    have : z₀ ∈ (codeCurve (α₁ ω)).finiteTrace := by rw [f1]; exact hzR
    exact this) hr (by rw [f1, f2]; exact hag) r₁ r₂ hlim'
  exact hgen d₁ d₂ n hn

/-- **The order of two flow lines and the absence of common arcs.** -/
theorem ae_ordered {κ θ₁ θ₂ : ℝ} {b : Steps} {h : Ω → HField} {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}
    (hκ : 0 < κ) (hκ4 : κ < 4) (hb : b.valid) (hθ : θ₁ < θ₂) (hleg₁ : (b.word κ 0 θ₁).legal)
    (hleg₂ : (b.word κ 0 θ₂).legal) (hh : IsGFFWithBoundaryData P h b.value b.changes)
    (hη₁ : IsFlowLine κ b.value b.changes 0 θ₁ P h η₁ ζ₁) (hη₂ : IsFlowLine κ b.value b.changes 0 θ₂ P h η₂ ζ₂)
    {u₀ : ℂ → ℝ} (hu₀ : IsBoundedHarmonicExtension b.value b.changes u₀) :
    ∀ᵐ ω ∂P, range (η₂ ω) ⊆ closedLeftSide (η₁ ω) ∧
      ∀ a c : ℝ≥0, a < c → ∃ t ∈ Ioo a c, η₁ ω t ∈ QuantumZipper.H \ range (η₂ ω) := by
  obtain ⟨θ, hθ', hgen⟩ := exists_good_angle hκ hκ4 hθ
  have hleg := legal_between hκ hκ4 hb hleg₁ hleg₂ hθ'.1.le hθ'.2.le
  obtain ⟨η, ζ, hη⟩ := N7_1L.exists_isFlowLine_pos hκ hb (x := 0) (θ := θ) hh
  have hord : ∀ {a₁ a₂ : ℝ} {γ₁ γ₂ : Ω → ℝ≥0 → ℂ} {l₁ l₂ : Ω → ℝ≥0∞}, a₁ < a₂ →
      IsFlowLine κ b.value b.changes 0 a₁ P h γ₁ l₁ → IsFlowLine κ b.value b.changes 0 a₂ P h γ₂ l₂ →
      ∀ᵐ ω ∂P, ∀ a c : ℝ≥0, (a : ℝ≥0∞) < l₁ ω → (c : ℝ≥0∞) < l₂ ω →
        HasOrderedProperCompletions (γ₁ ω) a (γ₂ ω) c := fun ha h1 h2 =>
    (Seal.Final.IsFlowLine_stays_right_of_lt hκ hκ4 hb le_rfl ha hh h1 h2).1
  obtain ⟨_, _, _, _, g₁, _⟩ := exists_arm hκ hκ4 hb hleg₁ hh hη₁ hu₀
  obtain ⟨_, _, _, _, g₂, _⟩ := exists_arm hκ hκ4 hb hleg₂ hh hη₂ hu₀
  obtain ⟨_, _, _, _, g, _⟩ := exists_arm hκ hκ4 hb hleg hh hη hu₀
  filter_upwards [g₁, g₂, g, hord hθ hη₁ hη₂, hord hθ'.1 hη₁ hη, hord hθ'.2 hη hη₂,
    ae_generic hκ hκ4 hb hleg₁ hleg hh hη₁ hη hu₀ hgen, Supp9D.ae_exists_mem_H_of_isFlowLine hη₁]
    with ω ⟨t1, _, k1, z1, _⟩ ⟨t2, _, k2, z2, _⟩ ⟨t, _, k, z, _⟩ o12 o1 o2 hno hreal
  have hlt : ∀ a : ℝ≥0, (a : ℝ≥0∞) < ⊤ := fun a => ENNReal.coe_lt_top
  rw [t1, t2] at o12
  rw [t1, t] at o1
  rw [t, t2] at o2
  rw [t1] at hreal
  have q1 := order_complete k1 k z1 z fun a c => o1 a c (hlt _) (hlt _)
  have q2 := order_complete k k2 z z2 fun a c => o2 a c (hlt _) (hlt _)
  refine ⟨order_complete k1 k2 z1 z2 fun a c => o12 a c (hlt _) (hlt _), fun a c hac => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs, hsH⟩ := hreal a c hac (hlt _)
  have hop : IsOpen (Ioo a c ∩ η₁ ω ⁻¹' QuantumZipper.H) := isOpen_Ioo.inter (QuantumZipper.isOpen_H.preimage k1.1)
  obtain ⟨v, hsv, hv⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show s < s + 1 by simp)).1
    (nhdsWithin_le_nhds (hop.mem_nhds ⟨hs, hsH⟩))
  have hsub : ∀ t ∈ Ioo s v, η₁ ω t ∈ range (η ω) := fun t ht => by
    obtain ⟨h1, h2⟩ := hv ht
    have h3 : η₁ ω t ∈ range (η₂ ω) := by
      by_contra h4
      exact hcon t h1 ⟨h2, h4⟩
    exact mem_middle k k1 z z1 q2 q1 h2 h3 ⟨t, rfl⟩
  obtain ⟨t', ht', r, hr, hag⟩ := local_agree k1 k hsv hsub
  exact hno _ r (hv ht').2 hr ⟨t', rfl⟩ hag

end IGBlueprint.Lib.ExtYu
