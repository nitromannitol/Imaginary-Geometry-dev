import IGBlueprint.Lib.ExtMillerWuPos

/-!
# Miller–Wu, intersection dimension: the times at which boundary points are hit
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory TopologicalSpace
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- The right side of an integrated path is path data of a one-force process. -/
theorem pth_of_path {κ ρ : ℝ} {nL : ℕ} {xL ρL : Fin nL → ℝ} {w v : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ}
    {b : ℝ≥0 → ℝ} (hwc : Continuous w) (hvc : Continuous v)
    (hp : IsIntegratedSLEPath κ xL (fun _ : Fin 1 => (0 : ℝ)) ρL (fun _ : Fin 1 => ρ) w vL
      (fun _ t => v t) b ⊤) :
    Pth (fun s => w s.toNNReal) (fun s => v s.toNNReal - w s.toNNReal) (fun s => v s.toNNReal) := by
  obtain ⟨hw0, -, hv0, -, -, -, -, -, hRle, -, -, hint, -, -, hReq, -, hnull, -⟩ := hp
  have hv0' : v 0 = 0 := hv0 0
  refine ⟨hwc.comp continuous_real_toNNReal, (hvc.comp continuous_real_toNNReal).sub
    (hwc.comp continuous_real_toNNReal), fun s => sub_nonneg.2 (hRle s.toNNReal ENNReal.coe_lt_top 0),
    by simp [hw0, hv0'], fun s _ => by ring, fun s hs => ?_, fun s hs => ?_, ?_⟩
  · have h3 := hReq s.toNNReal ENNReal.coe_lt_top 0
    simp only [zero_add, Real.coe_toNNReal s hs] at h3
    exact h3
  · have := hint s.toNNReal ENNReal.coe_lt_top 0
    rw [Real.coe_toNNReal s hs] at this
    refine (this.const_mul (-2)).congr fun r _ => ?_
    show -2 * (w r.toNNReal - v r.toNNReal)⁻¹ = _
    rw [← neg_sub (v r.toNNReal), inv_neg, div_eq_mul_inv]; ring
  · refine measure_mono_null (fun r hr => ?_) (hnull 0)
    exact ⟨hr.1, ENNReal.coe_lt_top, (sub_eq_zero.1 hr.2).symm⟩

/-- The boundary points hit to the right of `0`, read from the flow. -/
def Hs (w : ℝ → ℝ) : Set ℝ :=
  {x | 0 < x ∧ ∀ y, x < y → ∃ s : ℝ≥0, Alive w y s ∧ ¬ Alive w x s}

/-- `x` is hit at time `t`. -/
def Eat (w : ℝ → ℝ) (x : ℝ) (t : ℝ≥0) : Prop :=
  ¬ Alive w x t ∧ ∀ y, x < y → Alive w y t

theorem Eat.unique {w : ℝ → ℝ} {x y : ℝ} {t : ℝ≥0} (h : Eat w x t) (h' : Eat w y t) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd (h.2 y h1) h'.1
  · exact h1
  · exact absurd (h'.2 x h1) h.1

/-- A living point lives a bit longer. -/
theorem alive_open {w : ℝ → ℝ} (hw : Continuous w) {x t : ℝ} (ht : 0 ≤ t) (h : Alive w x t) :
    ∃ t', t < t' ∧ Alive w x t' := by
  obtain ⟨δ, hδ, hr⟩ := exists_reg hw h ht
  have hδ2 : 0 < δ / 2 := by positivity
  have hr2 := hr.of_le hw hδ hδ2 (by linarith)
  have hc := continuous_fl hw hδ2 x
  have htm : t ∈ Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  have h1 : δ / 2 < fl w (δ / 2) x t := by
    rw [hr2.fl_cflow hw hδ2 htm, ← hr.fl_cflow hw hδ htm]
    linarith [le_fl w δ x t]
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1 ((hc.tendsto t).eventually_const_lt h1)
  refine ⟨t + η / 2, by linarith, Reg.alive hw hδ2 (δ := δ / 2) fun s hs => ?_⟩
  rcases le_total s t with hst | hst
  · exact hr2 s ⟨hs.1, hst⟩
  · have := hb (y := s) (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)]; linarith [hs.2])
    rw [fl, max_eq_left hs.1] at this
    exact ((lt_max_iff.1 this).resolve_right (lt_irrefl _)).le

/-- A hit point has a hitting time. -/
theorem exists_eat {w : ℝ → ℝ} (hw : Continuous w) (hw0 : w 0 = 0) {x : ℝ} (hx : x ∈ Hs w) :
    ∃ t : ℝ≥0, 0 < t ∧ Eat w x t ∧ ∀ s : ℝ, 0 ≤ s → s < t → Alive w x s := by
  set D : Set ℝ := {s | 0 ≤ s ∧ ¬ Alive w x s} with hD
  have hne : D.Nonempty := by
    obtain ⟨s, -, h⟩ := hx.2 (x + 1) (by linarith)
    exact ⟨s, s.coe_nonneg, h⟩
  have hbd : BddBelow D := ⟨0, fun s hs => hs.1⟩
  have ht0 : 0 ≤ sInf D := le_csInf hne fun s hs => hs.1
  have hal : ∀ s : ℝ, 0 ≤ s → s < sInf D → Alive w x s := fun s hs hst => by
    by_contra h
    exact absurd (csInf_le hbd ⟨hs, h⟩) (not_le.2 hst)
  have hna : ¬ Alive w x (sInf D) := fun h => by
    obtain ⟨t', h1, h2⟩ := alive_open hw ht0 h
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne h1
    exact hs.2 (h2.mono hst.le)
  have ht : 0 < sInf D := by
    refine lt_of_le_of_ne ht0 fun h0 => hna ?_
    rw [← h0]
    refine alive_of_forall_lt hw le_rfl fun s hs => ?_
    have : s = 0 := le_antisymm hs.2 hs.1
    rw [this, hw0]; exact hx.1
  refine ⟨⟨sInf D, ht0⟩, ht, ⟨hna, fun y hy => ?_⟩, hal⟩
  obtain ⟨s, h1, h2⟩ := hx.2 y hy
  exact h1.mono (csInf_le hbd ⟨s.coe_nonneg, h2⟩)

/-- **The right gap closes when a point is hit.** -/
theorem gap_zero {w T V : ℝ → ℝ} (hp : Pth w T V) {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : 0 < t)
    (h : ¬ Alive w x t) (hal : ∀ s : ℝ, 0 ≤ s → s < t → Alive w x s) : T t = 0 := by
  by_contra hne
  have hT : 0 < T t := lt_of_le_of_ne (hp.Tnn t) (Ne.symm hne)
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1
    ((hp.Tc.tendsto t).eventually_const_lt (half_lt_self hT))
  set t₁ := max 0 (t - η / 2) with ht₁
  have ht₁0 : 0 ≤ t₁ := le_max_left _ _
  have ht₁t : t₁ < t := max_lt ht (by linarith)
  obtain ⟨δ₁, hδ₁, hr₁⟩ := exists_reg hp.wc (hal t₁ ht₁0 ht₁t) ht₁0
  set δ := min δ₁ (T t / 2) with hδd
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  have hlow : ∀ s, 0 ≤ s → s < t → δ ≤ cflow w x s := fun s hs hst => by
    have hal' := hal s hs hst
    obtain ⟨δ₂, hδ₂, hr₂⟩ := exists_reg hp.wc hal' hs
    have hsm : s ∈ Icc 0 s := ⟨hs, le_rfl⟩
    rcases le_total s t₁ with h1 | h1
    · have hsm' : s ∈ Icc 0 t₁ := ⟨hs, h1⟩
      rw [← hr₁.fl_cflow hp.wc hδ₁ hsm']
      exact (min_le_left _ _).trans (le_fl _ _ _ _)
    · have h2 := hr₂.T_lt hp hδ₂ hx hsm
      rw [hr₂.fl_cflow hp.wc hδ₂ hsm] at h2
      have h3 := hb (y := s) (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hst)]
        have := (le_max_right 0 (t - η / 2)).trans h1
        linarith)
      exact (min_le_right _ _).trans (h3.le.trans h2.le)
  have hreg : ∀ s, 0 ≤ s → s < t → δ ≤ regFlow w δ x s := fun s hs hst => by
    obtain ⟨δ₂, hδ₂, hr₂⟩ := exists_reg hp.wc (hal s hs hst) hs
    have h1 := (isPosSol_regFlow hp.wc hδ₂ hr₂).eqOn_regFlow hp.wc hδ hs fun r hr => by
      rw [← cflow_eq_regFlow hp.wc hδ₂ hr₂ hr]
      exact hlow r hr.1 (hr.2.trans_lt hst)
    rw [h1 ⟨hs, le_rfl⟩, ← cflow_eq_regFlow hp.wc hδ₂ hr₂ ⟨hs, le_rfl⟩]
    exact hlow s hs hst
  refine h (Reg.alive hp.wc hδ (δ := δ) fun s hs => ?_)
  rcases hs.2.lt_or_eq with h1 | h1
  · exact hreg s hs.1 h1
  · subst h1
    have hc := (continuousOn_regFlow hp.wc hδ x).mono (Icc_subset_Ici_self : Icc 0 s ⊆ Ici 0)
    have : (𝓝[Ico 0 s] s).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht.ne]
      exact ⟨ht.le, le_rfl⟩
    refine ge_of_tendsto ((hc s ⟨ht.le, le_rfl⟩).mono Ico_subset_Icc_self) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using hreg r hr.1 hr.2

end IGBlueprint.Lib.ExtMillerWu
