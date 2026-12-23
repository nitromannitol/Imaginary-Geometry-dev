import IGBlueprint.Lib.N65_1FinGeoLat
import IGBlueprint.Lib.N65_1FinGeoChB
import IGBlueprint.Lib.N64_3FinCha
import IGBlueprint.Lib.N60_3FinFsh

/-!
# Node 65.1, `GeoStep`: the chart of the cell runs along the front (`reach_face`)

The front of a late comparison is, after the exchange, a part of the past, so the chart of the cell does not meet it (`front_past`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_3Fin (Late arm)
open IGBlueprint.Fusion (old)
open QuantumZipper (Hbar)

variable {d : Fusion} {c : Candidate} {σ : Side} {y₀ y₁ ρ₀ T₁ : ℝ} {τ : ℝ → ℝ} {t : ℝ≥0}

theorem front_past (hG : N60_4Fin.Good d) (hc : Late d c t) (s : Side) : (c.front d.K d.w d.g s).trace ⊆ exchange '' (Fusion.past d).trace := by
  obtain ⟨W, hW⟩ := N60_4Fin.lifted hG.fused hc
  obtain ⟨χ, S⟩ := N60_4Fin.stopStep d hG.fused
  have hWo : (W s).trace ⊆ (old d).trace := (N60_4Fin.lifted_walk S hc.lt.le hW s).trans (image_mono fun x hx => ⟨hx.1, hx.2.trans (S.lt t hc.lt).le⟩)
  have holdc : ContinuousOn (coverIn d.u) (old d).trace := fun x hx => (lift_cont hG hx).continuousWithinAt
  rw [N60_3Fin.front_arm, N6_3Fin.map_trace_of N17_2Rev.continuous_exchange, show arm d c s = (W s).map (coverIn d.u) from hW.arm s,
    (N7_4Fin.map_facts' (holdc.mono hWo)).2.2]
  refine image_mono ?_
  rw [← hG.turn.2.1, (N7_4Fin.map_facts' holdc).2.2]
  exact image_mono hWo

theorem front_simple (hc : Late d c t) (s : Side) : (c.front d.K d.w d.g s).Simple := by obtain ⟨-, -, -, -, h, -⟩ := N60_3Fin.front_clock hc s; exact h

/-- The chart of the cell in the outward half-plane is finite on the closed half-plane. -/
theorem out_pt (hF : N60_3Fin.Fused d) (h0 : ∀ x : ℝ, Fusion.chart d (realPt x) ≠ pt 0) {z : ℂ} (hz : z ∈ Hbar) :
    outChart d (pt z) = pt (localCoord (outChart d) z) := by
  have h1 : Fusion.chart d (pt z) ≠ pt 0 := by
    rcases (show (0:ℝ) ≤ z.im from hz).eq_or_lt with h | h
    · rw [show z = ((z.re : ℝ) : ℂ) from Complex.ext (by simp) (by simp [← h])]; exact h0 _
    · intro e
      have h2 : pt (0:ℂ) ∈ half := e ▸ (N60_3Fin.cell_half d (hF.marked.2.1.1.2.2.1.mapsTo ⟨z, h, rfl⟩)).1
      exact N59_1Fin.real_not_half 0 (by rw [show realPt 0 = pt 0 from by rw [← Complex.ofReal_zero]; rfl]; exact h2)
  have h2 : outChart d (pt z) ≠ pole := fun e => h1 (by
    have : exchange (exchange (Fusion.chart d (pt z))) = exchange pole := congrArg exchange e
    rw [N3_2.exchange_exchange, N17_2Ends.exchange_pole] at this; exact this)
  show _ = pt (value (outChart d (pt z)))
  obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 h2
  rw [← hv]; rfl

theorem reach_mem (hR : Reach d c σ y₀ y₁ τ) (hρ₁ : ρ₀ ≤ σ.sign * (y₁ - y₀)) {y : ℝ} (hy : |y - y₀| ≤ ρ₀) : σ.sign * (y - y₁) ≤ 0 := by
  have h1 : σ.sign * (y - y₀) ≤ ρ₀ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, show |σ.sign| = 1 by cases σ <;> norm_num [Side.sign], one_mul]; exact hy
  nlinarith [mul_sub σ.sign y y₀, mul_sub σ.sign y y₁, mul_sub σ.sign y₁ y₀]

theorem sign_sq (σ : Side) : σ.sign * σ.sign = 1 := by cases σ <;> norm_num [Side.sign]

theorem end_abs {ρ : ℝ} (hρ : 0 ≤ ρ) : |y₀ - σ.sign * ρ - y₀| = ρ := by
  rw [sub_sub_cancel_left, abs_neg, abs_mul, show |σ.sign| = 1 by cases σ <;> norm_num [Side.sign], one_mul, abs_of_nonneg hρ]

theorem reach_cont (hF : N60_3Fin.Fused d) (hR : Reach d c σ y₀ y₁ τ) : ContinuousOn τ {y | σ.sign * (y - y₁) ≤ 0} := by
  obtain ⟨t, hc⟩ := hR.late
  exact N60_1Fin.time_cont (front_simple hc σ) (N17_2Rev.continuous_exchange.comp (N60_3Fin.bdry_cont hF)).continuousOn hR.run

/-- **The chart of the cell runs along the front.** -/
theorem reach_face (hG : N60_4Fin.Good d) (hCk : N51_1Fin.Tre.Ck d.u (Fusion.r d).W (Fusion.time d)) (h0 : ∀ x : ℝ, Fusion.chart d (realPt x) ≠ pt 0)
    (hR : Reach d c σ y₀ y₁ τ) (hρ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ σ.sign * (y₁ - y₀)) (hT₁ : τ (y₀ - σ.sign * ρ₀) ≤ T₁) :
    Face (c.front d.K d.w d.g σ) (localCoord (outChart d)) σ τ y₀ ρ₀ T₁ := by
  have hF := hG.fused'
  have hext := hF.marked.2.1
  obtain ⟨t, hc⟩ := hR.late
  have hv : ∀ {z : ℂ}, z ∈ Hbar → pt (localCoord (outChart d) z) = outChart d (pt z) := fun hz => (out_pt hF h0 hz).symm
  have hb : ∀ {z : ℂ}, z ∈ Hbar → pt z ∈ closure half := fun hz => N4_5.pt_mem_closure_half hz
  have hcell : ∀ {z : ℂ}, z ∈ H → Fusion.chart d (pt z) ∈ half \ (Fusion.past d).trace := fun hz => N60_3Fin.cell_half d (hext.1.2.2.1.mapsTo ⟨_, hz, rfl⟩)
  have hab : ∀ {y : ℝ}, |y - y₀| < ρ₀ → 0 < σ.sign * (y₁ - y) ∧ 0 < σ.sign * (y - (y₀ - σ.sign * ρ₀)) := fun {y} hy => by
    have h2 := abs_lt.1 hy
    have h3 := sign_sq σ
    have h4 : σ.sign * (y - (y₀ - σ.sign * ρ₀)) = σ.sign * (y - y₀) + ρ₀ := by linear_combination ρ₀ * h3
    have h5 : σ.sign * (y₁ - y) = σ.sign * (y₁ - y₀) - σ.sign * (y - y₀) := by ring
    rw [h4, h5]
    cases σ <;> simp only [Side.sign] at * <;> constructor <;> linarith
  have hmem := fun {y : ℝ} (hy : |y - y₀| < ρ₀) => reach_mem hR hρ₁ hy.le
  have hcont : ContinuousOn (outChart d) (closure half) := N17_2Rev.continuous_exchange.comp_continuousOn hext.2
  refine ⟨hρ, ?_, ?_, ?_, ?_, fun z hz hm => ?_, fun y hy => ⟨⟨?_, ?_⟩, ?_⟩, ?_, fun y y' hy hy' h => ?_⟩
  · refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 ?_
    exact (hcont.comp OnePoint.continuous_coe.continuousOn fun z hz => hb hz).congr fun z hz => hv hz
  · obtain ⟨-, -, -, -, hu, hm, -⟩ := N64_3Fin.chartStep d hCk
    intro z hz
    have hz' : pt z ∈ half := ⟨z, hz, rfl⟩
    refine (hu.2.2.2.2 z hz' fun e => ?_).differentiableWithinAt
    obtain ⟨w, -, hw⟩ := hm ⟨_, hz', rfl⟩
    exact OnePoint.coe_ne_infty w (hw.trans e)
  · intro z hz z' hz' e
    have h1 : outChart d (pt z) = outChart d (pt z') := by rw [← hv (N59_1Fin.H_sub hz), ← hv (N59_1Fin.H_sub hz'), e]
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn ⟨_, hz, rfl⟩ ⟨_, hz', rfl⟩ (N7_1C.exchange_injective h1))
  · intro z hz
    have h1 : outChart d (pt z) ∈ half := N47_2Fin.turn_exchange.maps (hcell hz).1
    rw [← hv (N59_1Fin.H_sub hz)] at h1
    obtain ⟨w, hw, e⟩ := h1
    rwa [← OnePoint.coe_injective e]
  · rw [hv (N59_1Fin.H_sub hz)] at hm
    obtain ⟨p, hp, e⟩ := front_past hG hc σ hm
    exact (hcell hz).2 (N7_1C.exchange_injective e ▸ hp)
  · refine ((hR.run y₁ (by simp)).1.1).trans_lt (hR.anti y y₁ ?_ (by simp))
    have := (hab hy).1; rw [mul_sub] at this ⊢; linarith
  · refine (hR.anti _ y ?_ (hmem hy)).trans_le hT₁
    have := (hab hy).2; rw [mul_sub] at this ⊢; linarith
  · rw [(hR.run y (hmem hy)).2, hv (N59_1Fin.real_mem y)]; rfl
  · exact (reach_cont hF hR).mono fun y hy => hmem (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  · exact hR.anti y y' (by rw [mul_sub]; linarith) (hmem hy')

/-- **The front is in the open half-plane at a dense set of times** before the last point reached. -/
theorem reach_dense (hF : N60_3Fin.Fused d) (hR : Reach d c σ y₀ y₁ τ) (hd : ∀ a b : ℝ, a < b → ∃ y ∈ Ioo a b, Fusion.chart d (realPt y) ∈ half) {y₂ : ℝ}
    (hy₂ : σ.sign * (y₂ - y₁) ≤ 0) (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ τ y₂) : ∃ t ∈ Ioo x y, (c.front d.K d.w d.g σ).run t ∈ half := by
  have hs : ∀ a b : ℝ, σ.sign * (a - b) = σ.sign * a - σ.sign * b := fun a b => mul_sub _ _ _
  rcases lt_or_ge x (τ y₁) with h | h
  · obtain ⟨t, h1, h2⟩ := exists_between (lt_min hxy h)
    exact ⟨t, ⟨h1, h2.trans_le (min_le_left _ _)⟩, hR.free t ⟨hx.trans h1.le, (h2.trans_le (min_le_right _ _)).le⟩⟩
  · have hc : ContinuousOn τ (uIcc y₁ y₂) := (reach_cont hF hR).mono fun a ha => by
      show σ.sign * (a - y₁) ≤ 0
      rcases mem_uIcc.1 ha with h1 | h1 <;> cases σ <;> simp only [Side.sign] at hy₂ ⊢ <;> linarith [h1.1, h1.2]
    have hsub := fun {a : ℝ} (ha : a ∈ uIcc y₁ y₂) => show σ.sign * (a - y₁) ≤ 0 by
      rcases mem_uIcc.1 ha with h1 | h1 <;> cases σ <;> simp only [Side.sign] at hy₂ ⊢ <;> linarith [h1.1, h1.2]
    have hI := intermediate_value_uIcc hc
    have h12 : τ y₁ ≤ τ y₂ := h.trans (hxy.le.trans hy)
    rw [uIcc_of_le h12] at hI
    obtain ⟨a, ha, rfl⟩ := hI ⟨h, hxy.le.trans hy⟩
    obtain ⟨b, hb, rfl⟩ := hI ⟨h.trans hxy.le, hy⟩
    have hab : σ.sign * (b - a) < 0 := by
      rcases lt_trichotomy (σ.sign * (b - a)) 0 with h1 | h1 | h1
      · exact h1
      · have : b = a := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (N7_3Fin.sign_ne σ))
        rw [this] at hxy; exact absurd hxy (lt_irrefl _)
      · have := hR.anti a b (by rw [hs] at h1 ⊢; linarith) (hsub hb); linarith
    have hne : a ≠ b := fun e => by rw [e, sub_self, mul_zero] at hab; exact lt_irrefl _ hab
    obtain ⟨v, hv, hvh⟩ := hd (min a b) (max a b) (min_lt_max.2 hne)
    have h1 : σ.sign * (b - v) < 0 ∧ σ.sign * (v - a) < 0 := by
      cases σ <;> simp only [Side.sign] at hab ⊢
      · have : a < b := by linarith
        rw [min_eq_left this.le, max_eq_right this.le] at hv; constructor <;> linarith [hv.1, hv.2]
      · have : b < a := by linarith
        rw [min_eq_right this.le, max_eq_left this.le] at hv; constructor <;> linarith [hv.1, hv.2]
    have h2 : σ.sign * (v - y₁) ≤ 0 := by have := hsub ha; rw [hs] at this ⊢; have := h1.2; rw [hs] at this; linarith
    refine ⟨τ v, ⟨hR.anti _ _ h1.2 (hsub ha), hR.anti _ _ h1.1 h2⟩, ?_⟩
    rw [(hR.run v h2).2]; exact N47_2Fin.turn_exchange.maps hvh

end IGBlueprint.Lib.N65_1Fin
