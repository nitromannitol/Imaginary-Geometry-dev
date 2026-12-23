import IGBlueprint.Lib.N14_1FinTstCfg
import IGBlueprint.Lib.N3_2Code
import IGBlueprint.Lib.N14_1ShoreRead

/-!
# Node 14.1, the step `Kern`: the chart of a shore law is a Borel function of the curve, up to a scaling

`fit_of_cfg`: a chart of the region between the wall of the side `s` and the curve `z`, rescaled so that the mark
`±1` is fixed, is the normalized side chart (`N3_2.Fit`). `chart_eq`: so each chart of this region is, after a
scaling, the Borel choice `N3_2.wallChart s z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N3_2

variable {s : Side} {z : Curve} {Φ : SphereMap}

theorem sign_mem (s : Side) : s.sign ∈ s.ray := by
  show 0 < s.sign * s.sign
  rw [N4_5G.sign_sq]; exact one_pos

theorem mul_mem_ray {b t : ℝ} (hb : 0 < b) (ht : t ∈ s.ray) : b * t ∈ s.ray := by
  show 0 < s.sign * (b * t)
  rw [mul_left_comm]; exact mul_pos hb ht

/-- A real point on the closed opposite ray is not on the ray. -/
theorem real_closed_opp {t : ℝ} (h : realPt t ∈ closure s.opp.physicalRay) : t ∉ s.ray := by
  intro ht
  have ht' : 0 < s.sign * t := ht
  rw [N10_7Fin.closure_ray] at h
  rcases h with h | h | ⟨x, hx, h⟩
  · have : t = 0 := Complex.ofReal_injective (OnePoint.coe_injective h)
    rw [this, mul_zero] at ht'; exact lt_irrefl _ ht'
  · exact OnePoint.coe_ne_infty _ h
  · have e : x = t := Complex.ofReal_injective (OnePoint.coe_injective h)
    have hx' : 0 < s.opp.sign * x := hx
    rw [N6_6.opp_sign, e] at hx'
    linarith

theorem half_closed_opp {q : Sph} (hq : q ∈ half) : q ∉ closure s.opp.physicalRay := by
  intro h
  obtain ⟨u, hu, rfl⟩ := hq
  have hu' : 0 < u.im := hu
  rw [N10_7Fin.closure_ray] at h
  rcases h with h | h | ⟨x, -, h⟩
  · rw [OnePoint.coe_injective h] at hu'; simp at hu'
  · exact OnePoint.coe_ne_infty _ h
  · rw [← (OnePoint.coe_injective h : (x : ℂ) = u)] at hu'; simp at hu'

theorem closed_opp_sub : closure (s.opp.physicalRay : Set Sph) ⊆ closure half := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨x, -, rfl⟩; exact N9_8.realPt_mem_closure_half x

/-- **The normalized side chart** from any chart of the region. -/
theorem fit_of_cfg (h : Cfg s z Φ) : ∃ b : ℝ, 0 < b ∧ Fit z s (Φ ∘ dilation b) := by
  obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ : realPt s.sign ∈ bank Φ s := by rw [h.wall]; exact ⟨_, sign_mem s, rfl⟩
  have hb : 0 < s.sign * x := hx
  set b := s.sign * x with hbd
  have hbs : b * s.sign = x := by rw [hbd, mul_right_comm, N4_5G.sign_sq, one_mul]
  have hd : N7_3Fin.Emb (dilation b) := by rw [N17_2Chart.dilation_eq]; exact N7_3Fin.Emb.aff hb 0
  have hE : N7_3Fin.Emb Φ := ⟨h.cont, h.inj, h.pole, h.up, h.cht.diff⟩
  have hF := hE.comp hd
  have hr : ∀ t, (Φ ∘ dilation b) (realPt t) = Φ (realPt (b * t)) := fun t => by
    rw [Function.comp_apply, N61_1.dilation_realPt]
  have h0 : (Φ ∘ dilation b) (realPt 0) = pt 0 := by
    rw [hr, mul_zero, show realPt 0 = pt 0 by simp [realPt], h.zero]
  have hoff : ∀ q ∈ closure half, q ∉ closure (s.opp.physicalRay : Set Sph) → Φ q ∉ z.trace := by
    intro q hq hn hm
    rw [← h.crv'] at hm
    obtain ⟨q', hq', e⟩ := hm
    exact hn (h.inj (closed_opp_sub hq') hq e ▸ hq')
  refine ⟨b, hb, ?_, hF.inj, ?_, fun t ht => ⟨fun hm => ?_, ?_⟩, fun t ht => ?_, ?_, ?_, ?_⟩
  · exact ext_of_upper hF.diff (fun u hu => hF.pt_eq hu) hF.cont hF.inj
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨hF.up hq, hoff _ (hd.maps (subset_closure hq)) (half_closed_opp (hd.up hq))⟩
  · have h1 : (Φ ∘ dilation b) (realPt t) ∈ bank Φ s := by rw [hr]; exact ⟨_, ⟨_, mul_mem_ray hb ht, rfl⟩, rfl⟩
    rw [h.wall] at h1
    obtain ⟨x, -, e⟩ := h1
    obtain ⟨u, hu, e'⟩ := hm
    have hu' : 0 < u.im := hu
    rw [← (OnePoint.coe_injective (e.trans e'.symm) : (x : ℂ) = u)] at hu'
    simp at hu'
  · rw [hr]
    exact hoff _ (N9_8.realPt_mem_closure_half _) fun hc => real_closed_opp hc (mul_mem_ray hb ht)
  · have h1 : (Φ ∘ dilation b) (realPt t) ∈ bank Φ s.opp := by
      rw [hr]; exact ⟨_, ⟨_, mul_mem_ray hb ht, rfl⟩, rfl⟩
    rw [h.crv] at h1
    obtain ⟨u, hu, e⟩ := h1
    exact ⟨u, Ioo_subset_Icc_self hu, e⟩
  · rw [h0, ← h.chord.1]; exact N9_8.run_mem_trace _ _
  · rw [hF.inf, ← h.chord.2.1]; exact N9_8.run_mem_trace _ _
  · rw [hr, hbs, he]

/-- **Each chart of the region is a scaling of the Borel choice.** -/
theorem chart_eq (h : Cfg s z Φ) : ∃ a : ℝ, 0 < a ∧
    EqOn Φ (fillChart (wallChart s z) ∘ dilation a) (closure half) := by
  obtain ⟨b, hb, hF⟩ := fit_of_cfg h
  have hoff : realPt s.sign ∉ z.trace := fun hm =>
    Set.disjoint_left.1 (real_off h.chord s h.off) (show s.sign ∈ z.realTrace from hm) (sign_mem s)
  obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec h.simple h.chord.1 h.chord.2.1 h.chord.2.2 hoff
  obtain ⟨h1, h2⟩ := wallChart_and_fit hp
  have h3 : EqOn (Φ ∘ dilation b) (fillChart (wallChart s z)) (closure half) := (hF.unique h2).trans h1.symm
  refine ⟨b⁻¹, inv_pos.2 hb, fun q hq => ?_⟩
  have h4 := h3 (N15_6P.dil_closure (inv_pos.2 hb) hq)
  have h5 := congrFun (N61_1.dil_inv_comp (inv_ne_zero hb.ne')) q
  rw [inv_inv] at h5
  rw [Function.comp_apply, ← h4, Function.comp_apply, show dilation b (dilation b⁻¹ q) = q from h5]

end IGBlueprint.Lib.N14_1FinTrc
