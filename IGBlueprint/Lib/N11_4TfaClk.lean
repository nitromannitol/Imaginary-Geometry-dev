import IGBlueprint.Lib.N11_4TfaCpt
import IGBlueprint.Lib.N11_4GeoArcs

/-! # Node 11.4, the third gate: pieces of a simple path

`run_seg`: the clock of a piece. `mem_first`, `mem_front`, `mem_last`: the three parts of a near flank on the clock of the path. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

local notation "I" => unitInterval

variable {F : ℝ → Sph} {a b : ℝ}

/-- **The clock of a piece of a simple path.** -/
theorem run_seg (hF : ContinuousOn F I) (hi : InjOn F I) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ θ : ℝ → ℝ, StrictMonoOn θ I ∧ MapsTo θ I (Icc a b) ∧ SurjOn θ I (Icc a b) ∧ θ 0 = a ∧ θ 1 = b ∧ ∀ x ∈ I, (seg F a b).run x = F (θ x) := by
  have haI : a ∈ I := ⟨ha, hab.le.trans hb⟩
  have hbI : b ∈ I := ⟨ha.trans hab.le, hb⟩
  have h0 : 0 < b - a := sub_pos.2 hab
  have hi' : InjOn (fun x => F (a + (b - a) * x)) I := fun x hx y hy h => by
    have := hi (mid_mem haI hbI hx) (mid_mem haI hbI hy) h
    exact mul_left_cancel₀ h0.ne' (add_left_cancel this)
  obtain ⟨θ, h1, -, h3, h4, h5, h6, h7⟩ := N11_4Ar.run_ofFun_inj (seg_cont hF haI hbI) hi'
  refine ⟨fun x => a + (b - a) * θ x, fun x hx y hy h => ?_, fun x hx => ?_, fun y hy => ?_, ?_, ?_, h7⟩
  · have := mul_lt_mul_of_pos_left (h1 hx hy h) h0
    show a + (b - a) * θ x < a + (b - a) * θ y
    linarith
  · have := h3 hx
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  · obtain ⟨x, hx, e⟩ := h6 (show (y - a) / (b - a) ∈ I from ⟨div_nonneg (by linarith [hy.1]) h0.le, (div_le_one h0).2 (by linarith [hy.2])⟩)
    refine ⟨x, hx, ?_⟩
    show a + (b - a) * θ x = y
    rw [e, mul_div_cancel₀ _ h0.ne']; ring
  · show a + (b - a) * θ 0 = a
    rw [h4]; ring
  · show a + (b - a) * θ 1 = b
    rw [h5]; ring

variable (J : Junction)

theorem mem_first (hF : ContinuousOn F I) (hi : InjOn F I) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {p : Sph} :
    p ∈ first J (seg F a b) ↔ ∃ u ∈ Icc a b, F u = p ∧ ∀ v ∈ Ico a u, F v ∈ lev J 8 := by
  obtain ⟨θ, h1, h2, h3, h4, h5, h6⟩ := run_seg hF hi ha hab hb
  have h0 : (0 : ℝ) ∈ I := I0
  constructor
  · rintro ⟨u, hu, rfl, h⟩
    refine ⟨θ u, h2 hu, (h6 u hu).symm, fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := h3 ⟨hv.1, hv.2.le.trans (h2 hu).2⟩
    rw [← h6 w hw]
    exact h w ⟨hw.1, (h1.lt_iff_lt hw hu).1 hv.2⟩
  · rintro ⟨u, hu, rfl, h⟩
    obtain ⟨w, hw, rfl⟩ := h3 hu
    refine ⟨w, hw, h6 w hw, fun v hv => ?_⟩
    have hv' : v ∈ I := ⟨hv.1, hv.2.le.trans hw.2⟩
    rw [h6 v hv']
    exact h _ ⟨(h2 hv').1, h1 hv' hw hv.2⟩

theorem mem_front (hF : ContinuousOn F I) (hi : InjOn F I) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {p : Sph} :
    p ∈ front J (seg F a b) ↔ ∃ u ∈ Icc a b, F u = p ∧ (∀ v ∈ Ico a u, F v ∈ lev J 11) ∧ ∃ v ∈ Icc a u, F v ∉ lev J 8 := by
  obtain ⟨θ, h1, h2, h3, h4, h5, h6⟩ := run_seg hF hi ha hab hb
  constructor
  · rintro ⟨u, hu, rfl, h, v, hv, hv8⟩
    have hv' : v ∈ I := ⟨hv.1, hv.2.trans hu.2⟩
    refine ⟨θ u, h2 hu, (h6 u hu).symm, fun v hv => ?_, θ v, ⟨(h2 hv').1, (h1.le_iff_le hv' hu).2 hv.2⟩, h6 v hv' ▸ hv8⟩
    obtain ⟨w, hw, rfl⟩ := h3 ⟨hv.1, hv.2.le.trans (h2 hu).2⟩
    rw [← h6 w hw]
    exact h w ⟨hw.1, (h1.lt_iff_lt hw hu).1 hv.2⟩
  · rintro ⟨u, hu, rfl, h, v, hv, hv8⟩
    obtain ⟨w, hw, rfl⟩ := h3 hu
    obtain ⟨v, hv', rfl⟩ := h3 ⟨hv.1, hv.2.trans hu.2⟩
    refine ⟨w, hw, h6 w hw, fun v hv => ?_, v, ⟨hv'.1, (h1.le_iff_le hv' hw).1 hv.2⟩, (h6 v hv').symm ▸ hv8⟩
    have hv' : v ∈ I := ⟨hv.1, hv.2.le.trans hw.2⟩
    rw [h6 v hv']
    exact h _ ⟨(h2 hv').1, h1 hv' hw hv.2⟩

theorem mem_last (hF : ContinuousOn F I) (hi : InjOn F I) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {p : Sph}
    (h : p ∈ last J (seg F a b)) : ∃ v ∈ Icc a b, ∃ u ∈ Icc v b, F u = p ∧ F v ∉ lev J 11 := by
  obtain ⟨θ, h1, h2, h3, h4, h5, h6⟩ := run_seg hF hi ha hab hb
  obtain ⟨u, hu, rfl, v, hv, hv8⟩ := h
  have hv' : v ∈ I := ⟨hv.1, hv.2.trans hu.2⟩
  exact ⟨θ v, h2 hv', θ u, ⟨(h1.le_iff_le hv' hu).2 hv.2, (h2 hu).2⟩, (h6 u hu).symm, h6 v hv' ▸ hv8⟩

end IGBlueprint.Lib.N11_4Tfa
