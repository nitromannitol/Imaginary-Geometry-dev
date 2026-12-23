import IGBlueprint.Lib.N3_2Code

/-! # The reflected chart of the right side of a chord that avoids the positive ray -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate
open IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N6_6Region QuantumZipper.CA

namespace IGBlueprint.Lib.ExtZhan

variable {c : Curve} {p : Pocket}

/-- The reflected chart. -/
abbrev phi (p : Pocket) : ℂ → ℂ := schwarzReflect (localCoord p.chart)

/-- The chart on the positive ray. -/
def phr (p : Pocket) (s : ℝ) : ℝ := (value (p.chart (realPt s))).re

theorem phi_up {z : ℂ} (hz : 0 ≤ z.im) : phi p z = localCoord p.chart z := if_pos hz

theorem phi_down {z : ℂ} (hz : z.im < 0) : phi p z = conj (localCoord p.chart (conj z)) :=
  if_neg hz.not_ge

theorem real_mem {x : ℝ} : x ∈ Side.right.ray ↔ 0 < x := by simp [Side.ray, Side.sign]

theorem phr_pos (hp : N9_8.ispec c 1 p) {s : ℝ} (hs : 0 < s) :
    0 < phr p s ∧ p.chart (realPt s) = realPt (phr p s) ∧ phi p s = phr p s := by
  obtain ⟨y, hy, he⟩ := real_positive hp hs
  have h1 : phr p s = y := by rw [phr, he]; rfl
  refine ⟨h1 ▸ hy, by rw [h1, he], ?_⟩
  rw [phi_up (by simp), h1]
  show value (p.chart (realPt s)) = _
  rw [he]; rfl

theorem phi_im (hp : N9_8.ispec c 1 p) {z : ℂ} (hz : 0 < z.im) : 0 < (phi p z).im := by
  rw [phi_up hz.le]; exact (upper_positive hp hz).1

theorem phi_conj {z : ℂ} (hz : z.im ≠ 0) : phi p (conj z) = conj (phi p z) := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [phi_down h, Complex.conj_conj, phi_up (by simpa using h.le)]
  · rw [phi_down (by simpa using h), Complex.conj_conj, phi_up h.le]

theorem slit_split {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < z.im ∨ (∃ x : ℝ, 0 < x ∧ z = x) ∨ z.im < 0 := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · exact .inr (.inr h)
  · rcases Complex.mem_slitPlane_iff.1 hz with h1 | h1
    · exact .inr (.inl ⟨z.re, h1, Complex.ext rfl (by simp [h])⟩)
    · exact absurd h h1
  · exact .inl h

theorem phi_im_neg (hp : N9_8.ispec c 1 p) {z : ℂ} (hz : z.im < 0) : (phi p z).im < 0 := by
  have h1 := phi_im hp (z := conj z) (by simpa using hz)
  rw [phi_conj hz.ne, Complex.conj_im] at h1; linarith

theorem chart_inj (hp : N9_8.ispec c 1 p) : InjOn p.chart (closure half) := hp.1.2.2.2.2.1.2

theorem phi_inj_up (hp : N9_8.ispec c 1 p) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (h : phi p z = phi p w) : z = w := by
  rw [phi_up hz.le, phi_up hw.le] at h
  have h1 := chart_inj hp (subset_closure (N6_6.pt_mem_half hz)) (subset_closure (N6_6.pt_mem_half hw))
    (by rw [(upper_positive hp hz).2, (upper_positive hp hw).2, h])
  exact OnePoint.coe_injective h1

theorem phi_inj (hp : N9_8.ispec c 1 p) : InjOn (phi p) Complex.slitPlane := by
  intro z hz w hw h
  rcases slit_split hz with h1 | ⟨x, hx, rfl⟩ | h1 <;> rcases slit_split hw with h2 | ⟨y, hy, rfl⟩ | h2
  · exact phi_inj_up hp h1 h2 h
  · have := phi_im hp h1; rw [h, (phr_pos hp hy).2.2] at this; simp at this
  · have := phi_im hp h1; rw [h] at this; exact absurd (phi_im_neg hp h2) this.not_gt
  · have := phi_im hp h2; rw [← h, (phr_pos hp hx).2.2] at this; simp at this
  · rw [(phr_pos hp hx).2.2, (phr_pos hp hy).2.2, Complex.ofReal_inj] at h
    have h3 := chart_inj hp (N9_8.realPt_mem_closure_half x) (N9_8.realPt_mem_closure_half y)
      (by rw [(phr_pos hp hx).2.1, (phr_pos hp hy).2.1, h])
    exact OnePoint.coe_injective h3
  · have := phi_im_neg hp h2; rw [← h, (phr_pos hp hx).2.2] at this; simp at this
  · have := phi_im hp h2; rw [← h] at this; exact absurd (phi_im_neg hp h1) this.not_gt
  · have := phi_im_neg hp h1; rw [h, (phr_pos hp hy).2.2] at this; simp at this
  · have h3 := phi_inj_up hp (z := conj z) (w := conj w) (by simpa using h1) (by simpa using h2)
      (by rw [phi_conj h1.ne, phi_conj h2.ne, h])
    simpa using congrArg conj h3

theorem phi_diff (hp : N9_8.ispec c 1 p) : DifferentiableOn ℂ (phi p) Complex.slitPlane :=
  fun z hz => (reflect_diff hp z hz).differentiableWithinAt

theorem phi_deriv (hp : N9_8.ispec c 1 p) {x : ℝ} (hx : 0 < x) :
    0 < (deriv (phi p) x).re ∧ (deriv (phi p) x).im = 0 := by
  have hr := N6_6.base_conformal hp.1 (u := x) (by rw [positive_side hp]; exact real_mem.2 hx)
  have hd := hr.deriv_schwarzReflect_pos (y := x) (mem_ball_self (abs_pos.2 hx.ne'))
  exact ⟨hd.2, hd.1⟩

theorem phr_deriv (hp : N9_8.ispec c 1 p) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (phr p) (deriv (phi p) x).re x := by
  have h1 := (reflect_diff hp x (Complex.mem_slitPlane_iff.2 (.inl (by simpa using hx)))).hasDerivAt
  refine h1.real_of_complex.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  show _ = (phi p y).re
  rw [(phr_pos hp hy).2.2, Complex.ofReal_re]

theorem phr_mono (hp : N9_8.ispec c 1 p) : StrictMonoOn (phr p) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx => (phr_deriv hp hx).continuousAt.continuousWithinAt)
    fun x hx => by
      rw [interior_Ioi] at hx
      rw [(phr_deriv hp hx).deriv]; exact (phi_deriv hp hx).1

theorem phr_one (hp : N9_8.ispec c 1 p) : phr p 1 = 1 := by
  have h1 : phi p 1 = 1 := reflect_one hp
  have h2 := (phr_pos hp one_pos).2.2
  rw [Complex.ofReal_one, h1] at h2
  exact_mod_cast h2.symm

theorem phr_surj (hc : Free c) (hp : N9_8.ispec c 1 p) {y : ℝ} (hy : 0 < y) :
    ∃ x, 0 < x ∧ phr p x = y := by
  have h1 := whole_base hp.1 (by rw [positive_side hp]; exact hc.2.2) y
    (by rw [positive_side hp]; exact real_mem.2 hy)
  obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := h1
  rw [positive_side hp] at hx
  exact ⟨x, real_mem.1 hx, by rw [phr, he]; rfl⟩

/-- The reflected image. -/
def Om (p : Pocket) : Set ℂ := phi p '' Complex.slitPlane

theorem dom_eq (hp : N9_8.ispec c 1 p) {w : ℂ} (hw : 0 < w.im) : w ∈ Om p ↔ w ∈ points p.dom := by
  have hb := hp.1.2.2.2.2.1.1.1.1.2.2.1
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases slit_split hz with h1 | ⟨x, hx, rfl⟩ | h1
    · have h2 := hb.mapsTo (N6_6.pt_mem_half h1)
      rw [(upper_positive hp h1).2, ← phi_up h1.le] at h2
      obtain ⟨y, hy, he⟩ := h2
      rwa [← OnePoint.coe_injective he]
    · rw [(phr_pos hp hx).2.2] at hw; simp at hw
    · exact absurd (phi_im_neg hp h1) hw.not_gt
  · intro h
    obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hb.surjOn (mem_image_of_mem pt h)
    have hz' : 0 < z.im := hz
    refine ⟨z, Complex.mem_slitPlane_iff.2 (.inr hz'.ne'), ?_⟩
    rw [phi_up hz'.le]
    rw [(upper_positive hp hz').2] at he
    exact OnePoint.coe_injective he

theorem Om_conj {w : ℂ} (hw : w.im ≠ 0) (hp : N9_8.ispec c 1 p) : conj w ∈ Om p ↔ w ∈ Om p := by
  have key : ∀ v : ℂ, v.im ≠ 0 → v ∈ Om p → conj v ∈ Om p := by
    rintro _ hv ⟨z, hz, rfl⟩
    have hz0 : z.im ≠ 0 := fun h0 => by
      rcases slit_split hz with h1 | ⟨x, hx, rfl⟩ | h1
      · exact h1.ne' h0
      · rw [(phr_pos hp hx).2.2] at hv; simp at hv
      · exact h1.ne h0
    exact ⟨conj z, Complex.mem_slitPlane_iff.2 (.inr (by simpa using hz0)), phi_conj hz0⟩
  exact ⟨fun h => by simpa using key _ (by simpa using hw) h, key w hw⟩

theorem Om_real (hc : Free c) (hp : N9_8.ispec c 1 p) {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ Om p := by
  obtain ⟨y, hy, he⟩ := phr_surj hc hp hx
  exact ⟨y, Complex.mem_slitPlane_iff.2 (.inl (by simpa using hy)), by rw [(phr_pos hp hy).2.2, he]⟩

theorem Om_slit (hp : N9_8.ispec c 1 p) : Om p ⊆ Complex.slitPlane := by
  rintro _ ⟨z, hz, rfl⟩; exact reflect_mem hp hz

theorem Om_open (hp : N9_8.ispec c 1 p) : IsOpen (Om p) :=
  QuantumZipper.CA.isOpen_image_of_injOn' Complex.isOpen_slitPlane (phi_diff hp) (phi_inj hp)

/-- A boundary point in the upper half-plane lies on the curve. -/
theorem frontier_up (hp : N9_8.ispec c 1 p) {w : ℂ} (hw : 0 < w.im) (h : w ∈ frontier (Om p)) :
    w ∈ c.finiteTrace := by
  rw [(Om_open hp).frontier_eq] at h
  by_contra hn
  have h1 : pt w ∈ closure (onSphere p.dom) := by
    have h2 : w ∈ closure (points p.dom) := by
      have h := h.1
      rw [mem_closure_iff_nhds] at h ⊢
      intro t ht
      obtain ⟨v, hv, hvO⟩ := h (t ∩ {z | 0 < z.im}) (Filter.inter_mem ht
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw))
      exact ⟨v, hv.1, (dom_eq hp hv.2).1 hvO⟩
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h2)
  obtain ⟨v, hv, he⟩ := dom_closed hp.1 ⟨h1, N6_6.pt_mem_half hw, hn⟩
  exact h.2 ((dom_eq hp hw).2 (OnePoint.coe_injective he ▸ hv))

/-- A boundary point is `≤ 0`, or on the curve, or its conjugate is. -/
theorem frontier_cases (hc : Free c) (hp : N9_8.ispec c 1 p) {w : ℂ} (h : w ∈ frontier (Om p)) :
    w ∉ Complex.slitPlane ∨ (0 < w.im ∧ w ∈ c.finiteTrace) ∨
      (0 < (conj w).im ∧ conj w ∈ c.finiteTrace) := by
  rcases lt_trichotomy w.im 0 with h1 | h1 | h1
  · right; right
    have h2 : 0 < (conj w).im := by simpa using h1
    refine ⟨h2, frontier_up hp h2 ?_⟩
    rw [(Om_open hp).frontier_eq] at h ⊢
    refine ⟨?_, fun h3 => h.2 ((Om_conj h1.ne hp).1 h3)⟩
    have h := h.1
    rw [mem_closure_iff_nhds] at h ⊢
    intro t ht
    have h4 : conj ⁻¹' t ∈ 𝓝 w := Complex.continuous_conj.continuousAt.preimage_mem_nhds ht
    obtain ⟨v, hv, hvO⟩ := h _ (Filter.inter_mem h4
        ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds h1))
    exact ⟨conj v, hv.1, (Om_conj (ne_of_lt hv.2) hp).2 hvO⟩
  · left; intro h2
    rcases Complex.mem_slitPlane_iff.1 h2 with h3 | h3
    · rw [(Om_open hp).frontier_eq] at h
      have e : w = (w.re : ℂ) := Complex.ext rfl (by simp [h1])
      exact h.2 (e ▸ Om_real hc hp h3)
    · exact h3 h1
  · exact .inr (.inl ⟨h1, frontier_up hp h1 h⟩)

theorem dom_conn (hp : N9_8.ispec c 1 p) : IsPreconnected (points p.dom) := by
  obtain ⟨z, _, he⟩ := hp.1.2.2.2.1
  rw [he]; exact isPreconnected_connectedComponentIn

theorem dom_sub (hp : N9_8.ispec c 1 p) {z : ℂ} (hz : z ∈ points p.dom) :
    0 < z.im ∧ z ∉ c.finiteTrace := by
  obtain ⟨_, _, he⟩ := hp.1.2.2.2.1
  rw [he] at hz
  have h := connectedComponentIn_subset _ _ hz
  exact ⟨h.1, h.2⟩

theorem one_closure (hp : N9_8.ispec c 1 p) : ((1 : ℝ) : ℂ) ∈ closure (points p.dom) := by
  have h := base_closure hp.1 hp.2.1
  rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
  exact h

end IGBlueprint.Lib.ExtZhan
