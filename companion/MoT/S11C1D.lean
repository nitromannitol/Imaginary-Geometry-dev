import MoT.S11M2C

/-!
# 11.C2, part D: the slit chart in an affine frame; equal lengths from the root (no fields)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Bornology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11C1

open Anc Sk11 S11M2

local notation "ℍu" => QuantumZipper.H

variable {a : Stage} {y : ℝ}

theorem neBot_real (x : ℝ) : (𝓝[ℍu] (x : ℂ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (by rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]; show (0 : ℝ) ≤ (x : ℂ).im; simp)

/-- The affine frame at a real point. -/
theorem aff_tendsto {ε : ℝ} (hε : 0 < ε) (x v : ℝ) :
    Tendsto (fun z : ℂ => (x : ℂ) + ε * z) (𝓝[ℍu] (v : ℂ)) (𝓝[ℍu] ((x + ε * v : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Continuous fun z : ℂ => (x : ℂ) + ε * z := by fun_prop
    have h2 := (h1.tendsto (v : ℂ)).mono_left (nhdsWithin_le_nhds (s := ℍu))
    simpa using h2
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz : 0 < z.im := hz
    show 0 < ((x : ℂ) + ε * z).im
    simpa using mul_pos hε hz

theorem frame_lim (h : SlitGeom a y) {ε : ℝ} (hε : 0 < ε) (e₀ x v : ℝ) :
    Tendsto (fun z : ℂ => slitMap a (x + ε * z) / e₀) (𝓝[ℍu] (v : ℂ)) (𝓝 (bdry (slitMap a) (x + ε * v) / e₀)) :=
  ((h.lim _).comp (aff_tendsto hε x v)).div_const _

theorem frame_bdry (h : SlitGeom a y) {ε : ℝ} (hε : 0 < ε) (e₀ x v : ℝ) :
    bdry (fun z : ℂ => slitMap a (x + ε * z) / e₀) v = bdry (slitMap a) (x + ε * v) / e₀ :=
  haveI := neBot_real v
  (frame_lim h hε e₀ x v).limUnder_eq

/-- **The slit chart in the zoom.** `x` is an access of the root, `ε` the scale there, `e₀` the scale at the root in the image. -/
theorem slit_chart (h : SlitGeom a y) {x ε e₀ q : ℝ} (hε : 0 < ε) (h₀ : 0 < e₀) {s : Side} (hx : bdry (slitMap a) x = 0)
    (hu : bdry (slitMap a) (x + ε * s.sign) = ((e₀ * (s.sign * q) : ℝ) : ℂ))
    (hr : ∀ v : ℝ, 0 < s.sign * v → ∃ u : ℝ, 0 < s.sign * u ∧ bdry (slitMap a) (x + ε * v) = u) :
    S11J.SlitChart (zoomEta a e₀) (lastVisit a / e₀ ^ 2) s q fun z => slitMap a (x + ε * z) / e₀ := by
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  have h₀c : (e₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₀.ne'
  have maps : ∀ z ∈ ℍu, (x : ℂ) + ε * z ∈ ℍu := fun z hz => by
    have hz : 0 < z.im := hz
    show 0 < ((x : ℂ) + ε * z).im
    simpa using mul_pos hε hz
  have scale : ∀ (c : ℝ), 0 < c → ∀ z ∈ ℍu, z / c ∈ ℍu := fun c hc z hz => by
    have hz : 0 < z.im := hz
    show 0 < (z / (c : ℂ)).im
    rw [Complex.div_ofReal_im]; positivity
  have img : ∀ z : ℂ, z ∈ zoomEta a e₀ '' Icc 0 (lastVisit a / e₀ ^ 2) ↔ e₀ * z ∈ etaLine a '' Icc 0 (lastVisit a) := fun z => by
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨e₀ ^ 2 * t, ⟨by have := ht.1; positivity, ?_⟩, ?_⟩
      · have := (le_div_iff₀ (by positivity : 0 < e₀ ^ 2)).1 ht.2; linarith
      · unfold zoomEta; field_simp
    · rintro ⟨t, ht, e⟩
      refine ⟨t / e₀ ^ 2, ⟨by have := ht.1; positivity, by have := ht.2; gcongr⟩, ?_⟩
      unfold zoomEta
      rw [mul_div_cancel₀ _ (by positivity : e₀ ^ 2 ≠ 0), e]; field_simp
  refine ⟨⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · exact (h.diff.comp (by fun_prop) maps).div_const _
  · intro z hz
    have h1 := h.bij.mapsTo (maps z hz)
    refine ⟨scale e₀ h₀ _ h1.1, fun h2 => h1.2 ?_⟩
    have := (img _).1 h2
    rwa [mul_div_cancel₀ _ h₀c] at this
  · intro z hz z' hz' e
    have h1 : slitMap a (x + ε * z) = slitMap a (x + ε * z') := by
      have e : slitMap a (x + ε * z) / e₀ = slitMap a (x + ε * z') / e₀ := e
      field_simp at e; exact e
    exact mul_left_cancel₀ hεc (add_left_cancel (h.bij.injOn (maps z hz) (maps z' hz') h1))
  · rintro z ⟨hz, hz'⟩
    have h1 : (e₀ : ℂ) * z ∈ ℍu := by
      have hz : 0 < z.im := hz
      show 0 < ((e₀ : ℂ) * z).im
      simpa using mul_pos h₀ hz
    obtain ⟨v, hv, e⟩ := h.bij.surjOn ⟨h1, fun h2 => hz' ((img z).2 h2)⟩
    refine ⟨(v - x) / ε, scale ε hε _ ?_, ?_⟩
    · have hv : 0 < v.im := hv
      show 0 < (v - (x : ℂ)).im
      simpa using hv
    · show slitMap a (x + ε * ((v - x) / ε)) / e₀ = z
      rw [mul_div_cancel₀ _ hεc, add_sub_cancel, e, mul_div_cancel_left₀ _ h₀c]
  · have := frame_lim h hε e₀ x 0
    rw [mul_zero, add_zero, hx, zero_div] at this
    simpa using this
  · have h1 : Tendsto (fun z : ℂ => (x : ℂ) + ε * z) (cobounded ℂ ⊓ 𝓟 ℍu) (cobounded ℂ ⊓ 𝓟 ℍu) := by
      refine tendsto_inf.2 ⟨Tendsto.mono_left ?_ inf_le_left, tendsto_principal.2 (eventually_inf_principal.2 (Eventually.of_forall maps))⟩
      exact (tendsto_const_add_cobounded _).comp (tendsto_mul_left_cobounded hεc)
    have h2 := h.infty.comp h1
    have h3 : Tendsto (fun z : ℂ => z / (e₀ : ℂ)) (cobounded ℂ) (cobounded ℂ) := by
      simp_rw [div_eq_inv_mul]; exact tendsto_mul_left_cobounded (inv_ne_zero h₀c)
    exact h3.comp h2
  · have := frame_lim h hε e₀ x s.sign
    rw [hu] at this
    convert this using 2
    push_cast; field_simp
  · intro v hv
    obtain ⟨u, hu, e⟩ := hr v hv
    refine ⟨u / e₀, by rw [mul_div_assoc']; positivity, ?_⟩
    have := frame_lim h hε e₀ x v
    rw [e] at this
    push_cast; exact this

/-- The second access of the root is unique. -/
theorem access_unique (h : SlitGeom a y) {y' : ℝ} (h0 : 0 < y') (e : bdry (slitMap a) y' = 0) : y' = y := by
  obtain ⟨ρ, -, hρm, -, hρy, hρ⟩ := h.right
  have hm := right_mem h h0.le le_rfl (e.trans h.chord.1.symm)
  have r1 : y ∈ Icc (0 : ℝ) y := ⟨h.y_pos.le, le_rfl⟩
  have h3 : 0 ≤ ρ y' := hρy ▸ hρm.antitoneOn hm r1 hm.2
  rw [hρ y' hm, ← h.chord.1] at e
  exact hρm.injOn hm r1 ((inj_eta h h3 le_rfl e).trans hρy.symm)

theorem root_left (h : SlitGeom a y) : bdry (slitMap a) (-1) = 0 := by
  obtain ⟨τ, -, -, hτ1, -, hτ⟩ := h.left
  rw [hτ _ mem_left, hτ1]; exact h.chord.1

theorem root_right (h : SlitGeom a y) : bdry (slitMap a) y = 0 := by
  obtain ⟨ρ, -, -, -, hρy, hρ⟩ := h.right
  rw [hρ _ ⟨h.y_pos.le, le_rfl⟩, hρy]; exact h.chord.1

/-- **Equal lengths from the root.** From equal lengths from the tip (11.M2): equal totals minus equal parts. -/
theorem seam_root (h : SlitGeom a y) {ν : Measure ℝ} (h0 : ∀ x, ν {x} = 0) (hf : ∀ c d, ν (Icc c d) < ⊤)
    (hp : ∀ c d, 0 < c → c < d → 0 < ν (Ioo c d))
    (hM : ∀ x ∈ Icc (-1 : ℝ) 0, ∀ x' : ℝ, 0 ≤ x' → bdry (slitMap a) x = bdry (slitMap a) x' → ν (Icc x 0) = ν (Icc 0 x'))
    {u u' : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 0) (hu' : u' ∈ Ioo 0 y) :
    bdry (slitMap a) u = bdry (slitMap a) u' ↔ ν (Ioc (-1) u) = ν (Ico u' y) := by
  have : NullSingletonClass ν := ⟨h0⟩
  have hy := h.y_pos
  have tot := hM (-1) mem_left y hy.le ((root_left h).trans (root_right h).symm)
  have s1 : ν (Icc (-1) 0) = ν (Ioc (-1) u) + ν (Icc u 0) := by
    rw [← measure_congr (Ioc_ae_eq_Icc (a := (-1 : ℝ)) (b := 0)), ← Ioc_union_Ioc_eq_Ioc hu.1.le hu.2.le,
      measure_union (Set.disjoint_left.2 fun v h1 h2 => absurd h2.1 (not_lt.2 h1.2)) measurableSet_Ioc, measure_congr (Ioc_ae_eq_Icc (a := u))]
  have s2 : ∀ v ∈ Icc 0 y, ν (Icc 0 y) = ν (Ico v y) + ν (Icc 0 v) := fun v hv => by
    rw [← measure_congr (Ico_ae_eq_Icc (a := (0 : ℝ)) (b := y)), ← Ico_union_Ico_eq_Ico hv.1 hv.2, union_comm,
      measure_union (Set.disjoint_left.2 fun v h1 h2 => absurd h2.2 (not_lt.2 h1.1)) measurableSet_Ico, measure_congr (Ico_ae_eq_Icc (b := v))]
  have fwd : ∀ v ∈ Icc 0 y, bdry (slitMap a) u = bdry (slitMap a) v → ν (Ioc (-1) u) = ν (Ico v y) := fun v hv e => by
    have e1 := hM u ⟨hu.1.le, hu.2.le⟩ v hv.1 e
    rw [s1, s2 v hv, e1] at tot
    exact (ENNReal.add_left_inj (hf _ _).ne).1 tot
  refine ⟨fwd u' ⟨hu'.1.le, hu'.2.le⟩, fun e => ?_⟩
  obtain ⟨τ, -, hτm, hτ1, hτ0, hτ⟩ := h.left
  obtain ⟨ρ, hρc, -, hρ0, hρy, hρ⟩ := h.right
  have mu : u ∈ Icc (-1 : ℝ) 0 := ⟨hu.1.le, hu.2.le⟩
  have t1 : 0 ≤ τ u := hτ1 ▸ hτm.monotoneOn mem_left mu hu.1.le
  have t2 : τ u ≤ lastVisit a := hτ0 ▸ hτm.monotoneOn mu ⟨by norm_num, le_rfl⟩ hu.2.le
  obtain ⟨v, hv, hvt⟩ := intermediate_value_Icc' hy.le hρc (show τ u ∈ Icc (ρ y) (ρ 0) by rw [hρy, hρ0]; exact ⟨t1, t2⟩)
  have ev : bdry (slitMap a) u = bdry (slitMap a) v := by rw [hτ u mu, hρ v hv, hvt]
  have e2 : ν (Ico v y) = ν (Ico u' y) := (fwd v hv ev).symm.trans e
  have strict : ∀ c d, 0 ≤ c → c < d → d ≤ y → ν (Ico d y) ≠ ν (Ico c y) := fun c d hc hcd hd => by
    have e3 : ν (Ico c y) = ν (Ico c d) + ν (Ico d y) := by
      rw [← Ico_union_Ico_eq_Ico hcd.le hd, measure_union (Set.disjoint_left.2 fun v h1 h2 => absurd h1.2 (not_lt.2 h2.1)) measurableSet_Ico]
    have h5 : 0 < ν (Ico c d) := (hp ((c + d) / 2) d (by linarith) (by linarith)).trans_le
      (measure_mono fun v hv => ⟨by linarith [hv.1], hv.2⟩)
    rw [e3]
    rw [add_comm]
    exact (ENNReal.lt_add_right ((measure_mono Ico_subset_Icc_self).trans_lt (hf _ _)).ne h5.ne').ne
  rcases lt_trichotomy v u' with hlt | rfl | hlt
  · exact absurd e2.symm (strict v u' hv.1 hlt hu'.2.le)
  · exact ev
  · exact absurd e2 (strict u' v hu'.1.le hlt hv.2)

end MoT.S11C1
