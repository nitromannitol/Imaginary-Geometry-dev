import IGBlueprint.Lib.N14_1FinTrcRomScn
import IGBlueprint.Lib.N14_1FinTrcCorArc

/-!
# Node 14.1, room at a tip: a scene from an arc

The arc: `L₀` from the box to a point `P` of the level `ℓ`, above this level; then a segment in the logarithmic coordinate down to the slab.
`mkScn`: if the arc is in an open set `W`, then there is a scene with a tube `O` in `W` around the arc. A point of the tube which is not in the closed set `A`
is below the level `-b`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N10_7Fin (eA)
open IGBlueprint.Lib.N14_1FinTrcCor (JArc)
open QuantumZipper (H)

attribute [-instance] curveTopology

theorem thick_conn {L : Set ℂ} (hL : IsPreconnected L) (hne : L.Nonempty) {ε : ℝ} (hε : 0 < ε) : IsPreconnected (thickening ε L) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hsub : L ⊆ thickening ε L := self_subset_thickening hε L
  refine isPreconnected_of_forall x₀ fun y hy => ?_
  obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.1 hy
  refine ⟨L ∪ ball x ε, union_subset hsub (ball_subset_thickening hx ε), .inl hx₀, .inr hxy, ?_⟩
  exact hL.union x hx (mem_ball_self hε) (convex_ball _ _).isPreconnected

theorem low_pt {z : ℂ} (h : z ≠ 0) (c : ℝ) : low c (pt z) ↔ ‖z‖ < Real.exp c := by
  have h1 : pt z = logPoint (Complex.log z) := by unfold logPoint; rw [Complex.exp_log h]
  rw [h1, N14_1FinOvl.low_log, Complex.log_re, Real.log_lt_iff_lt_exp (norm_pos_iff.2 h)]

theorem H_ne {z : ℂ} (h : z ∈ H) : z ≠ 0 := by rintro rfl; exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < (0 : ℂ).im from h))

variable {F : ℂ → ℂ} {σ : Side} {α β h₂ h₃ φ₁ φ₃ s₀ s₁ ℓ φ b : ℝ} {W L₀ : Set ℂ} {x : ℂ}

/-- The last piece of the arc. -/
def lgs (σ : Side) (ℓ φ h₃ φ₃ : ℝ) (r : ℝ) : ℂ := hz σ (ℓ + r * (h₃ - ℓ)) (φ + r * (φ₃ - φ))

theorem lgs_cont : Continuous (lgs σ ℓ φ h₃ φ₃) := hz_cont (by fun_prop) (by fun_prop)

theorem lgs_norm (r : ℝ) : ‖lgs σ ℓ φ h₃ φ₃ r‖ = Real.exp (ℓ + r * (h₃ - ℓ)) := hz_norm

/-- **The scene around an arc.** -/
theorem mkScn (hFc : ContinuousOn F fr) (hFi : InjOn F fr) (hFu : MapsTo F fr H) (hα : 0 < α ∧ α ≤ 1 / 4 ∧ α ≤ β ∧ β ≤ 1 / 2)
    (hs : 0 < s₁ ∧ s₁ < s₀) (hs1 : s₀ ≤ 1) (hW : IsOpen W) (hWu : W ⊆ H) (hL : JArc L₀ x (hz σ ℓ φ)) (hLW : L₀ ⊆ W)
    (hseg : ∀ y ∈ Icc (-(1 / 2) : ℝ) (1 / 2), F ⟨-s₁, y⟩ ∈ L₀) (hlev : ∀ z ∈ L₀, Real.exp ℓ ≤ ‖z‖)
    (hang : 0 < φ₃ ∧ φ₃ < φ₁ ∧ φ₁ < π) (hb : h₂ < -b ∧ -b < ℓ) (hwide : 1 < h₂ - h₃ ∧ eA / (h₂ - h₃ - 1) ≤ 1 / 100)
    (hlog : ∀ r ∈ Icc (0 : ℝ) 1, lgs σ ℓ φ h₃ φ₃ r ∈ W)
    (hfr : ∀ z : ℂ, -s₀ < z.re → z.re < 0 → |z.im| < 3 / 4 → Real.exp h₂ ≤ ‖F z‖) :
    ∃ (O N : Set ℂ) (A : Set Sph), Scn F σ α β h₂ h₃ φ₁ φ₃ s₀ s₁ O N A ∧ O ⊆ W ∧
      N ⊆ F '' {z | -s₀ < z.re ∧ z.re < 0 ∧ |z.im| < 3 / 4} ∪ W ∧ ∀ z ∈ O, pt z ∉ A → low (-b) (pt z) := by
  set g := lgs σ ℓ φ h₃ φ₃
  have gc : Continuous g := lgs_cont
  have gn : ∀ r, ‖g r‖ = Real.exp (ℓ + r * (h₃ - ℓ)) := lgs_norm
  have h3 : 0 < ℓ - h₃ := by linarith [hwide.1, hb.1, hb.2]
  have g0 : g 0 = hz σ ℓ φ := by show hz _ _ _ = _; simp
  have g1 : g 1 = hz σ h₃ φ₃ := by show hz _ _ _ = _; simp
  have gi : InjOn g (Icc 0 1) := fun r _ r' _ e => by
    have h1 := congrArg norm e
    rw [gn, gn] at h1
    have h2 := Real.exp_injective h1
    have : (r - r') * (h₃ - ℓ) = 0 := by linarith
    rcases mul_eq_zero.1 this with h4 | h4 <;> linarith
  have hJ : JArc (L₀ ∪ g '' Icc 0 1) x (hz σ h₃ φ₃) := by
    refine hL.union (.inr ⟨g, gc.continuousOn, gi, g0, g1, rfl⟩) ?_
    rintro _ ⟨h1, r, hr, rfl⟩
    have h2 := hlev _ h1
    rw [gn, Real.exp_le_exp] at h2
    have h4 : r = 0 := le_antisymm (by nlinarith) hr.1
    rw [h4, g0]; rfl
  -- the two parts
  set m := (h₂ - b) / 2 with hm
  have hm1 : h₂ < m := by linarith [hb.1]
  have hm2 : m < -b := by linarith [hb.1]
  set r₁ := (ℓ - m) / (ℓ - h₃) with hr₁
  have r1 : r₁ * (ℓ - h₃) = ℓ - m := div_mul_cancel₀ _ h3.ne'
  have r2 : 0 < r₁ := div_pos (by linarith [hb.2]) h3
  have r3 : r₁ < 1 := (div_lt_one h3).2 (by linarith [hwide.1])
  set L₁ := L₀ ∪ g '' Icc 0 r₁
  set L₂ := g '' Icc r₁ 1
  have hLe : L₀ ∪ g '' Icc 0 1 = L₁ ∪ L₂ := by
    rw [union_assoc, ← image_union, Icc_union_Icc_eq_Icc r2.le r3.le]
  have c1 : IsCompact L₁ := hL.compact.union (isCompact_Icc.image gc)
  have c2 : IsCompact L₂ := isCompact_Icc.image gc
  have hLc : IsPreconnected L₀ := by
    rcases hL with ⟨-, h⟩ | ⟨f, hf, -, -, -, h⟩
    · rw [h]; exact isPreconnected_singleton
    · rw [← h]; exact isPreconnected_Icc.image _ hf
  have p1 : IsPreconnected L₁ := hLc.union _ hL.right ⟨0, ⟨le_rfl, r2.le⟩, g0⟩ (isPreconnected_Icc.image _ gc.continuousOn)
  have hsW : ∀ r ∈ Icc (0 : ℝ) 1, g r ∈ W := hlog
  have hlw : L₁ ⊆ W ∩ {z | Real.exp h₂ < ‖z‖} := by
    rintro z (h1 | ⟨r, hr, rfl⟩)
    · exact ⟨hLW h1, (Real.exp_lt_exp.2 (by linarith [hb.1, hb.2])).trans_le (hlev z h1)⟩
    · refine ⟨hsW r ⟨hr.1, hr.2.trans r3.le⟩, ?_⟩
      show Real.exp h₂ < ‖g r‖; rw [gn, Real.exp_lt_exp]
      nlinarith [mul_le_mul_of_nonneg_right hr.2 h3.le]
  have hlw2 : L₂ ⊆ W ∩ {z | ‖z‖ < Real.exp (-b)} := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨hsW r ⟨r2.le.trans hr.1, hr.2⟩, ?_⟩
    show ‖g r‖ < Real.exp (-b); rw [gn, Real.exp_lt_exp]
    nlinarith [mul_le_mul_of_nonneg_right hr.1 h3.le]
  obtain ⟨ε₁, e1, t1⟩ := c1.exists_cthickening_subset_open (hW.inter (isOpen_lt continuous_const continuous_norm)) hlw
  obtain ⟨ε₂, e2, t2⟩ := c2.exists_cthickening_subset_open (hW.inter (isOpen_lt continuous_norm continuous_const)) hlw2
  set ε := min (ε₁ / 2) ε₂
  have e0 : 0 < ε := by positivity
  have e3 : ε < ε₁ := (min_le_left _ _).trans_lt (half_lt_self e1)
  set Fr := {z : ℂ | -s₀ < z.re ∧ z.re < 0 ∧ |z.im| < 3 / 4}
  have hFr : Fr ⊆ fr := fun z hz => by
    have := abs_lt.1 hz.2.2
    exact ⟨⟨by linarith [hz.1], by linarith [hz.2.1]⟩, by linarith [this.1], by linarith [this.2]⟩
  have hFrc : Convex ℝ Fr := by
    have : Fr = Ioo (-s₀) 0 ×ℂ Ioo (-(3 / 4)) (3 / 4) := by
      ext z; constructor
      · rintro ⟨a1, a2, a3⟩; exact ⟨⟨a1, a2⟩, abs_lt.1 a3⟩
      · rintro ⟨a1, a2⟩; exact ⟨a1.1, a1.2, abs_lt.2 a2⟩
    rw [this]; exact cvx (convex_Ioo _ _) (convex_Ioo _ _)
  have t1' : thickening ε₁ L₁ ⊆ W ∩ {z | Real.exp h₂ < ‖z‖} := (thickening_subset_cthickening _ _).trans t1
  have hO : thickening ε (L₁ ∪ L₂) = thickening ε L₁ ∪ thickening ε L₂ := thickening_union _ _ _
  have hp1 : F ⟨-s₁, 0⟩ ∈ L₁ := .inl (hseg 0 ⟨by norm_num, by norm_num⟩)
  have o1 : thickening ε L₁ ⊆ W := fun z hz => (t1' (thickening_mono e3.le _ hz)).1
  have o2 : thickening ε L₂ ⊆ W ∩ {z | ‖z‖ < Real.exp (-b)} := (thickening_subset_cthickening _ _).trans ((cthickening_mono (min_le_right _ _) _).trans t2)
  have hOW : thickening ε (L₁ ∪ L₂) ⊆ W := by rw [hO]; exact union_subset o1 (o2.trans inter_subset_left)
  have hNe : F '' Fr ∪ thickening ε₁ L₁ ⊆ F '' Fr ∪ W := union_subset_union_right _ (t1'.trans inter_subset_left)
  have hNH : F '' Fr ∪ thickening ε₁ L₁ ⊆ H := hNe.trans (union_subset (by rintro _ ⟨z, hz, rfl⟩; exact hFu (hFr hz)) hWu)
  refine ⟨thickening ε (L₁ ∪ L₂), F '' Fr ∪ thickening ε₁ L₁, pt '' cthickening ε L₁, ?_, hOW, hNe, ?_⟩
  · refine ⟨hFc, hFi, hFu, hα, hs, isOpen_thickening, ?_, hOW.trans hWu, ?_, hNH, ?_, fun z a1 a2 a3 => .inl ⟨z, ⟨a1, a2, a3⟩, rfl⟩,
      ((c1.cthickening).image OnePoint.continuous_coe).isClosed, image_mono ((cthickening_subset_thickening' e1 e3 _).trans subset_union_right), hang, hwide, ?_⟩
    · refine thick_conn ?_ ⟨_, .inl hp1⟩ e0
      rw [← hLe]
      exact hLc.union _ hL.right ⟨0, ⟨le_rfl, zero_le_one⟩, g0⟩ (isPreconnected_Icc.image _ gc.continuousOn)
    · refine (hFrc.isPreconnected.image _ (hFc.mono hFr)).union (F ⟨-s₁, 0⟩) ⟨_, ⟨?_, ?_, ?_⟩, rfl⟩ (self_subset_thickening e1 _ hp1) (thick_conn p1 ⟨_, hp1⟩ e1)
      · show -s₀ < -s₁; linarith [hs.2]
      · show -s₁ < 0; linarith [hs.1]
      · show |(0 : ℝ)| < _; norm_num
    · rintro z hz
      rw [low_pt (H_ne (hNH hz)), not_lt]
      rcases hz with ⟨w, hw, rfl⟩ | hz
      · exact hfr w hw.1 hw.2.1 hw.2.2
      · exact le_of_lt (t1' hz).2
    · have h01 : F ⟨-s₁, 0⟩ ≠ F ⟨-s₁, 1 / 2⟩ := fun e => by
        have a1 : ∀ y : ℝ, |y| ≤ 1 / 2 → (⟨-s₁, y⟩ : ℂ) ∈ fr := fun y hy => by
          have := abs_le.1 hy
          exact ⟨⟨by show -3 < -s₁; linarith [hs.2], by show -s₁ < 5; linarith [hs.1]⟩, by show -4 < y; linarith, by show y < 4; linarith⟩
        have := congrArg Complex.im (hFi (a1 0 (by norm_num)) (a1 (1 / 2) (by norm_num)) e)
        norm_num at this
      rcases hJ with ⟨h1, h2⟩ | ⟨l, l1, l2, -, l4, l5⟩
      · have a1 : F ⟨-s₁, 0⟩ ∈ L₀ ∪ g '' Icc 0 1 := .inl (hseg 0 ⟨by norm_num, by norm_num⟩)
        have a2 : F ⟨-s₁, 1 / 2⟩ ∈ L₀ ∪ g '' Icc 0 1 := .inl (hseg (1 / 2) ⟨by norm_num, by norm_num⟩)
        rw [h2] at a1 a2
        exact absurd (Eq.trans a1 (Eq.symm a2)) h01
      · refine ⟨l, l1, l2, fun t ht => self_subset_thickening e0 _ ?_, l4, fun y hy => ?_⟩
        · rw [← hLe, ← l5]; exact ⟨t, ht, rfl⟩
        · have : F ⟨-s₁, y⟩ ∈ l '' Icc 0 1 := by rw [l5]; exact .inl (hseg y hy)
          exact this
  · intro z hz hA
    rw [hO] at hz
    rcases hz with hz | hz
    · exact absurd ⟨z, thickening_subset_cthickening _ _ hz, rfl⟩ hA
    · rw [low_pt (H_ne (hWu (o2 hz).1))]; exact (o2 hz).2

end IGBlueprint.Lib.N14_1FinTrcRom
