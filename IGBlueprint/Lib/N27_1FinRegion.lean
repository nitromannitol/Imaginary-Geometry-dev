import IGBlueprint.Lib.N27_1FinCorr

/-!
# Node 27.1: the observation region

`Rg s r` is a star-shaped region of the half-plane whose closure meets the real line only in
`[-r, r]` and `[s - r, s + r]`. `exists_region_map` parametrizes it by the half-plane, flat over
both real intervals.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1

/-- One truncated cone over `[c - r, c + r]`. -/
def cone (c r : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.im < 2 ∧ |z.re - c| < r + z.im}

def Rg (s r : ℝ) : Set ℂ := cone 0 r ∪ cone s r

theorem isOpen_cone (c r : ℝ) : IsOpen (cone c r) := by
  have h1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h2 : IsOpen {z : ℂ | z.im < 2} := isOpen_lt Complex.continuous_im continuous_const
  have h3 : IsOpen {z : ℂ | |z.re - c| < r + z.im} := isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem convex_cone (c r : ℝ) : Convex ℝ (cone c r) := by
  intro x hx y hy a b ha hb hab
  have e1 : (a • x + b • y).im = a * x.im + b * y.im := by simp
  have e2 : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have hx3 := abs_lt.1 hx.2.2
  have hy3 := abs_lt.1 hy.2.2
  have hb' : b = 1 - a := by linarith
  rcases eq_or_lt_of_le ha with h0 | h0
  · have h1 : b = 1 := by linarith
    subst h1; rw [← h0]; simpa using hy
  · refine ⟨by rw [e1]; nlinarith [hx.1, hy.1, mul_pos h0 hx.1, mul_nonneg hb hy.1.le], ?_, ?_⟩
    · rw [e1]; nlinarith [hx.2.1, hy.2.1, mul_pos h0 (sub_pos.2 hx.2.1), mul_nonneg hb (sub_pos.2 hy.2.1).le]
    · rw [e1, e2, abs_lt, hb']
      have p1 := mul_pos h0 (sub_pos.2 hx3.1)
      have p2 := mul_pos h0 (sub_pos.2 hx3.2)
      have p3 := mul_nonneg hb (sub_pos.2 hy3.1).le
      have p4 := mul_nonneg hb (sub_pos.2 hy3.2).le
      rw [hb'] at p3 p4
      constructor <;> nlinarith

theorem isOpen_Rg (s r : ℝ) : IsOpen (Rg s r) := (isOpen_cone _ _).union (isOpen_cone _ _)

theorem Rg_sub {s r : ℝ} : Rg s r ⊆ H := by rintro z (h | h) <;> exact h.1

section Region

variable {s r : ℝ} (hs : s = 1 ∨ s = -1) (hr : 0 < r)
include hs hr

/-- The star centre. -/
theorem centre_mem : (((s / 2 : ℝ) : ℂ) + Complex.I) ∈ cone 0 r ∧ (((s / 2 : ℝ) : ℂ) + Complex.I) ∈ cone s r := by
  have e1 : (((s / 2 : ℝ) : ℂ) + Complex.I).im = 1 := by simp
  have e2 : (((s / 2 : ℝ) : ℂ) + Complex.I).re = s / 2 := by simp
  constructor <;> refine ⟨by rw [e1]; norm_num, by rw [e1]; norm_num, ?_⟩ <;> rw [e1, e2, abs_lt] <;>
    rcases hs with rfl | rfl <;> constructor <;> linarith

theorem star_Rg : StarConvex ℝ (((s / 2 : ℝ) : ℂ) + Complex.I) (Rg s r) := by
  obtain ⟨h1, h2⟩ := centre_mem hs hr
  rintro y (hy | hy) a b ha hb hab
  · exact Or.inl ((convex_cone _ _) h1 hy ha hb hab)
  · exact Or.inr ((convex_cone _ _) h2 hy ha hb hab)

theorem connected_Rg : IsConnected (Rg s r) :=
  ((star_Rg hs hr).isPathConnected (Or.inl (centre_mem hs hr).1)).isConnected

theorem simply_Rg : IsSimplyConnected (Rg s r) := by
  have hc := (star_Rg hs hr).contractibleSpace ⟨_, Or.inl (centre_mem hs hr).1⟩
  exact (inferInstance : SimplyConnectedSpace (Rg s r))

omit hr in
theorem isBounded_Rg : Bornology.IsBounded (Rg s r) := by
  refine (isBounded_iff_forall_norm_le).2 ⟨r + 5, ?_⟩
  have key : ∀ z : ℂ, 0 < z.im → z.im < 2 → |z.re| ≤ r + 3 → ‖z‖ ≤ r + 5 := fun z h1 h2 h3 =>
    (Complex.norm_le_abs_re_add_abs_im z).trans (by rw [abs_of_pos h1]; linarith)
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  rintro z (h | h)
  · exact key z h.1 h.2.1 (by have := h.2.2; rw [sub_zero] at this; linarith [h.2.1])
  · refine key z h.1 h.2.1 ?_
    have h1 : |z.re| ≤ |z.re - s| + |s| := by simpa using abs_add_le (z.re - s) s
    linarith [h.2.2, h.2.1]

omit hs hr in
/-- A half-disc over each base. -/
theorem halfdisc_Rg : H ∩ ball ((0 : ℝ) : ℂ) (min r 1) ⊆ Rg s r ∧ H ∩ ball (s : ℂ) (min r 1) ⊆ Rg s r := by
  have key : ∀ (c : ℝ) (z : ℂ), z ∈ H → z ∈ ball (c : ℂ) (min r 1) → z ∈ cone c r := by
    intro c z h1 h2
    have h3 : 0 < z.im := h1
    have h4 : ‖z - c‖ < min r 1 := by rwa [mem_ball, dist_eq_norm] at h2
    have h5 : |z.re - c| ≤ ‖z - c‖ := by simpa using Complex.abs_re_le_norm (z - c)
    have h6 : z.im ≤ ‖z - c‖ := by
      have := (le_abs_self _).trans (Complex.abs_im_le_norm (z - c))
      simpa using this
    exact ⟨h3, by linarith [min_le_right r 1], by linarith [min_le_left r 1]⟩
  exact ⟨fun z hz => Or.inl (key 0 z hz.1 hz.2), fun z hz => Or.inr (key s z hz.1 hz.2)⟩

theorem closure_Rg_real {x : ℝ} (hx : (x : ℂ) ∈ closure (Rg s r)) : |x| ≤ r ∨ |x - s| ≤ r := by
  have key : ∀ c : ℝ, IsClosed {z : ℂ | |z.re - c| ≤ r + z.im} := fun c =>
    isClosed_le (by fun_prop) (by fun_prop)
  rw [Rg, closure_union] at hx
  rcases hx with hx | hx
  · left
    have h1 : |(x : ℂ).re - 0| ≤ r + (x : ℂ).im :=
      closure_minimal (fun z (hz : z ∈ cone 0 r) => (hz.2.2.le : |z.re - 0| ≤ r + z.im)) (key 0) hx
    simpa using h1
  · right
    have h1 : |(x : ℂ).re - s| ≤ r + (x : ℂ).im :=
      closure_minimal (fun z (hz : z ∈ cone s r) => (hz.2.2.le : |z.re - s| ≤ r + z.im)) (key s) hx
    simpa using h1

/-- The region as a flat image of the half-plane. -/
theorem exists_region_map : ∃ (G k₀ k₁ : ℂ → ℂ) (δ : ℝ), 0 < δ ∧ DifferentiableOn ℂ G H ∧
    BijOn G H (Rg s r) ∧
    (FlatAt k₀ 0 δ ∧ k₀ 0 = 0 ∧ MapsTo k₀ (ball 0 δ) (ball 0 (min r 1)) ∧ EqOn G k₀ (H ∩ ball 0 δ)) ∧
    (FlatAt k₁ s δ ∧ k₁ s = s ∧ MapsTo k₁ (ball (s : ℂ) δ) (ball (s : ℂ) (min r 1)) ∧
      EqOn G k₁ (H ∩ ball (s : ℂ) δ)) := by
  have hm : 0 < min r 1 := lt_min hr one_pos
  have hne : Rg s r ≠ univ := fun h => by
    have h1 : (0 : ℂ) ∈ Rg s r := by rw [h]; trivial
    have h2 : 0 < (0 : ℂ).im := Rg_sub h1
    simp at h2
  have chart : ∀ c : ℝ, H ∩ ball (c : ℂ) (min r 1) ⊆ Rg s r → BdChart (Rg s r) id c (min r 1) :=
    fun c hc => ⟨hm, differentiableOn_id, injOn_id _, fun z hz => hc hz, fun t _ ht => by
      have h2 : 0 < (id (t : ℂ)).im := Rg_sub ht
      simp at h2⟩
  have hd : id ((0 : ℝ) : ℂ) ≠ id (s : ℂ) := fun h => by
    have h1 : (0 : ℝ) = s := Complex.ofReal_injective h
    rcases hs with rfl | rfl <;> norm_num at h1
  obtain ⟨G, k₀, k₁, δ, hδ, hGd, hGb, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ :=
    exists_two_flat (isOpen_Rg s r) (connected_Rg hs hr) (simply_Rg hs hr) hne
      (chart 0 halfdisc_Rg.1) (chart s halfdisc_Rg.2) hd hs
  refine ⟨G, k₀, k₁, δ, hδ, hGd, hGb, ⟨a1, by simpa using a2, ?_, a4⟩, ⟨b1, b2, b3, b4⟩⟩
  simpa using a3

end Region

end IGBlueprint.Lib.N27_1Fin
