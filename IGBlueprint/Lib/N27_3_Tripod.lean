import IGBlueprint.Lib.N5_4Parametrize

/-!
Three arcs in a half disc from `0`, from `±1` and from the circle that meet at one point can be
moved onto any other such configuration by a homeomorphism of the plane that fixes the real axis
and preserves the upper half plane (planar step of node 27.3).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N27_3Tripod

open IGBlueprint.Lib.N30_1Arc IGBlueprint.Lib.N5_4
open IGBlueprint

/-! ### Arcs -/

/-- The segment from `a` to `b`. -/
def seg (a b : ℂ) (t : ℝ) : ℂ := a + (t : ℂ) * (b - a)

/-- The arc of the circle of radius `R` from the angle `θ₀` to the angle `θ₁`. -/
def semi (R θ₀ θ₁ t : ℝ) : ℂ :=
  (R : ℂ) * Complex.exp ((((1 - t) * θ₀ + t * θ₁ : ℝ) : ℂ) * Complex.I)

/-- The concatenation of two parametrized arcs. -/
def cat (f g : ℝ → ℂ) (t : ℝ) : ℂ := if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)

theorem cat_left {f g : ℝ → ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : cat f g (t / 2) = f t := by
  rw [cat, if_pos (by linarith [ht.2])]
  congr 1; ring

theorem cat_right {f g : ℝ → ℂ} (h : f 1 = g 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cat f g ((1 + t) / 2) = g t := by
  rw [cat]
  split_ifs with h1
  · have h0 : t = 0 := by linarith [ht.1]
    subst h0
    rw [← h]; congr 1; ring
  · congr 1; ring

theorem arc_cat {f g : ℝ → ℂ} (h : f 1 = g 0) : arc (cat f g) = arc f ∪ arc g := by
  apply Subset.antisymm
  · rintro z ⟨t, ht, rfl⟩
    rw [cat]
    split_ifs with h1
    · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
    · exact Or.inr ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩
  · rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, cat_left ht⟩
    · exact ⟨(1 + t) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, cat_right h ht⟩

theorem isArc_cat {f g : ℝ → ℂ} {a b c : ℂ} (hf : IsArcFrom f a b) (hg : IsArcFrom g b c)
    (hfg : arc f ∩ arc g ⊆ {b}) : IsArcFrom (cat f g) a c := by
  obtain ⟨fc, fi, f0, f1⟩ := hf
  obtain ⟨gc, gi, g0, g1⟩ := hg
  have h : f 1 = g 0 := f1.trans g0.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (cat f g) (Icc 0 (1 / 2)) := by
      refine ContinuousOn.congr (fc.comp (by fun_prop : Continuous fun t : ℝ => 2 * t).continuousOn
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)) fun t ht => ?_
      rw [cat, if_pos ht.2]; rfl
    have h2 : ContinuousOn (cat f g) (Icc (1 / 2) 1) := by
      refine ContinuousOn.congr (gc.comp
        (by fun_prop : Continuous fun t : ℝ => 2 * t - 1).continuousOn
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)) fun t ht => ?_
      rcases eq_or_lt_of_le ht.1 with h3 | h3
      · rw [cat, if_pos h3.symm.le, ← h3]
        show f (2 * (1 / 2)) = g (2 * (1 / 2) - 1)
        norm_num [h]
      · rw [cat, if_neg (not_le.2 h3)]; rfl
    have h3 := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h3
  · have key : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ 1 / 2 → ¬ y ≤ 1 / 2 →
        cat f g x = cat f g y → False := by
      intro x hx y hy hx2 hy2 hxy
      rw [cat, cat, if_pos hx2, if_neg hy2] at hxy
      have hx' : 2 * x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
      have hy' : 2 * y - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hy.2]⟩
      have hb : g (2 * y - 1) = b := hfg ⟨⟨2 * x, hx', hxy⟩, ⟨2 * y - 1, hy', rfl⟩⟩
      have h4 := gi hy' ⟨le_rfl, zero_le_one⟩ (hb.trans g0.symm)
      exact hy2 (by linarith)
    intro x hx y hy hxy
    by_cases hx2 : x ≤ 1 / 2 <;> by_cases hy2 : y ≤ 1 / 2
    · rw [cat, cat, if_pos hx2, if_pos hy2] at hxy
      have := fi ⟨by linarith [hx.1], by linarith⟩ ⟨by linarith [hy.1], by linarith⟩ hxy
      linarith
    · exact (key x hx y hy hx2 hy2 hxy).elim
    · exact (key y hy x hx hy2 hx2 hxy.symm).elim
    · rw [cat, cat, if_neg hx2, if_neg hy2] at hxy
      have := gi ⟨by linarith, by linarith [hx.2]⟩ ⟨by linarith, by linarith [hy.2]⟩ hxy
      linarith
  · rw [cat, if_pos (by norm_num), mul_zero, f0]
  · rw [cat, if_neg (by norm_num)]
    norm_num [g1]

theorem isArc_seg {a b : ℂ} (h : a ≠ b) : IsArcFrom (seg a b) a b := by
  refine ⟨by unfold seg; fun_prop, fun x _ y _ hxy => ?_, by simp [seg], by simp [seg]⟩
  have h1 : ((x : ℂ) - y) * (b - a) = 0 := by
    unfold seg at hxy; linear_combination hxy
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact Complex.ofReal_injective (sub_eq_zero.1 h2)
  · exact absurd (sub_eq_zero.1 h2).symm h

theorem arc_seg_real {x y : ℝ} {z : ℂ} (hz : z ∈ arc (seg (x : ℂ) y)) :
    z.im = 0 ∧ z.re ∈ uIcc x y := by
  obtain ⟨t, ht, rfl⟩ := hz
  have h1 : seg (x : ℂ) y t = ((x + t * (y - x) : ℝ) : ℂ) := by simp [seg]
  rw [h1, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨rfl, ?_⟩
  rcases le_total x y with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith [ht.1, ht.2]
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith [ht.1, ht.2]

theorem mem_arc_seg_real {x y r : ℝ} (hr : r ∈ uIcc x y) : (r : ℂ) ∈ arc (seg (x : ℂ) y) := by
  rw [← segment_eq_uIcc, segment_eq_image'] at hr
  obtain ⟨t, ht, rfl⟩ := hr
  exact ⟨t, ht, by simp [seg]⟩

/-- A point of the circle part of the boundary. -/
theorem arc_semi {R θ₀ θ₁ : ℝ} {z : ℂ} (hz : z ∈ arc (semi R θ₀ θ₁)) :
    ∃ θ ∈ uIcc θ₀ θ₁, z = (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨(1 - t) * θ₀ + t * θ₁, ?_, rfl⟩
  rcases le_total θ₀ θ₁ with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith [ht.1, ht.2]
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith [ht.1, ht.2]

theorem mem_arc_semi {R θ₀ θ₁ θ : ℝ} (hθ : θ ∈ uIcc θ₀ θ₁) :
    (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ arc (semi R θ₀ θ₁) := by
  rw [← segment_eq_uIcc, segment_eq_image] at hθ
  obtain ⟨t, ht, rfl⟩ := hθ
  exact ⟨t, ht, by simp [semi]⟩

theorem norm_exp_point {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    ‖(R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = R := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hR]

theorem arg_exp_point {R θ : ℝ} (hR : 0 < R) (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    Complex.arg ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  rw [Complex.arg_real_mul _ hR, Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩

theorem im_exp_point (R θ : ℝ) :
    ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = R * Real.sin θ := by
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem isArc_semi {R θ₀ θ₁ : ℝ} (hR : 0 < R) (h0 : θ₀ ∈ Icc (0 : ℝ) Real.pi)
    (h1 : θ₁ ∈ Icc (0 : ℝ) Real.pi) (h : θ₀ ≠ θ₁) :
    IsArcFrom (semi R θ₀ θ₁) ((R : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))
      ((R : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * θ₀ + t * θ₁ ∈ Icc (0 : ℝ) Real.pi := by
    intro t ht
    have := (convex_Icc (0 : ℝ) Real.pi) h0 h1 (sub_nonneg.2 ht.2) ht.1 (by ring)
    simpa using this
  refine ⟨by unfold semi; fun_prop, fun x hx y hy hxy => ?_, by simp [semi], by simp [semi]⟩
  have h2 := congrArg Complex.arg hxy
  unfold semi at h2
  rw [arg_exp_point hR (hmem x hx), arg_exp_point hR (hmem y hy)] at h2
  have h3 : (x - y) * (θ₁ - θ₀) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exact absurd (sub_eq_zero.1 h4).symm h

/-! ### Tripods -/

/-- The open half disc of radius `R`. -/
def HD (R : ℝ) : Set ℂ := {z | 0 < z.im ∧ ‖z‖ < R}

/-- Three arcs meeting at one point of the half disc, starting at `0` and `s` and ending on the
circle. -/
structure Tripod (s R : ℝ) where
  α : ℝ → ℂ
  β : ℝ → ℂ
  γ : ℝ → ℂ
  αc : ContinuousOn α (Icc 0 1)
  αi : InjOn α (Icc 0 1)
  βc : ContinuousOn β (Icc 0 1)
  βi : InjOn β (Icc 0 1)
  γc : ContinuousOn γ (Icc 0 1)
  γi : InjOn γ (Icc 0 1)
  α0 : α 0 = 0
  β0 : β 0 = (s : ℂ)
  α1 : α 1 = γ 0
  β1 : β 1 = γ 0
  αin : ∀ t ∈ Ioc (0 : ℝ) 1, α t ∈ HD R
  βin : ∀ t ∈ Ioc (0 : ℝ) 1, β t ∈ HD R
  γin : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ HD R
  γnorm : ‖γ 1‖ = R
  γim : 0 < (γ 1).im
  αβ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, α t = β u → t = 1 ∧ u = 1
  αγ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, α t = γ u → t = 1 ∧ u = 0
  βγ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, β t = γ u → t = 1 ∧ u = 0

/-- The angle of the positive real point on the side `s`. -/
def θs (s : ℝ) : ℝ := if s = 1 then 0 else Real.pi

namespace Tripod

variable {s R : ℝ} (T : Tripod s R)

/-- The angle of the end point of the third arc. -/
def θq : ℝ := Complex.arg (T.γ 1)

/-- The arc from `0` to the end point. -/
def uII : ℝ → ℂ := cat T.α T.γ

/-- The boundary arc from `0` to the end point on the side away from `s`. -/
def vII : ℝ → ℂ := cat (seg 0 ((-s * R : ℝ) : ℂ)) (semi R (θs (-s)) T.θq)

/-- The boundary arc from `s` to the end point. -/
def vIII : ℝ → ℂ := cat (seg (s : ℂ) ((s * R : ℝ) : ℂ)) (semi R (θs s) T.θq)

def uIII : ℝ → ℂ := cat T.β T.γ

def vI : ℝ → ℂ := cat (seg 0 (s : ℂ)) T.β

/-- The first boundary arc of each of the three faces. -/
def U : Fin 3 → ℝ → ℂ := ![T.α, T.uII, T.uIII]

/-- The second boundary arc of each of the three faces. -/
def V : Fin 3 → ℝ → ℂ := ![T.vI, T.vII, T.vIII]

/-- The three faces. -/
def face (i : Fin 3) : Set ℂ := jordanIn (arc (T.U i) ∪ arc (T.V i))

/-- The boundary of a face. -/
def bd (i : Fin 3) : Set ℂ := arc (T.U i) ∪ arc (T.V i)

variable (hs : s = 1 ∨ s = -1) (hR : 1 < R)

theorem mem01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

theorem mem11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

include hs in
theorem ss : s * s = 1 := by rcases hs with h | h <;> subst h <;> norm_num

include hs in
theorem abs_s : |s| = 1 := by rcases hs with h | h <;> subst h <;> norm_num

theorem θs_mem (x : ℝ) : θs x ∈ Icc (0 : ℝ) Real.pi := by
  unfold θs; split_ifs <;> simp [Real.pi_pos.le]

include hs in
theorem exp_θs (r : ℝ) : (r : ℂ) * Complex.exp ((θs s : ℂ) * Complex.I) = ((s * r : ℝ) : ℂ) := by
  rcases hs with h | h <;> subst h
  · simp [θs]
  · simp [θs, show (-1 : ℝ) ≠ 1 by norm_num, Complex.exp_pi_mul_I]

include hs in
theorem exp_θn (r : ℝ) :
    (r : ℂ) * Complex.exp ((θs (-s) : ℂ) * Complex.I) = ((-s * r : ℝ) : ℂ) := by
  exact exp_θs (s := -s) (by rcases hs with h | h <;> subst h <;> norm_num) r

theorem θq_mem : T.θq ∈ Ioo (0 : ℝ) Real.pi := by
  have h1 : 0 ≤ T.θq := Complex.arg_nonneg_iff.2 T.γim.le
  refine ⟨lt_of_le_of_ne h1 fun h => ?_, ?_⟩
  · have := (Complex.arg_eq_zero_iff.1 h.symm).2
    exact T.γim.ne' this
  · exact Complex.arg_lt_pi_iff.2 (Or.inr T.γim.ne')

include hR in
theorem exp_θq : (R : ℂ) * Complex.exp ((T.θq : ℂ) * Complex.I) = T.γ 1 := by
  have h := Complex.norm_mul_exp_arg_mul_I (T.γ 1)
  rw [T.γnorm] at h
  exact h

theorem θs_ne_θq (x : ℝ) : θs x ≠ T.θq := by
  have h := T.θq_mem
  unfold θs; split_ifs
  · exact h.1.ne
  · exact h.2.ne'

/-- Points on the real axis or on the circle. -/
theorem not_mem_HD {z : ℂ} (h : z.im = 0 ∨ ‖z‖ = R) : z ∉ HD R := by
  rintro ⟨h1, h2⟩
  rcases h with h | h
  · exact h1.ne' h
  · exact h2.ne h

theorem α_cases {z : ℂ} (hz : z ∈ arc T.α) : z = 0 ∨ z ∈ HD R := by
  obtain ⟨t, ht, rfl⟩ := hz
  rcases eq_or_lt_of_le ht.1 with h | h
  · left; rw [← h, T.α0]
  · exact Or.inr (T.αin t ⟨h, ht.2⟩)

theorem β_cases {z : ℂ} (hz : z ∈ arc T.β) : z = (s : ℂ) ∨ z ∈ HD R := by
  obtain ⟨t, ht, rfl⟩ := hz
  rcases eq_or_lt_of_le ht.1 with h | h
  · left; rw [← h, T.β0]
  · exact Or.inr (T.βin t ⟨h, ht.2⟩)

theorem γ_cases {z : ℂ} (hz : z ∈ arc T.γ) : z = T.γ 1 ∨ z ∈ HD R := by
  obtain ⟨t, ht, rfl⟩ := hz
  rcases eq_or_lt_of_le ht.2 with h | h
  · left; rw [h]
  · exact Or.inr (T.γin t ⟨ht.1, h⟩)

theorem αβ_mem {z : ℂ} (h1 : z ∈ arc T.α) (h2 : z ∈ arc T.β) : z = T.γ 0 := by
  obtain ⟨t, ht, rfl⟩ := h1
  obtain ⟨u, hu, h⟩ := h2
  rw [(T.αβ t ht u hu h.symm).1, T.α1]

theorem αγ_mem {z : ℂ} (h1 : z ∈ arc T.α) (h2 : z ∈ arc T.γ) : z = T.γ 0 := by
  obtain ⟨t, ht, rfl⟩ := h1
  obtain ⟨u, hu, h⟩ := h2
  rw [(T.αγ t ht u hu h.symm).1, T.α1]

theorem βγ_mem {z : ℂ} (h1 : z ∈ arc T.β) (h2 : z ∈ arc T.γ) : z = T.γ 0 := by
  obtain ⟨t, ht, rfl⟩ := h1
  obtain ⟨u, hu, h⟩ := h2
  rw [(T.βγ t ht u hu h.symm).1, T.β1]

theorem c_mem_α : T.γ 0 ∈ arc T.α := ⟨1, mem11, T.α1⟩
theorem c_mem_β : T.γ 0 ∈ arc T.β := ⟨1, mem11, T.β1⟩
theorem c_mem_γ : T.γ 0 ∈ arc T.γ := ⟨0, mem01, rfl⟩
theorem c_mem_HD : T.γ 0 ∈ HD R := T.γin 0 ⟨le_rfl, zero_lt_one⟩

/-! #### Boundary points -/

include hs hR in
theorem segs_re {a b : ℝ} {z : ℂ} (hz : z ∈ arc (seg ((s * a : ℝ) : ℂ) ((s * b : ℝ) : ℂ)))
    (hab : a ≤ b) : z.im = 0 ∧ a ≤ s * z.re ∧ s * z.re ≤ b := by
  obtain ⟨h1, h2⟩ := arc_seg_real hz
  refine ⟨h1, ?_⟩
  rcases hs with h | h <;> subst h
  · rw [uIcc_of_le (by linarith)] at h2
    constructor <;> linarith [h2.1, h2.2]
  · rw [uIcc_of_ge (by linarith)] at h2
    constructor <;> linarith [h2.1, h2.2]

include hR in
theorem semi_pt {θ₀ : ℝ} (hθ : θ₀ ∈ Icc (0 : ℝ) Real.pi) {z : ℂ}
    (hz : z ∈ arc (semi R θ₀ T.θq)) :
    ∃ θ ∈ uIcc θ₀ T.θq, θ ∈ Icc (0 : ℝ) Real.pi ∧ ‖z‖ = R ∧ 0 ≤ z.im ∧ z.arg = θ ∧
      z = (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  obtain ⟨θ, h1, rfl⟩ := arc_semi hz
  have h2 : θ ∈ Icc (0 : ℝ) Real.pi :=
    uIcc_subset_Icc hθ (Ioo_subset_Icc_self T.θq_mem) h1
  have hR0 : (0 : ℝ) < R := by linarith
  refine ⟨θ, h1, h2, norm_exp_point hR0.le θ, ?_, arg_exp_point hR0 h2, rfl⟩
  rw [im_exp_point]
  exact mul_nonneg hR0.le (Real.sin_nonneg_of_nonneg_of_le_pi h2.1 h2.2)

include hR in
/-- The two semicircle arcs meet only at the end point. -/
theorem semi_inter (hs : s = 1 ∨ s = -1) {z : ℂ} (h1 : z ∈ arc (semi R (θs s) T.θq))
    (h2 : z ∈ arc (semi R (θs (-s)) T.θq)) : z = T.γ 1 := by
  obtain ⟨θ, hu, -, -, -, ha, he⟩ := T.semi_pt hR (θs_mem s) h1
  obtain ⟨θ', hu', -, -, -, ha', -⟩ := T.semi_pt hR (θs_mem (-s)) h2
  have hθ : θ = θ' := ha.symm.trans ha'
  have hq := T.θq_mem
  have h : θ = T.θq := by
    rw [← hθ] at hu'
    rcases hs with h | h <;> subst h <;>
      simp only [θs, neg_neg, if_true, show (-1 : ℝ) ≠ 1 by norm_num, if_false] at hu hu'
    · rw [uIcc_of_le hq.1.le] at hu
      rw [uIcc_of_ge hq.2.le] at hu'
      exact le_antisymm hu.2 hu'.1
    · rw [uIcc_of_ge hq.2.le] at hu
      rw [uIcc_of_le hq.1.le] at hu'
      exact le_antisymm hu'.2 hu.1
  rw [he, h, T.exp_θq hR]

/-! #### The boundary arcs are arcs -/

include hs hR in
theorem isArc_vII : IsArcFrom T.vII 0 (T.γ 1) := by
  have hR0 : (0 : ℝ) < R := by linarith
  have h1 : IsArcFrom (seg 0 ((-s * R : ℝ) : ℂ)) 0 ((-s * R : ℝ) : ℂ) := by
    refine isArc_seg fun h => ?_
    have h' : -s * R = 0 := Complex.ofReal_eq_zero.1 h.symm
    rcases hs with h2 | h2 <;> subst h2 <;> linarith
  have h2 := isArc_semi hR0 (θs_mem (-s)) (Ioo_subset_Icc_self T.θq_mem) (T.θs_ne_θq (-s))
  rw [exp_θn hs, T.exp_θq hR] at h2
  refine isArc_cat h1 h2 fun z hz => ?_
  obtain ⟨-, -, -, h3, -, -, -⟩ := T.semi_pt hR (θs_mem (-s)) hz.2
  have h4 : z ∈ arc (seg (((-s) * 0 : ℝ) : ℂ) (((-s) * R : ℝ) : ℂ)) := by
    rw [mul_zero, Complex.ofReal_zero]; exact hz.1
  obtain ⟨h5, h6, h7⟩ := segs_re (s := -s)
    (by rcases hs with h | h <;> subst h <;> norm_num) hR h4 hR0.le
  have h8 : z = (z.re : ℂ) := Complex.ext rfl (by simp [h5])
  have h9 : |z.re| = R := by rwa [h8, Complex.norm_real, Real.norm_eq_abs] at h3
  have h10 : -s * z.re = R := by
    rw [← h9, ← abs_of_nonneg h6, abs_mul, abs_neg, abs_s hs, one_mul]
  show z = ((-s * R : ℝ) : ℂ)
  rw [h8]
  congr 1
  have h11 := ss hs
  linear_combination -s * h10 - z.re * h11

include hs hR in
theorem isArc_vIII : IsArcFrom T.vIII (s : ℂ) (T.γ 1) := by
  have hR0 : (0 : ℝ) < R := by linarith
  have h1 : IsArcFrom (seg (s : ℂ) ((s * R : ℝ) : ℂ)) (s : ℂ) ((s * R : ℝ) : ℂ) := by
    refine isArc_seg fun h => ?_
    have h' : s = s * R := Complex.ofReal_injective h
    rcases hs with h2 | h2 <;> subst h2 <;> linarith
  have h2 := isArc_semi hR0 (θs_mem s) (Ioo_subset_Icc_self T.θq_mem) (T.θs_ne_θq s)
  rw [exp_θs hs, T.exp_θq hR] at h2
  refine isArc_cat h1 h2 fun z hz => ?_
  obtain ⟨-, -, -, h3, -, -, -⟩ := T.semi_pt hR (θs_mem s) hz.2
  have h4 : z ∈ arc (seg ((s * 1 : ℝ) : ℂ) ((s * R : ℝ) : ℂ)) := by
    rw [mul_one]; exact hz.1
  obtain ⟨h5, h6, h7⟩ := segs_re hs hR h4 hR.le
  have h8 : z = (z.re : ℂ) := Complex.ext rfl (by simp [h5])
  have h9 : |z.re| = R := by rwa [h8, Complex.norm_real, Real.norm_eq_abs] at h3
  have h10 : s * z.re = R := by
    rw [← h9, ← abs_of_nonneg (zero_le_one.trans h6), abs_mul, abs_s hs, one_mul]
  show z = ((s * R : ℝ) : ℂ)
  rw [h8]
  congr 1
  have h11 := ss hs
  linear_combination s * h10 - z.re * h11

include hR in
theorem isArc_uII : IsArcFrom T.uII 0 (T.γ 1) := by
  refine isArc_cat ⟨T.αc, T.αi, T.α0, T.α1⟩ ⟨T.γc, T.γi, rfl, rfl⟩ fun z hz => ?_
  exact T.αγ_mem hz.1 hz.2

theorem isArc_uIII : IsArcFrom T.uIII (s : ℂ) (T.γ 1) := by
  refine isArc_cat ⟨T.βc, T.βi, T.β0, T.β1⟩ ⟨T.γc, T.γi, rfl, rfl⟩ fun z hz => ?_
  exact T.βγ_mem hz.1 hz.2

include hs hR in
/-- A point of the segment from `0` to `s`. -/
theorem seg0_pt {z : ℂ} (hz : z ∈ arc (seg 0 (s : ℂ))) :
    z.im = 0 ∧ 0 ≤ s * z.re ∧ s * z.re ≤ 1 ∧ ‖z‖ < R := by
  have h4 : z ∈ arc (seg ((s * 0 : ℝ) : ℂ) ((s * 1 : ℝ) : ℂ)) := by
    rw [mul_zero, mul_one, Complex.ofReal_zero]; exact hz
  obtain ⟨h5, h6, h7⟩ := segs_re hs hR h4 zero_le_one
  have h8 : z = (z.re : ℂ) := Complex.ext rfl (by simp [h5])
  have h9 : |z.re| = s * z.re := by
    rw [← abs_of_nonneg h6, abs_mul, abs_s hs, one_mul]
  refine ⟨h5, h6, h7, ?_⟩
  rw [h8, Complex.norm_real, Real.norm_eq_abs, h9]
  exact h7.trans_lt hR

include hs hR in
theorem isArc_vI : IsArcFrom T.vI 0 (T.γ 0) := by
  have h1 : IsArcFrom (seg 0 (s : ℂ)) 0 (s : ℂ) := by
    refine isArc_seg fun h => ?_
    have h' : s = 0 := Complex.ofReal_eq_zero.1 h.symm
    rcases hs with h2 | h2 <;> subst h2 <;> norm_num at h'
  refine isArc_cat h1 ⟨T.βc, T.βi, T.β0, T.β1⟩ fun z hz => ?_
  rcases T.β_cases hz.2 with h | h
  · exact h
  · exact absurd h (not_mem_HD (Or.inl (seg0_pt hs hR hz.1).1))

include hs hR in
theorem isArc_U (i : Fin 3) :
    IsArcFrom (T.U i) (![0, 0, (s : ℂ)] i) (![T.γ 0, T.γ 1, T.γ 1] i) := by
  fin_cases i
  · exact ⟨T.αc, T.αi, T.α0, T.α1⟩
  · exact T.isArc_uII hR
  · exact T.isArc_uIII

include hs hR in
theorem isArc_V (i : Fin 3) :
    IsArcFrom (T.V i) (![0, 0, (s : ℂ)] i) (![T.γ 0, T.γ 1, T.γ 1] i) := by
  fin_cases i
  · exact T.isArc_vI hs hR
  · exact T.isArc_vII hs hR
  · exact T.isArc_vIII hs hR

/-! #### Arc sets -/

theorem arc_uII : arc T.uII = arc T.α ∪ arc T.γ := arc_cat T.α1
theorem arc_uIII : arc T.uIII = arc T.β ∪ arc T.γ := arc_cat T.β1

theorem arc_vI : arc T.vI = arc (seg 0 (s : ℂ)) ∪ arc T.β :=
  arc_cat (by rw [T.β0]; simp [seg])

include hs hR in
theorem arc_vII :
    arc T.vII = arc (seg 0 ((-s * R : ℝ) : ℂ)) ∪ arc (semi R (θs (-s)) T.θq) := by
  refine arc_cat ?_
  have h : semi R (θs (-s)) T.θq 0 = ((-s * R : ℝ) : ℂ) := by
    rw [← exp_θn hs]; simp [semi]
  rw [h]; simp [seg]

include hs hR in
theorem arc_vIII :
    arc T.vIII = arc (seg (s : ℂ) ((s * R : ℝ) : ℂ)) ∪ arc (semi R (θs s) T.θq) := by
  refine arc_cat ?_
  have h : semi R (θs s) T.θq 0 = ((s * R : ℝ) : ℂ) := by
    rw [← exp_θs hs]; simp [semi]
  rw [h]; simp [seg]

include hs hR in
theorem inter_UV (i : Fin 3) :
    arc (T.U i) ∩ arc (T.V i) ⊆ {![0, 0, (s : ℂ)] i, ![T.γ 0, T.γ 1, T.γ 1] i} := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hsemi : ∀ (x : ℝ) (z : ℂ), z ∈ arc (semi R (θs x) T.θq) → ‖z‖ = R := fun x z hz =>
    (T.semi_pt hR (θs_mem x) hz).choose_spec.2.2.1
  have hsegn : ∀ z ∈ arc (seg 0 ((-s * R : ℝ) : ℂ)), z.im = 0 ∧ 0 ≤ -s * z.re := by
    intro z hz
    have h4 : z ∈ arc (seg (((-s) * 0 : ℝ) : ℂ) (((-s) * R : ℝ) : ℂ)) := by
      rw [mul_zero, Complex.ofReal_zero]; exact hz
    obtain ⟨h5, h6, -⟩ := segs_re (s := -s)
      (by rcases hs with h | h <;> subst h <;> norm_num) hR h4 hR0.le
    exact ⟨h5, h6⟩
  have hsegs : ∀ z ∈ arc (seg (s : ℂ) ((s * R : ℝ) : ℂ)), z.im = 0 ∧ 1 ≤ s * z.re := by
    intro z hz
    have h4 : z ∈ arc (seg ((s * 1 : ℝ) : ℂ) ((s * R : ℝ) : ℂ)) := by rw [mul_one]; exact hz
    obtain ⟨h5, h6, -⟩ := segs_re hs hR h4 hR.le
    exact ⟨h5, h6⟩
  have h0R : ‖(0 : ℂ)‖ ≠ R := by rw [norm_zero]; exact hR0.ne
  have hsR : ‖(s : ℂ)‖ ≠ R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_s hs]; exact hR.ne
  fin_cases i
  · rintro z ⟨h1, h2⟩
    change z ∈ arc T.α at h1
    change z ∈ arc T.vI at h2
    change z = 0 ∨ z = T.γ 0
    rw [T.arc_vI] at h2
    rcases h2 with h2 | h2
    · rcases T.α_cases h1 with h | h
      · exact Or.inl h
      · exact absurd h (not_mem_HD (Or.inl (seg0_pt hs hR h2).1))
    · exact Or.inr (T.αβ_mem h1 h2)
  · rintro z ⟨h1, h2⟩
    change z ∈ arc T.uII at h1
    change z ∈ arc T.vII at h2
    change z = 0 ∨ z = T.γ 1
    rw [T.arc_uII] at h1
    have hbd : z.im = 0 ∨ ‖z‖ = R := by
      rw [T.arc_vII hs hR] at h2
      rcases h2 with h2 | h2
      · exact Or.inl (hsegn z h2).1
      · exact Or.inr (hsemi _ z h2)
    rcases h1 with h1 | h1
    · exact Or.inl ((T.α_cases h1).resolve_right fun h => not_mem_HD hbd h)
    · exact Or.inr ((T.γ_cases h1).resolve_right fun h => not_mem_HD hbd h)
  · rintro z ⟨h1, h2⟩
    change z ∈ arc T.uIII at h1
    change z ∈ arc T.vIII at h2
    change z = (s : ℂ) ∨ z = T.γ 1
    rw [T.arc_uIII] at h1
    have hbd : z.im = 0 ∨ ‖z‖ = R := by
      rw [T.arc_vIII hs hR] at h2
      rcases h2 with h2 | h2
      · exact Or.inl (hsegs z h2).1
      · exact Or.inr (hsemi _ z h2)
    rcases h1 with h1 | h1
    · exact Or.inl ((T.β_cases h1).resolve_right fun h => not_mem_HD hbd h)
    · exact Or.inr ((T.γ_cases h1).resolve_right fun h => not_mem_HD hbd h)

/-! ### The faces -/

include hs hR in
theorem isJordan_bd (i : Fin 3) : IsJordanCurve (T.bd i) :=
  isJordanCurve_arc_union (T.isArc_U hs hR i) (T.isArc_V hs hR i) (T.inter_UV hs hR i)

/-- The interior of a half disc is the inside of its boundary. -/
theorem jordanIn_halfDisc {J : Set ℂ} (hR0 : 0 < R)
    (hJ : ∀ z, z ∈ J ↔ (z.im = 0 ∧ ‖z‖ ≤ R) ∨ (0 ≤ z.im ∧ ‖z‖ = R)) : jordanIn J = HD R := by
  have hopen : IsOpen (HD R) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt continuous_norm continuous_const)
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ R} :=
    (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_norm continuous_const)
  have hsub : Jᶜ ⊆ HD R ∪ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ R}ᶜ := by
    intro z hz
    by_cases h : 0 ≤ z.im ∧ ‖z‖ ≤ R
    · refine Or.inl ⟨lt_of_le_of_ne h.1 fun h0 => ?_, lt_of_le_of_ne h.2 fun h0 => ?_⟩
      · exact hz ((hJ z).2 (Or.inl ⟨h0.symm, h.2⟩))
      · exact hz ((hJ z).2 (Or.inr ⟨h.1, h0⟩))
    · exact Or.inr h
  have hHDJ : HD R ⊆ Jᶜ := by
    intro z hz h
    rcases (hJ z).1 h with h | h
    · exact hz.1.ne' h.1
    · exact hz.2.ne h.2
  apply Subset.antisymm
  · intro z hz
    by_contra hzH
    have hzJ : z ∈ Jᶜ := hz.1
    have key : ∀ w : ℂ, w ≠ 0 → (fun t : ℝ => z + (t : ℂ) * w) '' Ici 0 ⊆ Jᶜ → False := by
      intro w hw hS
      have h1 : (fun t : ℝ => z + (t : ℂ) * w) '' Ici 0 ⊆ connectedComponentIn Jᶜ z :=
        (isPreconnected_ray z w).subset_connectedComponentIn
          ⟨0, self_mem_Ici, by simp⟩ hS
      exact not_isBounded_ray hw (hz.2.subset h1)
    by_cases him : z.im < 0
    · refine key (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero) ?_
      rintro _ ⟨t, ht, rfl⟩ h
      have h2 : (z + (t : ℂ) * -Complex.I).im = z.im - t := by simp [sub_eq_add_neg]
      have h3 : z.im - t < 0 := by linarith [show (0:ℝ) ≤ t from ht]
      rcases (hJ _).1 h with h | h
      · exact h3.ne (h2.symm.trans h.1)
      · exact h3.not_ge (h2 ▸ h.1)
    · have hn : R < ‖z‖ := by
        rcases hsub hzJ with h | h
        · exact absurd h hzH
        · exact not_le.1 fun hle => h ⟨not_lt.1 him, hle⟩
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hn
        linarith
      refine key z hz0 ?_
      rintro _ ⟨t, ht, rfl⟩ h
      have h2 : z + (t : ℂ) * z = ((1 + t : ℝ) : ℂ) * z := by push_cast; ring
      have h3 : R < ‖z + (t : ℂ) * z‖ := by
        rw [h2, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [show (0:ℝ) ≤ t from ht])]
        exact hn.trans_le (le_mul_of_one_le_left (norm_nonneg _)
          (by linarith [show (0:ℝ) ≤ t from ht]))
      rcases (hJ _).1 h with h | h
      · exact h3.not_ge h.2
      · exact h3.ne' h.2
  · intro z hz
    refine ⟨hHDJ hz, ?_⟩
    have h1 : connectedComponentIn Jᶜ z ⊆ HD R := by
      refine IsPreconnected.subset_left_of_subset_union hopen hcl.isOpen_compl ?_
        ((connectedComponentIn_subset _ _).trans hsub)
        ⟨z, mem_connectedComponentIn (hHDJ hz), hz⟩ isPreconnected_connectedComponentIn
      exact disjoint_left.2 fun w hw hw' => hw' ⟨hw.1.le, hw.2.le⟩
    exact (isBounded_closedBall (x := (0:ℂ)) (r := R)).subset fun w hw => by
      simpa using (h1 hw).2.le

include hs hR in
/-- The three faces lie in the half disc, are pairwise disjoint, and with the two arcs into the
meeting point they exhaust it. -/
theorem faces :
    (∀ i, T.face i ⊆ HD R) ∧ (∀ i j, i ≠ j → Disjoint (T.face i) (T.face j)) ∧
      HD R ⊆ T.face 0 ∪ T.face 1 ∪ T.face 2 ∪ arc T.α ∪ arc T.β ∪ arc T.γ := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with h | h <;> subst h <;> norm_num
  have hss := ss hs
  set P : ℝ → ℂ := cat (seg 0 ((s * R : ℝ) : ℂ)) (semi R (θs s) T.θq) with hPdef
  have hsemiP : semi R (θs s) T.θq 0 = ((s * R : ℝ) : ℂ) := by
    rw [← exp_θs hs]; simp [semi]
  have harcP : arc P = arc (seg 0 ((s * R : ℝ) : ℂ)) ∪ arc (semi R (θs s) T.θq) :=
    arc_cat (by rw [hsemiP]; simp [seg])
  have hsegP : ∀ z ∈ arc (seg 0 ((s * R : ℝ) : ℂ)), z.im = 0 ∧ 0 ≤ s * z.re ∧ s * z.re ≤ R := by
    intro z hz
    have h4 : z ∈ arc (seg ((s * 0 : ℝ) : ℂ) ((s * R : ℝ) : ℂ)) := by
      rw [mul_zero, Complex.ofReal_zero]; exact hz
    exact segs_re hs hR h4 hR0.le
  have hsegN : ∀ z ∈ arc (seg 0 ((-s * R : ℝ) : ℂ)), z.im = 0 ∧ 0 ≤ -s * z.re ∧ -s * z.re ≤ R := by
    intro z hz
    have h4 : z ∈ arc (seg (((-s) * 0 : ℝ) : ℂ) (((-s) * R : ℝ) : ℂ)) := by
      rw [mul_zero, Complex.ofReal_zero]; exact hz
    exact segs_re hs' hR h4 hR0.le
  have hsegS : ∀ z ∈ arc (seg (s : ℂ) ((s * R : ℝ) : ℂ)), z.im = 0 ∧ 1 ≤ s * z.re ∧ s * z.re ≤ R := by
    intro z hz
    have h4 : z ∈ arc (seg ((s * 1 : ℝ) : ℂ) ((s * R : ℝ) : ℂ)) := by rw [mul_one]; exact hz
    exact segs_re hs hR h4 hR.le
  have hsemi : ∀ (x : ℝ) (z : ℂ), z ∈ arc (semi R (θs x) T.θq) → ‖z‖ = R := fun x z hz =>
    (T.semi_pt hR (θs_mem x) hz).choose_spec.2.2.1
  have hPbd : ∀ z ∈ arc P, z.im = 0 ∨ ‖z‖ = R := by
    intro z hz
    rw [harcP] at hz
    rcases hz with h | h
    · exact Or.inl (hsegP z h).1
    · exact Or.inr (hsemi _ z h)
  have hVbd : ∀ z ∈ arc T.vII, z.im = 0 ∨ ‖z‖ = R := by
    intro z hz
    rw [T.arc_vII hs hR] at hz
    rcases hz with h | h
    · exact Or.inl (hsegN z h).1
    · exact Or.inr (hsemi _ z h)
  have hPa : IsArcFrom P 0 (T.γ 1) := by
    have h1 : IsArcFrom (seg 0 ((s * R : ℝ) : ℂ)) 0 ((s * R : ℝ) : ℂ) := by
      refine isArc_seg fun h => ?_
      have h' : s * R = 0 := Complex.ofReal_eq_zero.1 h.symm
      rcases hs with h2 | h2 <;> subst h2 <;> linarith
    have h2 := isArc_semi hR0 (θs_mem s) (Ioo_subset_Icc_self T.θq_mem) (T.θs_ne_θq s)
    rw [exp_θs hs, T.exp_θq hR] at h2
    refine isArc_cat h1 h2 fun z hz => ?_
    obtain ⟨h5, h6, -⟩ := hsegP z hz.1
    have h3 := hsemi _ z hz.2
    have h8 : z = (z.re : ℂ) := Complex.ext rfl (by simp [h5])
    have h9 : |z.re| = R := by rwa [h8, Complex.norm_real, Real.norm_eq_abs] at h3
    have h10 : s * z.re = R := by
      rw [← h9, ← abs_of_nonneg h6, abs_mul, abs_s hs, one_mul]
    show z = ((s * R : ℝ) : ℂ)
    rw [h8]
    congr 1
    linear_combination s * h10 - z.re * hss
  have hPV : arc P ∩ arc T.vII ⊆ {0, T.γ 1} := by
    rintro z ⟨h1, h2⟩
    rw [harcP] at h1
    rw [T.arc_vII hs hR] at h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · refine Or.inl ?_
      obtain ⟨a1, a2, -⟩ := hsegP z h1
      obtain ⟨-, b2, -⟩ := hsegN z h2
      have h3 : s * z.re = 0 := le_antisymm (by linarith) a2
      have h4 : z.re = 0 := by
        rcases mul_eq_zero.1 h3 with h | h
        · rcases hs with h' | h' <;> rw [h'] at h <;> norm_num at h
        · exact h
      exact Complex.ext h4 a1
    · exfalso
      obtain ⟨a1, a2, -⟩ := hsegP z h1
      obtain ⟨θ, hu, hθ, hn, -, -, he⟩ := T.semi_pt hR (θs_mem (-s)) h2
      have h8 : z = (z.re : ℂ) := Complex.ext rfl (by simp [a1])
      have h9 : |z.re| = R := by rwa [h8, Complex.norm_real, Real.norm_eq_abs] at hn
      have h10 : z = ((s * R : ℝ) : ℂ) := by
        have h11 : s * z.re = R := by
          rw [← h9, ← abs_of_nonneg a2, abs_mul, abs_s hs, one_mul]
        rw [h8]; congr 1
        linear_combination s * h11 - z.re * hss
      have h12 : θ = θs s := by
        have h13 : z.arg = θs s := by
          rw [h10, ← exp_θs hs, arg_exp_point hR0 (θs_mem s)]
        have h14 : z.arg = θ := by rw [he, arg_exp_point hR0 hθ]
        exact h14.symm.trans h13
      have hq := T.θq_mem
      rw [h12] at hu
      rcases hs with h | h <;> subst h <;>
        simp only [θs, neg_neg, if_true, show (-1 : ℝ) ≠ 1 by norm_num, if_false] at hu
      · rw [uIcc_of_ge hq.2.le] at hu
        exact absurd hu.1 (not_le.2 hq.1)
      · rw [uIcc_of_le hq.1.le] at hu
        exact absurd hu.2 (not_le.2 hq.2)
    · exfalso
      have hn := hsemi _ z h1
      obtain ⟨b1, b2, -⟩ := hsegN z h2
      obtain ⟨θ, hu, hθ, -, -, -, he⟩ := T.semi_pt hR (θs_mem s) h1
      have h8 : z = (z.re : ℂ) := Complex.ext rfl (by simp [b1])
      have h9 : |z.re| = R := by rwa [h8, Complex.norm_real, Real.norm_eq_abs] at hn
      have h10 : z = ((-s * R : ℝ) : ℂ) := by
        have h11 : -s * z.re = R := by
          rw [← h9, ← abs_of_nonneg b2, abs_mul, abs_neg, abs_s hs, one_mul]
        rw [h8]; congr 1
        linear_combination -s * h11 - z.re * hss
      have h12 : θ = θs (-s) := by
        have h13 : z.arg = θs (-s) := by
          rw [h10, ← exp_θn hs, arg_exp_point hR0 (θs_mem (-s))]
        have h14 : z.arg = θ := by rw [he, arg_exp_point hR0 hθ]
        exact h14.symm.trans h13
      have hq := T.θq_mem
      rw [h12] at hu
      rcases hs with h | h <;> subst h <;>
        simp only [θs, neg_neg, if_true, show (-1 : ℝ) ≠ 1 by norm_num, if_false] at hu
      · rw [uIcc_of_le hq.1.le] at hu
        exact absurd hu.2 (not_le.2 hq.2)
      · rw [uIcc_of_ge hq.2.le] at hu
        exact absurd hu.1 (not_le.2 hq.1)
    · exact Or.inr (T.semi_inter hR hs h1 h2)
  have huP : arc P ∩ arc T.uII ⊆ {0, T.γ 1} := by
    rintro z ⟨h1, h2⟩
    have hbd := hPbd z h1
    rw [T.arc_uII] at h2
    rcases h2 with h2 | h2
    · exact Or.inl ((T.α_cases h2).resolve_right fun h => not_mem_HD hbd h)
    · exact Or.inr ((T.γ_cases h2).resolve_right fun h => not_mem_HD hbd h)
  have huV : arc T.vII ∩ arc T.uII ⊆ {0, T.γ 1} := fun z hz =>
    T.inter_UV hs hR 1 ⟨hz.2, hz.1⟩
  have hJ0 : jordanIn (arc P ∪ arc T.vII) = HD R := by
    refine jordanIn_halfDisc hR0 fun z => ?_
    rw [harcP, T.arc_vII hs hR]
    constructor
    · rintro ((h | h) | (h | h))
      · obtain ⟨a1, a2, a3⟩ := hsegP z h
        have h8 : z = (z.re : ℂ) := Complex.ext rfl (by simp [a1])
        refine Or.inl ⟨a1, ?_⟩
        rw [h8, Complex.norm_real, Real.norm_eq_abs,
          show |z.re| = s * z.re by rw [← abs_of_nonneg a2, abs_mul, abs_s hs, one_mul]]
        exact a3
      · obtain ⟨θ, -, -, hn, hi, -, -⟩ := T.semi_pt hR (θs_mem s) h
        exact Or.inr ⟨hi, hn⟩
      · obtain ⟨a1, a2, a3⟩ := hsegN z h
        have h8 : z = (z.re : ℂ) := Complex.ext rfl (by simp [a1])
        refine Or.inl ⟨a1, ?_⟩
        rw [h8, Complex.norm_real, Real.norm_eq_abs,
          show |z.re| = -s * z.re by rw [← abs_of_nonneg a2, abs_mul, abs_neg, abs_s hs, one_mul]]
        exact a3
      · obtain ⟨θ, -, -, hn, hi, -, -⟩ := T.semi_pt hR (θs_mem (-s)) h
        exact Or.inr ⟨hi, hn⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have h8 : z = (z.re : ℂ) := Complex.ext rfl (by simp [h1])
        have h9 : |z.re| ≤ R := by rwa [h8, Complex.norm_real, Real.norm_eq_abs] at h2
        rcases le_total 0 (s * z.re) with h | h
        · refine Or.inl (Or.inl ?_)
          rw [h8, ← Complex.ofReal_zero]
          refine mem_arc_seg_real ?_
          have h10 : s * z.re ≤ R := by
            rw [← abs_of_nonneg h, abs_mul, abs_s hs, one_mul]; exact h9
          rcases hs with h' | h' <;> subst h'
          · rw [uIcc_of_le (by linarith)]
            constructor <;> linarith
          · rw [uIcc_of_ge (by linarith)]
            constructor <;> linarith
        · refine Or.inr (Or.inl ?_)
          rw [h8, ← Complex.ofReal_zero]
          refine mem_arc_seg_real ?_
          have h10 : -(s * z.re) ≤ R := by
            rw [← abs_of_nonpos h, abs_mul, abs_s hs, one_mul]; exact h9
          rcases hs with h' | h' <;> subst h'
          · rw [uIcc_of_ge (by linarith)]
            constructor <;> linarith
          · rw [uIcc_of_le (by linarith)]
            constructor <;> linarith
      · have harg : z.arg ∈ Icc (0 : ℝ) Real.pi :=
          ⟨Complex.arg_nonneg_iff.2 h1, Complex.arg_le_pi z⟩
        have he : z = (R : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) := by
          have h := Complex.norm_mul_exp_arg_mul_I z
          rw [h2] at h
          exact h.symm
        have hq := T.θq_mem
        have h0 : θs 1 = 0 := by simp [θs]
        have hπ : θs (-1) = Real.pi := by simp [θs, show (-1 : ℝ) ≠ 1 by norm_num]
        have hor : z.arg ∈ uIcc (θs s) T.θq ∨ z.arg ∈ uIcc (θs (-s)) T.θq := by
          rcases le_total z.arg T.θq with h | h
          · have h3 : z.arg ∈ uIcc (θs 1) T.θq := by
              rw [h0, uIcc_of_le hq.1.le]; exact ⟨harg.1, h⟩
            rcases hs with h' | h' <;> subst h'
            · exact Or.inl h3
            · exact Or.inr (by rwa [neg_neg])
          · have h3 : z.arg ∈ uIcc (θs (-1)) T.θq := by
              rw [hπ, uIcc_of_ge hq.2.le]; exact ⟨h, harg.2⟩
            rcases hs with h' | h' <;> subst h'
            · exact Or.inr h3
            · exact Or.inl h3
        rcases hor with h | h
        · refine Or.inl (Or.inr ?_)
          rw [he]
          exact mem_arc_semi h
        · refine Or.inr (Or.inr ?_)
          rw [he]
          exact mem_arc_semi h
  -- first crosscut
  have huII := T.isArc_uII hR
  have hVII := T.isArc_vII hs hR
  have hin : arcInt T.uII ⊆ jordanIn (arc P ∪ arc T.vII) := by
    rw [hJ0]
    rintro _ ⟨t, ht, rfl⟩
    show cat T.α T.γ t ∈ HD R
    rw [cat]
    split_ifs with h
    · exact T.αin _ ⟨by linarith [ht.1], by linarith⟩
    · exact T.γin _ ⟨by linarith, by linarith [ht.2]⟩
  have h1 := jordanIn_diff_arc hPa hVII huII hPV huP huV hin
  have d1 := disjoint_jordanIn_left_right hPa hVII huII hPV huP huV hin
  rw [hJ0] at h1
  set E : Set ℂ := jordanIn (arc P ∪ arc T.uII) with hE
  have hF1 : jordanIn (arc T.vII ∪ arc T.uII) = T.face 1 := by
    show _ = jordanIn (arc T.uII ∪ arc T.vII)
    rw [union_comm]
  rw [hF1] at h1 d1
  -- second crosscut
  set u1 : ℝ → ℂ := cat (seg (s : ℂ) 0) T.α with hu1def
  set g' : ℝ → ℂ := fun t => T.γ (1 - t) with hg'
  set v1 : ℝ → ℂ := cat T.vIII g' with hv1def
  have harcg : arc g' = arc T.γ := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [hg']⟩
  have hg'a : IsArcFrom g' (T.γ 1) (T.γ 0) := by
    refine ⟨T.γc.comp (by fun_prop : Continuous fun t : ℝ => 1 - t).continuousOn
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩), fun x hx y hy h => ?_,
      by simp [hg'], by simp [hg']⟩
    have := T.γi ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩ h
    linarith
  have hsegs0 : ∀ z ∈ arc (seg (s : ℂ) 0), z ∈ arc (seg 0 (s : ℂ)) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [seg]; ring⟩
  have hsegs0' : ∀ z ∈ arc (seg 0 (s : ℂ)), z ∈ arc (seg (s : ℂ) 0) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [seg]; ring⟩
  have harcu1 : arc u1 = arc (seg 0 (s : ℂ)) ∪ arc T.α := by
    rw [hu1def, arc_cat (by rw [T.α0]; simp [seg])]
    congr 1
    exact Subset.antisymm hsegs0 hsegs0'
  have harcv1 : arc v1 = arc T.vIII ∪ arc T.γ := by
    rw [hv1def, arc_cat ((T.isArc_vIII hs hR).2.2.2.trans hg'a.2.2.1.symm), harcg]
  have hu1a : IsArcFrom u1 (s : ℂ) (T.γ 0) := by
    have h2 : IsArcFrom (seg (s : ℂ) 0) (s : ℂ) 0 := by
      refine isArc_seg fun h => ?_
      have h' : s = 0 := Complex.ofReal_eq_zero.1 h
      rcases hs with h3 | h3 <;> subst h3 <;> norm_num at h'
    refine isArc_cat h2 ⟨T.αc, T.αi, T.α0, T.α1⟩ fun z hz => ?_
    rcases T.α_cases hz.2 with h | h
    · exact h
    · exact absurd h (not_mem_HD (Or.inl (seg0_pt hs hR (hsegs0 z hz.1)).1))
  have hVbd3 : ∀ z ∈ arc T.vIII, z.im = 0 ∨ ‖z‖ = R := by
    intro z hz
    rw [T.arc_vIII hs hR] at hz
    rcases hz with h | h
    · exact Or.inl (hsegS z h).1
    · exact Or.inr (hsemi _ z h)
  have hv1a : IsArcFrom v1 (s : ℂ) (T.γ 0) := by
    refine isArc_cat (T.isArc_vIII hs hR) hg'a fun z hz => ?_
    have h2 : z ∈ arc T.γ := harcg ▸ hz.2
    exact (T.γ_cases h2).resolve_right fun h => not_mem_HD (hVbd3 z hz.1) h
  have hβa : IsArcFrom T.β (s : ℂ) (T.γ 0) := ⟨T.βc, T.βi, T.β0, T.β1⟩
  have hsR : ‖(s : ℂ)‖ ≠ R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_s hs]; exact hR.ne
  have h11 : arc u1 ∩ arc v1 ⊆ {(s : ℂ), T.γ 0} := by
    rintro z ⟨a, b⟩
    rw [harcu1] at a
    rw [harcv1] at b
    rcases a with a | a <;> rcases b with b | b
    · refine Or.inl ?_
      obtain ⟨a1, a2, a3, a4⟩ := seg0_pt hs hR a
      rw [T.arc_vIII hs hR] at b
      rcases b with b | b
      · obtain ⟨-, b2, -⟩ := hsegS z b
        have h4 : s * z.re = 1 := le_antisymm a3 b2
        refine Complex.ext ?_ (by simpa using a1)
        rw [Complex.ofReal_re]
        linear_combination s * h4 - z.re * hss
      · exact absurd (hsemi _ z b) a4.ne
    · have h2 := (seg0_pt hs hR a).1
      rcases T.γ_cases b with h | h
      · have := T.γim
        rw [← h, h2] at this
        exact absurd this (lt_irrefl 0)
      · exact absurd h (not_mem_HD (Or.inl h2))
    · exfalso
      have hbd := hVbd3 z b
      rcases T.α_cases a with h | h
      · rcases (show z ∈ arc (seg (s : ℂ) ((s * R : ℝ) : ℂ)) ∪ arc (semi R (θs s) T.θq) from
          T.arc_vIII hs hR ▸ b) with b | b
        · have := (hsegS z b).2.1
          rw [h] at this
          simp at this
          linarith
        · have := hsemi _ z b
          rw [h, norm_zero] at this
          exact hR0.ne this
      · exact not_mem_HD hbd h
    · exact Or.inr (T.αγ_mem a b)
  have h12 : arc u1 ∩ arc T.β ⊆ {(s : ℂ), T.γ 0} := by
    rintro z ⟨a, b⟩
    rw [harcu1] at a
    rcases a with a | a
    · exact Or.inl ((T.β_cases b).resolve_right fun h =>
        not_mem_HD (Or.inl (seg0_pt hs hR a).1) h)
    · exact Or.inr (T.αβ_mem a b)
  have h13 : arc v1 ∩ arc T.β ⊆ {(s : ℂ), T.γ 0} := by
    rintro z ⟨a, b⟩
    rw [harcv1] at a
    rcases a with a | a
    · exact Or.inl ((T.β_cases b).resolve_right fun h => not_mem_HD (hVbd3 z a) h)
    · exact Or.inr (T.βγ_mem b a)
  have hset : arc u1 ∪ arc v1 = arc P ∪ arc T.uII := by
    rw [harcu1, harcv1, T.arc_vIII hs hR, harcP, T.arc_uII]
    have hsplit : arc (seg 0 (s : ℂ)) ∪ arc (seg (s : ℂ) ((s * R : ℝ) : ℂ)) =
        arc (seg 0 ((s * R : ℝ) : ℂ)) := by
      apply Subset.antisymm
      · rintro z (h | h)
        · obtain ⟨a1, a2, a3, -⟩ := seg0_pt hs hR h
          rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [a1]), ← Complex.ofReal_zero]
          refine mem_arc_seg_real ?_
          rcases hs with h' | h' <;> subst h'
          · rw [uIcc_of_le (by linarith)]
            constructor <;> linarith
          · rw [uIcc_of_ge (by linarith)]
            constructor <;> linarith
        · obtain ⟨a1, a2, a3⟩ := hsegS z h
          rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [a1]), ← Complex.ofReal_zero]
          refine mem_arc_seg_real ?_
          rcases hs with h' | h' <;> subst h'
          · rw [uIcc_of_le (by linarith)]
            constructor <;> linarith
          · rw [uIcc_of_ge (by linarith)]
            constructor <;> linarith
      · intro z h
        obtain ⟨a1, a2, a3⟩ := hsegP z h
        have h8 : z = (z.re : ℂ) := Complex.ext rfl (by simp [a1])
        rcases le_total (s * z.re) 1 with h' | h'
        · refine Or.inl ?_
          rw [h8, ← Complex.ofReal_zero]
          refine mem_arc_seg_real ?_
          rcases hs with h'' | h'' <;> subst h''
          · rw [uIcc_of_le (by linarith)]
            constructor <;> linarith
          · rw [uIcc_of_ge (by linarith)]
            constructor <;> linarith
        · refine Or.inr ?_
          rw [h8]
          refine mem_arc_seg_real ?_
          rcases hs with h'' | h'' <;> subst h''
          · rw [uIcc_of_le (by linarith)]
            constructor <;> linarith
          · rw [uIcc_of_ge (by linarith)]
            constructor <;> linarith
    rw [← hsplit]
    ac_rfl
  have hβin : arcInt T.β ⊆ jordanIn (arc u1 ∪ arc v1) := by
    rw [hset, ← hE]
    have h2 : arcInt T.β ⊆ T.face 1 ∪ E := by
      rintro _ ⟨t, ht, rfl⟩
      rw [union_comm, ← h1]
      refine ⟨T.βin t ⟨ht.1, ht.2.le⟩, fun h => ?_⟩
      rw [T.arc_uII] at h
      have hIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      rcases h with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
      · exact ht.2.ne (T.αβ a ha t hIcc h).2
      · exact ht.2.ne (T.βγ t hIcc a ha h.symm).1
    have hJ1 : IsJordanCurve (arc T.uII ∪ arc T.vII) := T.isJordan_bd hs hR 1
    have hJE : IsJordanCurve (arc P ∪ arc T.uII) := isJordanCurve_arc_union hPa huII huP
    have hpre : IsPreconnected (arcInt T.β) := hβa.isPreconnected_arcInt
    have hopen1 : IsOpen (T.face 1) := InteractingSLE.WangWu.isOpen_jordanIn hJ1
    have hopenE : IsOpen E := InteractingSLE.WangWu.isOpen_jordanIn hJE
    have hdis : Disjoint E (T.face 1) := d1
    rcases hpre.subset_or_subset hopenE hopen1 hdis (by rwa [union_comm]) with h | h
    · exact h
    · exfalso
      have h0 : (s : ℂ) ∈ closure (arcInt T.β) := by
        have h3 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
          rw [closure_Ioo zero_ne_one]; exact mem01
        have h4 := ContinuousWithinAt.mem_closure_image
          ((T.βc 0 mem01).mono Ioo_subset_Icc_self) h3
        rwa [T.β0] at h4
      have h5 : (s : ℂ) ∈ closure (T.face 1) := closure_mono h h0
      change (s : ℂ) ∈ closure (jordanIn (arc T.uII ∪ arc T.vII)) at h5
      rw [InteractingSLE.WangWu.closure_jordanIn hJ1] at h5
      rcases h5 with h5 | h5
      · have h6 : (s : ℂ) ∈ jordanIn (arc P ∪ arc T.vII) := by
          have h7 : (s : ℂ) ∈ HD R \ arc T.uII := h1 ▸ Or.inr h5
          rw [hJ0]; exact h7.1
        rw [hJ0] at h6
        exact not_mem_HD (Or.inl (Complex.ofReal_im s)) h6
      · rw [T.arc_uII, T.arc_vII hs hR] at h5
        rcases h5 with (h5 | h5) | (h5 | h5)
        · rcases T.α_cases h5 with h | h
          · have h' : s = 0 := Complex.ofReal_eq_zero.1 h
            rcases hs with h3 | h3 <;> subst h3 <;> norm_num at h'
          · exact not_mem_HD (Or.inl (Complex.ofReal_im s)) h
        · rcases T.γ_cases h5 with h | h
          · have := T.γim
            rw [← h, Complex.ofReal_im] at this
            exact lt_irrefl 0 this
          · exact not_mem_HD (Or.inl (Complex.ofReal_im s)) h
        · have h2 := (hsegN _ h5).2.1
          rw [Complex.ofReal_re] at h2
          nlinarith
        · exact hsR (hsemi _ _ h5)
  have h2 := jordanIn_diff_arc hu1a hv1a hβa h11 h12 h13 hβin
  have d2 := disjoint_jordanIn_left_right hu1a hv1a hβa h11 h12 h13 hβin
  rw [hset, ← hE] at h2
  have hF0 : jordanIn (arc u1 ∪ arc T.β) = T.face 0 := by
    show _ = jordanIn (arc T.α ∪ arc T.vI)
    rw [harcu1, T.arc_vI]; congr 1; ac_rfl
  have hF2 : jordanIn (arc v1 ∪ arc T.β) = T.face 2 := by
    show _ = jordanIn (arc T.uIII ∪ arc T.vIII)
    rw [harcv1, T.arc_uIII]; congr 1; ac_rfl
  rw [hF0, hF2] at h2 d2
  have hsub1 : T.face 1 ⊆ HD R := fun z hz => (h1.symm ▸ Or.inr hz : z ∈ HD R \ arc T.uII).1
  have hsubE : E ⊆ HD R := fun z hz => (h1.symm ▸ Or.inl hz : z ∈ HD R \ arc T.uII).1
  have hsub0 : T.face 0 ⊆ E := fun z hz => (h2.symm ▸ Or.inl hz : z ∈ E \ arc T.β).1
  have hsub2 : T.face 2 ⊆ E := fun z hz => (h2.symm ▸ Or.inr hz : z ∈ E \ arc T.β).1
  have d01 : Disjoint (T.face 0) (T.face 1) := d1.mono_left hsub0
  have d21 : Disjoint (T.face 2) (T.face 1) := d1.mono_left hsub2
  refine ⟨fun i => ?_, fun i j hij => ?_, fun z hz => ?_⟩
  · fin_cases i
    · exact hsub0.trans hsubE
    · exact hsub1
    · exact hsub2.trans hsubE
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact d01
    · exact d2
    · exact d01.symm
    · exact absurd rfl hij
    · exact d21.symm
    · exact d2.symm
    · exact d21
    · exact absurd rfl hij
  · by_cases hw : z ∈ arc T.uII
    · rw [T.arc_uII] at hw
      rcases hw with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
    · have h3 : z ∈ E ∪ T.face 1 := h1 ▸ ⟨hz, hw⟩
      rcases h3 with h3 | h3
      · by_cases hb : z ∈ arc T.β
        · exact Or.inl (Or.inr hb)
        · have h4 : z ∈ T.face 0 ∪ T.face 2 := h2 ▸ ⟨h3, hb⟩
          rcases h4 with h4 | h4
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h4))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))

end Tripod

end IGBlueprint.Lib.N27_3Tripod
