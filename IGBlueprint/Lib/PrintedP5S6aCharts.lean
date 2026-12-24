import IGBlueprint.Lib.PrintedP5S6aSides
import IGBlueprint.Lib.PrintedP5S6aFibre

/-!
# IG IV, Theorem 1.7: side charts of a simple arc and boundary limits

The charts of the two sides of a simple arc about an interior point, read in the exterior disk of the
arc. A lemma on the argument of `v g'(v) / g(v)` at a boundary point: it tends to zero along the radius
for a map `g` of the disk which extends across the point and keeps the circle there. A logarithm on the
disk of a function continuous up to the circle has boundary limits.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (puncDisc)

/-! ## The charts of the two sides -/

/-- The chart of the arc about the circle angle `θ`, read on a half disk. -/
def arcSide (arc : ℝ → ℂ) (θ : ℝ) (z : ℂ) : ℂ :=
  F (baseArc arc) (Complex.exp (((θ : ℂ) + z) * I)) + arc 0

theorem norm_exp_side (θ : ℝ) (z : ℂ) : ‖Complex.exp (((θ : ℂ) + z) * I)‖ = Real.exp (-z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

theorem exp_side_closed {θ : ℝ} {z : ℂ} (hz : 0 ≤ z.im) :
    Complex.exp (((θ : ℂ) + z) * I) ∈ closedBall (0 : ℂ) 1 \ {0} := by
  refine ⟨mem_closedBall_zero_iff.2 ?_, Complex.exp_ne_zero _⟩
  rw [norm_exp_side, Real.exp_le_one_iff]
  linarith

theorem exp_side_punc {θ : ℝ} {z : ℂ} (hz : 0 < z.im) :
    Complex.exp (((θ : ℂ) + z) * I) ∈ (puncDisc : Set ℂ) := by
  refine mem_punc.2 ⟨?_, Complex.exp_ne_zero _⟩
  rw [norm_exp_side, Real.exp_lt_one_iff]
  linarith

theorem exp_side_real (θ y : ℝ) : Complex.exp (((θ : ℂ) + y) * I) = cis (θ + y) := by
  unfold cis
  push_cast
  ring_nf

section Arc

variable {arc : ℝ → ℂ} (h : ArcData arc)
include h

theorem arcSide_cont (θ : ℝ) : ContinuousOn (arcSide arc θ) {z | 0 ≤ z.im} :=
  (h.hull.F_cont.comp (by fun_prop : Continuous fun z => Complex.exp (((θ : ℂ) + z) * I)).continuousOn
    fun _ hz => exp_side_closed hz).add continuousOn_const

theorem arcSide_diff (θ : ℝ) : DifferentiableOn ℂ (arcSide arc θ) {z | 0 < z.im} :=
  (h.hull.F_diff.comp
    (by fun_prop : Differentiable ℂ fun z => Complex.exp (((θ : ℂ) + z) * I)).differentiableOn
    fun _ hz => exp_side_punc hz).add_const _

theorem arcSide_not_mem (θ : ℝ) {z : ℂ} (hz : 0 < z.im) : arcSide arc θ z ∉ arc '' Icc 0 1 := by
  intro hc
  rw [← ArcData.sub_mem_base] at hc
  refine Hull.ext_disjoint (h.hull.F_mem (exp_side_punc (θ := θ) hz)) ?_
  simpa [arcSide] using hc

theorem arcSide_inj (θ : ℝ) : InjOn (arcSide arc θ) {z | 0 < z.im ∧ ‖z‖ < 1} := by
  intro a ha b hb hab
  have h1 : Complex.exp (((θ : ℂ) + a) * I) = Complex.exp (((θ : ℂ) + b) * I) :=
    h.hull.F_inj (exp_side_punc ha.1) (exp_side_punc hb.1) (add_right_cancel hab)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 : a - b = (n : ℂ) * (2 * π) := by
    have : (a - b) * I = ((n : ℂ) * (2 * π)) * I := by linear_combination hn
    exact mul_right_cancel₀ I_ne_zero this
  have h3 : ‖a - b‖ < 2 := (norm_sub_le _ _).trans_lt (by linarith [ha.2, hb.2])
  have h4 : ‖a - b‖ = |(n : ℝ)| * (2 * π) := by
    rw [h2, show ((n : ℂ) * (2 * π)) = (((n : ℝ) * (2 * π) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
  have h5 : n = 0 := by
    by_contra h0
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    nlinarith [Real.pi_gt_three]
  rw [h5] at h2
  simpa [sub_eq_zero] using h2

omit h in
theorem arcSide_real {φ : ℝ → ℝ} (hF : ∀ u, F (baseArc arc) (cis u) = arc (φ u) - arc 0) (θ y : ℝ) :
    arcSide arc θ y = arc (φ (θ + y)) := by
  rw [arcSide, exp_side_real, hF, sub_add_cancel]

/-- A chart of one side of the arc, on a half disk which it sends near the point of angle `θ`. -/
theorem exists_sideChart {φ : ℝ → ℝ} (hF : ∀ u, F (baseArc arc) (cis u) = arc (φ u) - arc 0)
    (hφI : ∀ u, φ u ∈ Icc (0 : ℝ) 1) {θ a b : ℝ} (hθ : θ ∈ Ioo a b) (hm : InjOn φ (Icc a b))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R, 0 < R ∧ (∀ y ∈ Ioo (-R) R, θ + y ∈ Ioo a b) ∧
      ContinuousOn (arcSide arc θ) (closure (halfDisk R)) ∧
      InjOn (arcSide arc θ) (closure (halfDisk R)) ∧
      DifferentiableOn ℂ (arcSide arc θ) (halfDisk R) ∧
      MapsTo (arcSide arc θ) (halfDisk R) (ball (arcSide arc θ 0) δ \ arc '' Icc 0 1) := by
  have h0 : (0 : ℂ) ∈ {z : ℂ | 0 ≤ z.im} := by simp
  have hcw := (arcSide_cont h θ 0 h0)
  obtain ⟨r, hr, hr1⟩ := Metric.continuousWithinAt_iff.1 hcw δ hδ
  set R := min (min (r / 2) (1 / 2)) (min ((θ - a) / 2) ((b - θ) / 2)) with hR
  have hR0 : 0 < R := lt_min (lt_min (half_pos hr) (by norm_num))
    (lt_min (by linarith [hθ.1]) (by linarith [hθ.2]))
  have hRr : R ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hR1 : R ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hRa : R ≤ (θ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hRb : R ≤ (b - θ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hcl : closure (halfDisk R) ⊆ {z : ℂ | 0 ≤ z.im} ∩ closedBall 0 R := by
    refine closure_minimal (fun z hz => ?_)
      ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall)
    obtain ⟨h1, h2⟩ := mem_halfDisk'.1 hz
    exact ⟨h1.le, mem_closedBall_zero_iff.2 h2.le⟩
  have hin : ∀ y ∈ Icc (-R) R, θ + y ∈ Ioo a b := fun y hy =>
    ⟨by linarith [hy.1, hθ.1], by linarith [hy.2, hθ.2]⟩
  refine ⟨R, hR0, fun y hy => hin y (Ioo_subset_Icc_self hy),
    (arcSide_cont h θ).mono (fun z hz => (hcl hz).1), ?_,
    (arcSide_diff h θ).mono fun z hz => (mem_halfDisk'.1 hz).1, fun z hz => ?_⟩
  · have key : ∀ z ∈ closure (halfDisk R), z.im = 0 →
        arcSide arc θ z = arc (φ (θ + z.re)) ∧ z.re ∈ Icc (-R) R := by
      intro z hz hz0
      have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz0])
      refine ⟨?_, abs_le.1 ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 (hcl hz).2))⟩
      conv_lhs => rw [hzr]
      exact arcSide_real hF θ z.re
    have hsmall : ∀ z ∈ closure (halfDisk R), ‖z‖ < 1 := fun z hz =>
      (mem_closedBall_zero_iff.1 (hcl hz).2).trans_lt (by linarith)
    intro z hz w hw hzw
    rcases eq_or_lt_of_le (show 0 ≤ z.im from (hcl hz).1) with hz0 | hz0 <;>
      rcases eq_or_lt_of_le (show 0 ≤ w.im from (hcl hw).1) with hw0 | hw0
    · obtain ⟨h1, h2⟩ := key z hz hz0.symm
      obtain ⟨h3, h4⟩ := key w hw hw0.symm
      rw [h1, h3] at hzw
      have h5 := h.inj (hφI _) (hφI _) hzw
      have h6 := hm (Ioo_subset_Icc_self (hin _ h2)) (Ioo_subset_Icc_self (hin _ h4)) h5
      exact Complex.ext (by linarith) (by rw [← hz0, ← hw0])
    · obtain ⟨h1, -⟩ := key z hz hz0.symm
      refine absurd ?_ (arcSide_not_mem h θ hw0)
      rw [← hzw, h1]
      exact mem_image_of_mem _ (hφI _)
    · obtain ⟨h3, -⟩ := key w hw hw0.symm
      refine absurd ?_ (arcSide_not_mem h θ hz0)
      rw [hzw, h3]
      exact mem_image_of_mem _ (hφI _)
    · exact arcSide_inj h θ ⟨hz0, hsmall z hz⟩ ⟨hw0, hsmall w hw⟩ hzw
  · obtain ⟨h1, h2⟩ := mem_halfDisk'.1 hz
    refine ⟨hr1 h1.le ?_, arcSide_not_mem h θ h1⟩
    rw [dist_zero_right]
    linarith

/-- **One chart for each side** of the arc about an interior point: what a user of the claim for one ray
needs to read its integer. -/
theorem exists_side_charts {τ₀ : ℝ} (hτ : τ₀ ∈ Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (f g : ℂ → ℂ) (R : ℝ) (s t : ℝ → ℝ), 0 < R ∧ f 0 = arc τ₀ ∧ g 0 = arc τ₀ ∧
      (ContinuousOn f (closure (halfDisk R)) ∧ InjOn f (closure (halfDisk R)) ∧
        DifferentiableOn ℂ f (halfDisk R) ∧
        MapsTo f (halfDisk R) (ball (arc τ₀) δ \ arc '' Icc 0 1) ∧
        (∀ y ∈ Ioo (-R) R, s y ∈ Icc (0 : ℝ) 1 ∧ f y = arc (s y)) ∧ StrictMonoOn s (Ioo (-R) R)) ∧
      (ContinuousOn g (closure (halfDisk R)) ∧ InjOn g (closure (halfDisk R)) ∧
        DifferentiableOn ℂ g (halfDisk R) ∧
        MapsTo g (halfDisk R) (ball (arc τ₀) δ \ arc '' Icc 0 1) ∧
        (∀ y ∈ Ioo (-R) R, t y ∈ Icc (0 : ℝ) 1 ∧ g y = arc (t y)) ∧ StrictAntiOn t (Ioo (-R) R)) := by
  obtain ⟨θ₀, θ₁, φ, h01, h10, hφc, hφp, hφI, hF, hφ0, hφ1, hmono, hanti⟩ := ArcData.circle_param h
  have h2 : φ (θ₀ + 2 * π) = 0 := by
    have := hφp θ₀ 1
    rw [Int.cast_one, one_mul] at this
    rw [this, hφ0]
  obtain ⟨θL, hL, hLe⟩ : τ₀ ∈ φ '' Ioo θ₀ θ₁ := by
    refine intermediate_value_Ioo h01.le hφc.continuousOn ?_
    rw [hφ0, hφ1]; exact hτ
  obtain ⟨θR, hR, hRe⟩ : τ₀ ∈ φ '' Ioo θ₁ (θ₀ + 2 * π) := by
    refine intermediate_value_Ioo' h10.le hφc.continuousOn ?_
    rw [h2, hφ1]; exact hτ
  obtain ⟨R1, hR1, hin1, hc1, hi1, hd1, hm1⟩ :=
    exists_sideChart h hF hφI hL hmono.injOn hδ
  obtain ⟨R2, hR2, hin2, hc2, hi2, hd2, hm2⟩ :=
    exists_sideChart h hF hφI hR hanti.injOn hδ
  have h0 : ∀ θ, arcSide arc θ 0 = arc (φ θ) := fun θ => by
    have := arcSide_real hF θ 0
    simpa using this
  set R := min R1 R2 with hRR
  have hs1 : halfDisk R ⊆ halfDisk R1 := fun z hz => by
    obtain ⟨a, b⟩ := mem_halfDisk'.1 hz
    exact mem_halfDisk'.2 ⟨a, b.trans_le (min_le_left _ _)⟩
  have hs2 : halfDisk R ⊆ halfDisk R2 := fun z hz => by
    obtain ⟨a, b⟩ := mem_halfDisk'.1 hz
    exact mem_halfDisk'.2 ⟨a, b.trans_le (min_le_right _ _)⟩
  have hI1 : Ioo (-R) R ⊆ Ioo (-R1) R1 :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hI2 : Ioo (-R) R ⊆ Ioo (-R2) R2 :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  refine ⟨arcSide arc θL, arcSide arc θR, R, fun y => φ (θL + y), fun y => φ (θR + y), lt_min hR1 hR2,
    by rw [h0, hLe], by rw [h0, hRe],
    ⟨hc1.mono (closure_mono hs1), hi1.mono (closure_mono hs1), hd1.mono hs1, ?_,
      fun y _ => ⟨hφI _, arcSide_real hF θL y⟩, ?_⟩,
    ⟨hc2.mono (closure_mono hs2), hi2.mono (closure_mono hs2), hd2.mono hs2, ?_,
      fun y _ => ⟨hφI _, arcSide_real hF θR y⟩, ?_⟩⟩
  · rw [h0, hLe] at hm1; exact hm1.mono_left hs1
  · intro x hx y hy hxy
    exact hmono (Ioo_subset_Icc_self (hin1 _ (hI1 hx))) (Ioo_subset_Icc_self (hin1 _ (hI1 hy)))
      (add_lt_add_right hxy _)
  · rw [h0, hRe] at hm2; exact hm2.mono_left hs2
  · intro x hx y hy hxy
    exact hanti (Ioo_subset_Icc_self (hin2 _ (hI2 hx))) (Ioo_subset_Icc_self (hin2 _ (hI2 hy)))
      (add_lt_add_right hxy _)

end Arc

/-! ## Arguments along a boundary point -/

/-- A continuous function whose exponential is one is constant on a preconnected set. -/
theorem const_of_exp_eq_one {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {f : X → ℂ} (hf : ContinuousOn f S) (h : ∀ x ∈ S, Complex.exp (f x) = 1) {x y : X} (hx : x ∈ S)
    (hy : y ∈ S) : f x = f y := by
  have hn : ∀ z ∈ S, ∃ n : ℤ, f z = (n : ℂ) * (2 * π * I) := fun z hz =>
    Complex.exp_eq_one_iff.1 (h z hz)
  have key : ∀ a ∈ S, ∀ b ∈ S, ¬ (f a).im < (f b).im := by
    intro a ha b hb hab
    obtain ⟨n, hn1⟩ := hn a ha
    obtain ⟨m, hm1⟩ := hn b hb
    have ha' : (f a).im = n * (2 * π) := by rw [hn1]; simp
    have hb' : (f b).im = m * (2 * π) := by rw [hm1]; simp
    have hnm : n < m := by
      rw [ha', hb'] at hab
      exact_mod_cast lt_of_mul_lt_mul_right hab Real.two_pi_pos.le
    have hmid : (n * (2 * π) + π : ℝ) ∈ (fun z => (f z).im) '' S := by
      have hoc := (hS.image (fun z => (f z).im) (Complex.continuous_im.comp_continuousOn hf)).ordConnected
      refine hoc.out (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) ⟨?_, ?_⟩
      · show (f a).im ≤ _
        rw [ha']; linarith [Real.pi_pos]
      · show _ ≤ (f b).im
        rw [hb']
        have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
        nlinarith [Real.pi_pos]
    obtain ⟨c, hc, hce⟩ := hmid
    obtain ⟨k, hk⟩ := hn c hc
    have hk' : (f c).im = k * (2 * π) := by rw [hk]; simp
    have h1 : ((2 * k : ℤ) : ℝ) * π = ((2 * n + 1 : ℤ) : ℝ) * π := by
      push_cast
      have : (f c).im = n * (2 * π) + π := hce
      rw [hk'] at this
      linarith
    have h2 : 2 * k = 2 * n + 1 := by exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero h1
    omega
  obtain ⟨n, hn1⟩ := hn x hx
  obtain ⟨m, hm1⟩ := hn y hy
  have h1 : (f x).im = (f y).im := le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))
  have h2 : ∀ (z : ℂ) (k : ℤ), z = (k : ℂ) * (2 * π * I) → z.re = 0 := fun z k hz => by
    rw [hz]; simp
  exact Complex.ext (by rw [h2 _ n hn1, h2 _ m hm1]) h1

/-- **Boundary limits of a logarithm.** If `exp Λ = P` in the punctured disk and `P` is continuous up
to the circle and not zero at a point `a` of it, then `Λ` has a limit at `a`, and near `a` it differs
from that limit by the principal logarithm of `P u / P a`. -/
theorem exists_boundary_log {P Λ : ℂ → ℂ} {a : ℂ} (ha : ‖a‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hP : ContinuousOn P (closedBall 0 1 ∩ ball a ε)) (hPa : P a ≠ 0)
    (hΛ : ContinuousOn Λ (puncDisc : Set ℂ))
    (h : ∀ u ∈ (puncDisc : Set ℂ) ∩ ball a ε, Complex.exp (Λ u) = P u) :
    ∃ c : ℂ, Complex.exp c = P a ∧ ∃ δ > 0, δ ≤ ε ∧
      (∀ u ∈ closedBall (0 : ℂ) 1 ∩ ball a δ, P u / P a ∈ slitPlane) ∧
      ∀ u ∈ (puncDisc : Set ℂ) ∩ ball a δ, Λ u = c + Complex.log (P u / P a) := by
  have haB : a ∈ closedBall (0 : ℂ) 1 ∩ ball a ε :=
    ⟨mem_closedBall_zero_iff.2 ha.le, mem_ball_self hε⟩
  have hq : ContinuousWithinAt (fun u => P u / P a) (closedBall 0 1 ∩ ball a ε) a :=
    (hP a haB).div_const _
  obtain ⟨r, hr, hr1⟩ := Metric.continuousWithinAt_iff.1 hq 1 one_pos
  set δ := min (min r ε) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hr hε) (by norm_num)
  have hδr : δ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have hsl : ∀ u ∈ closedBall (0 : ℂ) 1 ∩ ball a δ, P u / P a ∈ slitPlane := by
    intro u hu
    have h1 := hr1 (x := u) ⟨hu.1, ball_subset_ball hδε hu.2⟩ ((mem_ball.1 hu.2).trans_le hδr)
    rw [div_self hPa] at h1
    have h2 := Complex.mem_slitPlane_of_norm_lt_one (z := P u / P a - 1) (by rwa [dist_eq_norm] at h1)
    rwa [add_sub_cancel] at h2
  set S := ball (0 : ℂ) 1 ∩ ball a δ with hS
  have hSc : Convex ℝ S := (convex_ball _ _).inter (convex_ball _ _)
  have hSp : S ⊆ (puncDisc : Set ℂ) := by
    intro u hu
    refine mem_punc.2 ⟨mem_ball_zero_iff.1 hu.1, fun h0 => ?_⟩
    have := mem_ball.1 hu.2
    rw [h0, dist_zero_left, ha] at this
    linarith
  have hSc' : S ⊆ closedBall (0 : ℂ) 1 ∩ ball a δ := inter_subset_inter_left _ ball_subset_closedBall
  set u₀ : ℂ := ((1 - δ / 2 : ℝ) : ℂ) * a with hu0
  have hu0S : u₀ ∈ S := by
    refine ⟨mem_ball_zero_iff.2 ?_, mem_ball.2 ?_⟩
    · rw [hu0, norm_mul, Complex.norm_real, ha, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [hu0, dist_eq_norm, show ((1 - δ / 2 : ℝ) : ℂ) * a - a = ((-(δ / 2) : ℝ) : ℂ) * a by
        push_cast; ring, norm_mul, Complex.norm_real, ha, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hδ0)]
      linarith
  set Φ := fun u => Λ u - Complex.log (P u / P a) with hΦ
  have hΦc : ContinuousOn Φ S := by
    refine (hΛ.mono hSp).sub (ContinuousOn.clog ?_ fun u hu => hsl u (hSc' hu))
    exact (hP.mono (hSc'.trans (inter_subset_inter_right _ (ball_subset_ball hδε)))).div_const _
  have hΦe : ∀ u ∈ S, Complex.exp (Φ u) = P a := by
    intro u hu
    have h1 : P u / P a ≠ 0 := slitPlane_ne_zero (hsl u (hSc' hu))
    have h2 : P u ≠ 0 := fun h0 => h1 (by rw [h0, zero_div])
    rw [hΦ]
    show Complex.exp (Λ u - _) = _
    rw [Complex.exp_sub, Complex.exp_log h1, h u ⟨hSp hu, ball_subset_ball hδε hu.2⟩]
    field_simp
  have hconst : ∀ u ∈ S, Φ u = Φ u₀ := by
    intro u hu
    have h1 : Φ u - Φ u₀ = Φ u₀ - Φ u₀ := by
      refine const_of_exp_eq_one hSc.isPreconnected (hΦc.sub continuousOn_const) (fun v hv => ?_)
        hu hu0S
      show Complex.exp (Φ v - Φ u₀) = 1
      rw [Complex.exp_sub, hΦe v hv, hΦe u₀ hu0S, div_self hPa]
    rw [sub_self, sub_eq_zero] at h1
    exact h1
  refine ⟨Φ u₀, hΦe u₀ hu0S, δ, hδ0, hδε, hsl, fun u hu => ?_⟩
  have huS : u ∈ S := ⟨mem_ball_zero_iff.2 (mem_punc.1 hu.1).1, hu.2⟩
  rw [← hconst u huS, hΦ]
  ring

theorem neBot_punc {a : ℂ} (ha : ‖a‖ = 1) : (𝓝[(puncDisc : Set ℂ)] a).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  set r := min (ε / 2) (1 / 2) with hr
  have hr0 : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hr1 : r ≤ 1 / 2 := min_le_right _ _
  refine ⟨((1 - r : ℝ) : ℂ) * a, mem_punc.2 ⟨?_, mul_ne_zero ?_ ?_⟩, ?_⟩
  · rw [norm_mul, Complex.norm_real, ha, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  · exact Complex.ofReal_ne_zero.2 (by linarith : (1 - r : ℝ) ≠ 0)
  · rintro rfl
    simp at ha
  · rw [dist_eq_norm, show a - ((1 - r : ℝ) : ℂ) * a = (r : ℂ) * a by push_cast; ring, norm_mul,
      Complex.norm_real, ha, mul_one, Real.norm_of_nonneg hr0.le]
    linarith [min_le_left (ε / 2) (1 / 2)]

/-- The limit of a logarithm at a boundary point, from `exists_boundary_log`. -/
theorem tendsto_boundary_log {P Λ : ℂ → ℂ} {a c : ℂ} {ε δ : ℝ} (ha : ‖a‖ = 1) (hδ : 0 < δ)
    (hδε : δ ≤ ε) (hP : ContinuousOn P (closedBall 0 1 ∩ ball a ε)) (hPa : P a ≠ 0)
    (h : ∀ u ∈ (puncDisc : Set ℂ) ∩ ball a δ, Λ u = c + Complex.log (P u / P a)) :
    Tendsto Λ (𝓝[(puncDisc : Set ℂ)] a) (𝓝 c) := by
  have haB : a ∈ closedBall (0 : ℂ) 1 ∩ ball a ε :=
    ⟨mem_closedBall_zero_iff.2 ha.le, mem_ball_self (hδ.trans_le hδε)⟩
  have hsub : (puncDisc : Set ℂ) ∩ ball a ε ⊆ closedBall 0 1 ∩ ball a ε :=
    inter_subset_inter_left _ fun u hu => mem_closedBall_zero_iff.2 (mem_punc.1 hu).1.le
  have hle : 𝓝[(puncDisc : Set ℂ)] a ≤ 𝓝[closedBall 0 1 ∩ ball a ε] a := by
    rw [← nhdsWithin_inter_of_mem' (s := (puncDisc : Set ℂ)) (t := ball a ε)
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (hδ.trans_le hδε)))]
    exact nhdsWithin_mono a hsub
  have h1 : Tendsto (fun u => P u / P a) (𝓝[(puncDisc : Set ℂ)] a) (𝓝 1) := by
    have := ((hP a haB).div_const (P a)).tendsto
    rw [div_self hPa] at this
    exact this.mono_left hle
  have h2 : Tendsto (fun u => c + Complex.log (P u / P a)) (𝓝[(puncDisc : Set ℂ)] a) (𝓝 c) := by
    have := (h1.clog one_mem_slitPlane).const_add c
    rwa [Complex.log_one, add_zero] at this
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hδ)] with u h3 h4
  exact (h u ⟨h3, h4⟩).symm

/-! ## The secant lemma -/

/-- **The secant lemma.** Let `g` be holomorphic about the segment `[0, a]`, injective on it, with
`g 0 = 0`, sending the segment before `a` into the disk and `a` to the circle, and with `a g' a / g a`
positive. Then the logarithm of `v g' v / g v` which vanishes at zero has a real limit at `a` along the
radius. -/
theorem secant_lemma {g Λ : ℂ → ℂ} {a : ℂ} {N : Set ℂ} (hN : IsOpen N) (hg : DifferentiableOn ℂ g N)
    (hseg : ∀ r ∈ Icc (0 : ℝ) 1, (r : ℂ) * a ∈ N) (h0 : g 0 = 0)
    (hlt : ∀ r ∈ Ico (0 : ℝ) 1, ‖g (r * a)‖ < 1) (h1 : ‖g a‖ = 1)
    (hi : InjOn (fun r : ℝ => g (r * a)) (Icc 0 1)) (hd : ∀ r ∈ Icc (0 : ℝ) 1, deriv g (r * a) ≠ 0)
    (ha : a ≠ 0) {d : ℝ} (hd0 : 0 < d) (hpos : a * deriv g a = d * g a)
    (hΛ : ContinuousOn (fun r : ℝ => Λ (r * a)) (Ioo 0 1))
    (hΛ0 : Tendsto (fun r : ℝ => Λ (r * a)) (𝓝[>] 0) (𝓝 0))
    (hexp : ∀ r ∈ Ioo (0 : ℝ) 1, Complex.exp (Λ (r * a)) = r * a * deriv g (r * a) / g (r * a)) :
    ∃ m : ℂ, m.im = 0 ∧ Tendsto (fun r : ℝ => Λ (r * a)) (𝓝[<] 1) (𝓝 m) := by
  set cl : ℝ → ℝ := fun r => max 0 (min r 1) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclI : ∀ r, cl r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hcle : ∀ r ∈ Icc (0 : ℝ) 1, cl r = r := fun r hr => by
    show max 0 (min r 1) = r
    rw [min_eq_left hr.2, max_eq_right hr.1]
  set γ' : ℝ → ℂ := fun r => a * deriv g (cl r * a) with hγ
  have hγc : Continuous γ' := by
    refine continuous_const.mul ?_
    exact ((hg.deriv hN).continuousOn).comp_continuous
      ((Complex.continuous_ofReal.comp hclc).mul continuous_const) fun r => hseg _ (hclI r)
  set G : ℝ × ℝ → ℂ := fun p => ∫ τ in (0 : ℝ)..1, γ' (cl p.1 + τ * (cl p.2 - cl p.1)) with hG
  have hGc : Continuous G := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact hγc.comp (((hclc.comp (continuous_fst.comp continuous_fst))).add (continuous_snd.mul
      ((hclc.comp (continuous_snd.comp continuous_fst)).sub
        (hclc.comp (continuous_fst.comp continuous_fst)))))
  have hdiag : ∀ s ∈ Icc (0 : ℝ) 1, G (s, s) = a * deriv g (s * a) := by
    intro s hs
    rw [hG]
    simp only [sub_self, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    show a * deriv g (cl (cl s) * a) = _
    rw [hcle s hs, hcle s hs]
  have hsec : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ((t : ℂ) - s) * G (s, t) = g (t * a) - g (s * a) := by
    intro s hs t ht
    have hmem : ∀ τ ∈ uIcc (0 : ℝ) 1, s + τ * (t - s) ∈ Icc (0 : ℝ) 1 := by
      intro τ hτ
      rw [uIcc_of_le zero_le_one] at hτ
      have := (convex_Icc (0 : ℝ) 1) hs ht (sub_nonneg.2 hτ.2) hτ.1 (by ring)
      simp only [smul_eq_mul] at this
      convert this using 1
      ring
    have hder : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => g (((s + τ * (t - s) : ℝ) : ℂ) * a))
        (((t : ℂ) - s) * γ' (s + τ * (t - s))) τ := by
      intro τ hτ
      have hm := hmem τ hτ
      have h2 : HasDerivAt g (deriv g (((s + τ * (t - s) : ℝ) : ℂ) * a))
          (((s + τ * (t - s) : ℝ) : ℂ) * a) :=
        (hg.differentiableAt (hN.mem_nhds (hseg _ hm))).hasDerivAt
      have h3 : HasDerivAt (fun τ : ℝ => ((s + τ * (t - s) : ℝ) : ℂ) * a) (((t : ℂ) - s) * a) τ := by
        have h4 : HasDerivAt (fun τ : ℝ => s + τ * (t - s)) (t - s) τ := by
          simpa using ((hasDerivAt_id τ).mul_const (t - s)).const_add s
        have h5 := h4.ofReal_comp.mul_const a
        rwa [Complex.ofReal_sub] at h5
      have h6 := h2.comp τ h3
      have h7 : γ' (s + τ * (t - s)) = a * deriv g (((s + τ * (t - s) : ℝ) : ℂ) * a) := by
        show a * deriv g (cl _ * a) = _
        rw [hcle _ hm]
      refine h6.congr_deriv ?_
      rw [h7]
      ring
    have hint : IntervalIntegrable (fun τ => ((t : ℂ) - s) * γ' (s + τ * (t - s)))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hγc.comp (by fun_prop))).intervalIntegrable _ _
    have h8 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    rw [intervalIntegral.integral_const_mul] at h8
    have h9 : G (s, t) = ∫ τ in (0 : ℝ)..1, γ' (s + τ * (t - s)) := by
      show (∫ τ in (0 : ℝ)..1, γ' (cl s + τ * (cl t - cl s))) = _
      rw [hcle s hs, hcle t ht]
    rw [h9, h8]
    simp
  have hG0 : ∀ p, G p ≠ 0 := by
    intro p
    have hp : G p = G (cl p.1, cl p.2) := by
      show (∫ τ in (0 : ℝ)..1, γ' (cl p.1 + τ * (cl p.2 - cl p.1))) =
        ∫ τ in (0 : ℝ)..1, γ' (cl (cl p.1) + τ * (cl (cl p.2) - cl (cl p.1)))
      rw [hcle _ (hclI p.1), hcle _ (hclI p.2)]
    rw [hp]
    rcases eq_or_ne (cl p.1) (cl p.2) with he | he
    · rw [← he, hdiag _ (hclI _)]
      exact mul_ne_zero ha (hd _ (hclI _))
    · intro h2
      have h3 := hsec _ (hclI p.1) _ (hclI p.2)
      rw [h2, mul_zero] at h3
      exact he (hi (hclI p.1) (hclI p.2) (sub_eq_zero.1 h3.symm).symm)
  obtain ⟨L, hLc, hLe⟩ := N29_5Fin.exists_log_convex (W := (univ : Set (ℝ × ℝ))) convex_univ isOpen_univ
    univ_nonempty hGc.continuousOn (fun p _ => hG0 p)
  have hLc' : Continuous L := continuousOn_univ.1 hLc
  have hLe' : ∀ p, Complex.exp (L p) = G p := fun p => hLe p (mem_univ _)
  set m : ℝ → ℂ := fun r => L (r, r) - L (0, r) with hm
  have hmc : Continuous m :=
    (hLc'.comp (continuous_id.prodMk continuous_id)).sub
      (hLc'.comp (continuous_const.prodMk continuous_id))
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hG0r : ∀ r ∈ Ioc (0 : ℝ) 1, G (0, r) = g (r * a) / r := by
    intro r hr
    have h2 := hsec 0 h00 r ⟨hr.1.le, hr.2⟩
    rw [Complex.ofReal_zero, sub_zero, zero_mul, h0, sub_zero] at h2
    rw [eq_div_iff (Complex.ofReal_ne_zero.2 hr.1.ne'), mul_comm, h2]
  have hme : ∀ r ∈ Ioo (0 : ℝ) 1, Complex.exp (m r) = r * a * deriv g (r * a) / g (r * a) := by
    intro r hr
    show Complex.exp (L (r, r) - L (0, r)) = _
    rw [Complex.exp_sub, hLe', hLe', hdiag r (Ioo_subset_Icc_self hr), hG0r r ⟨hr.1, hr.2.le⟩,
      div_div_eq_mul_div]
    ring
  have heq : ∀ r ∈ Ioo (0 : ℝ) 1, Λ (r * a) = m r := by
    intro r hr
    set Φ : ℝ → ℂ := fun r => Λ (r * a) - m r with hΦ
    have hΦc : ContinuousOn Φ (Ioo 0 1) := hΛ.sub hmc.continuousOn
    have hΦe : ∀ s ∈ Ioo (0 : ℝ) 1, Complex.exp (Φ s) = 1 := by
      intro s hs
      show Complex.exp (Λ (s * a) - m s) = 1
      rw [Complex.exp_sub, hexp s hs, ← hme s hs, div_self (Complex.exp_ne_zero _)]
    have hconst : ∀ s ∈ Ioo (0 : ℝ) 1, Φ s = Φ r := fun s hs =>
      const_of_exp_eq_one isPreconnected_Ioo hΦc hΦe hs hr
    have hm0 : m 0 = 0 := sub_self _
    have h2 : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
      have := hΛ0.sub ((hmc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      rwa [hm0, sub_zero] at this
    have h3 : Tendsto Φ (𝓝[>] 0) (𝓝 (Φ r)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
      exact (hconst s hs).symm
    have h4 := tendsto_nhds_unique h3 h2
    exact sub_eq_zero.1 h4
  refine ⟨m 1, ?_, ?_⟩
  swap
  · refine ((hmc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact (heq s hs).symm
  have hga : g a ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
  set κ : ℝ → ℂ := fun s => G (s, 1) / g a with hκ
  have hκ1 : κ 1 = d := by
    show G (1, 1) / g a = d
    rw [hdiag 1 h11, Complex.ofReal_one, one_mul, hpos, mul_div_assoc, div_self hga, mul_one]
  have hκ0 : κ 0 = 1 := by
    show G (0, 1) / g a = 1
    rw [hG0r 1 ⟨one_pos, le_rfl⟩, Complex.ofReal_one, one_mul, div_one, div_self hga]
  have hκs : ∀ s ∈ Icc (0 : ℝ) 1, κ s ∈ slitPlane := by
    intro s hs
    refine Or.inl ?_
    rcases eq_or_lt_of_le hs.2 with h2 | h2
    · rw [h2, hκ1]; simpa using hd0
    have h3 := hsec s hs 1 h11
    rw [Complex.ofReal_one, one_mul] at h3
    have h4 : κ s = ((1 - s : ℝ) : ℂ)⁻¹ * (1 - g (s * a) / g a) := by
      have h5 : ((1 - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      show G (s, 1) / g a = _
      rw [eq_inv_mul_iff_mul_eq₀ h5, ← mul_div_assoc, Complex.ofReal_sub, Complex.ofReal_one, h3]
      field_simp
    rw [h4, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    refine mul_pos (inv_pos.2 (by linarith)) ?_
    rw [Complex.sub_re, Complex.one_re, sub_pos]
    refine (Complex.re_le_norm _).trans_lt ?_
    rw [norm_div, h1, div_one]
    exact hlt s ⟨hs.1, h2⟩
  set Ψ : ℝ → ℂ := fun s => L (s, 1) - L (0, 1) - Complex.log (κ s) with hΨ
  have hκc : Continuous κ := (hGc.comp (continuous_id.prodMk continuous_const)).div_const _
  have hΨc : ContinuousOn Ψ (Icc 0 1) :=
    ((hLc'.comp (continuous_id.prodMk continuous_const)).continuousOn.sub continuousOn_const).sub
      (hκc.continuousOn.clog hκs)
  have hΨe : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (Ψ s) = 1 := by
    intro s hs
    show Complex.exp (L (s, 1) - L (0, 1) - Complex.log (κ s)) = 1
    have h2 : κ s ≠ 0 := slitPlane_ne_zero (hκs s hs)
    have h3 : G (0, 1) = g a := by
      rw [hG0r 1 ⟨one_pos, le_rfl⟩, Complex.ofReal_one, one_mul, div_one]
    have h4 : G (s, 1) ≠ 0 := hG0 _
    rw [Complex.exp_sub, Complex.exp_sub, hLe', hLe', Complex.exp_log h2, h3]
    show G (s, 1) / g a / (G (s, 1) / g a) = 1
    exact div_self (div_ne_zero h4 hga)
  have h2 := const_of_exp_eq_one isPreconnected_Icc hΨc hΨe h11 h00
  have h3 : Ψ 0 = 0 := by
    show L (0, 1) - L (0, 1) - Complex.log (κ 0) = 0
    rw [hκ0, Complex.log_one, sub_self, sub_zero]
  rw [h3] at h2
  have h4 : m 1 = Complex.log (κ 1) := sub_eq_zero.1 h2
  rw [h4, hκ1, ← Complex.ofReal_log hd0.le, Complex.ofReal_im]

end IGBlueprint.PrintedP5
