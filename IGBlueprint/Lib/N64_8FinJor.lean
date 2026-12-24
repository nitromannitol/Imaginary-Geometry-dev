import IGBlueprint.Lib.N60_3FinJor
import IGBlueprint.Lib.N74_1Jordan
import IGBlueprint.Lib.N23_1JordanSpine

/-!
# Node 64.8: one access for one pair of boundary values

`f` is the chart of the region of the exit, `m` the chart of the region of the target, `q` the projection, and `m ∘ g = q ∘ f`. If two real points
have the same value of `f` and the same value of `g`, then the images of an arc between them are Jordan curves which correspond under `m` and `q`.
The inside of the first curve contains a boundary value of `f`, which is off the region of the exit, and the projection of this value is in the
region of the target. This contradicts `surv`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.WangWu
open InteractingSLE.Foundations.ThetaCurve (subset_jordanIn_or_subset_jordanOut subset_jordanOut_of_not_isBounded)
open LQGMetric.JordanMap (IsJordanCurve)

/-- **The inside goes to the inside.** -/
theorem image_in {q : ℂ → ℂ} {J : Set ℂ} (hJ : IsJordanCurve J) (hJ' : IsJordanCurve (q '' J)) (hc : ContinuousOn q (closure (jordanIn J)))
    (ho : IsOpen (q '' jordanIn J)) (hd : Disjoint (q '' jordanIn J) (q '' J)) : q '' jordanIn J = jordanIn (q '' J) := by
  obtain ⟨-, c1, b1, n1, -⟩ := JordanSides hJ
  obtain ⟨-, c1', b1', -, -, c2', b2', -⟩ := JordanSides hJ'
  have hcl : closure (q '' jordanIn J) ⊆ q '' jordanIn J ∪ q '' J := by
    have h1 : closure (q '' jordanIn J) ⊆ q '' closure (jordanIn J) :=
      closure_minimal (image_mono subset_closure) (b1.isCompact_closure.image_of_continuousOn hc).isClosed
    refine h1.trans ?_
    rw [closure_eq_self_union_frontier, frontier_jordanIn hJ, image_union]
  have hcon : IsPreconnected (q '' jordanIn J) := c1.image _ (hc.mono subset_closure)
  have hsub : ∀ V : Set ℂ, IsPreconnected V → V ⊆ (q '' J)ᶜ → (V ∩ q '' jordanIn J).Nonempty → V ⊆ q '' jordanIn J := fun V hV hVs hne => by
    refine hV.subset_of_closure_inter_subset ho hne ?_
    rintro y ⟨hy, hyV⟩
    exact (hcl hy).resolve_right (hVs hyV)
  have hb : IsBounded (q '' jordanIn J) := (b1.isCompact_closure.image_of_continuousOn hc).isBounded.subset (image_mono subset_closure)
  obtain ⟨p, hp⟩ := n1
  rcases subset_jordanIn_or_subset_jordanOut hJ' hcon (fun y hy hy' => disjoint_left.1 hd hy hy') with h1 | h1
  · exact h1.antisymm (hsub _ c1' (jordanIn_subset_compl _) ⟨_, h1 ⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩)
  · exact absurd (hb.subset (hsub _ c2' (jordanOut_subset_compl _) ⟨_, h1 ⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩)) b2'

/-! ### The arc between two real points -/

/-- The height of the arc. -/
def ht (x y t : ℝ) : ℝ := (t - x) * (y - t)
/-- The arc. -/
def ac (x y s : ℝ) : ℂ := ⟨x + s * (y - x), ht x y (x + s * (y - x))⟩
def under (x y : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.im < ht x y z.re}
def above (x y : ℝ) : Set ℂ := {z | 0 < z.im ∧ ht x y z.re < z.im}

section Arc
variable {x y : ℝ} (hxy : x < y)

theorem ac_cont : Continuous (ac x y) := by
  have : ac x y = fun s : ℝ => ((x + s * (y - x) : ℝ) : ℂ) + ((ht x y (x + s * (y - x)) : ℝ) : ℂ) * Complex.I := by
    funext s; exact Complex.ext (by simp [ac]) (by simp [ac])
  rw [this]; unfold ht; fun_prop

theorem ac_zero : ac x y 0 = x := Complex.ext (by simp [ac]) (by simp [ac, ht])
theorem ac_one : ac x y 1 = y := Complex.ext (by simp [ac]) (by simp [ac, ht])

include hxy

theorem ac_H {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : ac x y s ∈ H := by
  show 0 < (x + s * (y - x) - x) * (y - (x + s * (y - x)))
  have h1 : 0 < y - x := sub_pos.2 hxy
  have h2 : 0 < s * (y - x) := mul_pos hs.1 h1
  have h3 : 0 < (1 - s) * (y - x) := mul_pos (sub_pos.2 hs.2) h1
  exact mul_pos (by linarith) (by linarith)

theorem ac_im {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ (ac x y s).im := by
  rcases hs.1.eq_or_lt with h | h
  · rw [← h, ac_zero]; simp
  rcases hs.2.eq_or_lt with h' | h'
  · rw [h', ac_one]; simp
  exact le_of_lt (ac_H hxy ⟨h, h'⟩)

theorem ac_inj {s s' : ℝ} (e : ac x y s = ac x y s') : s = s' := by
  have h1 : x + s * (y - x) = x + s' * (y - x) := congrArg Complex.re e
  exact mul_right_cancel₀ (sub_pos.2 hxy).ne' (by linarith)

/-- A point at the height of the arc. -/
theorem ac_of {z : ℂ} (hz : z ∈ H) (e : z.im = ht x y z.re) : ∃ s ∈ Ioo (0:ℝ) 1, ac x y s = z := by
  have h1 : 0 < y - x := sub_pos.2 hxy
  have h2 : 0 < (z.re - x) * (y - z.re) := by rw [show (z.re - x) * (y - z.re) = z.im from e.symm]; exact hz
  have h3 : 0 < z.re - x ∧ 0 < y - z.re := by
    rcases mul_pos_iff.1 h2 with h | h
    · exact h
    · linarith [h.1, h.2]
  have h4 : x + (z.re - x) / (y - x) * (y - x) = z.re := by rw [div_mul_cancel₀ _ h1.ne']; ring
  refine ⟨(z.re - x) / (y - x), ⟨div_pos h3.1 h1, (div_lt_one h1).2 (by linarith [h3.2])⟩, Complex.ext h4 ?_⟩
  show ht x y (x + (z.re - x) / (y - x) * (y - x)) = z.im
  rw [h4, e]

omit hxy in
theorem under_conn : IsPreconnected (under x y) := by
  refine Convex.isPreconnected fun p hp q hq a b ha hb hab => ?_
  have e1 : (a • p + b • q).im = a * p.im + b * q.im := by simp
  have e2 : (a • p + b • q).re = a * p.re + b * q.re := by simp
  have hb' : b = 1 - a := by linarith
  have h1 : a * p.im + b * q.im < a * ht x y p.re + b * ht x y q.re ∧ 0 < a * p.im + b * q.im := by
    rcases ha.eq_or_lt with h | h
    · rw [← h] at hab ⊢; rw [show b = 1 by linarith]; simp only [zero_mul, zero_add, one_mul]; exact ⟨hq.2, hq.1⟩
    · exact ⟨add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.2 h) (mul_le_mul_of_nonneg_left hq.2.le hb),
        add_pos_of_pos_of_nonneg (mul_pos h hp.1) (mul_nonneg hb hq.1.le)⟩
  refine ⟨by rw [e1]; exact h1.2, ?_⟩
  rw [e1, e2]
  refine h1.1.trans_le ?_
  have h3 : ht x y (a * p.re + b * q.re) - (a * ht x y p.re + b * ht x y q.re) = a * b * (p.re - q.re) ^ 2 := by
    unfold ht; rw [hb']; ring
  have : 0 ≤ a * b * (p.re - q.re) ^ 2 := by positivity
  linarith

omit hxy in
theorem ht_le (t : ℝ) : ht x y t ≤ (y - x) ^ 2 / 4 := by unfold ht; nlinarith [sq_nonneg (2 * t - x - y)]

omit hxy in
theorem above_conn : IsPreconnected (above x y) := by
  set M := (y - x) ^ 2 / 4 with hM
  have hM0 : 0 ≤ M := by positivity
  refine isPreconnected_of_forall (⟨0, M + 1⟩ : ℂ) fun z hz => ?_
  have h1 : IsPreconnected {w : ℂ | w.re = z.re ∧ z.im ≤ w.im} := by
    refine Convex.isPreconnected ?_
    exact (convex_hyperplane Complex.reLm.isLinear _).inter (convex_halfSpace_ge Complex.imLm.isLinear _)
  have h2 : IsPreconnected {w : ℂ | M < w.im} := (convex_halfSpace_gt Complex.imLm.isLinear _).isPreconnected
  refine ⟨{w : ℂ | w.re = z.re ∧ z.im ≤ w.im} ∪ {w : ℂ | M < w.im}, ?_, Or.inr (show M < M + 1 by linarith), Or.inl ⟨rfl, le_rfl⟩, ?_⟩
  · rintro w (⟨h3, h4⟩ | h3)
    · exact ⟨hz.1.trans_le h4, by show ht x y w.re < w.im; rw [h3]; exact hz.2.trans_le h4⟩
    · exact ⟨hM0.trans_lt h3, (ht_le _).trans_lt h3⟩
  · refine IsPreconnected.union (⟨z.re, max z.im (M + 1)⟩ : ℂ) ⟨rfl, le_max_left _ _⟩ ?_ h1 h2
    show M < max z.im (M + 1)
    exact lt_max_of_lt_right (by linarith)

end Arc

/-- The chart `f`, the chart `m`, the projection `q` and the inclusion `g`. -/
structure Pr (f g q m : ℂ → ℂ) : Prop where
  fc : ContinuousOn f {z | 0 ≤ z.im}
  fd : DifferentiableOn ℂ f H
  fi : InjOn f H
  fo : IsOpen (f '' H)
  fH : ∀ z ∈ H, f z ∈ H
  fb : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (f z).im
  fr : ∀ x : ℝ, f x ∉ f '' H
  bdd : ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖f z - z‖ ≤ M
  gc : ContinuousOn g {z | 0 ≤ z.im}
  gi : InjOn g H
  gD : ∀ z : ℂ, 0 ≤ z.im → g z ∈ closure D
  mc : ContinuousOn m (closure D)
  mi : InjOn m D
  mo : ∀ V ⊆ D, IsOpen V → IsOpen (m '' V)
  mb : ∀ z ∈ circle, m z ∉ m '' D
  qc : ContinuousOn q {z | 0 ≤ z.im}
  qo : ∀ V ⊆ H, IsOpen V → IsOpen (q '' V)
  qi : ∀ z ∈ H, ∀ w : ℂ, 0 ≤ w.im → q z = q w → z = w
  comm : ∀ z : ℂ, 0 ≤ z.im → m (g z) = q (f z)
  surv : ∀ w ∈ H, q w ∈ m '' D → w ∈ f '' H

namespace Pr

variable {f g q m : ℂ → ℂ} (h : Pr f g q m) {x y : ℝ}
include h

theorem f_loop (hxy : x < y) (e : f x = f y) : IsJordanCurve ((fun s => f (ac x y s)) '' Icc 0 1) := by
  refine N74_1Jordan.jordan_of_loop (h.fc.comp ac_cont.continuousOn fun s hs => ac_im hxy hs) (fun s hs s' hs' es => ?_) (by simpa only [ac_zero, ac_one] using e)
  rcases hs.1.eq_or_lt with h1 | h1 <;> rcases hs'.1.eq_or_lt with h2 | h2
  · rw [← h1, ← h2]
  · rw [← h1] at es; simp only [ac_zero] at es
    exact absurd ⟨_, ac_H hxy ⟨h2, hs'.2⟩, es.symm⟩ (h.fr x)
  · rw [← h2] at es; simp only [ac_zero] at es
    exact absurd ⟨_, ac_H hxy ⟨h1, hs.2⟩, es⟩ (h.fr x)
  · exact ac_inj hxy (h.fi (ac_H hxy ⟨h1, hs.2⟩) (ac_H hxy ⟨h2, hs'.2⟩) es)

theorem q_loop (hxy : x < y) (e : f x = f y) : IsJordanCurve ((fun s => q (f (ac x y s))) '' Icc 0 1) := by
  refine N74_1Jordan.jordan_of_loop (h.qc.comp (h.fc.comp ac_cont.continuousOn fun s hs => ac_im hxy hs) fun s hs => h.fb _ (ac_im hxy hs))
    (fun s hs s' hs' es => ?_) (by simp only [ac_zero, ac_one]; rw [e])
  rcases hs.1.eq_or_lt with h1 | h1 <;> rcases hs'.1.eq_or_lt with h2 | h2
  · rw [← h1, ← h2]
  · rw [← h1] at es; simp only [ac_zero] at es
    have h3 := ac_H hxy ⟨h2, hs'.2⟩
    exact absurd ⟨_, h3, h.qi _ (h.fH _ h3) _ (h.fb _ (by simp)) es.symm⟩ (h.fr x)
  · rw [← h2] at es; simp only [ac_zero] at es
    have h3 := ac_H hxy ⟨h1, hs.2⟩
    exact absurd ⟨_, h3, h.qi _ (h.fH _ h3) _ (h.fb _ (by simp)) es⟩ (h.fr x)
  · have h3 := ac_H hxy ⟨h1, hs.2⟩
    have h4 := ac_H hxy ⟨h2, hs'.2⟩
    exact ac_inj hxy (h.fi h3 h4 (h.qi _ (h.fH _ h3) _ (le_of_lt (h.fH _ h4)) es))

theorem g_loop (hxy : x < y) (e : g x = g y) : IsJordanCurve ((fun s => g (ac x y s)) '' Icc 0 1) := by
  refine N74_1Jordan.jordan_of_loop (h.gc.comp ac_cont.continuousOn fun s hs => ac_im hxy hs) (fun s hs s' hs' es => ?_) (by simpa only [ac_zero, ac_one] using e)
  have key : ∀ z ∈ H, g z ≠ g x := fun z hz e' => by
    have h3 := congrArg m e'
    rw [h.comm z (le_of_lt hz), h.comm x (by simp)] at h3
    exact h.fr x ⟨z, hz, h.qi _ (h.fH _ hz) _ (h.fb _ (by simp)) h3⟩
  rcases hs.1.eq_or_lt with h1 | h1 <;> rcases hs'.1.eq_or_lt with h2 | h2
  · rw [← h1, ← h2]
  · rw [← h1] at es; simp only [ac_zero] at es
    exact absurd es.symm (key _ (ac_H hxy ⟨h2, hs'.2⟩))
  · rw [← h2] at es; simp only [ac_zero] at es
    exact absurd es (key _ (ac_H hxy ⟨h1, hs.2⟩))
  · exact ac_inj hxy (h.gi (ac_H hxy ⟨h1, hs.2⟩) (ac_H hxy ⟨h2, hs'.2⟩) es)

omit h in
/-- The curve consists of points of the region and of one boundary point. -/
theorem f_on (e : f x = f y) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : s ∈ Ioo (0:ℝ) 1 ∨ f (ac x y s) = f x := by
  rcases hs.1.eq_or_lt with h1 | h1
  · right; rw [← h1, ac_zero]
  rcases hs.2.eq_or_lt with h2 | h2
  · right; rw [h2, ac_one, e]
  · exact Or.inl ⟨h1, h2⟩

/-- **The inside of the curve contains a boundary value.** -/
theorem inner (hxy : x < y) (e : f x = f y) : let J := (fun s => f (ac x y s)) '' Icc 0 1
    jordanIn J ⊆ H ∧ ∃ w ∈ jordanIn J, w ∉ f '' H := by
  intro J
  have hJ := h.f_loop hxy e
  obtain ⟨o1, c1, b1, n1, o2, c2, b2, -, -⟩ := JordanSides hJ
  have hcl : closure (jordanIn J) = jordanIn J ∪ J := by rw [closure_eq_self_union_frontier, frontier_jordanIn hJ]
  have hd := disjoint_jordanIn_jordanOut J
  have hJi : ∀ w ∈ J, 0 ≤ w.im := by rintro _ ⟨s, hs, rfl⟩; exact h.fb _ (ac_im hxy hs)
  -- the lower half-plane is outside
  have hlow : {w : ℂ | w.im < 0} ⊆ jordanOut J := by
    refine subset_jordanOut_of_not_isBounded (convex_halfSpace_lt Complex.imLm.isLinear _).isPreconnected (fun w hw hwJ => not_lt.2 (hJi w hwJ) hw) fun hb => ?_
    obtain ⟨M, hM⟩ := hb.subset_closedBall 0
    have h1 : (⟨0, -(|M| + 1)⟩ : ℂ) ∈ closedBall (0:ℂ) M := hM (show -(|M| + 1) < 0 by linarith [abs_nonneg M])
    have h2 := (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 h1)
    rw [abs_neg, abs_of_pos (by positivity)] at h2
    linarith [le_abs_self M]
  have hH : jordanIn J ⊆ H := by
    have h1 : jordanIn J ⊆ {w : ℂ | 0 ≤ w.im} := fun w hw => by
      by_contra hn; exact disjoint_left.1 hd hw (hlow (show w.im < 0 from not_le.1 hn))
    have h2 := interior_mono h1
    rw [o1.interior_eq, Complex.interior_setOfPred_le_im] at h2
    exact h2
  refine ⟨hH, ?_⟩
  have hoff : ∀ z ∈ H, z.im ≠ ht x y z.re → f z ∉ J := fun z hz hne => by
    rintro ⟨s, hs, e'⟩
    rcases f_on e hs with h1 | h1
    · have h2 := h.fi (ac_H hxy h1) hz e'
      rw [← h2] at hne; exact hne rfl
    · exact h.fr x ⟨z, hz, e'.symm.trans h1⟩
  -- above the arc
  have hup : f '' above x y ⊆ jordanOut J := by
    refine subset_jordanOut_of_not_isBounded (above_conn.image _ (h.fc.mono fun z hz => hz.1.le)) ?_ fun hb => ?_
    · rintro _ ⟨z, hz, rfl⟩; exact hoff z hz.1 hz.2.ne'
    · obtain ⟨M, hM⟩ := h.bdd
      obtain ⟨M', hM'⟩ := hb.subset_closedBall 0
      set R := |M| + |M'| + (y - x) ^ 2 / 4 + 1 with hR
      have hR0 : 0 < R := by positivity
      have h1 : (⟨0, R⟩ : ℂ) ∈ above x y := ⟨hR0, (ht_le _).trans_lt (by show _ < R; linarith [abs_nonneg M, abs_nonneg M'])⟩
      have h2 := mem_closedBall_zero_iff.1 (hM' (mem_image_of_mem f h1))
      have h3 := hM ⟨0, R⟩ hR0.le
      have h4 := Complex.abs_im_le_norm (⟨0, R⟩ : ℂ)
      rw [abs_of_pos (show 0 < (⟨0, R⟩ : ℂ).im from hR0)] at h4
      have h5 : ‖(⟨0, R⟩ : ℂ)‖ ≤ ‖f ⟨0, R⟩‖ + ‖f ⟨0, R⟩ - ⟨0, R⟩‖ := by
        have := norm_sub_le (f ⟨0, R⟩) (f ⟨0, R⟩ - ⟨0, R⟩)
        rwa [sub_sub_cancel] at this
      have h6 : R ≤ ‖(⟨0, R⟩ : ℂ)‖ := h4
      linarith [le_abs_self M, le_abs_self M', sq_nonneg (y - x)]
  -- below the arc
  have hdn : f '' under x y ⊆ jordanIn J := by
    have h1 : f (ac x y (1/2)) ∈ J := ⟨1/2, by constructor <;> norm_num, rfl⟩
    obtain ⟨w, ⟨z, hz, rfl⟩, hwi⟩ := mem_closure_iff_nhds.1 (mem_closure_jordanIn hJ h1) _
      (h.fo.mem_nhds (mem_image_of_mem f (ac_H hxy (s := 1/2) (by constructor <;> norm_num))))
    have h2 : z ∈ under x y := by
      rcases lt_trichotomy z.im (ht x y z.re) with h3 | h3 | h3
      · exact ⟨hz, h3⟩
      · obtain ⟨s, hs, rfl⟩ := ac_of hxy hz h3
        exact absurd ⟨s, Ioo_subset_Icc_self hs, rfl⟩ hwi.1
      · exact (disjoint_left.1 hd hwi (hup ⟨z, ⟨hz, h3⟩, rfl⟩)).elim
    rcases subset_jordanIn_or_subset_jordanOut hJ (under_conn.image _ (h.fc.mono fun z hz => hz.1.le)) (by
      rintro _ ⟨z, hz, rfl⟩; exact hoff z hz.1 hz.2.ne) with h3 | h3
    · exact h3
    · exact (disjoint_left.1 hd hwi (h3 ⟨z, h2, rfl⟩)).elim
  -- a boundary value which is not the end
  have hn := QuantumZipper.CA.Car.not_forall_eq_const_Ioo h.fd h.fi (fun _ _ => rfl) h.fc hxy (f x)
  push Not at hn
  obtain ⟨t, ht', hne⟩ := hn
  refine ⟨f t, ?_, h.fr t⟩
  have h1 : (t : ℂ) ∈ closure (under x y) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have hp : 0 < ht x y t := mul_pos (sub_pos.2 ht'.1) (sub_pos.2 ht'.2)
    refine ⟨⟨t, min (ε / 2) (ht x y t / 2)⟩, ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by show _ < ht x y t; linarith)⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_self, abs_zero, sub_zero, zero_add]
    rw [abs_of_pos (lt_min (by linarith) (by linarith))]
    exact (min_le_left _ _).trans_lt (by linarith)
  have h2 : f t ∈ closure (f '' under x y) :=
    ((h.fc t (by simp)).mono fun z hz => hz.1.le).mem_closure_image h1
  have h3 := closure_mono hdn h2
  rw [hcl] at h3
  refine h3.resolve_right ?_
  rintro ⟨s, hs, e'⟩
  rcases f_on e hs with h4 | h4
  · exact h.fr t ⟨_, ac_H hxy h4, e'⟩
  · exact hne (e'.symm.trans h4)

/-- **One access.** -/
theorem pair (hxy : x < y) (e : f x = f y) (eg : g x = g y) : False := by
  obtain ⟨hH, w, hw, hwn⟩ := h.inner hxy e
  have hJ := h.f_loop hxy e
  have hJ' := h.g_loop hxy eg
  have hJq := h.q_loop hxy e
  set J := (fun s => f (ac x y s)) '' Icc 0 1 with hJd
  set J' := (fun s => g (ac x y s)) '' Icc 0 1 with hJd'
  have eq : q '' J = (fun s => q (f (ac x y s))) '' Icc 0 1 := by rw [hJd, image_image]
  have em : m '' J' = (fun s => q (f (ac x y s))) '' Icc 0 1 := by
    rw [hJd', image_image]; exact image_congr fun s hs => h.comm _ (ac_im hxy hs)
  have hJi : ∀ w ∈ J, 0 ≤ w.im := by rintro _ ⟨s, hs, rfl⟩; exact h.fb _ (ac_im hxy hs)
  have hJD : J' ⊆ closure D := by rintro _ ⟨s, hs, rfl⟩; exact h.gD _ (ac_im hxy hs)
  have hD : jordanIn J' ⊆ D := N23_1.jordanIn_subset_disk hJ' hJD
  have h1 : q '' jordanIn J = jordanIn (q '' J) := by
    refine image_in hJ (by rw [eq]; exact hJq) (h.qc.mono ?_) (h.qo _ hH (isOpen_jordanIn hJ)) (disjoint_left.2 ?_)
    · exact closure_minimal (fun z hz => (show (0:ℝ) < z.im from hH hz).le) (isClosed_le continuous_const Complex.continuous_im)
    · rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e'⟩
      exact hz.1 (h.qi z (hH hz) z' (hJi z' hz') e'.symm ▸ hz')
  have h2 : m '' jordanIn J' = jordanIn (m '' J') := by
    refine image_in hJ' (by rw [em]; exact hJq) (h.mc.mono (closure_mono hD)) (h.mo _ hD (isOpen_jordanIn hJ')) (disjoint_left.2 ?_)
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e'⟩
    by_cases h3 : z' ∈ D
    · exact hz.1 (h.mi h3 (hD hz) e' ▸ hz')
    · refine h.mb z' ?_ ⟨z, hD hz, e'.symm⟩
      have h4 := hJD hz'
      rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at h4
      rw [D, mem_ball_zero_iff, not_lt] at h3
      exact mem_sphere_zero_iff_norm.2 (le_antisymm h4 h3)
  refine hwn (h.surv w (hH hw) ?_)
  have h3 : q w ∈ q '' jordanIn J := ⟨w, hw, rfl⟩
  rw [h1, eq, ← em, ← h2] at h3
  exact image_mono hD h3

end Pr

end IGBlueprint.Lib.N64_8Fin
