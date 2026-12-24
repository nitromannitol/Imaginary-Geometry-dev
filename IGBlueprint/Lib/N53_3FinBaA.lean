import IGBlueprint.Lib.N46_3FinRdXTrc
import IGBlueprint.Lib.N47_2FinLawSec
import IGBlueprint.Lib.N5_3LiftBase

/-!
# Node 53.3: the winding of a chart, seen from one boundary point

A chart `E` of the half-plane, close to `I z` far up, and a path `Y` to the far right outside its image, which starts at the boundary value at `x'`.
`windq`: the secants of the chart from `x` to `x'`, normalized far up, have the argument of the secants from the boundary value `q` at `x` to the points of the
path, normalized at the far end of the path. The boundary values need not be injective. The method and the first lemmas are those of
`Lib/N46_3FinRdXWnd.lean`, repeated here for a chart which is not injective at the boundary.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Ba

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (isOpen_H convex_H)

theorem argOf_same {x y : ℝ} {w : ℂ} (hx : ArgOf x w) (hy : ArgOf y w) (h : |x - y| < 2 * π) : x = y := by
  obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff hx hy
  have h0 : n = 0 := by
    by_contra h0
    have h1 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [hn, abs_mul, show |fullTurn| = 2 * π from abs_of_pos (by unfold fullTurn; positivity)] at h
    nlinarith [Real.pi_pos]
  rw [h0] at hn; push_cast at hn; linarith

/-- **A continuous argument of numbers with positive real part** is the principal one, if it is so once. -/
theorem stay {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsPreconnected U) {a : X → ℝ} {v : X → ℂ} (ha : ContinuousOn a U)
    (hv : ∀ x ∈ U, ArgOf (a x) (v x)) (hr : ∀ x ∈ U, 0 < (v x).re) {x₀ : X} (hx₀ : x₀ ∈ U) (h0 : |a x₀| < π / 2) :
    ∀ x ∈ U, |a x| < π / 2 ∧ a x = (v x).arg := by
  have hc : ∀ x ∈ U, 0 < Real.cos (a x) := fun x hx => by
    have h1 := hr x hx
    have h2 := (hv x hx).2
    have h3 : (v x).re = ‖v x‖ * Real.cos (a x) := by
      conv_lhs => rw [h2]
      unfold cis
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [h3] at h1
    exact pos_of_mul_pos_right h1 (norm_nonneg _)
  have hI : OrdConnected (a '' U) := (hU.image a ha).ordConnected
  intro x hx
  have h1 : |a x| < π / 2 := by
    by_contra h2
    rw [abs_lt] at h0
    have h3 : π / 2 ≤ a x ∨ a x ≤ -(π / 2) := by
      rcases le_or_gt (π / 2) (a x) with h | h
      · exact Or.inl h
      · refine Or.inr (not_lt.1 fun h' => h2 (abs_lt.2 ⟨h', h⟩))
    rcases h3 with h | h
    · obtain ⟨y, hy, e⟩ := hI.out (mem_image_of_mem a hx₀) (mem_image_of_mem a hx) ⟨h0.2.le, h⟩
      have := hc y hy
      rw [e, Real.cos_pi_div_two] at this; exact lt_irrefl _ this
    · obtain ⟨y, hy, e⟩ := hI.out (mem_image_of_mem a hx) (mem_image_of_mem a hx₀) ⟨h, h0.1.le⟩
      have := hc y hy
      rw [e, Real.cos_neg, Real.cos_pi_div_two] at this; exact lt_irrefl _ this
  refine ⟨h1, argOf_same (hv x hx) (N27_4Fin.argOf_arg (hv x hx).1) ?_⟩
  have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hr x hx))
  have := abs_sub (a x) (v x).arg
  linarith [Real.pi_pos]

/-- The upper half-plane with one real point. -/
def Hx (x : ℝ) : Set ℂ := insert (x : ℂ) H

theorem convex_Hx (x : ℝ) : Convex ℝ (Hx x) := by
  intro z hz w hw s t hs ht hst
  rcases hs.eq_or_lt with rfl | hs'
  · rw [zero_add] at hst; subst hst; simpa using hw
  rcases ht.eq_or_lt with rfl | ht'
  · rw [add_zero] at hst; subst hst; simpa using hz
  rcases hz with rfl | hz
  · rcases hw with rfl | hw
    · left; rw [← add_smul, hst, one_smul]
    · right
      show 0 < (s • (x:ℂ) + t • w).im
      have h1 : 0 < w.im := hw
      simp; positivity
  · right
    have h1 : 0 < z.im := hz
    have h2 : 0 ≤ w.im := by
      rcases hw with rfl | hw
      · simp
      · exact (show 0 < w.im from hw).le
    show 0 < (s • z + t • w).im
    simp; positivity

/-- A chart of the half-plane with an argument of its derivative, continuous at two real points, where it has values outside. -/
structure Adm (E : ℂ → ℂ) (θ : ℂ → ℝ) (x y : ℝ) : Prop where
  diff : DifferentiableOn ℂ E H
  inj : InjOn E H
  lift : Lift H E θ
  cx : ContinuousOn E (Hx x)
  cy : ContinuousOn E (Hx y)
  ox : ∀ z ∈ H, E x ≠ E z
  oy : ∀ z ∈ H, E y ≠ E z
  ne : x ≠ y
  ne' : E x ≠ E y

/-- The lift of the secants from the first point, or a point inside, to the second point, or a point inside. -/
structure Sc2 (E : ℂ → ℂ) (θ : ℂ → ℝ) (x y : ℝ) (S : ℂ × ℂ → ℝ) : Prop where
  cont : ContinuousOn S (Hx x ×ˢ Hx y)
  arg : ∀ z ∈ Hx x, ∀ w ∈ Hx y, ArgOf (S (z, w)) (dslope E z w)
  diag : ∀ z ∈ H, S (z, z) = θ z

variable {E : ℂ → ℂ} {x y : ℝ} {θ : ℂ → ℝ}

theorem real_notMem (x : ℝ) : (x : ℂ) ∉ H := fun h => by
  have : (0:ℝ) < (x:ℂ).im := h
  simp at this

/-- A pair is inside, or its points are different. -/
theorem Adm.cases (h : Adm E θ x y) {z w : ℂ} (hz : z ∈ Hx x) (hw : w ∈ Hx y) : (z ∈ H ∧ w ∈ H) ∨ (w ≠ z ∧ E w ≠ E z) := by
  rcases hz with rfl | hz
  · rcases hw with rfl | hw
    · exact Or.inr ⟨fun e => h.ne (Complex.ofReal_injective e.symm), h.ne'.symm⟩
    · exact Or.inr ⟨fun e => real_notMem x (e ▸ hw), (h.ox w hw).symm⟩
  · rcases hw with rfl | hw
    · exact Or.inr ⟨fun e => real_notMem y (e ▸ hz), h.oy z hz⟩
    · exact Or.inl ⟨hz, hw⟩

theorem Adm.dslope_cont (h : Adm E θ x y) : ContinuousOn (fun p : ℂ × ℂ => dslope E p.1 p.2) (Hx x ×ˢ Hx y) := by
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  rcases h.cases hz hw with ⟨h1, h2⟩ | ⟨hne, -⟩
  · have h3 := (N29_5Fin.continuousOn_dslope isOpen_H h.diff) (z, w) ⟨h1, h2⟩
    exact (h3.continuousAt ((isOpen_H.prod isOpen_H).mem_nhds ⟨h1, h2⟩)).continuousWithinAt
  · have h1 : ContinuousWithinAt (fun p : ℂ × ℂ => (E p.2 - E p.1) / (p.2 - p.1)) (Hx x ×ˢ Hx y) (z, w) := by
      refine ContinuousWithinAt.div (ContinuousWithinAt.sub ?_ ?_) (continuous_snd.sub continuous_fst).continuousWithinAt (sub_ne_zero.2 hne)
      · exact ContinuousWithinAt.comp (t := Hx y) (h.cy w hw) continuous_snd.continuousWithinAt fun p hp => hp.2
      · exact ContinuousWithinAt.comp (t := Hx x) (h.cx z hz) continuous_fst.continuousWithinAt fun p hp => hp.1
    refine h1.congr_of_eventuallyEq ?_ ?_
    · have : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, w), p.2 ≠ p.1 := (isOpen_ne_fun continuous_snd continuous_fst).mem_nhds hne
      filter_upwards [mem_nhdsWithin_of_mem_nhds this] with p hp
      rw [dslope_of_ne _ hp, slope_def_field]
    · show dslope E z w = _
      rw [dslope_of_ne _ hne, slope_def_field]

theorem Adm.dslope_ne (h : Adm E θ x y) {z w : ℂ} (hz : z ∈ Hx x) (hw : w ∈ Hx y) : dslope E z w ≠ 0 := by
  rcases h.cases hz hw with ⟨h1, h2⟩ | ⟨hne, he⟩
  · exact N29_5Fin.dslope_ne_zero isOpen_H h.diff h.inj h1 h2
  · rw [dslope_of_ne _ hne, slope_def_field]
    exact div_ne_zero (sub_ne_zero.2 he) (sub_ne_zero.2 hne)

theorem Adm.exists_sc2 (h : Adm E θ x y) : ∃ S, Sc2 E θ x y S := by
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have h0 : ArgOf (θ Complex.I) (dslope E Complex.I Complex.I) := by rw [dslope_same]; exact h.lift.2 _ hI
  obtain ⟨S, hS, hS0, hSa⟩ := N5_3LiftBase.exists_arg_lift_convex ((convex_Hx x).prod (convex_Hx y)) h.dslope_cont
    (fun p hp => h.dslope_ne hp.1 hp.2) (z₀ := (Complex.I, Complex.I)) ⟨Or.inr hI, Or.inr hI⟩ h0
  refine ⟨S, hS, fun z hz w hw => hSa (z, w) ⟨hz, hw⟩, fun z hz => ?_⟩
  have hdc : ContinuousOn (fun z => S (z, z) - θ z) H :=
    (hS.comp (continuous_id.prodMk continuous_id).continuousOn fun z hz => ⟨Or.inr hz, Or.inr hz⟩).sub h.lift.1
  have h2 := N29_1.connected_turn_constant convex_H.isPreconnected hdc (fun z hz => N27_1Fin.argOf_diff (w := deriv E z) (by
    have := hSa (z, z) ⟨Or.inr hz, Or.inr hz⟩
    simpa only [dslope_same] using this) (h.lift.2 z hz)) hz hI
  have h3 : S (z, z) - θ z = S (Complex.I, Complex.I) - θ Complex.I := h2
  linarith

/-- The argument of `y - z` for `z` above the real line or real. -/
def dn (y : ℝ) (z : ℂ) : ℝ := (z - y).arg - π

theorem dn_arg {z : ℂ} (hz : z ≠ y) : ArgOf (dn y z) (y - z) := by
  have h1 := N27_4Fin.argOf_arg (sub_ne_zero.2 hz)
  refine ⟨sub_ne_zero.2 hz.symm, ?_⟩
  have h2 : cis (dn y z) = -cis (z - y).arg := by
    unfold dn cis
    push_cast
    rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  rw [h2, norm_sub_rev, mul_neg, ← h1.2]; ring

theorem dn_cont : ContinuousOn (dn y) ({z | 0 ≤ z.im} \ {(y : ℂ)}) := by
  intro z hz
  refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
  have h1 : z - y ∈ {w : ℂ | 0 ≤ w.im} := by show 0 ≤ (z - y).im; simpa using hz.1
  have h2 : ContinuousWithinAt Complex.arg {w : ℂ | 0 ≤ w.im} (z - y) := by
    by_cases h3 : z - y ∈ Complex.slitPlane
    · exact (Complex.continuousAt_arg h3).continuousWithinAt
    · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h3
      have h4 : (z - y).re < 0 := lt_of_le_of_ne h3.1 fun e => hz.2 (sub_eq_zero.1 (Complex.ext e h3.2))
      exact Complex.continuousWithinAt_arg_of_re_neg_of_im_zero h4 h3.2
  exact h2.comp (f := fun z : ℂ => z - y) (by fun_prop) fun w hw => by show 0 ≤ (w - y).im; simpa using hw.1

theorem dn_right {t : ℝ} (h : t < y) : dn y t = 0 := by
  have : ((t : ℂ) - y) = ((t - y : ℝ) : ℂ) := by push_cast; ring
  rw [dn, this, Complex.arg_ofReal_of_neg (by linarith)]; ring

theorem dn_left {t : ℝ} (h : y < t) : dn y t = -π := by
  have : ((t : ℂ) - y) = ((t - y : ℝ) : ℂ) := by push_cast; ring
  rw [dn, this, Complex.arg_ofReal_of_nonneg (by linarith)]; ring

theorem Hx_cl {z : ℂ} (hz : z ∈ Hx x) : 0 ≤ z.im := by
  rcases hz with rfl | hz
  · simp
  · exact (show 0 < z.im from hz).le

theorem Adm.off (h : Adm E θ x y) {z : ℂ} (hz : z ∈ Hx x) : z ≠ y := by
  rcases hz with rfl | hz
  · exact fun e => h.ne (Complex.ofReal_injective e)
  · exact fun e => real_notMem y (e ▸ hz)

/-- **The argument of the secant to the second point.** -/
def Nn (S : ℂ × ℂ → ℝ) (y : ℝ) (z : ℂ) : ℝ := S (z, y) + dn y z

theorem Sc2.nn_arg {S : ℂ × ℂ → ℝ} (h : Adm E θ x y) (hS : Sc2 E θ x y S) {z : ℂ} (hz : z ∈ Hx x) : ArgOf (Nn S y z) (E y - E z) := by
  have hne := h.off hz
  have h1 := N4_1.argOf_mul' (hS.arg z hz y (mem_insert _ _)) (dn_arg hne)
  rwa [dslope_of_ne _ hne.symm, slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.2 hne.symm)] at h1

theorem Sc2.nn_cont {S : ℂ × ℂ → ℝ} (h : Adm E θ x y) (hS : Sc2 E θ x y S) : ContinuousOn (Nn S y) (Hx x) :=
  (hS.cont.comp (f := fun z : ℂ => (z, (y : ℂ))) (by fun_prop) fun z hz => ⟨hz, mem_insert _ _⟩).add
    (dn_cont.mono fun z hz => ⟨Hx_cl hz, h.off hz⟩)

end IGBlueprint.Lib.N53_3Fin.Ba
