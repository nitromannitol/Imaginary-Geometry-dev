import IGBlueprint.Lib.N27_1FinBkC
import IGBlueprint.Lib.N27_1FinBkB
import IGBlueprint.Lib.N27_1Q5
import IGBlueprint.Lib.N29_7FinPhase

/-!
# Node 27.1: the exponential chart near a bank point and its argument

`Loc d e t y₀ r T`: the half disc of radius `r` at the real point `y₀` of the cover chart after the time `t`
lies at the bank `d` of the past, and the chart moves little there. `ph` is the chart in the plane and `Ar`
the argument of its divided differences; on the bank it is the lifted argument of the ray (`Loc.arc`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (Psi Vis Lam Tp)

variable {e : PlaneRay} {t y₀ r : ℝ} {T : ℝ → ℝ} {d : Side}

/-- The bank `d` of the past up to `t`, in the cover chart. -/
def Bk (d : Side) (e : PlaneRay) (t : ℝ) : Set ℝ := d.select (Lb e t) (Rb e t)

theorem bk_sub : Bk d e t ⊆ Rb e t ∪ Lb e t := by
  cases d
  · exact fun y hy => Or.inr hy
  · exact fun y hy => Or.inl hy

theorem isOpen_Bk : IsOpen (Bk d e t) := by
  cases d
  · exact isOpen_Lb e t
  · exact isOpen_Rb e t

/-- A proper line is a closed embedding. -/
theorem line_tendsto {f : ℝ → ℂ} (hf : N29_1.ProperLine f) {X : Type} {l : Filter X} {S : X → ℝ} {t₀ : ℝ}
    (h : Tendsto (fun x => f (S x)) l (𝓝 (f t₀))) : Tendsto S l (𝓝 t₀) := by
  have h1 : Tendsto f (cocompact ℝ) (cocompact ℂ) := by
    rw [cocompact_eq_atBot_atTop, ← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded,
      tendsto_sup]
    constructor
    · refine tendsto_atTop_mono (fun x => Complex.abs_re_le_norm _) (tendsto_abs_atBot_atTop.comp hf.lo)
    · refine tendsto_atTop_mono (fun x => Complex.abs_re_le_norm _) (tendsto_abs_atTop_atTop.comp hf.hi)
  have h2 : IsProperMap f := isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, h1⟩
  have h3 := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hf.cont hf.inj h2.isClosedMap
  exact h3.isInducing.tendsto_nhds_iff.2 h

/-- The oscillation allowed to the chart. -/
def eo : ℝ := min 1 exp_slope_near.choose

theorem eo_pos : 0 < eo := lt_min one_pos exp_slope_near.choose_spec.1
theorem eo_le : eo ≤ 1 := min_le_left _ _
theorem eo_slope {a b : ℂ} (h : ‖b - a‖ < eo) : 0 < (N4_2.dd Complex.exp (b - a) 0).re :=
  exp_slope_near.choose_spec.2 a b (h.trans_le (min_le_right _ _))
theorem eo_im {a b : ℂ} (h : ‖b - a‖ < eo) : |(b - a).im| < π :=
  ((Complex.abs_im_le_norm _).trans_lt (h.trans_le eo_le)).trans (by linarith [Real.pi_gt_three])

theorem dd_comm (g : ℂ → ℂ) (a b : ℂ) : N4_2.dd g a b = N4_2.dd g b a := by
  unfold N4_2.dd
  by_cases h : a = b
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← neg_sub (g b), ← neg_sub b, neg_div_neg_eq]

theorem expTurn_symm {a b : ℂ} (h : ‖b - a‖ < eo) : expTurn a b = expTurn b a := by
  have h' : ‖a - b‖ < eo := by rwa [norm_sub_rev]
  have h1 := N27_1Q5.argOf_expTurn (eo_im h)
  have h2 := N27_1Q5.argOf_expTurn (eo_im h')
  rw [dd_comm] at h2
  obtain ⟨n, hn⟩ := argOf_diff h1 h2
  have h3 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (eo_slope h)))
  have h4 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (eo_slope h')))
  have h5 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt (h.trans_le eo_le))
  rw [Complex.sub_im] at h5
  have h6 : expTurn a b - expTurn b a = 0 := by
    refine N27_1Q5.turn_zero ⟨n, hn⟩ ?_
    rw [expTurn_eq, expTurn_eq, abs_lt]
    have := Real.pi_gt_three
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  linarith

/-- The times on the banks. -/
structure Times (e : PlaneRay) (t : ℝ) (T : ℝ → ℝ) : Prop where
  val : ∀ y ∈ Rb e t ∪ Lb e t, Vis e t (y : ℂ) ∧ Psi e t (y : ℂ) = e.tipLog (T y) ∧ T y ≤ t
  anti : StrictAntiOn T (Rb e t)
  mono : StrictMonoOn T (Lb e t)

theorem Times.inj (h : Times e t T) : InjOn T (Bk d e t) := by
  cases d
  · exact h.mono.injOn
  · exact h.anti.injOn

/-- A half disc at a bank point where the chart moves little. -/
structure Loc (d : Side) (e : PlaneRay) (t y₀ r : ℝ) (T : ℝ → ℝ) : Prop where
  times : Times e t T
  rpos : 0 < r
  bank : ∀ u ∈ Ioo (-r) r, y₀ + u ∈ Bk d e t
  osc : ∀ z ∈ hdk r, ∀ w ∈ hdk r, ‖Psi e t (y₀ + w) - Psi e t (y₀ + z)‖ < eo

/-- The chart. -/
def ph (e : PlaneRay) (t y₀ : ℝ) (w : ℂ) : ℂ := cexp (Psi e t (y₀ + w))

/-- The argument of its divided differences. -/
def Ar (e : PlaneRay) (t y₀ : ℝ) (z w : ℂ) : ℝ :=
  Lam e t (y₀ + z, y₀ + w) + expTurn (Psi e t (y₀ + z)) (Psi e t (y₀ + w))

theorem hdk_cases {w : ℂ} (h : w ∈ hdk r) : w ∈ halfDisk r ∨ ∃ x ∈ Ioo (-r) r, w = ((x : ℝ) : ℂ) := by
  rcases h.1.lt_or_eq with h1 | h1
  · exact Or.inl ⟨h1, mem_ball_zero_iff.2 h.2⟩
  · refine Or.inr ⟨w.re, abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt h.2), Complex.ext (by simp) (by simp [← h1])⟩

theorem up_half {w : ℂ} (h : w ∈ halfDisk r) : 0 < ((y₀ : ℂ) + w).im := by
  have : 0 < w.im := h.1
  simpa using this

theorem exp_old (he : N29_7Fin.Fine e) {y : ℝ} (hv : Vis e t (y : ℂ)) : cexp (Psi e t (y : ℂ)) ∈ e.trace t := by
  obtain ⟨c, hc, hcz⟩ := N29_7Fin.bank_last he hv
  exact Or.inr ⟨c, hc.1, hcz⟩

theorem exp_new (he : N29_7Fin.Fine e) {y : ℂ} (hy : 0 < y.im) : cexp (Psi e t y) ∉ e.trace t :=
  N24_3Fin.Hull.ext_disjoint (N29_8Fin.ext_Psi he.gen t hy).1

theorem Loc.shrink (h : Loc d e t y₀ r T) {r' : ℝ} (h0 : 0 < r') (h1 : r' ≤ r) : Loc d e t y₀ r' T where
  times := h.times
  rpos := h0
  bank u hu := h.bank u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  osc z hz w hw := h.osc z ⟨hz.1, hz.2.trans_le h1⟩ w ⟨hw.1, hw.2.trans_le h1⟩

namespace Loc

variable (he : N29_7Fin.Fine e) (h : Loc d e t y₀ r T)
include he h

theorem vis {w : ℂ} (hw : w ∈ hdk r) : Vis e t (y₀ + w) := by
  rcases hdk_cases hw with h1 | ⟨x, hx, rfl⟩
  · exact N29_7Fin.vis_of_pos he.gen t (up_half h1)
  · have := (h.times.val _ (bk_sub (h.bank x hx))).1
    rwa [Complex.ofReal_add] at this

omit he in
theorem real {x : ℝ} (hx : x ∈ Ioo (-r) r) : Psi e t (y₀ + (x : ℂ)) = e.tipLog (T (y₀ + x)) := by
  have := (h.times.val _ (bk_sub (h.bank x hx))).2.1
  rwa [Complex.ofReal_add] at this

theorem ph_real {x : ℝ} (hx : x ∈ Ioo (-r) r) : ph e t y₀ (x : ℂ) = e.η (T (y₀ + x)) := by
  unfold ph; rw [h.real hx, he.exp]

theorem psi_cont : ContinuousOn (fun w : ℂ => Psi e t (y₀ + w)) (hdk r) := fun w hw => by
  have h1 := N29_7Fin.Psi_cont he.gen (h.vis he hw)
  refine h1.comp (by fun_prop : Continuous fun w : ℂ => (y₀ : ℂ) + w).continuousWithinAt fun v hv => ?_
  have : 0 ≤ v.im := hv.1
  simpa using this

theorem ph_cont : ContinuousOn (ph e t y₀) (hdk r) := Complex.continuous_exp.comp_continuousOn (h.psi_cont he)

omit h in
theorem ph_diff : DifferentiableOn ℂ (ph e t y₀) (halfDisk r) := by
  have h1 := N29_7Fin.Psi_diff he.gen t
  refine DifferentiableOn.cexp (h1.comp (by fun_prop) fun w hw => ?_)
  exact up_half hw

theorem psi_ne {z w : ℂ} (hz : z ∈ hdk r) (hw : w ∈ hdk r) (hzw : z ≠ w) :
    Psi e t (y₀ + z) ≠ Psi e t (y₀ + w) := by
  intro hP
  rcases hdk_cases hz with h1 | ⟨x, hx, rfl⟩ <;> rcases hdk_cases hw with h2 | ⟨y, hy, rfl⟩
  · exact hzw (add_left_cancel (N29_7Fin.Psi_inj he.gen t (up_half h1) (up_half h2) hP))
  · have h3 := exp_new (t := t) he (up_half (y₀ := y₀) h1)
    rw [hP, ← Complex.ofReal_add] at h3
    exact h3 (exp_old he (by rw [Complex.ofReal_add]; exact h.vis he hw))
  · have h3 := exp_new (t := t) he (up_half (y₀ := y₀) h2)
    rw [← hP, ← Complex.ofReal_add] at h3
    exact h3 (exp_old he (by rw [Complex.ofReal_add]; exact h.vis he hz))
  · rw [h.real hx, h.real hy] at hP
    have := h.times.inj (h.bank x hx) (h.bank y hy) (he.line.inj hP)
    exact hzw (by rw [add_left_cancel this])

theorem ph_inj : InjOn (ph e t y₀) (hdk r) := fun z hz w hw hP => by
  by_contra hzw
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hP
  have h1 := h.osc w hw z hz
  rw [hn, add_sub_cancel_left, norm_mul, Complex.norm_intCast] at h1
  have h2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [h2] at h1
  have h3 : |(n : ℝ)| < 1 := by nlinarith [eo_le, Real.pi_gt_three, abs_nonneg (n : ℝ)]
  have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [h4] at hn
  exact h.psi_ne he hz hw hzw (by simpa using hn)

theorem mem_Tp {z w : ℂ} (hz : z ∈ hdk r) (hw : w ∈ hdk r) (hd : z = w → 0 < z.im) :
    ((y₀ : ℂ) + z, (y₀ : ℂ) + w) ∈ Tp e t := by
  by_cases hzw : z = w
  · subst hzw
    have : 0 < ((y₀ : ℂ) + z).im := by simpa using hd rfl
    exact Or.inl ⟨this, this⟩
  · exact Or.inr ⟨h.vis he hz, h.vis he hw, h.psi_ne he hz hw hzw⟩

theorem ar_cont : ContinuousOn (Function.uncurry (Ar e t y₀))
    {p | p.1 ∈ hdk r ∧ p.2 ∈ hdk r ∧ (p.1 = p.2 → 0 < p.1.im)} := by
  have h1 := (N29_7Fin.Lam_spec he.gen t).cont.comp
    (f := fun p : ℂ × ℂ => ((y₀ : ℂ) + p.1, (y₀ : ℂ) + p.2)) (s := {p | p.1 ∈ hdk r ∧ p.2 ∈ hdk r ∧
      (p.1 = p.2 → 0 < p.1.im)}) (by fun_prop) fun p hp => h.mem_Tp he hp.1 hp.2.1 hp.2.2
  refine h1.add (N27_1Q5.expTurn_cont ?_ ?_ fun p hp => eo_im (h.osc _ hp.1 _ hp.2.1))
  · exact (h.psi_cont he).comp continuousOn_fst fun p hp => hp.1
  · exact (h.psi_cont he).comp continuousOn_snd fun p hp => hp.2.1

theorem ar_arg {z w : ℂ} (hz : z ∈ hdk r) (hw : w ∈ hdk r) (hzw : z ≠ w) :
    ArgOf (Ar e t y₀ z w) ((ph e t y₀ w - ph e t y₀ z) / (w - z)) := by
  have h1 := (N29_7Fin.Lam_spec he.gen t).arg _ (h.mem_Tp he hz hw fun h' => (hzw h').elim)
  have h2 := N27_1Q5.argOf_expTurn (eo_im (h.osc z hz w hw))
  have h3 := N29_1.argOf_product h1 h2
  have hne := h.psi_ne he hz hw hzw
  have e1 : dslope (Psi e t) ((y₀ : ℂ) + z) ((y₀ : ℂ) + w) =
      (Psi e t (y₀ + w) - Psi e t (y₀ + z)) / (w - z) := by
    rw [dslope_of_ne _ (fun h' => hzw (add_left_cancel h').symm), slope_def_field]; ring
  have e2 : N4_2.dd Complex.exp (Psi e t (y₀ + z)) (Psi e t (y₀ + w)) =
      (ph e t y₀ w - ph e t y₀ z) / (Psi e t (y₀ + w) - Psi e t (y₀ + z)) := by
    rw [dd_comm]; unfold N4_2.dd ph; rw [ite_eq_right hne.symm]
  rw [e1, e2, div_mul_div_comm, mul_comm (w - z), mul_div_mul_left _ _ (sub_ne_zero.2 hne.symm)] at h3
  exact h3

omit h in
theorem ar_diag {w : ℂ} (hw : w ∈ halfDisk r) : ArgOf (Ar e t y₀ w w) (deriv (ph e t y₀) w) := by
  have hu := up_half (y₀ := y₀) hw
  have h1 := (N29_7Fin.Lam_spec he.gen t).arg ((y₀ : ℂ) + w, (y₀ : ℂ) + w) (Or.inl ⟨hu, hu⟩)
  have h2 := N27_1Q5.argOf_expTurn (u := Psi e t (y₀ + w)) (w := Psi e t (y₀ + w)) (by simpa using Real.pi_pos)
  have h3 := N29_1.argOf_product h1 h2
  rw [dslope_same, dd_self, Complex.deriv_exp] at h3
  have h4 : DifferentiableAt ℂ (Psi e t) (y₀ + w) :=
    (N29_7Fin.Psi_diff he.gen t).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hu)
  have h5 : HasDerivAt (ph e t y₀) (cexp (Psi e t (y₀ + w)) * deriv (Psi e t) (y₀ + w)) w := by
    have := (h4.hasDerivAt.comp_const_add (y₀ : ℂ) w).cexp
    exact this
  rw [h5.deriv, mul_comm]
  exact h3

theorem ar_symm {z w : ℂ} (hz : z ∈ hdk r) (hw : w ∈ hdk r) : Ar e t y₀ z w = Ar e t y₀ w z := by
  by_cases hzw : z = w
  · subst hzw; rfl
  unfold Ar
  have h1 := N29_7Fin.lam_symm he.gen (h.mem_Tp he hz hw fun h' => (hzw h').elim)
  rw [Prod.swap_prod_mk] at h1
  rw [h1, expTurn_symm (h.osc z hz w hw)]

/-- **On the bank the argument is the lifted argument of the ray.** -/
theorem arc {x₁ x₂ : ℝ} (h₁ : x₁ ∈ Ioo (-r) r) (h₂ : x₂ ∈ Ioo (-r) r) (hT : T (y₀ + x₁) < T (y₀ + x₂)) :
    logSecants univ e.tipLog (T (y₀ + x₁)) (T (y₀ + x₂)) +
      expTurn (e.tipLog (T (y₀ + x₁))) (e.tipLog (T (y₀ + x₂))) =
      Ar e t y₀ x₁ x₂ + ((x₂ - x₁ : ℝ) : ℂ).arg := by
  have h3 := N29_7Fin.Lam_old he hT (h.times.val _ (bk_sub (h.bank x₂ h₂))).2.2 (h.vis he (real_hdk h₁))
    (h.vis he (real_hdk h₂)) (h.real h₁) (h.real h₂)
  unfold Ar
  rw [h3, h.real h₁, h.real h₂]
  have h4 : ((y₀ : ℂ) + (x₂ : ℂ) - ((y₀ : ℂ) + (x₁ : ℂ))) = ((x₂ - x₁ : ℝ) : ℂ) := by push_cast; ring
  rw [h4]
  unfold N29_7Fin.arc
  ring

theorem t_cont : ContinuousOn (fun x => T (y₀ + x)) (Ioo (-r) r) := fun x hx => by
  refine line_tendsto he.line ?_
  have h1 := (h.psi_cont he).comp (f := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal.continuousOn
    (fun x hx => real_hdk hx)
  refine ((h1 x hx).tendsto.congr' ?_).trans_eq ?_
  · filter_upwards [self_mem_nhdsWithin] with v hv using h.real hv
  · simp only [Function.comp]; rw [h.real hx]

omit he in
theorem t_mono : d.select (StrictMonoOn (fun x => T (y₀ + x)) (Ioo (-r) r))
    (StrictAntiOn (fun x => T (y₀ + x)) (Ioo (-r) r)) := by
  have hb := h.bank
  cases d
  · exact fun x hx y hy hxy => h.times.mono (hb x hx) (hb y hy) (by linarith)
  · exact fun x hx y hy hxy => h.times.anti (hb x hx) (hb y hy) (by linarith)

end Loc

/-- **At every bank point there is such a half disc.** -/
theorem exists_loc (he : N29_7Fin.Fine e) (hT : Times e t T) (hy : y₀ ∈ Bk d e t) : ∃ r, Loc d e t y₀ r T := by
  obtain ⟨r₁, hr₁, hb⟩ := Metric.isOpen_iff.1 (isOpen_Bk (d := d) (e := e) (t := t)) _ hy
  have hc := N29_7Fin.Psi_cont he.gen (hT.val _ (bk_sub hy)).1
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhdsWithin_iff.1 (hc.tendsto (ball_mem_nhds _ (half_pos eo_pos)))
  have hm : ∀ w ∈ hdk (min r₁ r₂), ‖Psi e t (y₀ + w) - Psi e t (y₀ : ℂ)‖ < eo / 2 := fun w hw => by
    have h0 : 0 ≤ w.im := hw.1
    have h1 : (y₀ : ℂ) + w ∈ ball (y₀ : ℂ) r₂ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hw.2.trans_le (min_le_right _ _)
    have h2 : (y₀ : ℂ) + w ∈ {z : ℂ | 0 ≤ z.im} := by simpa using h0
    have := hb₂ ⟨h1, h2⟩
    rwa [mem_preimage, mem_ball, dist_eq_norm] at this
  refine ⟨min r₁ r₂, hT, lt_min hr₁ hr₂, fun u hu => hb ?_, fun z hz w hw => ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs]
    exact (abs_lt.2 hu).trans_le (min_le_left _ _)
  · have h1 := hm w hw
    have h2 := hm z hz
    calc ‖Psi e t (y₀ + w) - Psi e t (y₀ + z)‖
        = ‖(Psi e t (y₀ + w) - Psi e t (y₀ : ℂ)) - (Psi e t (y₀ + z) - Psi e t (y₀ : ℂ))‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ < eo := by linarith

end IGBlueprint.Lib.N27_1Fin
