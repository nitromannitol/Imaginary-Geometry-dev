import IGBlueprint.Lib.PrintedHeightJumpWind

/-! The winding number of the image of the boundary of a half disk. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.PrintedHeightJump.Wind
open IGBlueprint

def hd (c r : ℝ) : Set ℂ := {z | 0 < z.im ∧ ‖z - c‖ < r}
def kd (c r : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z - c‖ ≤ r}
def diam (c r t : ℝ) : ℂ := ((c - r + 2*r*t : ℝ) : ℂ)
def semi (c r t : ℝ) : ℂ := (c:ℂ) + (r:ℂ) * Complex.exp (((π*t : ℝ) : ℂ) * I)

lemma hd_sub (c r : ℝ) : hd c r ⊆ kd c r := fun _ h => ⟨h.1.le, h.2.le⟩

lemma isOpen_hd (c r : ℝ) : IsOpen (hd c r) :=
  (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

lemma convex_kd (c r : ℝ) : Convex ℝ (kd c r) := by
  have h : kd c r = {z : ℂ | 0 ≤ z.im} ∩ closedBall (c:ℂ) r := by
    ext z; simp [kd, mem_closedBall, dist_eq_norm]
  rw [h]; exact (convex_halfSpace_im_ge 0).inter (convex_closedBall _ _)

lemma convex_hd (c r : ℝ) : Convex ℝ (hd c r) := by
  have h : hd c r = {z : ℂ | 0 < z.im} ∩ ball (c:ℂ) r := by
    ext z; simp [hd, mem_ball, dist_eq_norm]
  rw [h]; exact (convex_halfSpace_im_gt 0).inter (convex_ball _ _)

lemma isCompact_kd (c r : ℝ) : IsCompact (kd c r) := by
  have h : kd c r = closedBall (c:ℂ) r ∩ {z : ℂ | 0 ≤ z.im} := by
    ext z; simp [kd, mem_closedBall, dist_eq_norm, and_comm]
  rw [h]; exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)

lemma continuous_diam (c r : ℝ) : Continuous (diam c r) := by unfold diam; fun_prop
lemma continuous_semi (c r : ℝ) : Continuous (semi c r) := by unfold semi; fun_prop
lemma diam_im (c r t : ℝ) : (diam c r t).im = 0 := ofReal_im _

lemma diam_mem {c r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Icc (0:ℝ) 1) : diam c r t ∈ kd c r := by
  refine ⟨(diam_im c r t).ge, ?_⟩
  rw [diam, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [ht.1, ht.2]

lemma semi_norm {c r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖semi c r t - c‖ = r := by
  rw [semi, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg hr]

lemma semi_mem {c r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Icc (0:ℝ) 1) : semi c r t ∈ kd c r := by
  refine ⟨?_, (semi_norm hr t).le⟩
  have : (semi c r t).im = r * Real.sin (π*t) := by
    rw [semi, add_im, ofReal_im, zero_add, im_ofReal_mul, exp_ofReal_mul_I_im]
  rw [this]
  refine mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · exact mul_nonneg Real.pi_pos.le ht.1
  · nlinarith [Real.pi_pos, ht.2]

lemma diam_zero (c r : ℝ) : diam c r 0 = ((c - r : ℝ) : ℂ) := by simp [diam]
lemma diam_one (c r : ℝ) : diam c r 1 = ((c + r : ℝ) : ℂ) := by
  rw [diam]; congr 1; ring
lemma semi_zero (c r : ℝ) : semi c r 0 = diam c r 1 := by simp [semi, diam_one]
lemma semi_one (c r : ℝ) : semi c r 1 = diam c r 0 := by
  rw [semi, diam_zero, mul_one, exp_pi_mul_I]; push_cast; ring

lemma kd_cases {c r : ℝ} {w : ℂ} (hr : 0 < r) (hw : w ∈ kd c r) :
    w ∈ hd c r ∨ (∃ t ∈ Icc (0:ℝ) 1, diam c r t = w) ∨ ∃ t ∈ Icc (0:ℝ) 1, semi c r t = w := by
  rcases hw.1.eq_or_lt with him | him
  · refine Or.inr (Or.inl ⟨(w.re - c + r)/(2*r), ?_, ?_⟩)
    · have h := hw.2
      have e : w - c = ((w.re - c : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [← him]
      rw [e, norm_real, Real.norm_eq_abs, abs_le] at h
      constructor
      · exact div_nonneg (by linarith) (by linarith)
      · rw [div_le_one (by linarith)]; linarith
    · rw [diam]
      have : c - r + 2 * r * ((w.re - c + r) / (2 * r)) = w.re := by field_simp; ring
      rw [this]; apply Complex.ext <;> simp [← him]
  rcases hw.2.eq_or_lt with hn | hn
  · have him' : 0 ≤ (w - c).im := by simpa using him.le
    refine Or.inr (Or.inr ⟨(w - c).arg / π, ⟨?_, ?_⟩, ?_⟩)
    · exact div_nonneg (arg_nonneg_iff.2 him') Real.pi_pos.le
    · rw [div_le_one Real.pi_pos]; exact arg_le_pi _
    · have := norm_mul_exp_arg_mul_I (w - c)
      rw [hn] at this
      rw [semi, mul_div_cancel₀ _ Real.pi_ne_zero, this]; ring
  · exact Or.inl ⟨him, hn⟩

lemma loop_image {c r : ℝ} (hr : 0 ≤ r) {g : ℂ → ℂ} (hg : ContinuousOn g (kd c r)) :
    Loop (g ∘ diam c r) (g ∘ semi c r) where
  left := hg.comp (continuous_diam c r).continuousOn fun _ ht => diam_mem hr ht
  right := hg.comp (continuous_semi c r).continuousOn fun _ ht => semi_mem hr ht
  join := by simp only [Function.comp, semi_zero]
  close := by simp only [Function.comp, semi_one]

/-- The boundary of the half disk turns once around each of its points. -/
lemma turn_boundary {c r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ∈ hd c r) :
    turn (diam c r) w + turn (semi c r) w = 2 * π := by
  set v : ℂ := (w - c)/r with hv
  have hr0 : (r:ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hvn : ‖v‖ < 1 := by
    rw [hv, norm_div, norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]; exact hw.2
  have hvi : 0 < v.im := by rw [hv, div_ofReal_im]; simpa using div_pos hw.1 hr
  have hw' : w = c + r * v := by rw [hv]; field_simp; ring
  have h1 : Turn (diam c r) w ((diam c r 1 - w).arg - (diam c r 0 - w).arg) := by
    have him : ∀ t, (diam c r t - w).im ≠ 0 := fun t => by
      rw [sub_im, diam_im]; linarith [hw.1]
    refine ⟨fun t => (diam c r t - w).arg, ?_, fun t _ => argOf_arg fun e => him t (by rw [e]; rfl),
      rfl⟩
    intro t _
    exact ((continuousAt_arg (Or.inr (him t))).comp
      (f := fun t => diam c r t - w) ((continuous_diam c r).sub continuous_const).continuousAt
      ).continuousWithinAt
  set k : ℝ → ℂ := fun t => 1 - v * Complex.exp (-(((π*t : ℝ) : ℂ) * I)) with hk
  have hkre : ∀ t, 0 < (k t).re := by
    intro t
    have hn : ‖v * Complex.exp (-(((π*t : ℝ) : ℂ) * I))‖ < 1 := by
      rw [norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]; exact hvn
    have := (re_le_norm _).trans_lt hn
    simp only [hk, sub_re, one_re]; linarith
  have h2 : Turn (semi c r) w (π + (k 1).arg - (k 0).arg) := by
    refine ⟨fun t => π*t + (k t).arg, ?_, fun t _ => ?_, by simp only; ring⟩
    · intro t _
      refine (ContinuousAt.add (by fun_prop) ?_).continuousWithinAt
      exact (continuousAt_arg (Or.inl (hkre t))).comp (f := k) (by rw [hk]; fun_prop)
    have e : semi c r t - w = ((r:ℂ) * Complex.exp (((π*t : ℝ) : ℂ) * I)) * k t := by
      rw [semi, hk, hw']
      simp only [Complex.exp_neg]
      field_simp
      ring
    have ha : ArgOf (π*t) ((r:ℂ) * Complex.exp (((π*t : ℝ) : ℂ) * I)) := by
      refine ⟨mul_ne_zero hr0 (Complex.exp_ne_zero _), ?_⟩
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]; rfl
    rw [e]
    exact argOf_mul ha (argOf_arg fun e => (hkre t).ne' (by rw [e]; rfl))
  have k0 : k 0 = 1 - v := by simp [hk]
  have k1 : k 1 = 1 + v := by
    have : Complex.exp (-((π : ℂ) * I)) = -1 := by rw [Complex.exp_neg, exp_pi_mul_I]; norm_num
    simp only [hk, mul_one, this]; ring
  have d1 : diam c r 1 - w = (r:ℂ) * (1 - v) := by rw [diam_one, hw']; push_cast; ring
  have d0 : diam c r 0 - w = (r:ℂ) * (-(1 + v)) := by rw [diam_zero, hw']; push_cast; ring
  have a0 : (-(1 + v)).arg = (1 + v).arg - π :=
    arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using hvi)
  rw [turn_eq h1, turn_eq h2, k0, k1, d1, d0, arg_real_mul _ hr, arg_real_mul _ hr, a0]; ring

/-- The winding number of the image of the boundary of a half disk. -/
theorem wind_image {c r : ℝ} (hr : 0 < r) (F : Flattening) (hF : PairLift univ F.F F.L)
    {f : ℂ → ℂ} (hc : ContinuousOn f (kd c r)) (hi : InjOn f (kd c r))
    (hh : DifferentiableOn ℂ f (hd c r)) :
    (∀ w ∈ hd c r, wind (F.F ∘ f ∘ diam c r) (F.F ∘ f ∘ semi c r) (F.F (f w)) = 2 * π) ∧
    (∀ z, z ∉ (F.F ∘ f) '' kd c r → wind (F.F ∘ f ∘ diam c r) (F.F ∘ f ∘ semi c r) z = 0) := by
  -- the change of coordinates keeps the winding numbers
  have key : ∀ y : ℂ, (∀ t ∈ Icc (0:ℝ) 1, f (diam c r t) ≠ y) →
      (∀ t ∈ Icc (0:ℝ) 1, f (semi c r t) ≠ y) →
      wind (F.F ∘ f ∘ diam c r) (F.F ∘ f ∘ semi c r) (F.F y)
        = wind (f ∘ diam c r) (f ∘ semi c r) y := by
    intro y y1 y2
    have hl := loop_image hr.le hc
    have one : ∀ π' : ℝ → ℂ, ContinuousOn (f ∘ π') (Icc 0 1) →
        (∀ t ∈ Icc (0:ℝ) 1, f (π' t) ≠ y) →
        turn (F.F ∘ f ∘ π') (F.F y)
          = turn (f ∘ π') y + (F.L y (f (π' 1)) - F.L y (f (π' 0))) := by
      intro π' cp hp
      obtain ⟨θ, hθ, ha, he⟩ := exists_turn cp hp
      have hL : ContinuousOn (fun t => F.L y (f (π' t))) (Icc 0 1) := by
        refine hF.1.comp (f := fun t => (y, f (π' t))) (continuousOn_const.prodMk cp) fun t ht => ?_
        exact ⟨mem_univ _, mem_univ _, (hp t ht).symm⟩
      refine turn_eq ⟨fun t => θ t + F.L y (f (π' t)), hθ.add hL, fun t ht => ?_, by
        simp only; rw [← he]; ring⟩
      have hne : y ≠ f (π' t) := (hp t ht).symm
      have h1 := (hF.2 y (mem_univ _) (f (π' t)) (mem_univ _) hne).1
      have := argOf_mul h1 (ha t ht)
      simp only [Function.comp] at this ⊢
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 hne.symm), add_comm] at this
      exact this
    rw [wind, wind, one _ hl.left y1, one _ hl.right y2, semi_zero, semi_one]; ring
  constructor
  · intro w hw
    have hwk := hd_sub c r hw
    have hne : ∀ u ∈ kd c r, u ≠ w → f u ≠ f w := fun u hu h e => h (hi hu hwk e)
    have dne : ∀ t, diam c r t ≠ w := fun t e => hw.1.ne' (by rw [← e, diam_im])
    have sne : ∀ t, semi c r t ≠ w := fun t e => hw.2.ne (by rw [← e, semi_norm hr.le])
    rw [key (f w) (fun t ht => hne _ (diam_mem hr.le ht) (dne t))
      (fun t ht => hne _ (semi_mem hr.le ht) (sne t))]
    have hat : DifferentiableAt ℂ f w := (hh w hw).differentiableAt ((isOpen_hd c r).mem_nhds hw)
    have q0 : ∀ u ∈ kd c r, dslope f w u ≠ 0 := by
      intro u hu
      by_cases h : u = w
      · rw [h, dslope_same]
        exact IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn (isOpen_hd c r) hh
          (hi.mono (hd_sub c r)) hw
      · rw [dslope_of_ne _ h, slope_def_field]
        exact div_ne_zero (sub_ne_zero.2 (hne u hu h)) (sub_ne_zero.2 h)
    have qc : ContinuousOn (dslope f w) (kd c r) := by
      intro u hu
      by_cases h : u = w
      · rw [h]; exact (continuousAt_dslope_same.2 hat).continuousWithinAt
      · exact (continuousWithinAt_dslope_of_ne h).2 (hc u hu)
    obtain ⟨θ, hθ, ha⟩ := exists_arg (convex_kd c r) ⟨w, hwk⟩ qc q0
    have one : ∀ π' : ℝ → ℂ, ContinuousOn π' (Icc 0 1) → (∀ t ∈ Icc (0:ℝ) 1, π' t ∈ kd c r) →
        (∀ t, π' t ≠ w) → turn (f ∘ π') (f w) = turn π' w + (θ (π' 1) - θ (π' 0)) := by
      intro π' cp hm hn
      obtain ⟨φ, hφ, hb, he⟩ := exists_turn (z := w) cp fun t _ => hn t
      refine turn_eq ⟨fun t => θ (π' t) + φ t, (hθ.comp cp hm).add hφ, fun t ht => ?_, by
        simp only; rw [← he]; ring⟩
      have := argOf_mul (ha _ (hm t ht)) (hb t ht)
      rwa [mul_comm, ← smul_eq_mul, sub_smul_dslope] at this
    rw [wind, one _ (continuous_diam c r).continuousOn (fun t ht => diam_mem hr.le ht) dne,
      one _ (continuous_semi c r).continuousOn (fun t ht => semi_mem hr.le ht) sne,
      semi_zero, semi_one, ← turn_boundary hr hw]
    ring
  · intro z hz
    set y := F.F.symm z with hy
    have hzy : F.F y = z := F.F.apply_symm_apply z
    have hne : ∀ u ∈ kd c r, f u ≠ y := fun u hu e =>
      hz ⟨u, hu, by rw [Function.comp, e, hzy]⟩
    rw [← hzy, key y (fun t ht => hne _ (diam_mem hr.le ht)) (fun t ht => hne _ (semi_mem hr.le ht))]
    obtain ⟨θ, hθ, ha⟩ := exists_arg (convex_kd c r)
      ⟨diam c r 0, diam_mem hr.le (by simp)⟩ (f := fun u => f u - y)
      (hc.sub continuousOn_const) fun u hu => sub_ne_zero.2 (hne u hu)
    have one : ∀ π' : ℝ → ℂ, ContinuousOn π' (Icc 0 1) → (∀ t ∈ Icc (0:ℝ) 1, π' t ∈ kd c r) →
        turn (f ∘ π') y = θ (π' 1) - θ (π' 0) := by
      intro π' cp hm
      exact turn_eq ⟨fun t => θ (π' t), hθ.comp cp hm, fun t ht => ha _ (hm t ht), rfl⟩
    rw [wind, one _ (continuous_diam c r).continuousOn (fun t ht => diam_mem hr.le ht),
      one _ (continuous_semi c r).continuousOn (fun t ht => semi_mem hr.le ht), semi_zero, semi_one]
    ring

end IGBlueprint.PrintedHeightJump.Wind
