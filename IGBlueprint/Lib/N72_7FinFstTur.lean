import IGBlueprint.Lib.N72_7FinFstFld
import IGBlueprint.Lib.N72_7FinFnrFld

/-!
# Node 72.7, `StartStep`: the turn of the chart, and the start at any angle

`start_turn`, `start_flat`, `start_here`: the clauses `turn`, `flat`, `here` of `Start`. `root_rot`: the field near a start `w` is the field near the start `0` of the turned pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Fst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N72_5Fin IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N72_0Fin.Loj (op op_im nrm)
open IGBlueprint.Lib.N72_7Fin.Fnr (rootField)
open QuantumZipper (H)

variable {x R : ℝ} {b : ℂ → ℝ} {p : ConeProfile}

theorem mem_H {y : ℂ} : y ∈ H ↔ 0 < y.im := Iff.rfl

theorem zt_im : ContinuousOn (zt 0) {y | 0 < y.im} := fun _ hy => (zt_diff hy).continuousAt.continuousWithinAt

/-- The derivative of the coordinate. -/
theorem zt_deriv {y : ℂ} (hy : 0 < y.im) : deriv (zt 0) y = (y ^ 2)⁻¹ / deriv sE (zt 0 y) := by
  have h0 : y ≠ 0 := fun e => by rw [e] at hy; simp at hy
  have hb : zt 0 y ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (zt_up hy).2
  have h1 : HasDerivAt (fun y => sE (zt 0 y)) (deriv sE (zt 0 y) * deriv (zt 0) y) y := (sym_sE.hasDerivAt hb).comp y (zt_diff hy).hasDerivAt
  have h2 : HasDerivAt (fun y : ℂ => -y⁻¹) ((y ^ 2)⁻¹) y := by
    have h3 := (hasDerivAt_inv h0).neg
    rw [neg_neg] at h3
    exact h3
  have h3 : (fun y => sE (zt 0 y)) =ᶠ[𝓝 y] fun y => -y⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hy] with z hz
    have := (zt_sE (x := 0) hz).1
    rwa [Complex.ofReal_zero, add_zero] at this
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  rw [eq_div_iff (sym_sE.deriv_ne hb), mul_comm]; exact h4

theorem argOf_cis {c a : ℝ} (hc : 0 < c) : ArgOf a ((c : ℂ) * cis a) := by
  have h : ‖cis a‖ = 1 := N72_0Fin.Loj.nc a
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (norm_pos_iff.1 (by rw [h]; exact one_pos)), ?_⟩
  rw [norm_mul, h, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le]

theorem argOf_all (hR : 0 < R) {y u v : ℂ} (hy : y ≠ 0) {a c : ℝ} (hu : ArgOf a u) (hv : ArgOf c v) : ArgOf (a - c - 2 * y.arg) (u * (R * ((y ^ 2)⁻¹ / v))) := by
  have p1 := norm_pos_iff.2 hu.1
  have p2 := norm_pos_iff.2 hv.1
  have p3 := norm_pos_iff.2 hy
  have h1 : y = ‖y‖ * cis y.arg := (Complex.norm_mul_exp_arg_mul_I y).symm
  have e : u * (R * ((y ^ 2)⁻¹ / v)) = ((‖u‖ * R / (‖y‖ ^ 2 * ‖v‖) : ℝ) : ℂ) * cis (a - c - 2 * y.arg) := by
    have h2 : cis (a - c - 2 * y.arg) = cis a / (cis c * cis y.arg ^ 2) := by
      unfold cis
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]
      congr 1; push_cast; ring
    have h3 : ∀ t : ℝ, cis t ≠ 0 := fun t => Complex.exp_ne_zero _
    have h4 := h3 c
    have h5 := h3 y.arg
    have q2 : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p2.ne'
    have q3 : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p3.ne'
    calc u * (R * ((y ^ 2)⁻¹ / v)) = (‖u‖ * cis a) * (R * (((‖y‖ * cis y.arg) ^ 2)⁻¹ / (‖v‖ * cis c))) := by rw [← h1, ← hu.2, ← hv.2]
      _ = _ := by rw [h2]; push_cast; field_simp
  rw [e]
  exact argOf_cis (by positivity)

/-- The coordinate at a real point beyond `5/2`. -/
theorem zt_far {y : ℝ} (hy : y ∈ Ioo (-(2 / 5) : ℝ) 0) : ∃ t : ℝ, |t| ≤ 1 / 2 ∧ zt 0 ((-y⁻¹ : ℝ) : ℂ) = t := by
  obtain ⟨t, h1, -, h2⟩ := real_ee (abs_le.2 ⟨hy.1.le, by linarith [hy.2]⟩)
  refine ⟨t, h1, ?_⟩
  rw [← h2]
  unfold zt
  have h0 : ((-y⁻¹ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_zero, add_zero]; exact Complex.ofReal_ne_zero.2 (neg_ne_zero.2 (inv_ne_zero hy.2.ne))
  rw [N59_2Fin.exchange_of_ne h0]
  congr 2
  push_cast
  rw [add_zero, inv_neg, neg_neg, inv_inv]

section
variable (hR : 0 < R) (hR1 : 8 * R < 1)
include hR hR1

/-- **The clause `turn`.** -/
theorem start_turn (lb : Lift (ball 0 1) sE b) : Lift H (localCoord (mm x R ∘ exchange)) (eT x R b) := by
  have hz : ∀ y ∈ H, zt 0 y ∈ ball (0 : ℂ) 1 := fun y hy => mem_ball_zero_iff.2 (zt_up hy).2
  constructor
  · refine ((aT_cont x).comp (continuousOn_const.mul zt_im) fun y hy => (zt_ball hR hR1 hy).2.1).sub (lb.1.comp zt_im hz) |>.sub (continuousOn_const.mul ?_)
    exact fun y hy => (Complex.continuousAt_arg (Or.inr (ne_of_gt hy))).continuousWithinAt
  · intro y hy
    have h0 : y ≠ 0 := fun e => by rw [e, mem_H] at hy; simp at hy
    have e1 : localCoord (mm x R ∘ exchange) = fun y => tT x (R * zt 0 y) := funext (mm_zt x R)
    have h1 : HasDerivAt (fun y => tT x (R * zt 0 y)) (deriv (tT x) (R * zt 0 y) * (R * deriv (zt 0) y)) y :=
      HasDerivAt.comp (h₂ := tT x) (h := fun y => R * zt 0 y) y ((tT_diff x).differentiableAt (isOpen_ball.mem_nhds (zt_ball hR hR1 hy).2.1)).hasDerivAt
        ((zt_diff hy).hasDerivAt.const_mul _)
    rw [e1, h1.deriv, zt_deriv hy]
    have h2 := (aT_lift x).2 _ (zt_ball hR hR1 hy).2.1
    have h3 := lb.2 _ (hz y hy)
    have h4 := sym_sE.deriv_ne (hz y hy)
    exact argOf_all hR h0 h2 h3

/-- **The clause `flat`.** -/
theorem start_flat (lb : Lift (ball 0 1) sE b) (lb0 : ∀ t : ℝ, |t| < 1 → b t = 0) {y : ℝ} (hy : y ∈ Ioo (-(2 / 5) : ℝ) 0) :
    Tendsto (eT x R b) (𝓝[H] ((-y⁻¹ : ℝ) : ℂ)) (𝓝 0) := by
  obtain ⟨t, h1, h2⟩ := zt_far hy
  have hp : 0 < -y⁻¹ := neg_pos.2 (inv_neg''.2 hy.2)
  have c1 : Tendsto (zt 0) (𝓝[H] ((-y⁻¹ : ℝ) : ℂ)) (𝓝 (t : ℂ)) := by
    rw [← h2]
    exact ((zt_cont (x := 0)) _ (by simp)).mono_left (nhdsWithin_mono _ fun z (hz : 0 < z.im) => hz.le)
  have ht : |t| < 1 := h1.trans_lt (by norm_num)
  have hRt : |R * t| < 1 := by rw [abs_mul, abs_of_pos hR]; nlinarith [abs_nonneg t]
  have mb : ∀ {s : ℝ}, |s| < 1 → (s : ℂ) ∈ ball (0 : ℂ) 1 := fun h => by rwa [mem_ball_zero_iff, Complex.norm_real]
  have c2 : Tendsto (fun z => aT x (R * zt 0 z)) (𝓝[H] ((-y⁻¹ : ℝ) : ℂ)) (𝓝 0) := by
    have h3 := ((aT_cont x).continuousAt (isOpen_ball.mem_nhds (mb hRt))).tendsto
    rw [aT_real hRt] at h3
    refine h3.comp ?_
    rw [Complex.ofReal_mul]
    exact c1.const_mul _
  have c3 : Tendsto (fun z => b (zt 0 z)) (𝓝[H] ((-y⁻¹ : ℝ) : ℂ)) (𝓝 0) := by
    have h3 := (lb.1.continuousAt (isOpen_ball.mem_nhds (mb ht))).tendsto
    rw [lb0 t ht] at h3
    exact h3.comp c1
  have c4 : Tendsto (fun z : ℂ => z.arg) (𝓝[H] ((-y⁻¹ : ℝ) : ℂ)) (𝓝 0) := by
    have h3 := (Complex.continuousAt_arg (x := ((-y⁻¹ : ℝ) : ℂ)) (Or.inl (by simpa using hp))).tendsto
    rw [Complex.arg_ofReal_of_nonneg hp.le] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have := (c2.sub c3).sub (c4.const_mul 2)
  rw [mul_zero, sub_zero, sub_zero] at this
  exact this

omit hR hR1 in
/-- **The clause `here`.** -/
theorem start_here {O : Region} (hO : ∀ y ∈ closure half, y ∈ O ↔ ‖mE (fr 0 y)‖ < (2 * rn 0 + 1) / 3) {y : ℝ} (hy : y ∈ Ioo (-(2 / 5) : ℝ) 0) : realPt (-y⁻¹) ∈ O := by
  obtain ⟨t, h1, h2⟩ := zt_far hy
  refine (hO _ (N9_8.realPt_mem_closure_half _)).2 ?_
  have h3 : mE (fr 0 (realPt (-y⁻¹))) = zt 0 ((-y⁻¹ : ℝ) : ℂ) := by
    show mE (exchange (translate ((0 : ℝ) : ℂ) (pt _))) = mE (exchange (pt (_ + ((0 : ℝ) : ℂ))))
    rw [N59_2Fin.translate_pt]
  rw [h3, h2, Complex.norm_real]
  have h4 := (rn_mem 0).1
  have h5 : rn 0 = 1 / 2 := by unfold rn; norm_num
  rw [h5]
  exact h1.trans_lt (by norm_num)

/-- **The start at any angle.** -/
theorem root_rot (hK : 0 < p.K) (lb : Lift (ball 0 1) sE b) (w : ℝ) (u : DiskField) :
    rootField p w u (localCoord (mm x R ∘ exchange)) (eT x R b) = rootField p 0 (nrm p.K p.c (u, w)) (localCoord (mm x R ∘ exchange)) (eT x R b) := by
  have hz := z0 U0 x R
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hH : ∀ y : ℂ, 0 < y.im → y ∈ points hWin := fun y hy => by rw [ptsH]; exact hy
  have hH' : ∀ y ∈ points hWin, 0 < y.im := fun y hy => by rw [ptsH] at hy; exact hy
  have e1 : localCoord (mm x R ∘ exchange) = fun y => tT x (R * zt 0 y) := funext (mm_zt x R)
  have e2 : ∀ y ∈ points hWin, Complex.exp (2 * π * Complex.I * tT x (R * zt 0 y)) = (op U0 x R).f (R * zt 0 y) := fun y hy =>
    tT_exp rfl (mem_ball_zero_iff.1 (zt_ball hR hR1 (hH' y hy)).2.1)
  set f : ℂ → ℂ := fun y => Complex.exp (2 * π * Complex.I * tT x (R * zt 0 y)) with hf
  have d : DifferentiableOn ℂ f (points hWin) := by
    refine DifferentiableOn.congr ((fbij hz).1.comp (fun y hy => ((zt_diff (hH' y hy)).const_mul (R : ℂ)).differentiableWithinAt) fun y hy => hH _ (zt_ball hR hR1 (hH' y hy)).1) e2
  have i : InjOn f (points hWin) := fun y hy y' hy' he => by
    have he := (e2 y hy).symm.trans (he.trans (e2 y' hy'))
    exact zt_inj (hH' y hy) (hH' y' hy') (mul_left_cancel₀ hRc ((fbij hz).2.injOn (hH _ (zt_ball hR hR1 (hH' y hy)).1) (hH _ (zt_ball hR hR1 (hH' y' hy')).1) he))
  have m : MapsTo f (points hWin) (points dWin) := fun y hy => by
    rw [show f y = _ from e2 y hy]; exact (fbij hz).2.mapsTo (hH _ (zt_ball hR hR1 (hH' y hy)).1)
  have cF : ContinuousOn (fun y => tT x (R * zt 0 y)) (points hWin) :=
    (tT_diff x).continuousOn.comp (continuousOn_const.mul (zt_im.mono hH')) fun y hy => (zt_ball hR hR1 (hH' y hy)).2.1
  have ce : ContinuousOn (eT x R b) (points hWin) := (start_turn hR hR1 lb).1.mono hH'
  have cb : ∀ v : ℝ, ContinuousOn (fun y => π / 2 * chi (dual p.K) - (chi (dual p.K) + p.circular.strength p.K) * (v + 2 * π * (tT x (R * zt 0 y)).re) -
      p.b * (2 * π * (tT x (R * zt 0 y)).im) - chi (dual p.K) * eT x R b y) (points hWin) := fun v =>
    ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cF))))).sub
      (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cF)))).sub (continuousOn_const.mul ce)
  have t := N36_2Fin.Rad.bij_turn w
  have hneg : -nrm p.K p.c (u, w) = pullAdd dWin (fun z => cis w * z) (fun _ => -(w * ((1 + p.c / 2) / √p.K))) (-u) := by
    unfold nrm N36_2Fin.Rad.rot
    exact IGBlueprint.Lib.N72_7Fin.Fnr.pa_minus t.1 t.2.injOn t.2.mapsTo continuousOn_const u
  have hS : chi (dual p.K) + p.circular.strength p.K = (1 + p.c / 2) / √p.K := by
    unfold CircleWord.strength
    rw [N72_2Fin.Fo.circ_total, chi_dual' hK]
    have := Real.sqrt_pos.2 hK
    field_simp; ring
  unfold rootField
  rw [e1, hneg]
  refine Eq.symm ((N4_6FieldCompose.pullAdd_comp t.1 t.2.injOn t.2.mapsTo continuousOn_const ?_ ?_ ?_ ?_ (-u)).trans (N14_1.pullAdd_congrOn (fun y _ => ?_) (fun y _ => ?_) _))
  · exact d.congr fun y _ => by simp [hf, cis]
  · exact i.congr fun y _ => by simp [hf, cis]
  · exact m.congr fun y _ => by simp [hf, cis]
  · exact cb 0
  · simp [cis]
  · dsimp only
    rw [hS]; ring

end

end IGBlueprint.Lib.N72_7Fin.Fst
