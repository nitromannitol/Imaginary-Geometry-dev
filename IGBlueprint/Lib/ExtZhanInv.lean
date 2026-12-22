import IGBlueprint.Lib.ExtZhanLocal
import IGBlueprint.Lib.ExtZhanUniq
import IGBlueprint.Lib.ExtZhanScale

/-! # Inversion invariance of `f(x) = E exp (-Λ(x))` for the unweighted flow -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {ι : Type} [Fintype ι] {κ : ℝ}

theorem hasFDerivAt_inv_pi {y : ι → ℝ} (hy : ∀ i, 0 < y i) :
    HasFDerivAt (fun z : ι → ℝ => z⁻¹) (dpw (-1) y) y := by
  refine (hasFDerivAt_pw (-1) hy).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  funext i; simp [pw]

theorem vf_inv {F : (ι → ℝ) → ℝ} {y : ι → ℝ} (hy : ∀ i, 0 < y i) (hF : DifferentiableAt ℝ F y⁻¹) (k : ℤ) :
    vf k (fun z => F z⁻¹) y = -1 * vf (2 - k) F y⁻¹ := by
  have h1 := hF.hasFDerivAt.comp y (hasFDerivAt_inv_pi hy)
  have h2 : fderiv ℝ (fun z : ι → ℝ => F z⁻¹) y = _ := h1.fderiv
  rw [vf, h2, vf, ContinuousLinearMap.comp_apply]
  have h3 : dpw (-1) y (pw k y) = (-1 : ℝ) • pw (2 - k) y⁻¹ := by
    funext i
    have := (hy i).ne'
    simp only [dpw, pw, ContinuousLinearMap.coe_pi', smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.smul_apply, Pi.inv_apply, inv_zpow']
    rw [mul_assoc, ← zpow_add₀ this]
    push_cast
    congr 2; ring
  rw [h3, map_smul, smul_eq_mul]

omit [Fintype ι] in
theorem Cfg.inv {a b : ι} {x : ι → ℝ} (hx : x ∈ Cfg a b) : x⁻¹ ∈ Cfg b a := by
  have hp := Cfg.pos hx
  refine ⟨inv_pos.2 (hp b), (inv_lt_inv₀ (hp b) (hp a)).2 hx.2.1, fun i h1 h2 =>
    ⟨(inv_lt_inv₀ (hp b) (hp i)).2 (hx.2.2 i h2 h1).2, (inv_lt_inv₀ (hp i) (hp a)).2 (hx.2.2 i h2 h1).1⟩⟩

theorem lamR_inv (m : ι → ι → ℝ) (y : ι → ℝ) : lamS m y⁻¹ = lamR m y := by
  simp [lamS, lamR]

theorem smooth_inv {a b : ι} {F : (ι → ℝ) → ℝ} {n : WithTop ℕ∞} (hF : ContDiffOn ℝ n F (Cfg b a)) :
    ContDiffOn ℝ n (fun z => F z⁻¹) (Cfg a b) := by
  refine hF.comp (f := fun z : ι → ℝ => z⁻¹) (fun y hy => ?_) fun y hy => Cfg.inv hy
  refine ((contDiffAt_pw (-1) (Cfg.pos hy)).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)).contDiffWithinAt
  funext i; simp [pw]

/-- The generator of the reflected function. -/
theorem gen_inv {a b : ι} {F : (ι → ℝ) → ℝ} (m : ι → ι → ℝ) (hF : ContDiffOn ℝ (2 : ℕ) F (Cfg b a))
    {y : ι → ℝ} (hy : y ∈ Cfg a b) :
    gen κ (fun z => F z⁻¹) y = lamR m y * F y⁻¹ + Lop κ m F y⁻¹ := by
  have hU := isOpen_Cfg a b
  have hU' := isOpen_Cfg b a
  have hd : ∀ z ∈ Cfg b a, DifferentiableAt ℝ F z := fun z hz =>
    (hF.contDiffAt (hU'.mem_nhds hz)).differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (vf 2 F) y⁻¹ :=
    ((vf_smooth hU' (fun z hz => Cfg.pos hz) (n := 1) hF 2).contDiffAt
      (hU'.mem_nhds (Cfg.inv hy))).differentiableAt (by norm_num)
  have h1 : ∀ z ∈ Cfg a b, vf 0 (fun z => F z⁻¹) z = -1 * vf 2 F z⁻¹ := fun z hz => by
    rw [vf_inv (Cfg.pos hz) (hd _ (Cfg.inv hz)) 0]; norm_num
  have h2 : vf 0 (vf 0 fun z => F z⁻¹) y = vf 2 (vf 2 F) y⁻¹ := by
    rw [vf_congr hU h1 0 y hy]
    have h3 := vf_inv (F := fun z => -1 * vf 2 F z) (Cfg.pos hy) (hd2.const_mul _) 0
    rw [h3]
    have h4 := vf_comb (y := y⁻¹) hd2 hd2 (-1) 0 (2 - 0)
    simp only [zero_mul, add_zero] at h4
    rw [h4]; norm_num
  have h5 : vf (-1) (fun z => F z⁻¹) y = -1 * vf 3 F y⁻¹ := by
    rw [vf_inv (Cfg.pos hy) (hd _ (Cfg.inv hy)) (-1)]; norm_num
  rw [gen_eq_vf (((smooth_inv hF).contDiffAt (hU.mem_nhds hy)).of_le (by norm_num)), h2, h5, Lop, lamR_inv]
  ring

theorem gen_sub {U : Set (ι → ℝ)} (hU : IsOpen U) (hp : ∀ y ∈ U, ∀ i, 0 < y i) {F G : (ι → ℝ) → ℝ}
    (hF : ContDiffOn ℝ (2 : ℕ) F U) (hG : ContDiffOn ℝ (2 : ℕ) G U) {y : ι → ℝ} (hy : y ∈ U) :
    gen κ (fun z => 1 * F z + (-1) * G z) y = gen κ F y - gen κ G y := by
  have d : ∀ {n : ℕ} {F : (ι → ℝ) → ℝ}, 1 ≤ n → ContDiffOn ℝ n F U → ∀ z ∈ U, DifferentiableAt ℝ F z :=
    fun hn hF z hz => (hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by
      exact_mod_cast (show _ ≠ 0 by omega))
  have h1 : ∀ k, ∀ z ∈ U, vf k (fun z => 1 * F z + (-1) * G z) z = 1 * vf k F z + (-1) * vf k G z :=
    fun k z hz => vf_comb (d (by norm_num) hF z hz) (d (by norm_num) hG z hz) _ _ k
  have c2 : ∀ {F : (ι → ℝ) → ℝ}, ContDiffOn ℝ (2 : ℕ) F U → ContDiffAt ℝ 2 F y := fun hF =>
    (hF.contDiffAt (hU.mem_nhds hy)).of_le (by norm_num)
  have hs : ContDiffOn ℝ (2 : ℕ) (fun z => 1 * F z + (-1) * G z) U :=
    (contDiffOn_const.mul hF).add (contDiffOn_const.mul hG)
  rw [gen_eq_vf (c2 hs), gen_eq_vf (c2 hF), gen_eq_vf (c2 hG), vf_congr hU (h1 0) 0 y hy, h1 (-1) y hy,
    vf_comb (d (by norm_num) (vf_smooth hU hp (n := 1) hF 0) y hy)
      (d (by norm_num) (vf_smooth hU hp (n := 1) hG 0) y hy)]
  ring

theorem rb_eq_bf {β : ℝ} {J : ℕ} {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    rb β J u v = bf (-J) (J - β) β u v := by
  have hv := hu.trans huv
  have hd : 0 < v - u := sub_pos.2 huv
  rw [rb, bf, ← Real.exp_log (pow_pos (div_pos hv hu) J), Real.rpow_def_of_pos (by positivity),
    ← Real.exp_add, Real.log_pow, Real.log_div hv.ne' hu.ne', Real.log_div hd.ne' hv.ne']
  congr 1; ring

theorem rb_inv {β : ℝ} {J : ℕ} {u v : ℝ} (hu : 0 < u) (huv : u < v) : rb β J v⁻¹ u⁻¹ = rb β J u v := by
  have hv := hu.trans huv
  rw [rb, rb]; congr 2 <;> field_simp

/-- **Inversion invariance of the unweighted flow.** -/
theorem FF_inv (hκ : 0 < κ) (hκ4 : κ < 4) : ∃ M : ℝ, 0 ≤ M ∧ ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}, TFrame κ P 𝓕 B → ∀ (a b : ι)
    (m : ι → ι → ℝ), (∀ i j, 0 ≤ m i j) → M ≤ m a b → M ≤ m b a →
    ∀ x ∈ Cfg a b, FF κ P B m x⁻¹ = FF κ P B m x := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, le_rfl, fun _ a => (hι.false a).elim⟩
  obtain ⟨M1, hM1, J, β, hβ1, hβ2, hβ8, H1⟩ := FF_props (ι := ι) hκ hκ4 5
  have hβ0 : 0 < β := by linarith
  have n1 : Ng κ (-J + (J + 2 - β)) β < 0 := by
    unfold Ng
    have h1 : κ * (β - 1) * (β - (2 + 8 / κ)) < 0 := mul_neg_of_pos_of_neg (mul_pos hκ (by linarith))
      (by have : 0 < 8 / κ := by positivity
          linarith)
    have h2 : κ * (8 / κ) = 8 := by field_simp
    nlinarith
  have n2 : Ng κ (-J + (J - β)) β < 0 := by
    unfold Ng
    have h1 : κ * β * (β - (8 / κ - 1)) < 0 := mul_neg_of_pos_of_neg (mul_pos hκ hβ0) (by linarith)
    have h2 : κ * (8 / κ) = 8 := by field_simp
    nlinarith
  obtain ⟨M2, hM2, H2⟩ := eq_zero_of_bound (ι := ι) hκ n1
  obtain ⟨M3, hM3, H3⟩ := eq_zero_of_bound (ι := ι) hκ n2
  refine ⟨max M1 (max M2 M3), le_max_of_le_left hM1, fun {Ω mΩ P 𝓕 B} tf a b m hm hab hba => ?_⟩
  simp only [max_le_iff] at hab hba
  obtain ⟨C, hC, HC⟩ := H1 a b m hm hab.1
  obtain ⟨C', hC', HC'⟩ := H1 b a m hm hba.1
  obtain ⟨sm, bd, -⟩ := HC tf
  obtain ⟨sm', bd', der'⟩ := HC' tf
  set f := FF κ P B m with hf
  -- the reflected operator annihilates `f`
  have hpos : ∀ y ∈ Cfg b a, ∀ i, 0 < y i := fun y hy => Cfg.pos hy
  have g' : ∀ y ∈ Cfg b a, gen κ f y = lamR m y * f y := fun y hy =>
    gen_FF hκ hκ4 tf hm (sm'.of_le (by norm_num)) hy
  have e' : ∀ y ∈ Cfg b a, vf 1 f y = 0 := fun y hy => by
    have h1 := euler_FF hκ hκ4 tf m (sm'.of_le (by norm_num)) hy
    have : pw 1 y = y := by funext i; simp [pw]
    rw [vf, this]; exact h1
  have hL : ∀ y ∈ Cfg b a, Lop κ m f y = 0 := by
    refine H2 tf.toFrame hm hba.2.1 (F := Lop κ m f)
      ((Lop_smooth (isOpen_Cfg b a) hpos (n := 3) sm').of_le (by norm_num))
      (gen_Lop (isOpen_Cfg b a) hpos sm' g' e')
      (C := (10 * κ + 20) * C' + 4 * wt m) (by have := wt_nonneg m; positivity) fun y hy => ?_
    have h1 := Lop_bound hκ hy (sm'.of_le (by norm_num)) (g' y hy) e'
      (abs_le.2 ⟨by linarith [(bd' y hy).1], (bd' y hy).2.1⟩)
      (der' y hy 1 le_rfl (by norm_num)) (der' y hy 2 (by norm_num) (by norm_num))
    refine h1.trans ?_
    have hu := hy.1
    have huv := hy.2.1
    have hv := hu.trans huv
    have hd : 0 < y a - y b := sub_pos.2 huv
    have e1 : bf (-J) (J + 2 - β) β (y b) (y a) = rb β J (y b) (y a) * y a ^ 2 := by
      rw [rb_eq_bf hu huv, bf, bf, ← Real.exp_log (pow_pos hv 2), ← Real.exp_add, Real.log_pow]
      congr 1; push_cast; ring
    have e2 : (y a - y b) ^ 2 ≤ rb β J (y b) (y a) * y a ^ 2 := by
      have r1 : 1 ≤ (y a / y b) ^ J := one_le_pow₀ ((one_le_div hu).2 huv.le)
      have r0 : 0 < (y a - y b) / y a := by positivity
      have r2 : ((y a - y b) / y a) ^ 2 ≤ ((y a - y b) / y a) ^ β := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge r0 ((div_le_one hv).2 (by linarith)) hβ2.le
      have r3 : ((y a - y b) / y a) ^ 2 ≤ rb β J (y b) (y a) := by
        rw [rb]; nlinarith [Real.rpow_pos_of_pos r0 β]
      calc (y a - y b) ^ 2 = ((y a - y b) / y a) ^ 2 * y a ^ 2 := by field_simp
        _ ≤ _ := by gcongr
    rw [e1]
    have := wt_nonneg m
    nlinarith [mul_le_mul_of_nonneg_left e2 this]
  -- comparison of `f` with its reflection
  have hpos2 : ∀ y ∈ Cfg a b, ∀ i, 0 < y i := fun y hy => Cfg.pos hy
  have smi := smooth_inv sm'
  have hG := H3 tf.toFrame hm hab.2.2 (F := fun z => 1 * f z⁻¹ + (-1) * f z)
    ((contDiffOn_const.mul (smi.of_le (by norm_num))).add (contDiffOn_const.mul (sm.of_le (by norm_num))))
    (fun y hy => ?_) (C := C + C') (by positivity) (fun y hy => ?_)
  · intro x hx
    have := hG x hx
    linarith
  · rw [gen_sub (F := fun z => f z⁻¹) (G := f) (isOpen_Cfg a b) hpos2 (smi.of_le (by norm_num))
      (sm.of_le (by norm_num)) hy, gen_inv m (sm'.of_le (by norm_num)) hy, hL _ (Cfg.inv hy),
      gen_FF hκ hκ4 tf hm (sm.of_le (by norm_num)) hy]
    ring
  · have h1 := bd y hy
    have h2 := bd' y⁻¹ (Cfg.inv hy)
    have e : rb β J (y⁻¹ b) (y⁻¹ a) = rb β J (y a) (y b) := rb_inv hy.1 hy.2.1
    rw [e] at h2
    rw [← rb_eq_bf hy.1 hy.2.1, abs_le]
    have hr := rb_nonneg (β := β) (J := J) hy.1 hy.2.1
    have p1 := mul_nonneg hC hr
    have p2 := mul_nonneg hC' hr
    constructor <;> nlinarith [h1.2.1, h1.2.2, h2.2.1, h2.2.2]

end IGBlueprint.Lib.ExtZhan
