import IGBlueprint.Lib.N24_3FinKernel

/-! # Node 24.3: families of transitions solve the radial Loewner equation -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib

theorem exists_primitive {φ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b)) :
    ∃ G : ℝ → ℂ, Continuous G ∧ ∀ x ∈ Icc a b, HasDerivAt G (φ x) x := by
  have hc : Continuous (IccExtend hab ((Icc a b).domRestrict φ)) := hφ.domRestrict.Icc_extend'
  have h1 : ∀ x, HasDerivAt (fun x => ∫ t in a..x, IccExtend hab ((Icc a b).domRestrict φ) t)
      (IccExtend hab ((Icc a b).domRestrict φ) x) x := fun x => (hc.integral_hasStrictDerivAt a x).hasDerivAt
  refine ⟨_,continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt,fun x hx => ?_⟩
  have h2 := h1 x
  rwa [IccExtend_of_mem _ _ hx] at h2

theorem ode_of_left {f φ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hφ : ContinuousOn φ (Icc a b))
    (h : ∀ x ∈ Ioc a b, HasDerivWithinAt f (φ x) (Icc a x) x) : ∀ x ∈ Icc a b, HasDerivWithinAt f (φ x) (Icc a b) x := by
  obtain ⟨G,hGc,hG⟩ := exists_primitive hab hφ
  have key := eq_of_has_deriv_right_eq (a := -b) (b := -a) (f := fun r => f (-r)) (g := fun r => G (-r) + (f b - G b))
    (f' := fun r => -φ (-r)) (fun r hr => by
      have hx : -r ∈ Ioc a b := ⟨by linarith [hr.2],by linarith [hr.1]⟩
      have h1 : HasDerivWithinAt f (φ (-r)) (Iic (-r)) (-r) := (h _ hx).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hx.1)
      have h2 : HasDerivWithinAt (fun r => f (-r)) ((-1 : ℝ) • φ (-r)) (Ici r) r :=
        HasDerivWithinAt.scomp (h := fun r : ℝ => -r) (s := Ici r) (t' := Iic (-r)) r h1
        (hasDerivAt_neg r).hasDerivWithinAt (fun t ht => neg_le_neg (mem_Ici.1 ht))
      simpa using h2)
    (fun r hr => by
      have hx : -r ∈ Icc a b := ⟨by linarith [hr.2],by linarith [hr.1]⟩
      have h2 := HasDerivAt.scomp (h := fun r : ℝ => -r) r (hG _ hx) (hasDerivAt_neg r)
      simpa using (h2.add_const (f b - G b)).hasDerivWithinAt)
    (hf.comp continuous_neg.continuousOn fun r hr => ⟨by linarith [hr.2],by linarith [hr.1]⟩)
    ((hGc.comp continuous_neg).add continuous_const).continuousOn (by simp)
  have h3 : ∀ x ∈ Icc a b, f x = G x + (f b - G b) := fun x hx => by
    simpa using key (-x) ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩
  intro x hx
  exact ((hG x hx).add_const _).hasDerivWithinAt.congr h3 (h3 x hx)

structure Fam (A : ℝ) (P : ℝ → ℝ → ℂ → ℂ) (W : ℝ → ℝ) : Prop where
  step : ∀ u v, 0 ≤ u → u ≤ v → v ≤ A → DiskStep (P u v) (v-u)
  self : ∀ v, 0 ≤ v → v ≤ A → ∀ y : ℂ, ‖y‖ ≤ 1 → P v v y = y
  comp : ∀ u v w, 0 ≤ u → u ≤ v → v ≤ w → w ≤ A → ∀ y : ℂ, ‖y‖ ≤ 1 → P u w y = P u v (P v w y)
  cts : ∀ w, 0 ≤ w → w ≤ A → ∀ y : ℂ, ‖y‖ ≤ 1 → ContinuousOn (fun u => P u w y) (Icc 0 w)
  drv : ContinuousOn W (Icc 0 A)
  loc : ∀ v, 0 < v → v ≤ A → ∀ ε > 0, ∃ δ > 0, ∀ u, 0 ≤ u → u ≤ v → v-u < δ → ∀ x : ℂ, ‖x‖ = 1 →
    ‖P u v x‖ < 1 → ‖x-cis (W v)‖ < ε

theorem conj_cis (x : ℝ) : conj (cis x) = cis (-x) := by
  unfold cis
  rw [← Complex.exp_conj]; congr 1
  simp

theorem norm_cis' (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem cis_mul_neg (x : ℝ) : cis x * cis (-x) = 1 := by
  rw [← conj_cis,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_cis']; simp

namespace Fam
variable {A : ℝ} {P : ℝ → ℝ → ℂ → ℂ} {W : ℝ → ℝ} (F : Fam A P W)
include F

theorem left_deriv {w : ℝ} (hwA : w ≤ A) {y₀ : ℂ} (hy₀ : ‖y₀‖ ≤ 1) {v : ℝ} (hv : 0 < v) (hvw : v ≤ w)
    (hne : P v w y₀ ≠ cis (W v)) :
    HasDerivWithinAt (fun u => P u w y₀) (P v w y₀ * radQ (P v w y₀ * cis (-W v))) (Icc 0 v) v := by
  set x₀ := cis (W v)
  have hx₀ : ‖x₀‖ = 1 := norm_cis' _
  set z := P v w y₀
  have hz : ‖z‖ ≤ 1 := (F.step v w hv.le hvw hwA).le hy₀
  set r₀ := ‖z-x₀‖
  have hr₀ : 0 < r₀ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set R := kr x₀ z
  have hR : radQ (z * cis (-W v)) = R := by rw [← conj_cis]; exact (kr_eq hx₀).symm
  rw [hR,hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  set M := ‖R‖+1
  have hM : 0 < M := by positivity
  obtain ⟨ε,hε,hε1,hε2,hε3⟩ : ∃ ε > 0, 4*ε ≤ r₀ ∧ 16*ε/r₀^2 ≤ 1 ∧ 16*ε/r₀^2 ≤ c/2 := by
    refine ⟨min (r₀/4) (min 1 (c/2)*r₀^2/16),by positivity,?_,?_,?_⟩
    · have := min_le_left (r₀/4) (min 1 (c/2)*r₀^2/16); linarith
    all_goals
      have h1 := min_le_right (r₀/4) (min 1 (c/2)*r₀^2/16)
      rw [div_le_iff₀ (by positivity)]
    · have := mul_le_mul_of_nonneg_right (min_le_left 1 (c/2)) (sq_nonneg r₀); linarith
    · have := mul_le_mul_of_nonneg_right (min_le_right 1 (c/2)) (sq_nonneg r₀); linarith
  obtain ⟨δ,hδ,hloc⟩ := F.loc v hv (hvw.trans hwA) ε hε
  have hδ' : v - min δ (min (1/M) (c/2/M^2)) < v := by
    have : 0 < min δ (min (1/M) (c/2/M^2)) := by positivity
    linarith
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hδ')] with u hu hu'
  have hu'' : v - u < min δ (min (1/M) (c/2/M^2)) := by have : _ < u := hu'; linarith
  set d := v-u
  have hd0 : 0 ≤ d := sub_nonneg.2 hu.2
  have hd1 : d < δ := hu''.trans_le (min_le_left _ _)
  have hd2 : M*d ≤ 1 := by
    have h1 : d ≤ 1/M := (hu''.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    rwa [le_div_iff₀ hM,mul_comm] at h1
  have hd3 : M^2*d ≤ c/2 := by
    have h1 : d ≤ c/2/M^2 := (hu''.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    rwa [le_div_iff₀ (by positivity),mul_comm] at h1
  obtain ⟨q,hq,hq'⟩ := (F.step u v hu.1 hu.2 (hvw.trans hwA)).kernel hx₀ hε (hloc u hu.1 hu.2 hd1) hz hr₀ le_rfl hε1
  have hcomp : P u w y₀ = z*Complex.exp (-q) := by rw [F.comp u v w hu.1 hu.2 hvw hwA y₀ hy₀]; exact hq
  have hqn : ‖q‖ ≤ M*d := by
    have h1 := norm_add_le (q-d*R) (d*R)
    rw [sub_add_cancel,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd0] at h1
    have h2 := mul_le_mul_of_nonneg_right hε2 hd0
    have h3 : ‖q-d*R‖ ≤ 16*ε/r₀^2*d := hq'
    simp only [M]; linarith
  have hexp := Complex.norm_exp_sub_one_sub_id_le (x := -q) (by rw [norm_neg]; linarith)
  rw [norm_neg] at hexp
  have heq : P u w y₀ - z - (u-v)•(z*R) = z*((Complex.exp (-q)-1-(-q)) - (q-d*R)) := by
    rw [hcomp,Complex.real_smul]; simp only [d]; push_cast; ring
  show ‖P u w y₀ - P v w y₀ - (u-v)•(P v w y₀*R)‖ ≤ c*‖u-v‖
  rw [show P v w y₀ = z from rfl,heq,norm_mul,Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg hd0]
  have h1 := norm_sub_le (Complex.exp (-q)-1-(-q)) (q-d*R)
  have h2 : ‖q-d*R‖ ≤ 16*ε/r₀^2*d := hq'
  have h3 : ‖q‖^2 ≤ (M*d)^2 := pow_le_pow_left₀ (norm_nonneg _) hqn 2
  have h4 : (M*d)^2 ≤ c/2*d := by
    have := mul_le_mul_of_nonneg_right hd3 hd0
    calc _ = M^2*d*d := by ring
      _ ≤ _ := this
  have h5 := mul_le_mul_of_nonneg_right hε3 hd0
  calc _ ≤ 1*‖(Complex.exp (-q)-1-(-q)) - (q-d*R)‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ ≤ c*d := by linarith

/-- **The Loewner equation.** -/
theorem ode {w : ℝ} (hw0 : 0 ≤ w) (hwA : w ≤ A) {y₀ : ℂ} (hy₀ : ‖y₀‖ ≤ 1)
    (hne : ∀ v ∈ Icc 0 w, P v w y₀ ≠ cis (W v)) : ∀ v ∈ Icc 0 w,
    HasDerivWithinAt (fun u => P u w y₀) (P v w y₀ * radQ (P v w y₀ * cis (-W v))) (Icc 0 w) v := by
  have hc := F.cts w hw0 hwA y₀ hy₀
  have hm : ContinuousOn (fun v => P v w y₀ * cis (-W v)) (Icc 0 w) := by
    refine hc.mul ?_
    unfold cis
    exact Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn
      (F.drv.mono (Icc_subset_Icc_right hwA)).neg).mul continuousOn_const)
  refine ode_of_left hw0 hc (φ := fun v => P v w y₀ * radQ (P v w y₀ * cis (-W v))) (hc.mul ?_)
    fun v hv => F.left_deriv hwA hy₀ hv.1 hv.2 (hne v ⟨hv.1.le,hv.2⟩)
  refine (continuousOn_const.add hm).div (continuousOn_const.sub hm) fun v hv h => hne v hv ?_
  have h1 : P v w y₀ * cis (-W v) = 1 := (sub_eq_zero.1 h).symm
  have h2 := congrArg (· * cis (W v)) h1
  simp only [mul_assoc,one_mul] at h2
  rwa [mul_comm (cis (-W v)),cis_mul_neg,mul_one] at h2

/-- The driver as an angle in the capacity clock. -/
def _root_.IGBlueprint.Lib.N24_3Fin.ang (W : ℝ → ℝ) : Angle := fun t => W t

omit F in
theorem _root_.IGBlueprint.Lib.N24_3Fin.ang_eq (W : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) : ang W r.toNNReal = W r := by
  rw [ang,Real.coe_toNNReal _ hr]

theorem ang_cont {w : ℝ≥0} (hw : (w : ℝ) ≤ A) : ContinuousOn (fun r : ℝ => ang W r.toNNReal) (Icc 0 (w : ℝ)) :=
  (F.drv.mono (Icc_subset_Icc_right hw)).congr fun _ hr => ang_eq W hr.1

theorem radialInv_in {w : ℝ≥0} (hw : (w : ℝ) ≤ A) {y : ℂ} (hy : ‖y‖ < 1) : radialInv (ang W) w y = P 0 w y := by
  have hin : ∀ v ∈ Icc (0 : ℝ) w, ‖P v w y‖ < 1 := fun v hv => (F.step v w hv.1 hv.2 hw).maps y hy
  have h1 := F.ode w.coe_nonneg hw hy.le fun v hv h => by
    have := hin v hv; rw [h,norm_cis'] at this; exact lt_irrefl _ this
  refine radialInv_eq_of_solOn (F.ang_cont hw) (show y ∈ D by simpa [D] using hy) (y := fun u => P u w y)
    (fun v hv => ⟨by show _ ∈ ball _ _; simpa using hin v hv,?_⟩) (F.self w w.coe_nonneg hw y hy.le)
  have h2 := h1 v hv
  rwa [← ang_eq W hv.1] at h2

theorem radialInv_eq {w : ℝ≥0} (hw : (w : ℝ) ≤ A) {y : ℂ} (hy : ‖y‖ ≤ 1) : radialInv (ang W) w y = P 0 w y := by
  rcases hy.lt_or_eq with h | h
  · exact F.radialInv_in hw h
  · have hyc : y ∈ closure D := by rw [closure_D]; simpa using hy
    have hyD : y ∉ D := by show y ∉ ball _ _; simp [h]
    have hcont := (F.step 0 w le_rfl w.coe_nonneg hw).cont y (by simpa using hy)
    have h1 : Tendsto (radialInv (ang W) w) (𝓝[D] y) (𝓝 (P 0 w y)) := by
      refine ((hcont.tendsto.mono_left (nhdsWithin_mono _ ball_subset_closedBall))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (F.radialInv_in hw (by simpa using hv)).symm
    have hnb : (𝓝[D] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hyc
    rw [radialInv]
    simp only [ite_eq_right hyD]
    refine Tendsto.limUnder_eq (h1.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [radialInv]; simp only [ite_eq_left hv]

/-- Real boundary points follow the cotangent flow. -/
theorem real_ode {w : ℝ} (hw0 : 0 ≤ w) (hwA : w ≤ A) {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc 0 w))
    (hE : ∀ u ∈ Icc 0 w, E (γ u) = P u w (E (γ w))) (hs : ∀ u ∈ Icc 0 w, γ u - W u ∈ Ioo 0 (2*π)) :
    ∀ u ∈ Icc 0 w, HasDerivWithinAt γ (Real.cot ((γ u - W u)/2)) (Icc 0 w) u := by
  have hsin : ∀ u ∈ Icc 0 w, Real.sin ((γ u - W u)/2) ≠ 0 := fun u hu =>
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [(hs u hu).1]) (by linarith [(hs u hu).2])).ne'
  have hWc := F.drv.mono (Icc_subset_Icc_right hwA)
  have hbc : ContinuousOn (fun u => ((Real.cot ((γ u - W u)/2) : ℝ) : ℂ)) (Icc 0 w) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    have h1 : ContinuousOn (fun u => (γ u - W u)/2) (Icc 0 w) := (hγ.sub hWc).div_const _
    have h2 := (Real.continuous_cos.comp_continuousOn h1).div (Real.continuous_sin.comp_continuousOn h1) hsin
    exact h2.congr fun u _ => Real.cot_eq_cos_div_sin _
  have hy0 : ‖E (γ w : ℂ)‖ ≤ 1 := by simp [norm_E]
  have hkey : ∀ φ : ℝ, Real.sin (φ/2) ≠ 0 → radQ (cis φ) = Complex.I*(Real.cot (φ/2) : ℝ) ∧ cis φ ≠ 1 := by
    intro φ hφ
    have h1 : cis φ = Complex.exp ((φ/2 : ℝ)*Complex.I) * Complex.exp ((φ/2 : ℝ)*Complex.I) := by
      rw [cis,← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp ((φ/2 : ℝ)*Complex.I) = Real.cos (φ/2) + Real.sin (φ/2)*Complex.I := by
      rw [Complex.exp_mul_I]; push_cast; rfl
    have hsc := Real.sin_sq_add_cos_sq (φ/2)
    set S := Real.sin (φ/2)
    set C := Real.cos (φ/2)
    have hscC : (S : ℂ)^2+(C : ℂ)^2 = 1 := by exact_mod_cast hsc
    have hS : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hφ
    have h3 : cis φ = 1 + 2*Complex.I*S*(C+S*Complex.I) := by
      rw [h1,h2]
      linear_combination (S : ℂ)^2*(-1)*Complex.I_sq + hscC
    have hne : (C : ℂ)+S*Complex.I ≠ 0 := by rw [← h2]; exact Complex.exp_ne_zero _
    have h4 : cis φ ≠ 1 := by
      rw [h3]; intro h
      have : 2*Complex.I*S*(C+S*Complex.I) = 0 := by linear_combination h
      simp [hS,hne] at this
    refine ⟨?_,h4⟩
    have h5 : 1 - cis φ ≠ 0 := sub_ne_zero.2 (Ne.symm h4)
    have hcot : ((Real.cot (φ/2) : ℝ) : ℂ) = C/S := by rw [Real.cot_eq_cos_div_sin,Complex.ofReal_div]
    have h6 : Complex.I*((C : ℂ)/S)*(1-(1+2*Complex.I*S*(C+S*Complex.I))) = -2*Complex.I^2*C*(C+S*Complex.I) := by
      field_simp; ring
    rw [radQ,div_eq_iff h5,hcot,h3,h6]
    linear_combination (2*(S : ℂ)^2+2*C*(C+S*Complex.I))*Complex.I_sq - 2*hscC
  have hcisP : ∀ u ∈ Icc 0 w, P u w (E (γ w)) * cis (-W u) = cis (γ u - W u) := fun u hu => by
    rw [← hE u hu,← cis_eq_E]; unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hode := F.ode hw0 hwA hy0 fun v hv h => (hkey _ (hsin v hv)).2 (by
    rw [← hcisP v hv,h,cis_mul_neg])
  obtain ⟨G,hGc,hG⟩ := exists_primitive hw0 hbc
  have hconst := constant_of_has_deriv_right_zero (a := 0) (b := w)
    (f := fun u => P u w (E (γ w))*Complex.exp (-(Complex.I*G u)))
    ((F.cts w hw0 hwA _ hy0).mul (Complex.continuous_exp.comp (continuous_const.mul hGc).neg).continuousOn)
    (fun u hu => by
      have hu' := Ico_subset_Icc_self hu
      have h1 := (hode u hu').mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
      have h2 : HasDerivAt (fun u => Complex.exp (-(Complex.I*G u)))
          (Complex.exp (-(Complex.I*G u))*(-(Complex.I*((Real.cot ((γ u - W u)/2) : ℝ) : ℂ)))) u := (((hG u hu').const_mul Complex.I).neg).cexp
      refine (h1.mul h2.hasDerivWithinAt).congr_deriv ?_
      rw [hcisP u hu',(hkey _ (hsin u hu')).1]; ring)
  have h0w : (0 : ℝ) ∈ Icc 0 w := ⟨le_rfl,hw0⟩
  have heq : ∀ u ∈ Icc 0 w, (γ u : ℂ)*Complex.I = Complex.I*(G u - G 0 + γ 0) := by
    refine eqOn_of_exp isPreconnected_Icc ((Complex.continuous_ofReal.comp_continuousOn hγ).mul continuousOn_const)
      (continuousOn_const.mul ((hGc.continuousOn.sub continuousOn_const).add continuousOn_const)) (fun u hu => ?_) h0w
      (by ring)
    have h1 : P u w (E (γ w))*Complex.exp (-(Complex.I*G u)) = P 0 w (E (γ w))*Complex.exp (-(Complex.I*G 0)) := hconst u hu
    rw [← hE u hu,← hE 0 h0w] at h1
    have h2 : Complex.exp (Complex.I*(G u - G 0 + γ 0)) =
        E (γ 0) * Complex.exp (-(Complex.I*G 0)) * Complex.exp (Complex.I*G u) := by
      rw [E,← Complex.exp_add,← Complex.exp_add]; congr 1; ring
    rw [h2,← h1,mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]; rfl
  intro u hu
  have h1 : ∀ u ∈ Icc 0 w, γ u = (G u - G 0 + γ 0).re := fun u hu => by
    have h2 := heq u hu
    rw [mul_comm] at h2
    rw [← mul_left_cancel₀ Complex.I_ne_zero h2,Complex.ofReal_re]
  have h2 : HasDerivAt (fun u => (G u - G 0 + γ 0).re) (Real.cot ((γ u - W u)/2)) u := by
    have h3 := (((hG u hu).sub_const (G 0)).add_const (γ 0 : ℂ))
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h3).congr_deriv (Complex.ofReal_re _)
  exact h2.hasDerivWithinAt.congr h1 (h1 u hu)

end Fam

end IGBlueprint.Lib.N24_3Fin
