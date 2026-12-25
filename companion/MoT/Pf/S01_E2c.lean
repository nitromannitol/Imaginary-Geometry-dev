import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Independence.InfinitePi
import MoT.Pf.S01_E2b

/-!
# The norm of three-dimensional Brownian motion at finitely many times

The one-step bound, iterated: at finitely many times the law of `‖v + W‖` is at most
(last value)/(first value) times the law of one-dimensional Brownian motion from `‖v‖`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MoT.Pf.S01_E2

/-- The centred Gaussian vector of `ℝ³` with variance `s` in each coordinate. -/
noncomputable def γ3 (s : ℝ≥0) : Measure (Fin 3 → ℝ) := Measure.pi fun _ => gaussianReal 0 s

instance (s : ℝ≥0) : IsProbabilityMeasure (γ3 s) := by unfold γ3; infer_instance

/-- The Euclidean norm on `ℝ³`. -/
noncomputable def nrm (u : Fin 3 → ℝ) : ℝ := ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖

lemma measurable_nrm : Measurable nrm := by unfold nrm; fun_prop

lemma nrm_eq (u : Fin 3 → ℝ) : nrm u = √(u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by
  simp [nrm, EuclideanSpace.norm_eq, Fin.sum_univ_three]

lemma lintegral_pi_cons {α : Type*} [MeasurableSpace α] {n : ℕ} (μ : Fin (n + 1) → Measure α)
    [∀ i, SigmaFinite (μ i)] (f : (Fin (n + 1) → α) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ w, f w ∂Measure.pi μ =
      ∫⁻ a, ∫⁻ w, f (Fin.cons a w) ∂Measure.pi (fun i => μ i.succ) ∂μ 0 := by
  have h := (measurePreserving_piFinSuccAbove μ 0).symm _
  rw [← h.lintegral_comp hf]
  refine (lintegral_prod _ (by exact (hf.comp h.measurable).aemeasurable)).trans ?_
  exact lintegral_congr fun a => lintegral_congr fun w => by
    simp [Fin.insertNthEquiv, Fin.insertNth_zero']

lemma γ3_map_std (s : ℝ≥0) :
    (γ3 s).map (WithLp.toLp 2) =
      (stdGaussian (EuclideanSpace ℝ (Fin 3))).map fun g => √(s : ℝ) • g := by
  have h1 : (γ3 1).map (fun u i => √(s : ℝ) * u i) = γ3 s := by
    unfold γ3
    rw [Measure.pi_map_pi (f := fun _ x => √(s : ℝ) * x) fun _ => by fun_prop]
    congr 1
    funext _
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp
  rw [← map_pi_eq_stdGaussian, ← h1, γ3, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma γ3_zero : γ3 0 = Measure.dirac 0 := by
  classical
  unfold γ3
  simp only [gaussianReal_zero_var]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp_rw [Measure.dirac_apply' _ (hs _)]
  by_cases h : (0 : Fin 3 → ℝ) ∈ Set.pi univ s
  · rw [indicator_of_mem h, Finset.prod_eq_one fun i _ => ?_]
    · rfl
    exact indicator_of_mem (h i (mem_univ i)) _
  · rw [indicator_of_notMem h]
    obtain ⟨i, hi⟩ : ∃ i, (0 : ℝ) ∉ s i := by
      by_contra hc
      push Not at hc
      exact h fun i _ => hc i
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm

lemma lintegral_γ3 (s : ℝ≥0) (G : (Fin 3 → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ w, G w ∂γ3 s =
      ∫⁻ a, ∫⁻ b, ∫⁻ c, G ![a, b, c] ∂gaussianReal 0 s ∂gaussianReal 0 s ∂gaussianReal 0 s := by
  have mc : ∀ {n : ℕ} (a : ℝ), Measurable fun w : Fin n → ℝ => (Fin.cons a w : Fin (n + 1) → ℝ) :=
    fun a => measurable_pi_iff.2 fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using measurable_pi_apply j
  unfold γ3
  refine (lintegral_pi_cons _ G hG).trans (lintegral_congr fun a => ?_)
  refine (lintegral_pi_cons _ (fun w : Fin 2 → ℝ => G (Fin.cons a w))
    (hG.comp (mc a))).trans (lintegral_congr fun b => ?_)
  refine (lintegral_pi_cons _ (fun w : Fin 1 → ℝ => G (Fin.cons a (Fin.cons b w)))
    (hG.comp ((mc a).comp (mc b)))).trans (lintegral_congr fun c => ?_)
  rw [Measure.pi_of_empty, lintegral_dirac]
  congr 1

/-- **The one-step bound** for a shifted Gaussian vector. -/
lemma step_bound {v : Fin 3 → ℝ} (hv : v ≠ 0) {s : ℝ≥0} (hs : s ≠ 0) (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ w, F (nrm (v + w)) ∂γ3 s ≤
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y / nrm v) * gaussianPDF (nrm v) s y * F y := by
  obtain ⟨V, hV⟩ : ∃ V : EuclideanSpace ℝ (Fin 3), V = WithLp.toLp 2 v := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = nrm v := ⟨_, rfl⟩
  rw [← hx]
  have hxV : x = ‖V‖ := by rw [hx, hV]; rfl
  have hx0 : 0 < x := by
    rw [hxV, norm_pos_iff, hV, Ne, WithLp.toLp_eq_zero]; exact hv
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → ℝ, e = ![x, 0, 0] := ⟨_, rfl⟩
  have hE : ‖V‖ = ‖(WithLp.toLp 2 e : EuclideanSpace ℝ (Fin 3))‖ := by
    rw [← hxV]
    change x = nrm e
    rw [nrm_eq]; simp [he, Real.sqrt_sq hx0.le]
  set R := Submodule.reflection (ℝ ∙ (V - WithLp.toLp 2 e))ᗮ with hR
  have hRV : R V = WithLp.toLp 2 e := Submodule.reflection_sub hE
  have key : ∀ u : Fin 3 → ℝ, ∫⁻ w, F (nrm (u + w)) ∂γ3 s =
      ∫⁻ g, F ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3)) + √(s : ℝ) • g‖
        ∂stdGaussian (EuclideanSpace ℝ (Fin 3)) := by
    intro u
    have m : Measurable fun g : EuclideanSpace ℝ (Fin 3) =>
        F ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3)) + g‖ := hF.comp (by fun_prop)
    have := congrArg (fun μ => ∫⁻ g, F ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3)) + g‖ ∂μ)
      (γ3_map_std s)
    simp only at this
    rw [lintegral_map m (by fun_prop), lintegral_map m (by fun_prop)] at this
    exact this
  have rot : ∫⁻ w, F (nrm (v + w)) ∂γ3 s = ∫⁻ w, F (nrm (e + w)) ∂γ3 s := by
    rw [key v, key e]
    have m : Measurable fun g : EuclideanSpace ℝ (Fin 3) => F ‖V + √(s : ℝ) • g‖ :=
      hF.comp (by fun_prop)
    conv_lhs => rw [← hV, ← stdGaussian_map R.symm]
    rw [lintegral_map m (by fun_prop)]
    refine lintegral_congr fun g => ?_
    rw [← R.norm_map (V + _), map_add, map_smul, R.apply_symm_apply, hRV]
  rw [rot]
  have mG : Measurable fun w => F (nrm (e + w)) :=
    hF.comp (measurable_nrm.comp (measurable_const_add e))
  refine le_of_eq_of_le ((lintegral_γ3 s _ mG).trans ?_) (radial_bound hx0 hs F hF)
  refine lintegral_congr fun a => lintegral_congr fun b => lintegral_congr fun c => ?_
  congr 1
  rw [nrm_eq]
  simp [he]

/-- Partial sums. -/
def psum {G : Type*} [Add G] : (n : ℕ) → (Fin n → G) → Fin n → G
  | 0, _ => Fin.elim0
  | n + 1, w => Fin.cons (w 0) fun i => w 0 + psum n (Fin.tail w) i

lemma psum_cons {G : Type*} [Add G] {n : ℕ} (a : G) (w : Fin n → G) :
    psum (n + 1) (Fin.cons a w) = Fin.cons a fun i => a + psum n w i := by
  simp only [psum, Fin.cons_zero, Fin.tail_cons]

lemma measurable_psum {G : Type*} [Add G] [MeasurableSpace G] [MeasurableAdd₂ G] :
    ∀ n, Measurable (psum (G := G) n)
  | 0 => measurable_pi_iff.2 fun i => i.elim0
  | n + 1 => by
    have mt : Measurable fun w : Fin (n + 1) → G => Fin.tail w :=
      measurable_pi_iff.2 fun i => measurable_pi_apply i.succ
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [psum] using measurable_pi_apply 0
    · simpa [psum] using (measurable_pi_apply 0).fun_add
        ((measurable_pi_apply j).comp ((measurable_psum n).comp mt))

lemma psum_sub {G : Type*} [AddCommGroup G] : ∀ (n : ℕ) (u : Fin (n + 1) → G),
    psum n (fun i => u i.succ - u i.castSucc) = fun i => u i.succ - u 0
  | 0, _ => funext fun i => i.elim0
  | n + 1, u => by
    have h := psum_sub n (Fin.tail u)
    have e : (Fin.tail fun i : Fin (n + 1) => u i.succ - u i.castSucc)
        = fun i : Fin n => Fin.tail u i.succ - Fin.tail u i.castSucc := by
      funext i; simp [Fin.tail, Fin.castSucc_succ]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [psum]
    · simp only [psum, Fin.cons_succ, e, h, Fin.castSucc_zero]
      simp only [Fin.tail, Fin.succ_zero_eq_one]
      abel

/-- **The bound at finitely many times**, for increments. -/
lemma walk_bound : ∀ (n : ℕ) (v : Fin 3 → ℝ), v ≠ 0 → ∀ (d : Fin n → ℝ≥0)
    (f : (Fin n → ℝ) → ℝ≥0∞), Measurable f →
    ∫⁻ w, f (fun i => nrm (v + psum n w i)) ∂Measure.pi (fun i => γ3 (d i)) ≤
      (ENNReal.ofReal (nrm v))⁻¹ * ∫⁻ z, f (fun i => nrm v + psum n z i) *
        ENNReal.ofReal (nrm v + ∑ i, z i) ∂Measure.pi (fun i => gaussianReal 0 (d i)) := by
  intro n
  induction n with
  | zero =>
    intro v hv d f hf
    have hx : 0 < nrm v := by
      rw [nrm, norm_pos_iff, Ne, WithLp.toLp_eq_zero]; exact hv
    have e : ∀ g : Fin 0 → ℝ, f g = f default := fun g => congrArg f (Subsingleton.elim _ _)
    simp only [e (fun i => nrm v + _), e (fun i => nrm (v + _)), Finset.univ_eq_empty, Finset.sum_empty,
      add_zero, lintegral_const, measure_univ, mul_one]
    rw [mul_comm (f _), ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hx).ne'
      ENNReal.ofReal_ne_top, one_mul]
  | succ n ih =>
    intro v hv d f hf
    have hx : 0 < nrm v := by
      rw [nrm, norm_pos_iff, Ne, WithLp.toLp_eq_zero]; exact hv
    set x := nrm v with hxdef
    set g : ℝ → ℝ≥0∞ := fun y => ∫⁻ z, f (Fin.cons y fun i => y + psum n z i) *
      ENNReal.ofReal (y + ∑ i, z i) ∂Measure.pi (fun i : Fin n => gaussianReal 0 (d i.succ)) with hg
    have mcons : Measurable fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 fun i => p.1 + p.2 i : Fin (n + 1) → ℝ) :=
      measurable_pi_iff.2 fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using measurable_fst
        · simp only [Fin.cons_succ]
          exact measurable_fst.add ((measurable_pi_apply j).comp measurable_snd)
    have mg : Measurable g := by
      refine Measurable.lintegral_prod_right' (f := fun p : ℝ × (Fin n → ℝ) =>
        f (Fin.cons p.1 fun i => p.1 + psum n p.2 i) * ENNReal.ofReal (p.1 + ∑ i, p.2 i)) ?_
      refine (hf.comp (mcons.comp (measurable_fst.prodMk ((measurable_psum n).comp measurable_snd)))).mul
        (Measurable.ennreal_ofReal ?_)
      exact measurable_fst.add (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd)
    have m3 : Measurable fun w : Fin (n + 1) → Fin 3 → ℝ => f fun i => nrm (v + psum (n + 1) w i) :=
      hf.comp (measurable_pi_iff.2 fun i => measurable_nrm.comp
        (((measurable_pi_apply i).comp (measurable_psum (n + 1))).const_add v))
    have m1 : Measurable fun z : Fin (n + 1) → ℝ =>
        f (fun i => x + psum (n + 1) z i) * ENNReal.ofReal (x + ∑ i, z i) :=
      (hf.comp (measurable_pi_iff.2 fun i =>
        ((measurable_pi_apply i).comp (measurable_psum (n + 1))).const_add x)).mul
        (Measurable.ennreal_ofReal (by fun_prop))
    have R : ∫⁻ z, f (fun i => x + psum (n + 1) z i) * ENNReal.ofReal (x + ∑ i, z i)
        ∂Measure.pi (fun i => gaussianReal 0 (d i)) = ∫⁻ a, g (x + a) ∂gaussianReal 0 (d 0) := by
      rw [lintegral_pi_cons _ _ m1]
      refine lintegral_congr fun a => lintegral_congr fun z => ?_
      congr 2
      · rw [psum_cons]
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [add_assoc]
      · rw [Fin.sum_cons, add_assoc]
    have L : ∫⁻ w, f (fun i => nrm (v + psum (n + 1) w i)) ∂Measure.pi (fun i => γ3 (d i)) ≤
        ∫⁻ a, (ENNReal.ofReal (nrm (v + a)))⁻¹ * g (nrm (v + a)) ∂γ3 (d 0) := by
      rw [lintegral_pi_cons _ _ m3]
      refine lintegral_mono_ae ?_
      have hne : ∀ᵐ a ∂γ3 (d 0), v + a ≠ 0 := by
        rcases eq_or_ne (d 0) 0 with h0 | h0
        · have : γ3 (d 0) = Measure.dirac 0 := by rw [h0]; exact γ3_zero
          rw [this, ae_dirac_eq]
          simpa using hv
        · have := nullSingletonClass_gaussianReal (μ := 0) h0
          have : NullMeasurableSet ({-v} : Set (Fin 3 → ℝ)) (γ3 (d 0)) :=
            (measurableSet_singleton _).nullMeasurableSet
          have h1 : γ3 (d 0) {-v} = 0 := by unfold γ3; exact measure_singleton _
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with a ha h
          exact ha (eq_neg_of_add_eq_zero_right h)
      filter_upwards [hne] with a ha
      have := ih (v + a) ha (fun i => d i.succ) (fun r => f (Fin.cons (nrm (v + a)) r)) (by
        refine hf.comp (measurable_pi_iff.2 fun i => ?_)
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simpa using measurable_pi_apply j)
      refine le_of_eq_of_le (lintegral_congr fun w => ?_) this
      rw [psum_cons]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [add_assoc]
    refine L.trans ?_
    rw [R]
    rcases eq_or_ne (d 0) 0 with h0 | h0
    · have h3 : γ3 (d 0) = Measure.dirac 0 := by rw [h0]; exact γ3_zero
      rw [h3, h0, gaussianReal_zero_var, lintegral_dirac, lintegral_dirac, add_zero, add_zero]
    have mG : Measurable fun y => (ENNReal.ofReal y)⁻¹ * g y :=
      (ENNReal.measurable_ofReal.inv).mul mg
    refine (step_bound hv h0 _ mG).trans ?_
    rw [← hxdef]
    have shift : (gaussianReal 0 (d 0)).map (x + ·) = gaussianReal x (d 0) := by
      rw [gaussianReal_map_const_add, zero_add]
    rw [← lintegral_map mg (measurable_const_add x), shift, gaussianReal_of_var_ne_zero x h0,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) mg,
      ← lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul mg)]
    refine le_trans (setLIntegral_mono' measurableSet_Ioi fun y hy => le_of_eq ?_)
      (setLIntegral_le_lintegral (Ioi (0 : ℝ)) _)
    have hy' : (0 : ℝ) < y := hy
    have : ENNReal.ofReal (y / x) * (ENNReal.ofReal y)⁻¹ = (ENNReal.ofReal x)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos hx, ENNReal.div_eq_inv_mul, mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hy').ne' ENNReal.ofReal_ne_top, mul_one]
    rw [Pi.mul_apply, ← this]
    ring

/-! ## Brownian motion at finitely many times -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The increments of the times `0, t 0, t 1, …`. -/
def steps {n : ℕ} (t : Fin n → ℝ≥0) (i : Fin n) : ℝ≥0 :=
  (Fin.cons 0 t : Fin (n + 1) → ℝ≥0) i.succ - (Fin.cons 0 t : Fin (n + 1) → ℝ≥0) i.castSucc

/-- The increments of a path between these times. -/
def incr {n : ℕ} (B : ℝ≥0 → Ω → ℝ) (t : Fin n → ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  B ((Fin.cons 0 t : Fin (n + 1) → ℝ≥0) i.succ) ω - B ((Fin.cons 0 t : Fin (n + 1) → ℝ≥0) i.castSucc) ω

lemma mono_cons {n : ℕ} {t : Fin n → ℝ≥0} (ht : Monotone t) :
    Monotone (Fin.cons 0 t : Fin (n + 1) → ℝ≥0) := by
  intro i j hij
  induction i using Fin.cases with
  | zero => exact zero_le
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
    | succ j => simpa using ht (Fin.succ_le_succ_iff.1 hij)

lemma aemeasurable_incr {n : ℕ} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (t : Fin n → ℝ≥0) :
    AEMeasurable (incr B t) P :=
  .of_eval fun _ => (hB.aemeasurable _).sub (hB.aemeasurable _)

lemma law_incr {n : ℕ} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {t : Fin n → ℝ≥0}
    (ht : Monotone t) :
    P.map (incr B t) = Measure.pi fun i => gaussianReal 0 (steps t i) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hm := mono_cons ht
  have hi : iIndepFun (fun i ω => incr B t ω i) P := hB.hasIndepIncrements n _ hm
  have e := (iIndepFun_iff_map_fun_eq_pi_map (f := fun i ω => incr B t ω i)
    (fun i => (aemeasurable_incr hB t).eval i)).1 hi
  refine e.trans (congrArg _ (funext fun i => ?_))
  have h := (hB.hasLaw_sub ((Fin.cons 0 t : Fin (n + 1) → ℝ≥0) i.succ)
    ((Fin.cons 0 t : Fin (n + 1) → ℝ≥0) i.castSucc)).map_eq
  refine h.trans (congrArg _ ?_)
  have hle : (Fin.cons 0 t : Fin (n + 1) → ℝ≥0) i.castSucc ≤ (Fin.cons 0 t : Fin (n + 1) → ℝ≥0) i.succ :=
    hm i.castSucc_lt_succ.le
  ext
  rw [steps, NNReal.coe_sub hle, coe_nndist, Real.dist_eq]
  exact abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hle))

/-- The path at the times `t` is the partial sums of the increments. -/
lemma psum_incr {n : ℕ} {B : ℝ≥0 → Ω → ℝ} (t : Fin n → ℝ≥0) {ω : Ω} (h0 : B 0 ω = 0) :
    psum n (incr B t ω) = fun i => B (t i) ω := by
  have h := psum_sub n (fun i => B ((Fin.cons 0 t : Fin (n + 1) → ℝ≥0) i) ω)
  refine h.trans (funext fun i => ?_)
  simp [h0]

/-- The increments of three independent Brownian motions are independent Gaussian vectors. -/
lemma law_incr3 {n : ℕ} {B : Fin 3 → ℝ≥0 → Ω → ℝ} (hB : ∀ j, IsPreBrownianReal (B j) P)
    (hi : iIndepFun (fun j ω t => B j t ω) P) {t : Fin n → ℝ≥0} (ht : Monotone t) :
    P.map (fun ω i j => incr (B j) t ω i) = Measure.pi fun i => γ3 (steps t i) := by
  have := (hB 0).isGaussianProcess.isProbabilityMeasure
  have mi : ∀ j, AEMeasurable (incr (B j) t) P := fun j => aemeasurable_incr (hB j) t
  have hj : iIndepFun (fun j => incr (B j) t) P := by
    refine hi.comp (fun _ (p : ℝ≥0 → ℝ) (i : Fin n) =>
      p ((Fin.cons 0 t : Fin (n + 1) → ℝ≥0) i.succ) - p ((Fin.cons 0 t : Fin (n + 1) → ℝ≥0) i.castSucc))
      fun _ => ?_
    exact measurable_pi_iff.2 fun i => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have e := (iIndepFun_iff_map_fun_eq_pi_map (f := fun j => incr (B j) t) mi).1 hj
  simp only [law_incr (hB _) ht] at e
  have msw : Measurable fun (a : Fin 3 → Fin n → ℝ) (i : Fin n) (j : Fin 3) => a j i :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
      (measurable_pi_apply i).comp (measurable_pi_apply j)
  have m2 : AEMeasurable (fun ω j => incr (B j) t ω) P := .of_eval mi
  have e' : P.map (fun ω i j => incr (B j) t ω i) =
      (P.map fun ω j => incr (B j) t ω).map fun a i j => a j i := by
    rw [AEMeasurable.map_map_of_aemeasurable msw.aemeasurable m2]; rfl
  rw [e', e]
  -- swapping the two indices of a product measure
  set μ : Fin 3 → Fin n → Measure ℝ := fun _ i => gaussianReal 0 (steps t i) with hμ
  set ν : Fin n → Fin 3 → Measure ℝ := fun i _ => gaussianReal 0 (steps t i) with hν
  have h1 : (Measure.pi fun _ : Fin 3 => Measure.pi fun i : Fin n => gaussianReal 0 (steps t i)) =
      Measure.infinitePi fun j => Measure.infinitePi (μ j) := by
    simp only [hμ, Measure.infinitePi_eq_pi]
  have h2 : (Measure.pi fun i => γ3 (steps t i)) =
      Measure.infinitePi fun i => Measure.infinitePi (ν i) := by
    simp only [hν, γ3, Measure.infinitePi_eq_pi]
  have : ∀ j i, IsProbabilityMeasure (μ j i) := fun _ _ => by rw [hμ]; infer_instance
  have : ∀ i j, IsProbabilityMeasure (ν i j) := fun _ _ => by rw [hν]; infer_instance
  rw [h1, h2, ← Measure.infinitePi_map_curry ν]
  have h3 := Measure.infinitePi_map_curry_symm μ
  have h4 := Measure.infinitePi_map_piCongrLeft (fun p : Fin n × Fin 3 => ν p.1 p.2)
    (Equiv.prodComm (Fin 3) (Fin n))
  have h5 : (Measure.infinitePi fun p : Fin 3 × Fin n => μ p.1 p.2) =
      Measure.infinitePi fun p => ν (Equiv.prodComm (Fin 3) (Fin n) p).1
        (Equiv.prodComm (Fin 3) (Fin n) p).2 := rfl
  rw [← h4, ← h5, ← h3, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

end MoT.Pf.S01_E2
