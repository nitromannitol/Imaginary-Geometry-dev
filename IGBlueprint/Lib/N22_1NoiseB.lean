import IGBlueprint.Lib.N22_1NoiseExt
import InteractingSLE.Spec.Sec2.OneForceLaw

/-!
# Node 22.1, uniqueness: the centre value continued after the exit

`Bv` is the centre value of a coded ray, continued after the exit by an independent Brownian
motion. Its exponentials integrate to those of `capExp` (`integral_exp_Bv`), hence its path law is
determined by the integrals of `b (N_S) * ∏ capExp` (`pathLaw_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Noise

open IGBlueprint IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin IGBlueprint.Lib.N22_1Fin

/-! ### The centre value on coded rays -/

/-- The centre value of a coded ray. -/
def Nv (p : Seed) (t : ℝ) (s : RayPath) : ℝ := centerValue (rayDecode s) p t

/-- The exit time of a coded ray. -/
def Tx (V : Window) (s : RayPath) : ℝ := (rayDecode s).exitTime V

theorem noiseN_good {e : PlaneRay} (h : e ∈ Good) (p : Seed) (t : ℝ) :
    noiseN p t e = centerValue e p t := by
  classical
  unfold noiseN
  rw [ite_eq_left (⟨⟨h.1, h.2.1⟩, h.2.2⟩ : (Continuous e.U ∧ Continuous e.η) ∧ Continuous e.X)]

theorem Nv_eq (p : Seed) (t : ℝ) (s : RayPath) : Nv p t s = noiseN p t (rayDecode s) :=
  (noiseN_good (rayDecode_good s) p t).symm

theorem measurable_noise2 (p : Seed) : Measurable (Function.uncurry (noiseN p)) :=
  measurable_uncurry_of_continuous_of_measurable (fun e => continuous_noiseN p e)
    (measurable_noiseN p)

theorem continuous_Nv (p : Seed) (s : RayPath) : Continuous fun t => Nv p t s := by
  simp only [Nv_eq]; exact continuous_noiseN p _

theorem measurable_Nv_at (p : Seed) {α : Type} [MeasurableSpace α] {f : α → ℝ} {g : α → RayPath}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => Nv p (f x) (g x) := by
  simp only [Nv_eq]
  exact (measurable_noise2 p).comp (hf.prodMk (measurable_rayDecode.comp hg))

theorem measurable_Nv (p : Seed) (t : ℝ) : Measurable (Nv p t) :=
  measurable_Nv_at p measurable_const measurable_id

theorem measurable_Tx (V : Window) : Measurable (Tx V) :=
  (measurable_exitTime V).comp (measurable_rayDecode.subtype_mk (h := rayDecode_good))

theorem capExp_eq (p : Seed) (V : Window) (ξ a b : ℝ) (s : RayPath) :
    capExp p V ξ a b (rayDecode s) =
      Complex.exp (Complex.I * (ξ * (Nv p (min b (Tx V s)) s - Nv p (min a (Tx V s)) s) : ℝ) +
        (ξ ^ 2 / 2 * (min b (Tx V s) - min a (Tx V s)) : ℝ)) := rfl

theorem measurable_capExp (p : Seed) (V : Window) (ξ a b : ℝ) :
    Measurable fun s => capExp p V ξ a b (rayDecode s) := by
  simp only [capExp_eq]
  have h := measurable_Tx V
  have h1 := measurable_Nv_at p (measurable_const (a := b) |>.min h) measurable_id
  have h2 := measurable_Nv_at p (measurable_const (a := a) |>.min h) measurable_id
  simp only [id] at h1 h2
  fun_prop

theorem min_sub_min_le {a b c : ℝ} (hab : a ≤ b) : min b c - min a c ≤ b - a := by
  rcases le_total a c with h | h
  · rw [min_eq_left h]; linarith [min_le_left b c]
  · rw [min_eq_right h]; linarith [min_le_right b c]

theorem norm_exp_le {ξ a b c x : ℝ} (hab : a ≤ b) :
    ‖Complex.exp (Complex.I * (x : ℝ) + (ξ ^ 2 / 2 * (min b c - min a c) : ℝ))‖ ≤
      Real.exp (ξ ^ 2 / 2 * (b - a)) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have : (Complex.I * (x : ℝ) + ((ξ ^ 2 / 2 * (min b c - min a c) : ℝ) : ℂ)).re =
      ξ ^ 2 / 2 * (min b c - min a c) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (min_sub_min_le hab) (by positivity)

theorem norm_prod_capExp_le (p : Seed) (V : Window) (n : ℕ) {t : ℕ → ℝ} (ht : Monotone t)
    (ξ : ℕ → ℝ) (s : RayPath) :
    ‖∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s)‖ ≤
      ∏ i ∈ Finset.range n, Real.exp (ξ i ^ 2 / 2 * (t (i + 1) - t i)) := by
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [capExp_eq]
  exact norm_exp_le (ht (Nat.le_succ i))

/-- Integrability of functions of the centre value with compact support. -/
theorem integrable_b {Q : Measure RayPath} {p : Seed} {S : ℝ}
    (hf : ∀ R : ℝ, Q {s | |Nv p S s| ≤ R} < ⊤) {b : ℝ → ℂ} (hb : Continuous b)
    (hb' : HasCompactSupport b) : Integrable (fun s => b (Nv p S s)) Q := by
  obtain ⟨C, hC⟩ := hb'.exists_bound_of_continuous hb
  obtain ⟨R, hR⟩ := hb'.isCompact.isBounded.subset_closedBall 0
  have hm : Measurable fun s => b (Nv p S s) := hb.measurable.comp (measurable_Nv p S)
  have hs : Function.support (fun s => b (Nv p S s)) ⊆ {s | |Nv p S s| ≤ R} := fun s hs => by
    have := hR (subset_tsupport b hs)
    rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
  rw [← integrableOn_iff_integrable_of_support_subset hs]
  exact Measure.integrableOn_of_bounded (hf R).ne hm.aestronglyMeasurable
    (Eventually.of_forall fun s => hC _)

/-! ### Brownian exponentials -/

section Brown

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {W₀ : Measure Ω₀} [IsProbabilityMeasure W₀]
  {β : ℝ≥0 → Ω₀ → ℝ}

omit [IsProbabilityMeasure W₀] in
theorem brown_char (hβ : IsPreBrownianReal β W₀) {s t : ℝ≥0} (hst : s ≤ t) (ξ : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (ξ * (β t ω - β s ω) : ℝ)) ∂W₀ =
      Complex.exp ((-(ξ ^ 2 / 2 * ((t : ℝ) - s)) : ℝ)) := by
  have hl := hβ.hasLaw_sub t s
  have h1 := charFun_gaussianReal (μ := 0) (v := nndist t.1 s.1) ξ
  rw [← hl.map_eq, charFun_apply_real, integral_map hl.aemeasurable (by fun_prop)] at h1
  have h2 : ((nndist t.1 s.1 : ℝ≥0) : ℝ) = t - s := by
    exact (Real.dist_eq _ _).trans (abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)))
  refine Eq.trans ?_ (h1.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]
    congr 1; push_cast; ring
  · congr 1
    rw [show (((nndist t.1 s.1 : ℝ≥0) : ℂ)) = (((nndist t.1 s.1 : ℝ≥0) : ℝ) : ℂ) from rfl, h2]
    push_cast; ring

theorem brown_prod (hβ : IsPreBrownianReal β W₀) {r : ℕ → ℝ≥0} (hr : Monotone r) (n : ℕ)
    (ξ : ℕ → ℝ) :
    ∫ ω, ∏ i ∈ Finset.range n, Complex.exp (Complex.I * (ξ i * (β (r (i + 1)) ω - β (r i) ω) : ℝ))
      ∂W₀ = ∏ i ∈ Finset.range n,
        Complex.exp ((-(ξ i ^ 2 / 2 * ((r (i + 1) : ℝ) - r i)) : ℝ)) := by
  have hi : iIndepFun (fun (i : Fin n) ω => β (r (i + 1)) ω - β (r i) ω) W₀ :=
    hβ.hasIndepIncrements n (fun i : Fin (n + 1) => r i) fun i j hij => hr hij
  have h := hi.integral_fun_prod_comp
    (f := fun (i : Fin n) (x : ℝ) => Complex.exp (Complex.I * (ξ i * x : ℝ)))
    (fun i => (hβ.aemeasurable _).sub (hβ.aemeasurable _)) (fun i => by fun_prop)
  simp only [← Fin.prod_univ_eq_prod_range (fun i => Complex.exp (Complex.I *
    (ξ i * (β (r (i + 1)) _ - β (r i) _) : ℝ)))]
  rw [h, ← Fin.prod_univ_eq_prod_range (fun i =>
    Complex.exp ((-(ξ i ^ 2 / 2 * ((r (i + 1) : ℝ) - r i)) : ℝ)))]
  exact Finset.prod_congr rfl fun i _ => brown_char hβ (hr (Nat.le_succ _)) _

/-- The centre value continued after the exit by a Brownian motion. -/
def Bv (p : Seed) (V : Window) (S₀ : ℝ) (β : ℝ≥0 → Ω₀ → ℝ) (x : RayPath × Ω₀) (q : ℝ) : ℝ :=
  Nv p (min q (Tx V x.1)) x.1 +
    (β (max q (Tx V x.1) - S₀).toNNReal x.2 - β (Tx V x.1 - S₀).toNNReal x.2)

variable {p : Seed} {V : Window} {S₀ : ℝ}

omit [MeasurableSpace Ω₀] in
theorem Bv_of_le {x : RayPath × Ω₀} {q : ℝ} (h : q ≤ Tx V x.1) :
    Bv p V S₀ β x q = Nv p q x.1 := by
  unfold Bv; rw [min_eq_left h, max_eq_right h, sub_self, add_zero]

theorem measurable_Bv (hβm : ∀ t, Measurable (β t)) (hβc : ∀ ω, Continuous (β · ω)) (q : ℝ) :
    Measurable fun x => Bv p V S₀ β x q := by
  have h2 : Measurable (Function.uncurry β) :=
    measurable_uncurry_of_continuous_of_measurable hβc hβm
  have hT : Measurable fun x : RayPath × Ω₀ => Tx V x.1 := (measurable_Tx V).comp measurable_fst
  have hb : ∀ f : RayPath × Ω₀ → ℝ, Measurable f →
      Measurable fun x : RayPath × Ω₀ => β (f x).toNNReal x.2 := fun f hf =>
    h2.comp (hf.real_toNNReal.prodMk measurable_snd)
  exact (measurable_Nv_at p (measurable_const.min hT) measurable_fst).add
    ((hb _ ((measurable_const.max hT).sub_const _)).sub (hb _ (hT.sub_const _)))

/-- **Integration over the added piece.** -/
theorem integral_fiber (hβ : IsPreBrownianReal β W₀) {s : RayPath} (hs : S₀ ≤ Tx V s) {t : ℕ → ℝ}
    (ht : Monotone t) (n : ℕ) (ξ : ℕ → ℝ) :
    ∫ ω, ∏ i ∈ Finset.range n, Complex.exp (Complex.I *
        (ξ i * (Bv p V S₀ β (s, ω) (t (i + 1)) - Bv p V S₀ β (s, ω) (t i)) : ℝ)) ∂W₀ =
      (∏ i ∈ Finset.range n, Complex.exp ((-(ξ i ^ 2 / 2 * (t (i + 1) - t i)) : ℝ))) *
        ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s) := by
  set r : ℕ → ℝ≥0 := fun i => (max (t i) (Tx V s) - S₀).toNNReal with hr
  have hrm : Monotone r := fun i j hij =>
    Real.toNNReal_le_toNNReal (sub_le_sub_right (max_le_max_right _ (ht hij)) _)
  have hrc : ∀ i, (r i : ℝ) = max (t i) (Tx V s) - S₀ := fun i =>
    Real.coe_toNNReal _ (sub_nonneg.2 (hs.trans (le_max_right _ _)))
  have e1 : ∀ ω i, Complex.exp (Complex.I *
      (ξ i * (Bv p V S₀ β (s, ω) (t (i + 1)) - Bv p V S₀ β (s, ω) (t i)) : ℝ)) =
      Complex.exp (Complex.I *
        (ξ i * (Nv p (min (t (i + 1)) (Tx V s)) s - Nv p (min (t i) (Tx V s)) s) : ℝ)) *
      Complex.exp (Complex.I * (ξ i * (β (r (i + 1)) ω - β (r i) ω) : ℝ)) := fun ω i => by
    rw [← Complex.exp_add]
    congr 1
    simp only [Bv, hr]
    push_cast; ring
  simp only [e1, Finset.prod_mul_distrib]
  rw [integral_const_mul, brown_prod hβ hrm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [capExp_eq, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [hrc, hrc]
  have h1 := max_add_min (t i) (Tx V s)
  have h2 := max_add_min (t (i + 1)) (Tx V s)
  have h3 : max (t (i + 1)) (Tx V s) - S₀ - (max (t i) (Tx V s) - S₀) = (t (i + 1) - t i) -
      (min (t (i + 1)) (Tx V s) - min (t i) (Tx V s)) := by linarith
  rw [h3]
  push_cast; ring

section Law

variable (hβ : IsPreBrownianReal β W₀) (hβm : ∀ t, Measurable (β t))
  (hβc : ∀ ω, Continuous (β · ω)) {Q Q' : Measure RayPath} [SFinite Q] [SFinite Q']
include hβ hβm hβc

/-- **The exponentials of the continued centre value.** -/
theorem integral_exp_Bv (hT : ∀ᵐ s ∂Q, S₀ ≤ Tx V s) {t : ℕ → ℝ} (ht : Monotone t)
    (h0 : t 0 ≤ S₀) (hf : ∀ R : ℝ, Q {s | |Nv p (t 0) s| ≤ R} < ⊤) {b : ℝ → ℂ} (hb : Continuous b)
    (hb' : HasCompactSupport b) (n : ℕ) (ξ : ℕ → ℝ) :
    ∫ x, b (Bv p V S₀ β x (t 0)) * ∏ i ∈ Finset.range n, Complex.exp (Complex.I *
        (ξ i * (Bv p V S₀ β x (t (i + 1)) - Bv p V S₀ β x (t i)) : ℝ)) ∂Q.prod W₀ =
      (∏ i ∈ Finset.range n, Complex.exp ((-(ξ i ^ 2 / 2 * (t (i + 1) - t i)) : ℝ))) *
        ∫ s, b (Nv p (t 0) s) *
          ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s) ∂Q := by
  have hB := measurable_Bv (p := p) (V := V) (S₀ := S₀) hβm hβc
  have hT2 : ∀ᵐ x ∂Q.prod W₀, S₀ ≤ Tx V x.1 := Measure.quasiMeasurePreserving_fst.ae hT
  have hint : Integrable (fun x : RayPath × Ω₀ => b (Nv p (t 0) x.1) *
      ∏ i ∈ Finset.range n, Complex.exp (Complex.I *
        (ξ i * (Bv p V S₀ β x (t (i + 1)) - Bv p V S₀ β x (t i)) : ℝ))) (Q.prod W₀) := by
    refine ((integrable_b hf hb hb').comp_fst W₀).mul_bdd (c := 1) ?_
      (Eventually.of_forall fun x => ?_)
    · refine Measurable.aestronglyMeasurable (Finset.measurable_fun_prod _ fun i _ => ?_)
      have h1 := hB (t (i + 1))
      have h2 := hB (t i)
      fun_prop
    · rw [norm_prod]
      refine (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have e1 : ∫ x, b (Bv p V S₀ β x (t 0)) * ∏ i ∈ Finset.range n, Complex.exp (Complex.I *
        (ξ i * (Bv p V S₀ β x (t (i + 1)) - Bv p V S₀ β x (t i)) : ℝ)) ∂Q.prod W₀ =
      ∫ x, b (Nv p (t 0) x.1) * ∏ i ∈ Finset.range n, Complex.exp (Complex.I *
        (ξ i * (Bv p V S₀ β x (t (i + 1)) - Bv p V S₀ β x (t i)) : ℝ)) ∂Q.prod W₀ := by
    refine integral_congr_ae ?_
    filter_upwards [hT2] with x hx
    rw [Bv_of_le (h0.trans hx)]
  rw [e1, integral_prod _ hint, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hT] with s hs
  rw [integral_const_mul, integral_fiber hβ hs ht n ξ]
  ring

omit hβ in
theorem measurable_path :
    Measurable fun (x : RayPath × Ω₀) (q : ℚ) => Bv p V S₀ β x q :=
  Measurable.of_eval fun q => measurable_Bv hβm hβc q

omit hβ [SFinite Q] in
theorem path_finite (hT : ∀ᵐ s ∂Q, S₀ ≤ Tx V s) {q : ℚ} (hq : (q : ℝ) ≤ S₀) {R : ℝ}
    (hf : Q {s | |Nv p q s| ≤ R} < ⊤) :
    (Q.prod W₀).map (fun x (q : ℚ) => Bv p V S₀ β x q) {y | |y q| ≤ R} < ⊤ := by
  rw [Measure.map_apply (measurable_path hβm hβc)
    (measurableSet_le (by fun_prop) measurable_const)]
  refine lt_of_le_of_lt (measure_mono_ae (t := {s | |Nv p q s| ≤ R} ×ˢ univ) ?_) ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hT] with x hx h
    refine ⟨?_, trivial⟩
    have h' : |Bv p V S₀ β x q| ≤ R := h
    rwa [Bv_of_le (hq.trans hx)] at h'
  · rw [Measure.prod_prod, measure_univ, mul_one]; exact hf

/-- **The law of the continued centre value is determined by the stopped exponentials.** -/
theorem pathLaw_eq {S₁ : ℝ} (hS : S₁ ≤ S₀) (hT : ∀ᵐ s ∂Q, S₀ ≤ Tx V s)
    (hT' : ∀ᵐ s ∂Q', S₀ ≤ Tx V s)
    (hf : ∀ S ≤ S₁, ∀ R : ℝ, Q {s | |Nv p S s| ≤ R} < ⊤)
    (hf' : ∀ S ≤ S₁, ∀ R : ℝ, Q' {s | |Nv p S s| ≤ R} < ⊤)
    (h : ∀ b : ℝ → ℂ, Continuous b → HasCompactSupport b → ∀ (n : ℕ) (t ξ : ℕ → ℝ),
      Monotone t → t 0 ≤ S₁ →
        ∫ s, b (Nv p (t 0) s) *
          ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s) ∂Q =
        ∫ s, b (Nv p (t 0) s) *
          ∏ i ∈ Finset.range n, capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s) ∂Q') :
    (Q.prod W₀).map (fun x (q : ℚ) => Bv p V S₀ β x q) =
      (Q'.prod W₀).map (fun x (q : ℚ) => Bv p V S₀ β x q) := by
  have hp := measurable_path (p := p) (V := V) (S₀ := S₀) hβm hβc
  refine path_ext (S₁ := S₁) (fun q hq R => path_finite hβm hβc hT (hq.trans hS) (hf q hq R))
    (fun q hq R => path_finite hβm hβc hT' (hq.trans hS) (hf' q hq R)) ?_
  intro b hb hb' n t ξ ht h0
  have ht' : Monotone fun i => (t i : ℝ) := fun i j hij => Rat.cast_le.2 (ht hij)
  have hm : Measurable fun y : ℚ → ℝ => b (y (t 0)) * ∏ i ∈ Finset.range n,
      Complex.exp (Complex.I * (ξ i * (y (t (i + 1)) - y (t i)) : ℝ)) := by
    have := hb.measurable
    refine (by fun_prop : Measurable fun y : ℚ → ℝ => b (y (t 0))).mul
      (Finset.measurable_fun_prod _ fun i _ => ?_)
    fun_prop
  rw [integral_map hp.aemeasurable hm.aestronglyMeasurable,
    integral_map hp.aemeasurable hm.aestronglyMeasurable]
  rw [integral_exp_Bv hβ hβm hβc hT ht' (h0.trans hS) (hf _ h0) hb hb' n ξ,
    integral_exp_Bv hβ hβm hβc hT' ht' (h0.trans hS) (hf' _ h0) hb hb' n ξ,
    h b hb hb' n (fun i => (t i : ℝ)) ξ ht' h0]

end Law

end Brown

/-- A Brownian motion with continuous paths. -/
theorem exists_brown : ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (W₀ : Measure Ω₀)
    (_ : IsProbabilityMeasure W₀) (β : ℝ≥0 → Ω₀ → ℝ), IsPreBrownianReal β W₀ ∧
      (∀ t, Measurable (β t)) ∧ ∀ ω, Continuous (β · ω) := by
  obtain ⟨Ω, mΩ, P, hP, F, B, hB, hc, -⟩ := InteractingSLE.OneForce.exists_filteredBrownian
  exact ⟨Ω, mΩ, P, hP, B, hB.1.toIsPreBrownianReal, fun t => (hB.2.1 t).mono (F.le t) le_rfl, hc⟩

end IGBlueprint.Lib.N22_1Noise
