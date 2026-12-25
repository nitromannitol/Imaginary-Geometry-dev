import MoT.S03F3A
import MoT.S03F3Def

/-!
# F3, part B: the laws of the radial path and of the modes

`radLaw v` and `modeLaw v n` are Gaussian paths with the stated covariances; stationarity; a law on paths is
given by its covariance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F3
open S03F1

/-! ## Laws on paths -/

theorem gpath_map {M : Type} [MeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    {F : M → C(ℝ, ℝ)} (hF : Measurable F) {c : ℝ → ℝ → ℝ}
    (hg : IsGaussianProcess (fun (t : ℝ) ω => F ω t) P) (hm : ∀ t, ∫ ω, F ω t ∂P = 0)
    (hc : ∀ s t, cov[fun ω => F ω s, fun ω => F ω t; P] = c s t)
    (hcont : Continuous fun p : ℝ × ℝ => c p.1 p.2)
    (hgrow : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, c t t ≤ (C * (1 + |t|)) ^ 2) : GPath (P.map F) c := by
  have hprob : IsProbabilityMeasure (P.map F) := inferInstance
  refine ⟨hprob, ⟨fun I => ?_⟩, fun t => ?_, fun s t => ?_, hcont, hgrow⟩
  · have hr : Measurable fun X : C(ℝ, ℝ) => I.restrict fun t => X t :=
      measurable_pi_iff.2 fun i => measurable_coord _
    refine ⟨hr.aemeasurable, ?_⟩
    have e := Measure.map_map (μ := P) hr hF
    show IsGaussian ((P.map F).map fun X : C(ℝ, ℝ) => I.restrict fun t => X t)
    rw [e]
    exact (hg.hasGaussianLaw I).isGaussian_map
  · rw [integral_map hF.aemeasurable (measurable_coord t).aestronglyMeasurable]; exact hm t
  · rw [covariance_map (measurable_coord s).aestronglyMeasurable (measurable_coord t).aestronglyMeasurable
      hF.aemeasurable]
    exact hc s t

/-- A law on `C(ℝ, ℝ)` is given by its finite marginals. -/
theorem path_ext {μ ν : Measure C(ℝ, ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ I : Finset ℝ, μ.map (fun X => I.restrict fun t => X t) =
      ν.map (fun X => I.restrict fun t => X t)) : μ = ν := by
  let ev : C(ℝ, ℝ) → ℝ → ℝ := fun X t => X t
  have hev : Measurable ev := measurable_pi_iff.2 measurable_coord
  have hmap : μ.map ev = ν.map ev := by
    have h1 : IsProbabilityMeasure (μ.map ev) := inferInstance
    have h2 : IsProbabilityMeasure (ν.map ev) := inferInstance
    refine IsProjectiveLimit.unique (P := fun I : Finset ℝ => (μ.map ev).map I.restrict)
      (fun I => rfl) fun I => ?_
    show (ν.map ev).map I.restrict = (μ.map ev).map I.restrict
    rw [Measure.map_map (Finset.measurable_restrict I) hev, Measure.map_map (Finset.measurable_restrict I) hev]
    exact (h I).symm
  have hsig : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ, ℝ)) ≤
      MeasurableSpace.comap ev MeasurableSpace.pi := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun x => ?_
    rintro s ⟨T, hT, rfl⟩
    exact ⟨(fun f => f x) ⁻¹' T, measurable_pi_apply x hT, rfl⟩
  ext s hs
  obtain ⟨T, hT, rfl⟩ := hsig s hs
  rw [← Measure.map_apply hev hT, hmap, Measure.map_apply hev hT]

theorem GPath.ext {μ ν : Measure C(ℝ, ℝ)} {c : ℝ → ℝ → ℝ} (H : GPath μ c) (H' : GPath ν c) : μ = ν := by
  have := H.prob
  have := H'.prob
  refine path_ext fun I => ?_
  exact QuantumZipper.WedgeRes.map_eq_of_gaussian_vec (U := fun (i : I) (X : C(ℝ, ℝ)) => X i)
    (V := fun (i : I) (X : C(ℝ, ℝ)) => X i) (H.gauss.hasGaussianLaw I) (H'.gauss.hasGaussianLaw I)
    (fun i => measurable_coord _) (fun i => measurable_coord _) (fun i => H.memLp _) (fun i => H'.memLp _)
    (fun i => H.mean _) (fun i => H'.mean _) fun i j => by rw [H.cov, H'.cov]

/-! ## The covariances -/

/-- Two-sided Brownian motion of rate `v`. -/
def covB (v s t : ℝ) : ℝ := v / 2 * (|s| + |t| - |s - t|)

/-- The `n`-th mode. -/
def covO (v : ℝ) (n : ℕ) (s t : ℝ) : ℝ := v / n * Real.exp (-(n * |s - t|))

theorem measurable_pathMap {M : Type} [MeasurableSpace M] {F : M → C(ℝ, ℝ)}
    (h : ∀ t, Measurable fun ω => F ω t) : Measurable F := ContinuousMap.measurable_iff_eval.2 h

theorem measurable_modePath (v : ℝ) (n : ℕ) : Measurable (modePath v n) := by
  refine measurable_pathMap fun t => ?_
  show Measurable fun w : HalfPath => √(v / n) * (Real.exp (-(n * t)) * w (Real.exp (2 * (n * t))).toNNReal)
  exact ((ContinuousMap.measurable_eval _).const_mul _).const_mul _

theorem measurable_radPath (v : ℝ) : Measurable (radPath v) := by
  refine measurable_pathMap fun t => ?_
  have h1 : ∀ s : ℝ≥0, Measurable fun b : TwoSided => b.1 s := fun s =>
    (ContinuousMap.measurable_eval s).comp measurable_fst
  have h2 : ∀ s : ℝ≥0, Measurable fun b : TwoSided => b.2.1 0 s := fun s =>
    (ContinuousMap.measurable_eval s).comp ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))
  exact (((h1 _).sub (h1 _)).add ((h2 _).sub (h2 _))).const_mul _

theorem gpath_mode {v : ℝ} (hv : 0 ≤ v) {n : ℕ} (hn : 0 < n) : GPath (modeLaw v n) (covO v n) := by
  have hB : IsPreBrownianReal (fun t (b : HalfPath) => b t) wiener := isWiener_wiener.toIsPreBrownianReal
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hvn : 0 ≤ v / n := by positivity
  have e : ∀ (w : HalfPath) (t : ℝ), modePath v n w t =
      (√(v / n) * Real.exp (-(n * t))) * w (Real.exp (2 * (n * t))).toNNReal := fun w t => by
    show √(v / n) * (Real.exp (-(n * t)) * w (Real.exp (2 * (n * t))).toNNReal) = _
    ring
  refine gpath_map (measurable_modePath v n) ?_ (fun t => ?_) (fun s t => ?_) ?_ ⟨√(v / n), by positivity, fun t => ?_⟩
  · have := (hB.isGaussianProcess.comp_right fun t : ℝ => (Real.exp (2 * (n * t))).toNNReal).smul
      fun t => √(v / n) * Real.exp (-(n * t))
    refine this.congr fun t => Eventually.of_forall fun w => ?_
    simp [e, smul_eq_mul]
  · simp only [e]; rw [integral_const_mul, hB.integral_eval, mul_zero]
  · simp only [e]
    rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_fun_eval]
    unfold covO
    rw [NNReal.coe_min, Real.coe_toNNReal _ (Real.exp_pos _).le, Real.coe_toNNReal _ (Real.exp_pos _).le]
    have h1 : √(v / n) * √(v / n) = v / n := Real.mul_self_sqrt hvn
    rcases le_total s t with h | h
    · rw [min_eq_left (Real.exp_le_exp.2 (by nlinarith)), abs_of_nonpos (by linarith)]
      calc _ = (√(v / n) * √(v / n)) * (Real.exp (-(n * s)) * Real.exp (-(n * t)) * Real.exp (2 * (n * s))) := by ring
        _ = _ := by rw [h1, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    · rw [min_eq_right (Real.exp_le_exp.2 (by nlinarith)), abs_of_nonneg (by linarith)]
      calc _ = (√(v / n) * √(v / n)) * (Real.exp (-(n * s)) * Real.exp (-(n * t)) * Real.exp (2 * (n * t))) := by ring
        _ = _ := by rw [h1, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  · unfold covO; fun_prop
  · unfold covO
    rw [mul_pow, Real.sq_sqrt hvn]
    simp only [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact le_mul_of_one_le_right hvn (one_le_pow₀ (by linarith [abs_nonneg t]))

/-! ## The radial path -/

theorem gauss_comp {M N : Type} [MeasurableSpace M] [MeasurableSpace N] {P : Measure M} {P' : Measure N}
    {f : N → M} (hf : MeasurePreserving f P' P) {E : Type} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [MeasurableSpace E] {X : M → E} (hX : HasGaussianLaw X P) :
    HasGaussianLaw (fun ω => X (f ω)) P' := by
  have ha : AEMeasurable X (P'.map f) := by rw [hf.map_eq]; exact hX.aemeasurable
  refine ⟨ha.comp_measurable hf.measurable, ?_⟩
  have e : P'.map (fun ω => X (f ω)) = P.map X := by
    rw [← hf.map_eq, AEMeasurable.map_map_of_aemeasurable ha hf.measurable.aemeasurable]; rfl
  rw [e]; exact hX.isGaussian_map

theorem isGaussianProcess_add {M N T : Type} [MeasurableSpace M] [MeasurableSpace N] {P : Measure M}
    {P' : Measure N} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : T → M → ℝ} {Y : T → N → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P') :
    IsGaussianProcess (fun t (p : M × N) => X t p.1 + Y t p.2) (P.prod P') := by
  refine ⟨fun I => ?_⟩
  have h1 : HasGaussianLaw (fun p : M × N => I.restrict fun t => X t p.1) (P.prod P') :=
    gauss_comp measurePreserving_fst (hX.hasGaussianLaw I)
  have h2 : HasGaussianLaw (fun p : M × N => I.restrict fun t => Y t p.2) (P.prod P') :=
    gauss_comp measurePreserving_snd (hY.hasGaussianLaw I)
  have hi : IndepFun (fun p : M × N => I.restrict fun t => X t p.1)
      (fun p : M × N => I.restrict fun t => Y t p.2) (P.prod P') :=
    indepFun_prod₀ (hX.hasGaussianLaw I).aemeasurable (hY.hasGaussianLaw I).aemeasurable
  exact (hi.hasGaussianLaw h1 h2).add

theorem cov_congr {M : Type} [MeasurableSpace M] {P : Measure M} {X X' Y Y' : M → ℝ} (h : X =ᵐ[P] X')
    (h' : Y =ᵐ[P] Y') : cov[X, Y; P] = cov[X', Y'; P] := by
  unfold covariance
  rw [integral_congr_ae h, integral_congr_ae h']
  refine integral_congr_ae ?_
  filter_upwards [h, h'] with ω a b
  rw [a, b]

/-- One half of the radial path. -/
def halfB (v : ℝ) (σ : ℝ) (t : ℝ) (w : HalfPath) : ℝ := √v * (w (σ * t).toNNReal - w 0)

theorem halfB_law (v σ : ℝ) (hv : 0 ≤ v) : IsGaussianProcess (halfB v σ) wiener ∧
    (∀ t, MemLp (halfB v σ t) 2 wiener) ∧ (∀ t, ∫ w, halfB v σ t w ∂wiener = 0) ∧
    ∀ s t, cov[halfB v σ s, halfB v σ t; wiener] = v * min (max (σ * s) 0) (max (σ * t) 0) := by
  have hB : IsPreBrownianReal (fun t (b : HalfPath) => b t) wiener := isWiener_wiener.toIsPreBrownianReal
  have h0 : ∀ᵐ w : HalfPath ∂wiener, w 0 = 0 := hB.eval_zero_ae_eq_zero
  have e : ∀ t, (fun w : HalfPath => √v * w (σ * t).toNNReal) =ᵐ[wiener] halfB v σ t := fun t => by
    filter_upwards [h0] with w hw
    unfold halfB; rw [hw, sub_zero]
  have hG : IsGaussianProcess (halfB v σ) wiener := by
    have := (hB.isGaussianProcess.comp_right fun t : ℝ => (σ * t).toNNReal).smul fun _ => √v
    refine this.congr fun t => ?_
    filter_upwards [e t] with w hw
    rw [← hw]; rfl
  refine ⟨hG, fun t => (hG.hasGaussianLaw_eval t).memLp_two, fun t => ?_, fun s t => ?_⟩
  · rw [← integral_congr_ae (e t), integral_const_mul, hB.integral_eval, mul_zero]
  · rw [← cov_congr (e s) (e t), covariance_const_mul_left, covariance_const_mul_right,
      hB.covariance_fun_eval, ← mul_assoc, Real.mul_self_sqrt hv]
    rfl

theorem radPath_eq (v : ℝ) (b : TwoSided) (t : ℝ) :
    radPath v b t = halfB v 1 t b.1 + halfB v (-1) t (b.2.1 0) := by
  show √v * ((b.1 t.toNNReal - b.1 0) + (b.2.1 0 (-t).toNNReal - b.2.1 0 0)) = _
  unfold halfB; rw [one_mul, neg_one_mul]; ring

theorem twoSided_pair : MeasurePreserving (fun b : TwoSided => (b.1, b.2.1 0)) twoSided (wiener.prod wiener) := by
  have h1 : MeasurePreserving (fun q : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => q.1 0)
      ((Measure.pi fun _ => wiener).prod (Measure.pi fun _ => wiener)) wiener :=
    (measurePreserving_eval (fun _ : Fin 3 => wiener) 0).comp measurePreserving_fst
  exact (MeasurePreserving.id wiener).prod h1

theorem covB_eq (v s t : ℝ) : v * min (max (1 * s) 0) (max (1 * t) 0) +
    v * min (max (-1 * s) 0) (max (-1 * t) 0) = covB v s t := by
  unfold covB
  rw [one_mul, one_mul, neg_one_mul, neg_one_mul]
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht <;>
    rcases le_total s t with h | h
  all_goals
    simp only [abs_of_nonneg, abs_of_nonpos, hs, ht, h, max_eq_left, max_eq_right, neg_nonpos, neg_nonneg,
      min_eq_left, min_eq_right, neg_le_neg_iff, sub_nonneg, sub_nonpos, min_self]
    first
      | ring1
      | (rw [show s = 0 by linarith, show t = 0 by linarith]; ring1)

theorem gpath_rad {v : ℝ} (hv : 0 ≤ v) : GPath (radLaw v) (covB v) := by
  obtain ⟨g1, m1, z1, c1⟩ := halfB_law v 1 hv
  obtain ⟨g2, m2, z2, c2⟩ := halfB_law v (-1) hv
  let F : TwoSided → HalfPath × HalfPath := fun b => (b.1, b.2.1 0)
  have hF : MeasurePreserving F twoSided (wiener.prod wiener) := twoSided_pair
  have p1 : MeasurePreserving (fun b : TwoSided => b.1) twoSided wiener :=
    (measurePreserving_fst (μ := wiener) (ν := wiener)).comp hF
  have p2 : MeasurePreserving (fun b : TwoSided => b.2.1 0) twoSided wiener :=
    (measurePreserving_snd (μ := wiener) (ν := wiener)).comp hF
  have l1 : ∀ t, MemLp (fun b : TwoSided => halfB v 1 t b.1) 2 twoSided := fun t =>
    (m1 t).comp_measurePreserving p1
  have l2 : ∀ t, MemLp (fun b : TwoSided => halfB v (-1) t (b.2.1 0)) 2 twoSided := fun t =>
    (m2 t).comp_measurePreserving p2
  have meas : ∀ σ t, Measurable (halfB v σ t) := fun σ t =>
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).const_mul _
  have i1 : ∀ {f : HalfPath → ℝ}, Measurable f → ∫ b : TwoSided, f b.1 ∂twoSided = ∫ w, f w ∂wiener :=
    fun hf => by rw [← p1.map_eq, integral_map p1.measurable.aemeasurable hf.aestronglyMeasurable]
  have i2 : ∀ {f : HalfPath → ℝ}, Measurable f → ∫ b : TwoSided, f (b.2.1 0) ∂twoSided = ∫ w, f w ∂wiener :=
    fun hf => by rw [← p2.map_eq, integral_map p2.measurable.aemeasurable hf.aestronglyMeasurable]
  have hind : ∀ s t, IndepFun (fun b : TwoSided => halfB v 1 s b.1)
      (fun b : TwoSided => halfB v (-1) t (b.2.1 0)) twoSided := fun s t =>
    (indepFun_prod (μ := wiener)
      (ν := (Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener))
      (meas 1 s) (Y := fun q => halfB v (-1) t (q.1 0))
      ((meas (-1) t).comp ((measurable_pi_apply 0).comp measurable_fst)))
  refine gpath_map (measurable_radPath v) ?_ (fun t => ?_) (fun s t => ?_) ?_ ⟨v + 1, by positivity, fun t => ?_⟩
  · have hg := isGaussianProcess_add g1 g2
    refine ⟨fun I => ?_⟩
    have := gauss_comp hF (hg.hasGaussianLaw I)
    refine this.congr (Eventually.of_forall fun b => ?_)
    funext i
    exact (radPath_eq v b i).symm
  · simp only [radPath_eq]
    rw [integral_add ((l1 t).integrable one_le_two) ((l2 t).integrable one_le_two), i1 (meas _ _),
      i2 (meas _ _), z1, z2, add_zero]
  · simp only [radPath_eq]
    have l3 : MemLp (fun b : TwoSided => halfB v 1 t b.1 + halfB v (-1) t (b.2.1 0)) 2 twoSided :=
      (l1 t).add (l2 t)
    rw [covariance_fun_add_left (l1 s) (l2 s) l3,
      covariance_fun_add_right (l1 s) (l1 t) (l2 t), covariance_fun_add_right (l2 s) (l1 t) (l2 t),
      (hind s t).covariance_eq_zero (l1 s) (l2 t), covariance_comm (fun b : TwoSided => halfB v (-1) s (b.2.1 0)),
      (hind t s).covariance_eq_zero (l1 t) (l2 s), add_zero, zero_add, ← covB_eq, ← c1, ← c2]
    congr 1
    · conv_rhs => rw [← p1.map_eq]
      rw [covariance_map (meas _ _).aestronglyMeasurable (meas _ _).aestronglyMeasurable p1.measurable.aemeasurable]
      rfl
    · conv_rhs => rw [← p2.map_eq]
      rw [covariance_map (meas _ _).aestronglyMeasurable (meas _ _).aestronglyMeasurable p2.measurable.aemeasurable]
      rfl
  · unfold covB; fun_prop
  · unfold covB
    rw [sub_self, abs_zero]
    nlinarith [abs_nonneg t, mul_nonneg hv (abs_nonneg t), mul_nonneg hv hv,
      mul_nonneg (mul_nonneg hv hv) (abs_nonneg t), sq_nonneg (|t|), mul_nonneg hv (sq_nonneg (|t|)),
      mul_nonneg (mul_nonneg hv hv) (sq_nonneg (|t|))]

theorem radLaw_zero (v : ℝ) : ∀ᵐ X ∂radLaw v, X 0 = 0 := by
  have hs : MeasurableSet {X : C(ℝ, ℝ) | X 0 = 0} := measurable_coord 0 (measurableSet_singleton 0)
  refine (ae_map_iff (measurable_radPath v).aemeasurable hs).2 (Eventually.of_forall fun b => ?_)
  show √v * ((b.1 (0 : ℝ).toNNReal - b.1 0) + (b.2.1 0 (-(0 : ℝ)).toNNReal - b.2.1 0 0)) = 0
  simp

/-- The modes are stationary. -/
theorem mode_shift {v : ℝ} (hv : 0 ≤ v) {n : ℕ} (hn : 0 < n) (b : ℝ) :
    (modeLaw v n).map (fun X => X.comp ⟨fun x => x + b, by fun_prop⟩) = modeLaw v n := by
  have H := gpath_mode hv hn
  have := H.prob
  refine GPath.ext (c := covO v n) (gpath_map (measurable_pathMap fun t => measurable_coord (t + b))
    (H.gauss.comp_right fun t => t + b) (fun t => H.mean _) (fun s t => ?_) H.cont H.grow) H
  refine (H.cov (s + b) (t + b)).trans ?_
  unfold covO; rw [add_sub_add_right_eq_sub]

end MoT.S03F3
