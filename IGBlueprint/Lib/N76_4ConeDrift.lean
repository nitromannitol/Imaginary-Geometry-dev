import IGBlueprint.Lib.N76_4ConeSphere
import IGBlueprint.S76WeldingData
import QuantumZipper.Proofs.Probability.BMExistence

/-! The Brownian motion with drift conditioned to stay positive, as the norm of a Brownian motion of `ℝ³`
with a constant drift. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N76_4Cone

open IGBlueprint

/-! ### The Wiener measure on continuous paths -/

/-- A Wiener measure on the continuous paths, carried by the locally Hölder ones. -/
theorem exists_wiener : ∃ μ : Measure C(ℝ≥0, ℝ), IsProbabilityMeasure μ ∧
    IsPreBrownianReal (fun t (a : C(ℝ≥0, ℝ)) => a t) μ ∧
    ∀ T : ℝ≥0, ∀ᵐ a ∂μ, ∃ n : ℕ, ∀ s ≤ T, ∀ t ≤ T, |a s - a t| ≤ n * dist s t ^ (2 / 5 : ℝ) := by
  obtain ⟨B0, hB0⟩ := QuantumZipper.BMExist.exists_isBrownianReal_stdP
  have h := hB0.toIsPreBrownianReal
  set B := h.mk B0 with hBdef
  have hB : IsPreBrownianReal B _ := h.congr fun t => (h.mk_ae_eq t).symm
  let path : (ℕ → ℝ) → C(ℝ≥0, ℝ) := fun ω => ⟨fun t => B t ω, h.continuous_mk ω⟩
  have hpath : Measurable path := ContinuousMap.measurable_iff_eval.2 fun t => h.measurable_mk t
  have hP := h.isGaussianProcess.isProbabilityMeasure
  refine ⟨_, (Measure.isProbabilityMeasure_map_iff hpath.aemeasurable).2 hP, ⟨fun I => ?_⟩, fun T => ?_⟩
  · have hm : Measurable fun a : C(ℝ≥0, ℝ) => I.restrict fun t => a t :=
      Measurable.of_eval fun i => ContinuousMap.measurable_eval _
    refine ⟨hm.aemeasurable, ?_⟩
    rw [Measure.map_map hm hpath]
    exact (hB.hasLaw I).map_eq
  · have hmeas : MeasurableSet {a : C(ℝ≥0, ℝ) | ∃ n : ℕ, ∀ s ≤ T, ∀ t ≤ T,
        |a s - a t| ≤ n * dist s t ^ (2 / 5 : ℝ)} := by
      rw [setOf_exists]
      refine MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_
      simp only [setOf_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le ((continuous_eval_const s).sub (continuous_eval_const t)).abs
          continuous_const
    rw [ae_map_iff hpath.aemeasurable hmeas]
    refine ae_of_all _ fun ω => ?_
    set f : ℝ≥0 → ℝ := fun t => B t ω with hf
    have hfc : Continuous f := h.continuous_mk ω
    have hloc : ∀ x : ℝ≥0, ∃ U ∈ 𝓝 x, ∃ C : ℝ≥0, HolderOnWith C (2 / 5) f U := fun x =>
      h.memHolder_mk ω x (2 / 5) (by positivity) (by
        rw [← NNReal.coe_lt_coe]; norm_num)
    choose U hU C hC using hloc
    have hK : IsCompact (Iic T) := by
      rw [← Icc_bot]; exact isCompact_Icc
    obtain ⟨F, hF⟩ := hK.elim_nhds_subcover' (fun x _ => interior (U x))
      (fun x _ => interior_mem_nhds.2 (hU x))
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (ι := F) (c := fun x => interior (U x.1.1)) hK
      (fun _ => isOpen_interior) (by
        intro y hy
        obtain ⟨x, hx, hy'⟩ := mem_iUnion₂.1 (hF hy)
        exact mem_iUnion.2 ⟨⟨x, hx⟩, hy'⟩)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hfc.continuousOn
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (show (0 : ℝ≥0) ≤ T from zero_le))
    set C0 : ℝ := (∑ x ∈ F, (C x.1 : ℝ)) + 2 * M / δ ^ (2 / 5 : ℝ)
    obtain ⟨n, hn⟩ := exists_nat_ge C0
    refine ⟨n, fun s hs t ht => ?_⟩
    have hd : 0 ≤ dist s t ^ (2 / 5 : ℝ) := Real.rpow_nonneg dist_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hn hd)
    change |f s - f t| ≤ C0 * dist s t ^ (2 / 5 : ℝ)
    have hsum : 0 ≤ ∑ x ∈ F, (C x.1 : ℝ) := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
    have hδ' : 0 < δ ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hδ _
    by_cases hst : dist s t < δ
    · obtain ⟨x, hx⟩ := hleb s hs
      have h1 : s ∈ U x.1.1 := interior_subset (hx (mem_ball_self hδ))
      have h2 : t ∈ U x.1.1 := interior_subset (hx (by rwa [mem_ball, dist_comm]))
      have h3 := (hC x.1.1).dist_le h1 h2
      rw [Real.dist_eq] at h3
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ hd)
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      exact Finset.single_le_sum (f := fun x : Iic T => (C x.1 : ℝ)) (fun _ _ => NNReal.coe_nonneg _) x.2
    · have h1 : |f s - f t| ≤ 2 * M := by
        have a := hM s hs
        have b := hM t ht
        rw [Real.norm_eq_abs] at a b
        exact (abs_sub _ _).trans (by linarith)
      refine h1.trans ?_
      have h2 : δ ^ (2 / 5 : ℝ) ≤ dist s t ^ (2 / 5 : ℝ) :=
        Real.rpow_le_rpow hδ.le (not_lt.1 hst) (by norm_num)
      have h3 : 2 * M = 2 * M / δ ^ (2 / 5 : ℝ) * δ ^ (2 / 5 : ℝ) := (div_mul_cancel₀ _ hδ'.ne').symm
      rw [h3]
      exact mul_le_mul (le_add_of_nonneg_left hsum) h2 hδ'.le (add_nonneg hsum (by positivity))

/-- The Wiener measure. -/
def wm : Measure C(ℝ≥0, ℝ) := exists_wiener.choose

instance : IsProbabilityMeasure wm := exists_wiener.choose_spec.1

theorem wm_pre : IsPreBrownianReal (fun t (a : C(ℝ≥0, ℝ)) => a t) wm := exists_wiener.choose_spec.2.1

theorem wm_holder (T : ℝ≥0) : ∀ᵐ a ∂wm, ∃ n : ℕ, ∀ s ≤ T, ∀ t ≤ T, |a s - a t| ≤ n * dist s t ^ (2 / 5 : ℝ) :=
  exists_wiener.choose_spec.2.2 T

theorem wm_brownian : IsBrownianReal (fun t (a : C(ℝ≥0, ℝ)) => a t) wm :=
  ⟨wm_pre, ae_of_all _ fun a => a.continuous⟩

/-! ### Three coordinates with a drift -/

abbrev Om := Fin 3 → C(ℝ≥0, ℝ)

def pm : Measure Om := Measure.pi fun _ => wm

instance : IsProbabilityMeasure pm := by unfold pm; infer_instance

/-- The three-dimensional Brownian motion with drift `m` in the first direction. -/
def Y (m : ℝ) (t : ℝ≥0) (ω : Om) : E := WithLp.toLp 2 (fun i => ω i t) + (m * t) • e

def R (m : ℝ) (t : ℝ≥0) (ω : Om) : ℝ := ‖Y m t ω‖

theorem measurable_Y (m : ℝ) (t : ℝ≥0) : Measurable (Y m t) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
    (Measurable.of_eval fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))).add_const _

theorem measurable_R (m : ℝ) (t : ℝ≥0) : Measurable (R m t) := (measurable_Y m t).norm

theorem continuous_Y (m : ℝ) (ω : Om) : Continuous fun t => Y m t ω :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => (ω i).continuous)).add
    ((continuous_const.mul NNReal.continuous_coe).smul continuous_const)

/-- The radial process as a path. -/
def Xp (m : ℝ) (ω : Om) : C(ℝ≥0, ℝ) := ⟨fun t => R m t ω, (continuous_Y m ω).norm⟩

theorem measurable_Xp (m : ℝ) : Measurable (Xp m) :=
  ContinuousMap.measurable_iff_eval.2 fun t => measurable_R m t

/-! ### The increment -/

/-- The paths up to time `s`. -/
def past (s : ℝ≥0) (ω : Om) : Fin 3 → Iic s → ℝ := fun i u => ω i u.1

def incr (s t : ℝ≥0) (ω : Om) : Fin 3 → ℝ := fun i => ω i (s + t) - ω i s

theorem measurable_past (s : ℝ≥0) : Measurable (past s) :=
  Measurable.of_eval fun i => Measurable.of_eval fun u =>
    (ContinuousMap.measurable_eval u.1).comp (measurable_pi_apply i)

theorem measurable_incr (s t : ℝ≥0) : Measurable (incr s t) :=
  Measurable.of_eval fun i => ((ContinuousMap.measurable_eval (s + t)).comp (measurable_pi_apply i)).sub
    ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i))

theorem incr_past (s t : ℝ≥0) : pm.map (fun ω => (incr s t ω, past s ω)) =
    (Measure.pi fun _ : Fin 3 => gaussianReal 0 t).prod (pm.map (past s)) := by
  let g : C(ℝ≥0, ℝ) → ℝ := fun a => a (s + t) - a s
  let h : C(ℝ≥0, ℝ) → Iic s → ℝ := fun a u => a u.1
  have hg : Measurable g := (ContinuousMap.measurable_eval (s + t)).sub (ContinuousMap.measurable_eval s)
  have hh : Measurable h := Measurable.of_eval fun u => ContinuousMap.measurable_eval u.1
  have hind : IndepFun g h wm :=
    (wm_pre.indepFun_shift s).comp (φ := fun f : ℝ≥0 → ℝ => f t) (ψ := id) (measurable_pi_apply t) measurable_id
  have hlaw : wm.map g = gaussianReal 0 t := ((wm_pre.shift s).hasLaw_eval t).map_eq
  have h1 : wm.map (fun a => (g a, h a)) = (gaussianReal 0 t).prod (wm.map h) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hg.aemeasurable hh.aemeasurable).1 hind, hlaw]
  have hph : IsProbabilityMeasure (wm.map h) := (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 inferInstance
  have h2 : pm.map (past s) = Measure.pi fun _ : Fin 3 => wm.map h := by
    unfold pm
    exact Measure.pi_map_pi (f := fun _ => h) fun _ => hh.aemeasurable
  have h3 : pm.map (fun ω i => (g (ω i), h (ω i))) =
      Measure.pi fun _ : Fin 3 => (gaussianReal 0 t).prod (wm.map h) := by
    unfold pm
    have : ∀ _ : Fin 3, SigmaFinite (wm.map fun a => (g a, h a)) := fun _ => by rw [h1]; infer_instance
    rw [Measure.pi_map_pi (f := fun _ a => (g a, h a)) fun _ => (hg.prodMk hh).aemeasurable]
    exact congrArg _ (funext fun _ => h1)
  have h4 := measurePreserving_arrowProdEquivProdArrow ℝ (Iic s → ℝ) (Fin 3)
    (fun _ => gaussianReal 0 t) fun _ => wm.map h
  have hm : Measurable fun ω : Om => fun i => (g (ω i), h (ω i)) :=
    Measurable.of_eval fun i => (hg.prodMk hh).comp (measurable_pi_apply i)
  rw [h2, ← h4.map_eq, ← h3, Measure.map_map h4.measurable hm]
  rfl

/-! ### The Gaussian density -/

theorem lintegral_pi_prod : ∀ (n : ℕ) (g : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (g i)) →
    ∫⁻ v : Fin n → ℝ, ∏ i, g i (v i) = ∏ i, ∫⁻ x, g i x := by
  intro n
  induction n with
  | zero =>
      intro g _
      simp [volume_pi, Measure.pi_of_empty]
  | succ n ih =>
      intro g hg
      have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm _
      have hm : Measurable fun v : Fin (n + 1) → ℝ => ∏ i, g i (v i) :=
        Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)
      have hm' : Measurable fun v : Fin n → ℝ => ∏ i, g i.succ (v i) :=
        Finset.measurable_prod _ fun i _ => (hg i.succ).comp (measurable_pi_apply i)
      rw [← h.lintegral_comp hm, Fin.prod_univ_succ, ← ih (fun i => g i.succ) fun i => hg i.succ,
        Measure.volume_eq_prod, ← lintegral_prod_mul (hg 0).aemeasurable hm'.aemeasurable]
      refine lintegral_congr fun p => ?_
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

/-- The normalization of the Gaussian density of `ℝ³` of variance `t`. -/
def cg (t : ℝ) : ℝ := ((Real.sqrt (2 * π * t)) ^ 3)⁻¹

theorem cg_pos {t : ℝ} (ht : 0 < t) : 0 < cg t := by
  have : 0 < Real.sqrt (2 * π * t) := Real.sqrt_pos.2 (by positivity)
  unfold cg; positivity

theorem lintegral_gauss {t : ℝ≥0} (ht : 0 < t) {Φ : E → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ v, Φ (WithLp.toLp 2 v) ∂(Measure.pi fun _ : Fin 3 => gaussianReal 0 t) =
      ∫⁻ z : E, ENNReal.ofReal (cg t * Real.exp (-‖z‖ ^ 2 / (2 * t))) * Φ z := by
  have htne : t ≠ 0 := ht.ne'
  have hd : (Measure.pi fun _ : Fin 3 => gaussianReal 0 t) =
      volume.withDensity fun v : Fin 3 → ℝ => ∏ i, gaussianPDF 0 t (v i) := by
    have : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 t)) := by
      rw [← gaussianReal_of_var_ne_zero 0 htne]; infer_instance
    rw [gaussianReal_of_var_ne_zero 0 htne]
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have h1 : ∀ v : Fin 3 → ℝ, (univ.pi s).indicator (fun v => ∏ i, gaussianPDF 0 t (v i)) v =
        ∏ i, (s i).indicator (gaussianPDF 0 t) (v i) := fun v => by
      by_cases h : v ∈ univ.pi s
      · rw [indicator_of_mem h]
        exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i (mem_univ i)) _).symm
      · rw [indicator_of_notMem h]
        obtain ⟨i, hi⟩ : ∃ i, v i ∉ s i := by simpa [Set.mem_univ_pi] using h
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
    simp_rw [h1]
    rw [lintegral_pi_prod 3 _ fun i => (measurable_gaussianPDF 0 t).indicator (hs i)]
    exact Finset.prod_congr rfl fun i _ => by rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]
  have hF : Measurable fun z : E => ENNReal.ofReal (cg t * Real.exp (-‖z‖ ^ 2 / (2 * t))) * Φ z :=
    Measurable.mul (by fun_prop) hΦ
  have htoLp := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable
  have hp : Measurable fun v : Fin 3 → ℝ => ∏ i, gaussianPDF 0 t (v i) :=
    Finset.measurable_prod _ fun i _ => (measurable_gaussianPDF 0 t).comp (measurable_pi_apply i)
  rw [hd, lintegral_withDensity_eq_lintegral_mul _ hp (g := fun v => Φ (WithLp.toLp 2 v)) (hΦ.comp htoLp),
    ← (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp hF]
  refine lintegral_congr fun v => ?_
  simp only [Pi.mul_apply]
  congr 1
  unfold gaussianPDF gaussianPDFReal cg
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity, Finset.prod_mul_distrib, ← Real.exp_sum,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, EuclideanSpace.norm_sq_eq]
  congr 3
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- The density of the step of duration `t`. -/
def pd (m t : ℝ) (z : E) : ℝ≥0∞ := ENNReal.ofReal (cg t * Real.exp (-‖z - (m * t) • e‖ ^ 2 / (2 * t)))

theorem measurable_pd (m t : ℝ) : Measurable (pd m t) := by unfold pd; fun_prop

/-- The paths at time `s`, read from the past. -/
def Yp (m : ℝ) (s : ℝ≥0) (x : Fin 3 → Iic s → ℝ) : E := WithLp.toLp 2 (fun i => x i ⟨s, self_mem_Iic⟩) + (m * s) • e

theorem Yp_past (m : ℝ) (s : ℝ≥0) (ω : Om) : Yp m s (past s ω) = Y m s ω := rfl

theorem measurable_Yp (m : ℝ) (s : ℝ≥0) : Measurable (Yp m s) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
    (Measurable.of_eval fun i => (measurable_pi_apply _).comp (measurable_pi_apply i))).add_const _

/-- **The increment formula.** -/
theorem step_increment (m : ℝ) (s : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) {F : (Fin 3 → Iic s → ℝ) → ℝ≥0∞}
    (hF : Measurable F) {Φ : E → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, F (past s ω) * Φ (Y m (s + t) ω) ∂pm =
      ∫⁻ ω, F (past s ω) * ∫⁻ y, pd m t (y - Y m s ω) * Φ y ∂volume ∂pm := by
  have htoLp := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable
  let H : (Fin 3 → ℝ) × (Fin 3 → Iic s → ℝ) → ℝ≥0∞ := fun q =>
    F q.2 * Φ (Yp m s q.2 + WithLp.toLp 2 q.1 + (m * t) • e)
  have hH : Measurable H := (hF.comp measurable_snd).mul
    (hΦ.comp ((((measurable_Yp m s).comp measurable_snd).add (htoLp.comp measurable_fst)).add_const _))
  have h1 : ∀ ω, F (past s ω) * Φ (Y m (s + t) ω) = H (incr s t ω, past s ω) := fun ω => by
    have : Y m (s + t) ω = Y m s ω + WithLp.toLp 2 (incr s t ω) + (m * t) • e := by
      have hv : WithLp.toLp 2 (fun i => ω i (s + t)) =
          WithLp.toLp 2 (fun i => ω i s) + WithLp.toLp 2 (incr s t ω) := by
        rw [← WithLp.toLp_add]
        exact congrArg _ (funext fun i => by simp [incr])
      unfold Y
      rw [hv, NNReal.coe_add, mul_add, add_smul]
      abel
    rw [this]; rfl
  have hP : IsProbabilityMeasure (pm.map (past s)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_past s).aemeasurable).2 inferInstance
  have h2 : ∫⁻ x, F x * ∫⁻ y, pd m t (y - Yp m s x) * Φ y ∂volume ∂(pm.map (past s)) =
      ∫⁻ ω, F (past s ω) * ∫⁻ y, pd m t (y - Y m s ω) * Φ y ∂volume ∂pm := by
    have hm : Measurable fun x => F x * ∫⁻ y, pd m t (y - Yp m s x) * Φ y ∂volume := by
      refine hF.mul (Measurable.lintegral_prod_right' (f := fun q : (Fin 3 → Iic s → ℝ) × E =>
        pd m t (q.2 - Yp m s q.1) * Φ q.2) ?_)
      exact ((measurable_pd m t).comp (measurable_snd.sub ((measurable_Yp m s).comp measurable_fst))).mul
        (hΦ.comp measurable_snd)
    rw [lintegral_map hm (measurable_past s)]
    exact lintegral_congr fun ω => by rw [Yp_past]
  simp_rw [h1]
  rw [← lintegral_map hH ((measurable_incr s t).prodMk (measurable_past s)), incr_past,
    lintegral_prod_symm' _ hH, ← h2]
  refine lintegral_congr fun x => ?_
  have hz : Measurable fun z : E => Φ (Yp m s x + z + (m * t) • e) :=
    hΦ.comp ((measurable_const.add measurable_id).add_const _)
  simp only [H]
  rw [lintegral_const_mul (F x) (f := fun v => Φ (Yp m s x + WithLp.toLp 2 v + (m * t) • e)) (hz.comp htoLp),
    lintegral_gauss ht (Φ := fun z => Φ (Yp m s x + z + (m * t) • e)) hz]
  congr 1
  rw [← lintegral_sub_right_eq_self (μ := volume) (fun z : E =>
    ENNReal.ofReal (cg t * Real.exp (-‖z‖ ^ 2 / (2 * (t : ℝ)))) * Φ (Yp m s x + z + (m * t) • e))
    (Yp m s x + (m * t) • e)]
  refine lintegral_congr fun y => ?_
  unfold pd
  rw [sub_sub]
  congr 2
  abel

theorem ae_zero : ∀ᵐ ω ∂pm, ∀ i, ω i 0 = 0 := by
  have h : ∀ᵐ a ∂wm, a 0 = 0 := by
    have hl := wm_pre.hasLaw_eval 0
    rw [gaussianReal_zero_var] at hl
    have : ∀ᵐ x ∂(wm.map fun a : C(ℝ≥0, ℝ) => a 0), x = 0 := by
      rw [hl.map_eq]; simp
    exact ae_of_ae_map (ContinuousMap.measurable_eval 0).aemeasurable this
  refine ae_all_iff.2 fun i => ?_
  unfold pm
  exact (measurePreserving_eval (fun _ : Fin 3 => wm) i).quasiMeasurePreserving.ae h

theorem ae_Y_zero (m : ℝ) : ∀ᵐ ω ∂pm, Y m 0 ω = 0 := by
  filter_upwards [ae_zero] with ω h
  have : (fun i => ω i 0) = 0 := funext h
  simp [Y, this]

/-- The law of the position at a positive time. -/
theorem lintegral_Y (m : ℝ) {t : ℝ≥0} (ht : 0 < t) {Φ : E → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (Y m t ω) ∂pm = ∫⁻ y, pd m t y * Φ y := by
  have h := step_increment m 0 ht (F := fun _ => 1) measurable_const hΦ
  simp only [one_mul, zero_add] at h
  rw [h]
  have : ∀ᵐ ω ∂pm, ∫⁻ y, pd m t (y - Y m 0 ω) * Φ y ∂volume = ∫⁻ y, pd m t y * Φ y := by
    filter_upwards [ae_Y_zero m] with ω hω
    simp only [hω, sub_zero]
  rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]

theorem lintegral_pd (m : ℝ) {t : ℝ≥0} (ht : 0 < t) (x : E) : ∫⁻ y, pd m t (y - x) = 1 := by
  rw [lintegral_sub_right_eq_self (μ := volume) (pd m t) x]
  have h := lintegral_Y m ht (Φ := fun _ => 1) measurable_const
  simpa using h.symm

end IGBlueprint.Lib.N76_4Cone
