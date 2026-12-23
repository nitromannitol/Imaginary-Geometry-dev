import IGBlueprint.Lib.ExtZhanIto

/-! # The stopped Itô formula in expectation form -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open InteractingSLE (IsFilteredBrownianReal)
open InteractingSLE.Ito (itoGen)
open scoped NNReal

namespace IGBlueprint.Lib.ExtZhan

theorem measurable_integral_of_cont {α : Type*} [MeasurableSpace α] {f : α → ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hc : ∀ a, ContinuousOn (f a) (Icc 0 T))
    (hm : ∀ s ∈ Icc (0 : ℝ) T, Measurable fun a => f a s) :
    Measurable fun a => ∫ s in (0 : ℝ)..T, f a s := by
  let g : ℝ → α → ℝ := fun s a => f a (projIcc 0 T hT s)
  have hg : Measurable (Function.uncurry g) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun a => ?_) fun s => hm _ (projIcc 0 T hT s).2
    exact (continuousOn_iff_continuous_domRestrict.1 (hc a)).comp continuous_projIcc
  have h1 : (fun a => ∫ s in (0 : ℝ)..T, f a s) = fun a => ∫ s, g s a ∂(volume.restrict (Ioc 0 T)) := by
    funext a
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [g, projIcc_of_mem hT (Ioc_subset_Icc_self hs)]
  rw [h1]
  exact (hg.stronglyMeasurable.integral_prod_left).measurable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {κ : ℝ} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {ι : Type} [Fintype ι]

theorem Alive.contOn_Xv {W : ℝ → ℝ} (h : Alive W) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    ContinuousOn (Xv W x) (Ici 0) :=
  continuousOn_pi.2 fun i => h.contOn (hx i)

theorem Alive.contOn_comp {W : ℝ → ℝ} (h : Alive W) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {R : (ι → ℝ) → ℝ} (hR : ContinuousOn R {y | ∀ i, 0 < y i}) :
    ContinuousOn (fun s => R (Xv W x s)) (Ici 0) :=
  hR.comp (h.contOn_Xv hx) fun _ hs i => h.X_pos (hx i) hs

/-- The accumulated rate. -/
def acc (W : ℝ → ℝ) (x : ι → ℝ) (R : (ι → ℝ) → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, R (Xv W x s)

theorem Alive.contOn_acc {W : ℝ → ℝ} (h : Alive W) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {R : (ι → ℝ) → ℝ} (hR : ContinuousOn R {y | ∀ i, 0 < y i}) :
    ContinuousOn (acc W x R) (Ici 0) :=
  Alive.contOn_primitive (h.contOn_comp hx hR)

theorem continuous_nn {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    Continuous fun t : ℝ≥0 => f t :=
  hf.comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg

theorem Frame.measurable_Xv (fr : Frame κ P 𝓕 B) {x : ι → ℝ} (hx : ∀ i, 0 < x i) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => Xv (drive κ B ω) x t :=
  @Measurable.of_eval Ω ι (fun _ => ℝ) (𝓕 t) _ _ fun i => fr.measurable_X (hx i) t

theorem measurable_comp_contOn {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β]
    {f : α → β} (hf : Measurable f) {S : Set β} (hfS : ∀ a, f a ∈ S)
    {R : β → ℝ} (hR : ContinuousOn R S) : Measurable fun a => R (f a) := by
  have h1 : Measurable (S.domRestrict R) := (continuousOn_iff_continuous_domRestrict.1 hR).measurable
  exact h1.comp (hf.subtype_mk (h := hfS))

theorem isOpen_pos : IsOpen {y : ι → ℝ | ∀ i, 0 < y i} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

theorem Frame.measurable_comp (fr : Frame κ P 𝓕 B) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {R : (ι → ℝ) → ℝ} (hR : ContinuousOn R {y | ∀ i, 0 < y i}) {s : ℝ} (hs : 0 ≤ s) {t : ℝ≥0}
    (hst : s ≤ t) : Measurable[𝓕 t] fun ω => R (Xv (drive κ B ω) x s) := by
  have h0 : Measurable[𝓕 t] fun ω => Xv (drive κ B ω) x s :=
    (fr.measurable_Xv hx ⟨s, hs⟩).mono (𝓕.mono (show (⟨s, hs⟩ : ℝ≥0) ≤ t from hst)) le_rfl
  have h2 : ∀ ω, Xv (drive κ B ω) x s ∈ {y : ι → ℝ | ∀ i, 0 < y i} :=
    fun ω i => (fr.alive ω).X_pos (hx i) hs
  exact @measurable_comp_contOn Ω (ι → ℝ) (𝓕 t) _ _ _ _ h0 _ h2 _ hR

theorem Frame.measurable_acc (fr : Frame κ P 𝓕 B) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {R : (ι → ℝ) → ℝ} (hR : ContinuousOn R {y | ∀ i, 0 < y i}) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω => acc (drive κ B ω) x R t :=
  @measurable_integral_of_cont Ω (𝓕 t) _ _ t.coe_nonneg
    (fun ω => ((fr.alive ω).contOn_comp hx hR).mono Icc_subset_Ici_self)
    fun _ hs => fr.measurable_comp hx hR hs.1 hs.2

/-- **Stopped Itô formula in expectation.** -/
theorem Frame.ito [Nonempty ι] (fr : Frame κ P 𝓕 B) (hκ : 0 < κ) {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    {F R : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hUp : ∀ y ∈ U, ∀ i, 0 < y i)
    (hF : ContDiffOn ℝ 3 F U) (hR : ContinuousOn R {y | ∀ i, 0 < y i}) {K : Set (ι → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) {T : ℝ≥0} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) (hσT : ∀ ω, σ ω ≤ T)
    (hp : ∀ ω (t : ℝ≥0), t ≤ σ ω → Xv (drive κ B ω) x t ∈ K) :
    Integrable (fun ω => Real.exp (-acc (drive κ B ω) x R (σ ω)) * F (Xv (drive κ B ω) x (σ ω))) P ∧
    Integrable (fun ω => ∫ s in (0 : ℝ)..σ ω, Real.exp (-acc (drive κ B ω) x R s) *
      (gen κ F (Xv (drive κ B ω) x s) - R (Xv (drive κ B ω) x s) * F (Xv (drive κ B ω) x s))) P ∧
    ∫ ω, Real.exp (-acc (drive κ B ω) x R (σ ω)) * F (Xv (drive κ B ω) x (σ ω)) ∂P =
      F x + ∫ ω, (∫ s in (0 : ℝ)..σ ω, Real.exp (-acc (drive κ B ω) x R s) *
        (gen κ F (Xv (drive κ B ω) x s) - R (Xv (drive κ B ω) x s) * F (Xv (drive κ B ω) x s))) ∂P := by
  have hP := fr.bm.isProbabilityMeasure'
  set W : Ω → ℝ → ℝ := fun ω => drive κ B ω with hW
  have hWnn : ∀ ω (t : ℝ≥0), W ω t = √κ * B t ω := fun ω t => by simp [hW, drive]
  have h2c : ContinuousOn (fun y : ι → ℝ => fun i => 2 / y i) {y | ∀ i, 0 < y i} :=
    continuousOn_pi.2 fun i => continuousOn_const.div (continuous_apply i).continuousOn
      fun y hy => (hy i).ne'
  have hKp : K ⊆ {y | ∀ i, 0 < y i} := fun y hy => hUp y (hKU hy)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((h2c.prodMk hR).mono hKp)
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (s := K))
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x (by
    have := hp (Classical.choice (nonempty_of_isProbabilityMeasure P)) 0 zero_le
    rwa [show Xv (drive κ B _) x ((0 : ℝ≥0) : ℝ) = x from
      funext fun i => (fr.alive _).X_zero (hx i)] at this))
  let Λ : ℝ≥0 → Ω → (ι → ℝ) × ℝ := fun t ω =>
    (fun i => Xv (W ω) x t i + W ω t, acc (W ω) x R t)
  let lam : ℝ → Ω → (ι → ℝ) × ℝ := fun s ω =>
    (fun i => 2 / Xv (W ω) x s i, R (Xv (W ω) x s))
  have hposΛ : ∀ ω (t : ℝ≥0), pos ι κ (Λ t ω, B t ω) = Xv (W ω) x t := fun ω t => by
    funext i
    rw [pos_apply]
    simp only [Λ, hWnn]
    ring
  have hlamC : ∀ ω, ContinuousOn (fun s => lam s ω) (Ici 0) := fun ω =>
    (h2c.prodMk hR).comp ((fr.alive ω).contOn_Xv hx) fun _ hs i => (fr.alive ω).X_pos (hx i) hs
  have hlamI : ∀ ω (t : ℝ), 0 ≤ t → IntervalIntegrable (fun s => lam s ω) volume 0 t := fun ω t ht =>
    ((hlamC ω).mono fun s hs => by rw [uIcc_of_le ht] at hs; exact hs.1).intervalIntegrable
  have hΛ0 : ∀ ω, Λ 0 ω = (x, 0) := fun ω => by
    refine Prod.ext (funext fun i => ?_) ?_
    · change X (drive κ B ω) (x i) ((0 : ℝ≥0) : ℝ) + drive κ B ω ((0 : ℝ≥0) : ℝ) = x i
      rw [NNReal.coe_zero, (fr.alive ω).X_zero (hx i), (fr.alive ω).zero, add_zero]
    · simp [Λ, acc]
  have hΛe : ∀ ω (t : ℝ≥0), Λ t ω = Λ 0 ω + ∫ s in (0 : ℝ)..t, lam s ω := by
    intro ω t
    rw [hΛ0]
    have h1 := hlamI ω t t.coe_nonneg
    have ha : (∫ s in (0 : ℝ)..t, lam s ω).1 = ∫ s in (0 : ℝ)..t, (lam s ω).1 :=
      ((ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ).intervalIntegral_comp_comm h1).symm
    have hb : (∫ s in (0 : ℝ)..t, lam s ω).2 = ∫ s in (0 : ℝ)..t, (lam s ω).2 :=
      ((ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ).intervalIntegral_comp_comm h1).symm
    have h1' : IntervalIntegrable (fun s => (lam s ω).1) volume 0 t :=
      ⟨h1.1.fst, h1.2.fst⟩
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [Prod.fst_add, Pi.add_apply]
      rw [ha]
      have hc : (∫ s in (0 : ℝ)..t, (lam s ω).1) i = ∫ s in (0 : ℝ)..t, (lam s ω).1 i :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).intervalIntegral_comp_comm h1').symm
      rw [hc]
      simp only [Λ, lam, Xv]
      rw [(fr.alive ω).X_eq (hx i) t.coe_nonneg]
      ring
    · simp only [Prod.snd_add, zero_add]
      rw [hb]
      rfl
  have hcΛ : ∀ ω, Continuous fun t => Λ t ω := fun ω => by
    refine Continuous.prodMk (continuous_pi fun i => ?_) ?_
    · exact (continuous_nn ((fr.alive ω).contOn (hx i))).add
        ((fr.alive ω).cont.comp NNReal.continuous_coe)
    · exact continuous_nn ((fr.alive ω).contOn_acc hx hR)
  have hΛm : ∀ t, Measurable[𝓕 t] fun ω => Λ (min t (σ ω)) ω := by
    intro t
    have h1 : ∀ i, StronglyMeasurable[𝓕 t] fun ω => (Λ (min t (σ ω)) ω).1 i := fun i =>
      Semimart.stronglyAdapted_stop (f := fun s ω => (Λ s ω).1 i)
        (fun s => (((fr.measurable_X (hx i) s).add (fr.measurable_drive le_rfl)) :
          Measurable[𝓕 s] _).stronglyMeasurable)
        (fun ω => (continuous_apply i).comp (continuous_fst.comp (hcΛ ω))) hσ t
    have h2 : StronglyMeasurable[𝓕 t] fun ω => (Λ (min t (σ ω)) ω).2 :=
      Semimart.stronglyAdapted_stop (f := fun s ω => (Λ s ω).2)
        (fun s => (fr.measurable_acc hx hR s).stronglyMeasurable)
        (fun ω => continuous_snd.comp (hcΛ ω)) hσ t
    have h3 : Measurable[𝓕 t] fun ω => (Λ (min t (σ ω)) ω).1 :=
      @Measurable.of_eval Ω ι (fun _ => ℝ) (𝓕 t) _ _ fun i => (h1 i).measurable
    exact Measurable.prodMk h3 h2.measurable
  have hlamb : ∀ ω (s : ℝ), 0 ≤ s → s ≤ σ ω → ‖lam s ω‖ ≤ C := fun ω s hs0 hs =>
    hC _ (hp ω ⟨s, hs0⟩ hs)
  have hInt : ∀ ω (t : ℝ≥0), t ≤ σ ω → ‖∫ s in (0 : ℝ)..t, lam s ω‖ ≤ C * T := by
    intro ω t ht
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun s hs => ?_).trans ?_
    · rw [uIoc_of_le t.coe_nonneg] at hs
      exact hlamb ω s hs.1.le (hs.2.trans ht)
    · rw [sub_zero, abs_of_nonneg t.coe_nonneg]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht.trans (hσT ω)) hC0
  -- the compact set in Itô coordinates
  set C₁ := ‖((x, 0) : (ι → ℝ) × ℝ)‖ + C * T with hC₁
  set C₂ := (C₁ + C') / √κ with hC₂
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  let K' : Set (((ι → ℝ) × ℝ) × ℝ) := pos ι κ ⁻¹' K ∩ (closedBall 0 C₁ ×ˢ closedBall 0 C₂)
  have hK' : IsCompact K' :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_left
      (hK.isClosed.preimage (pos ι κ).continuous)
  have hΛK : ∀ ω (t : ℝ≥0), t ≤ σ ω → (Λ t ω, B t ω) ∈ K' := by
    intro ω t ht
    have h1 : ‖Λ t ω‖ ≤ C₁ := by
      rw [hΛe, hΛ0]
      exact (norm_add_le _ _).trans (add_le_add_right (hInt ω t ht) _)
    refine ⟨by rw [mem_preimage, hposΛ]; exact hp ω t ht, ?_, ?_⟩
    · simpa using h1
    · rw [mem_closedBall, dist_zero_right, hC₂, le_div_iff₀ hsκ, Real.norm_eq_abs]
      have h2 : √κ * B t ω = (Λ t ω).1 i₀ - Xv (W ω) x t i₀ := by
        simp only [Λ, hWnn]; ring
      have h3 : |(Λ t ω).1 i₀| ≤ C₁ :=
        (norm_le_pi_norm (Λ t ω).1 i₀).trans ((norm_fst_le _).trans h1)
      have h4 : |Xv (W ω) x t i₀| ≤ C' :=
        (norm_le_pi_norm (Xv (W ω) x t) i₀).trans (hC' _ (hp ω t ht))
      calc |B t ω| * √κ = |√κ * B t ω| := by rw [abs_mul, abs_of_pos hsκ, mul_comm]
        _ ≤ C₁ + C' := by rw [h2]; exact (abs_sub _ _).trans (add_le_add h3 h4)
  have hU' : IsOpen (pos ι κ ⁻¹' U) := hU.preimage (pos ι κ).continuous
  have hobs : ContDiffOn ℝ 3 (obs κ F) (pos ι κ ⁻¹' U) := by
    refine ContDiffOn.mul (by fun_prop) ?_
    exact hF.comp (pos ι κ).contDiff.contDiffOn fun q hq => hq
  have hmart := InteractingSLE.Ito.martingale_itoLocalized fr.bm fr.cont hU' hobs hK'
    (fun q hq => hKU hq.1) hσ hΛm (fun ω => hlamI ω _ (σ ω).coe_nonneg) (fun ω t _ => hΛe ω t)
    (Kb := C * T) (fun ω => by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := σ ω)
        (f := fun s => ‖lam s ω‖) (C := C) fun s hs => by
          rw [uIoc_of_le (σ ω).coe_nonneg] at hs
          rw [norm_norm]; exact hlamb ω s hs.1.le hs.2
      rw [sub_zero, abs_of_nonneg (σ ω).coe_nonneg] at h1
      exact (le_abs_self _).trans (h1.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hσT ω) hC0))) hΛK
  have hobsv : ∀ ω (t : ℝ≥0), obs κ F (Λ t ω, B t ω) =
      Real.exp (-acc (W ω) x R t) * F (Xv (W ω) x t) := fun ω t => by
    simp only [obs, hposΛ]; rfl
  have hgen : ∀ ω (t : ℝ≥0), t ≤ σ ω → (∫ s in (0 : ℝ)..t,
      itoGen (obs κ F) (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω)) =
      ∫ s in (0 : ℝ)..t, Real.exp (-acc (W ω) x R s) *
        (gen κ F (Xv (W ω) x s) - R (Xv (W ω) x s) * F (Xv (W ω) x s)) := by
    intro ω t ht
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    have hsn : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ hs.1
    have hle : s.toNNReal ≤ σ ω := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht
    beta_reduce
    rw [itoGen_obs hκ.le hU hF (by rw [hposΛ]; exact hKU (hp ω _ hle)), hposΛ, hsn]
    simp only [Λ, lam, gen, hsn]
    congr 1
    rw [show (fun i => 2 / Xv (W ω) x s i) = fun i => 2 / Xv (W ω) x s i from rfl]
    ring
  have hm := hmart
  have hTσ : ∀ ω, min T (σ ω) = σ ω := fun ω => min_eq_right (hσT ω)
  have hMT : (fun ω => obs κ F (Λ (min T (σ ω)) ω, B (min T (σ ω)) ω) -
      ∫ s in (0 : ℝ)..(min T (σ ω) : ℝ≥0), itoGen (obs κ F) (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω)) =
      fun ω => Real.exp (-acc (W ω) x R (σ ω)) * F (Xv (W ω) x (σ ω)) -
        ∫ s in (0 : ℝ)..σ ω, Real.exp (-acc (W ω) x R s) *
          (gen κ F (Xv (W ω) x s) - R (Xv (W ω) x s) * F (Xv (W ω) x s)) := by
    funext ω
    rw [hTσ, hobsv, hgen ω _ le_rfl]
  have hiT := hm.integrable T
  rw [hMT] at hiT
  obtain ⟨CF, hCF⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono hKU)
  have hAm : AEStronglyMeasurable
      (fun ω => Real.exp (-acc (W ω) x R (σ ω)) * F (Xv (W ω) x (σ ω))) P := by
    have h1 : Measurable fun ω => Λ (σ ω) ω := by
      have := (hΛm T).mono (𝓕.le T) le_rfl
      simpa only [hTσ] using this
    have h2 : Measurable fun ω => Xv (W ω) x (σ ω) := by
      have hBσ : StronglyMeasurable[𝓕 T] fun ω => B (min T (σ ω)) ω :=
        Semimart.stronglyAdapted_stop (f := B) (fun s => (fr.bm.2.1 s).stronglyMeasurable) fr.cont hσ T
      have hBσ' : Measurable fun ω => B (σ ω) ω := by
        have := hBσ.measurable.mono (𝓕.le T) le_rfl
        simpa only [hTσ] using this
      have := (pos ι κ).continuous.measurable.comp (h1.prodMk hBσ')
      rw [show (fun ω => Xv (W ω) x (σ ω)) = pos ι κ ∘ fun ω => (Λ (σ ω) ω, B (σ ω) ω) from
        funext fun ω => (hposΛ ω (σ ω)).symm]
      exact this
    have h3 := measurable_comp_contOn h2 (fun ω => hp ω _ le_rfl)
      (hF.continuousOn.mono hKU)
    exact ((Real.measurable_exp.comp h1.snd.neg).mul h3).aestronglyMeasurable
  have hAi : Integrable (fun ω => Real.exp (-acc (W ω) x R (σ ω)) * F (Xv (W ω) x (σ ω))) P := by
    refine Integrable.of_bound hAm (Real.exp (C * T) * CF) (ae_of_all _ fun ω => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (hCF _ (hp ω _ le_rfl)) (norm_nonneg _)
      (Real.exp_pos _).le
    have h1 := hInt ω (σ ω) le_rfl
    have h2 : acc (W ω) x R (σ ω) = (∫ s in (0 : ℝ)..(σ ω), lam s ω).2 := by
      have := congrArg Prod.snd (hΛe ω (σ ω))
      rw [hΛ0] at this
      simpa [Λ] using this
    rw [h2]
    exact (neg_le_abs _).trans ((norm_snd_le _).trans h1)
  have hBi := hAi.sub hiT
  have hBe : (fun ω => Real.exp (-acc (W ω) x R (σ ω)) * F (Xv (W ω) x (σ ω))) -
      (fun ω => Real.exp (-acc (W ω) x R (σ ω)) * F (Xv (W ω) x (σ ω)) -
        ∫ s in (0 : ℝ)..σ ω, Real.exp (-acc (W ω) x R s) *
          (gen κ F (Xv (W ω) x s) - R (Xv (W ω) x s) * F (Xv (W ω) x s))) =
      fun ω => ∫ s in (0 : ℝ)..σ ω, Real.exp (-acc (W ω) x R s) *
          (gen κ F (Xv (W ω) x s) - R (Xv (W ω) x s) * F (Xv (W ω) x s)) := by
    funext ω; simp
  rw [hBe] at hBi
  refine ⟨hAi, hBi, ?_⟩
  have he := hm.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  simp only [setIntegral_univ] at he
  have h0 : (fun ω => obs κ F (Λ (min 0 (σ ω)) ω, B (min 0 (σ ω)) ω) -
      ∫ s in (0 : ℝ)..(min 0 (σ ω) : ℝ≥0), itoGen (obs κ F) (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω)) =
      fun _ => F x := by
    funext ω
    rw [min_eq_left zero_le, hobsv]
    simp only [NNReal.coe_zero, acc, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
      one_mul, sub_zero]
    congr 1
    exact funext fun i => (fr.alive ω).X_zero (hx i)
  rw [h0, hMT, integral_const, probReal_univ, one_smul, integral_sub hAi hBi] at he
  linarith

end IGBlueprint.Lib.ExtZhan
