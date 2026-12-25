/-
# Theorem 1.9: the Itô step for a force point inside the domain

If the mean of the field at one point, which contains the arguments and the logarithms of the
singularity at `zs`, and its square minus the conformal radius clock are continuous local
martingales, then the driving function minus the force terms minus the drift of the singularity is
a continuous local martingale with quadratic variation `κ t`.
-/
import IGBlueprint.Lib.PrintedR4AMeanMart
import InteractingSLE.Spec.Sec2.T26PvIto
import IGBlueprint.Lib.PrintedR4AStopped
import IGBlueprint.Lib.PrintedR4AStoppedResidual

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper Complex
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open InteractingSLE InteractingSLE.Ito InteractingSLE.Coupling InteractingSLE.Sec2
  InteractingSLE.Sec2.T26Pv

/-! ### An Itô function with one finite variation coordinate subtracted from the mean -/

section Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `((y, s), x) ↦ (y, x - s)`. -/
def shiftL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : (E × ℝ) × ℝ →L[ℝ] E × ℝ :=
  ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ (E × ℝ) ℝ)).prod
    (ContinuousLinearMap.snd ℝ (E × ℝ) ℝ -
      (ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ (E × ℝ) ℝ))

@[simp] theorem shiftL_apply (p : (E × ℝ) × ℝ) : shiftL E p = (p.1.1, p.2 - p.1.2) := rfl

theorem partials_shift {G : E × ℝ → ℝ} {O : Set (E × ℝ)} (hO : IsOpen O) (hG : ContDiffOn ℝ 3 G O)
    {p : (E × ℝ) × ℝ} (hp : shiftL E p ∈ O) :
    (∀ (v : E) (s : ℝ), partialFst (G ∘ shiftL E) p (v, s) =
        partialFst G (shiftL E p) v - s * partialSnd G (shiftL E p)) ∧
      partialSnd (G ∘ shiftL E) p = partialSnd G (shiftL E p) ∧
      partialSndSnd (G ∘ shiftL E) p = partialSndSnd G (shiftL E p) := by
  have hOp : IsOpen (shiftL E ⁻¹' O) := hO.preimage (shiftL E).continuous
  have hdiff : DifferentiableOn ℝ G O := hG.differentiableOn (by norm_num)
  have hd : ∀ q ∈ shiftL E ⁻¹' O,
      HasFDerivAt (G ∘ shiftL E) ((fderiv ℝ G (shiftL E q)).comp (shiftL E)) q := fun q hq =>
    ((hdiff.differentiableAt (hO.mem_nhds hq)).hasFDerivAt).comp q (shiftL E).hasFDerivAt
  have h01 : shiftL E ((0 : E × ℝ), (1 : ℝ)) = ((0 : E), (1 : ℝ)) := by simp
  refine ⟨fun v s => ?_, ?_, ?_⟩
  · have hv : shiftL E ((v, s), (0 : ℝ)) = (v, (0 : ℝ)) + (-s) • ((0 : E), (1 : ℝ)) := by
      simp
    unfold partialFst partialSnd
    rw [(hd p hp).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    rw [hv, map_add, map_smul, smul_eq_mul]
    ring
  · unfold partialSnd
    rw [(hd p hp).fderiv, ContinuousLinearMap.comp_apply, h01]
  · have he : fderiv ℝ (G ∘ shiftL E) =ᶠ[𝓝 p] fun q =>
        ((ContinuousLinearMap.compL ℝ ((E × ℝ) × ℝ) (E × ℝ) ℝ).flip (shiftL E))
          (fderiv ℝ G (shiftL E q)) := by
      filter_upwards [hOp.mem_nhds hp] with q hq
      rw [(hd q hq).fderiv]
      rfl
    have hdd : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (shiftL E p)) (shiftL E p) := by
      have h1 : ContDiffOn ℝ 2 (fderiv ℝ G) O := hG.fderiv_of_isOpen hO (by norm_num)
      exact ((h1.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hp)).hasFDerivAt
    have hc := (((ContinuousLinearMap.compL ℝ ((E × ℝ) × ℝ) (E × ℝ) ℝ).flip
      (shiftL E)).hasFDerivAt).comp p (hdd.comp p (shiftL E).hasFDerivAt)
    unfold partialSndSnd
    rw [he.fderiv_eq]
    erw [hc.fderiv]
    show fderiv ℝ (fderiv ℝ G) (shiftL E p) (shiftL E (0, 1)) (shiftL E (0, 1)) = _
    rw [h01]

end Shift

/-! ### Local martingales from stopped martingales -/

theorem isContLocalMartingaleBefore_of_stopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓖 : Filtration ℝ≥0 mΩ} {ζ : Ω → WithTop ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ} (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) {t | (t : WithTop ℝ≥0) < ζ ω})
    (σ : ℕ → Ω → WithTop ℝ≥0) (hσ : ∀ n, IsStoppingTime 𝓖 (σ n))
    (hσζ : ∀ n ω, σ n ω = 0 ∨ σ n ω < ζ ω)
    (hex : ∀ᵐ ω ∂P, ∀ r : ℝ≥0, (r : WithTop ℝ≥0) < ζ ω → ∀ᶠ n in atTop, (r : WithTop ℝ≥0) < σ n ω)
    (hm : ∀ n, Martingale (stoppedProcess X (σ n)) 𝓖 P) :
    IsContLocalMartingaleBefore 𝓖 P ζ X := by
  refine ⟨hc, σ, hσ, hσζ, hex, fun n => ?_⟩
  have hA : MeasurableSet[𝓖 0] {ω | 0 < σ n ω} := by
    have h : MeasurableSet[𝓖 0] {ω | σ n ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)} := (hσ n) 0
    have e : {ω | 0 < σ n ω} = {ω | σ n ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0)}ᶜ := by
      ext ω
      simp only [mem_setOf_eq, mem_compl_iff, not_le, WithTop.coe_zero]
    rw [e]
    exact h.compl
  have e : stoppedProcess (fun t => {ω | 0 < σ n ω}.indicator (X t)) (σ n) =
      fun t => {ω | 0 < σ n ω}.indicator (stoppedProcess X (σ n) t) := by
    funext t ω
    by_cases h : ω ∈ {ω | 0 < σ n ω}
    · simp only [stoppedProcess, indicator_of_mem h]
    · simp only [stoppedProcess, indicator_of_notMem h]
  rw [e]
  refine ⟨fun t => ((hm n).1 t).indicator (𝓖.mono (zero_le : (0 : ℝ≥0) ≤ t) _ hA),
    fun i j hij => ?_⟩
  have hAi : MeasurableSet[𝓖 i] {ω | 0 < σ n ω} := 𝓖.mono (zero_le : (0 : ℝ≥0) ≤ i) _ hA
  filter_upwards [condExp_indicator (m := 𝓖 i) ((hm n).integrable j) hAi,
    (hm n).condExp_ae_eq hij] with ω h1 h2
  rw [h1]
  by_cases h : ω ∈ {ω | 0 < σ n ω}
  · rw [indicator_of_mem h, indicator_of_mem h, h2]
  · rw [indicator_of_notMem h, indicator_of_notMem h]

/-! ### The singular coordinate -/

section Coord

variable {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0} {z zs w₀ : ℂ}

theorem mem_befSw_of_fK_ne_zero (hWc : Continuous (W · ω)) (hz : z ∈ H) (h : fK W z t ω ≠ 0) :
    t ∈ befSw W z ω := by
  have halive : ω ∈ alv W z t := by
    by_contra hc
    exact h (by simp only [fK, hc, ↓reduceIte])
  have hnot := notMem_fwdHull_of_alive (w := fun s => W s ω) (ζ := ⊤) hWc.continuousOn
    (ENNReal.coe_lt_top : (t : ℝ≥0∞) < ⊤) hz halive.2.2
  have hsw : ¬ swallowTime (rpath (W · ω)) z ≤ ENNReal.ofReal (t : ℝ) := fun h' => hnot ⟨hz, h'⟩
  rw [ENNReal.ofReal_coe_nnreal, not_le] at hsw
  exact hsw

/-- The time derivative of the singular part of the mean, along the killed flow. -/
def rateK (α β : ℝ) (W : ℝ≥0 → Ω → ℝ) (zs w₀ : ℂ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  4 * ((fK W w₀ u ω)⁻¹).im * (α * ((fK W zs u ω)⁻¹).re - β * ((fK W zs u ω)⁻¹).im)

/-- The integrand of the singular coordinate at the time `t`. -/
def gateK (α β : ℝ) (W : ℝ≥0 → Ω → ℝ) (zs w₀ : ℂ) (t u : ℝ≥0) (ω : Ω) : ℝ :=
  if fK W w₀ t ω ≠ 0 ∧ fK W zs t ω ≠ 0 then rateK α β W zs w₀ (min u t) ω else 0

/-- The integral of the singular part of the mean. -/
def shiftS (α β : ℝ) (W : ℝ≥0 → Ω → ℝ) (zs w₀ : ℂ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in Ioc 0 t, gateK α β W zs w₀ t u ω ∂clk.measure

theorem continuousOn_rateK (α β : ℝ) (hWc : Continuous (W · ω)) (hzs : zs ∈ H) (hw : w₀ ∈ H) :
    ContinuousOn (fun u => rateK α β W zs w₀ u ω) (befSw W w₀ ω ∩ befSw W zs ω) := by
  have h1 : ContinuousOn (fun u => (fK W w₀ u ω)⁻¹) (befSw W w₀ ω ∩ befSw W zs ω) :=
    ((continuousOn_fK hWc hw).mono inter_subset_left).inv₀ fun u hu => fK_ne_zero hWc hw hu.1
  have h2 : ContinuousOn (fun u => (fK W zs u ω)⁻¹) (befSw W w₀ ω ∩ befSw W zs ω) :=
    ((continuousOn_fK hWc hzs).mono inter_subset_right).inv₀ fun u hu => fK_ne_zero hWc hzs hu.2
  exact (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1)).mul
    ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h2)).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2)))

theorem shiftS_eq (α β : ℝ) (hWc : Continuous (W · ω)) (hzs : zs ∈ H) (hw : w₀ ∈ H)
    (ht : t ∈ befSw W w₀ ω) (hts : t ∈ befSw W zs ω) :
    shiftS α β W zs w₀ t ω = ∫ u in Ioc 0 t, rateK α β W zs w₀ u ω ∂clk.measure := by
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  simp only [gateK]
  rw [if_pos ⟨fK_ne_zero hWc hw ht, fK_ne_zero hWc hzs hts⟩, min_eq_left hu.2]

theorem shiftS_zero (α β : ℝ) : shiftS α β W zs w₀ 0 ω = 0 := by
  simp [shiftS]

theorem singExtra_eq_shiftS (α β : ℝ) (hWc : Continuous (W · ω)) (hW0 : W 0 ω = 0) (hzs : zs ∈ H)
    (hw : w₀ ∈ H) (ht : t ∈ befSw W w₀ ω) (hts : t ∈ befSw W zs ω) :
    singExtra α β (rpath (W · ω)) t zs w₀ = mirrorPart α β zs w₀ + shiftS α β W zs w₀ t ω := by
  have h0 : rpath (W · ω) 0 = 0 := by simpa [rpath] using hW0
  rw [(singExtra_eq_integral α β (continuous_rpath' hWc) h0 t.coe_nonneg
    (Certify2426.mem_diff_fwdHull_of_lt_swallowTime hzs hts)
    (Certify2426.mem_diff_fwdHull_of_lt_swallowTime hw ht)).1,
    shiftS_eq α β hWc hzs hw ht hts, setIntegral_clk_eq_intervalIntegral]
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le t.coe_nonneg] at hx
  simp only [rateK, singRate, fK_toNNReal_of_mem_Icc hw ht hx, fK_toNNReal_of_mem_Icc hzs hts hx]

theorem measurable_rateK {mΩ : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ} (α β : ℝ)
    (hWa : StronglyAdapted 𝓖 W) (hWc : ∀ ω, Continuous (W · ω)) (hzs : zs ∈ H) (hw : w₀ ∈ H)
    (u : ℝ≥0) : Measurable[𝓖 u] (rateK α β W zs w₀ u) := by
  have h1 := (measurable_fK hWa hWc hw u).inv
  have h2 := (measurable_fK hWa hWc hzs u).inv
  exact ((Complex.measurable_im.comp h1).const_mul 4).mul
    (((Complex.measurable_re.comp h2).const_mul α).sub
      ((Complex.measurable_im.comp h2).const_mul β))

theorem measurable_shiftS {mΩ : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ} (α β : ℝ)
    (hWa : StronglyAdapted 𝓖 W) (hWc : ∀ ω, Continuous (W · ω)) (hzs : zs ∈ H) (hw : w₀ ∈ H)
    (t : ℝ≥0) : Measurable[𝓖 t] (shiftS α β W zs w₀ t) := by
  have hA : MeasurableSet[𝓖 t] {ω | fK W w₀ t ω ≠ 0 ∧ fK W zs t ω ≠ 0} :=
    ((measurable_fK hWa hWc hw t) (measurableSet_singleton (0 : ℂ)).compl).inter
      ((measurable_fK hWa hWc hzs t) (measurableSet_singleton (0 : ℂ)).compl)
  have hm : ∀ u, StronglyMeasurable[𝓖 t] (gateK α β W zs w₀ t u) := fun u => by
    have h := (measurable_rateK α β hWa hWc hzs hw (min u t)).mono
      (𝓖.mono (min_le_right u t)) le_rfl
    exact (Measurable.ite hA h measurable_const).stronglyMeasurable
  have hc : ∀ ω, Continuous fun u => gateK α β W zs w₀ t u ω := by
    intro ω
    by_cases h : fK W w₀ t ω ≠ 0 ∧ fK W zs t ω ≠ 0
    · have ht := mem_befSw_of_fK_ne_zero (hWc ω) hw h.1
      have hts := mem_befSw_of_fK_ne_zero (hWc ω) hzs h.2
      have hr := (continuousOn_rateK α β (hWc ω) hzs hw).comp_continuous
        (continuous_id.min continuous_const : Continuous fun u : ℝ≥0 => min u t)
        fun u => ⟨befSw_mono (min_le_right u t) ht, befSw_mono (min_le_right u t) hts⟩
      refine hr.congr fun u => ?_
      simp only [gateK, Function.comp_apply, id]
      rw [if_pos h]
    · have e : (fun u => gateK α β W zs w₀ t u ω) = fun _ => 0 := by
        funext u
        simp only [gateK]
        rw [if_neg h]
      rw [e]
      exact continuous_const
  letI : MeasurableSpace Ω := 𝓖 t
  have hu := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hc hm
  exact (hu.integral_prod_left' (μ := clk.measure.restrict (Ioc 0 t))).measurable

end Coord

/-! ### The Itô step -/

section Main

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The one-point semimartingale argument with a force point inside the domain.**
The state is described up to the stopping time `τ`, and everything is stopped there. -/
theorem isCLMBefore_martProc_sub_drift [IsProbabilityMeasure P] {κ c α β : ℝ} (hκ : 0 < κ)
    {ρ : ι → ℝ} {ε : ι → ℝ} (hε : ∀ j, ε j * ε j = 1) {W : ℝ≥0 → Ω → ℝ} {V : ι → ℝ≥0 → Ω → ℝ}
    (hWc : ∀ ω, Continuous (W · ω)) (hW0 : ∀ ω, W 0 ω = 0) (hWa : StronglyAdapted 𝓖 W)
    (hVc : ∀ ω j, Continuous (V j · ω)) (hVa : ∀ j, StronglyAdapted 𝓖 (V j))
    (hU : ∀ ω j, Monotone fun t => ε j * V j t ω) (hsign : ∀ ω j u, 0 ≤ ε j * (V j u ω - W u ω))
    (hpath : ∀ ω j, MartChar.IsForcePath (W · ω) (V j · ω))
    {zs w₀ : ℂ} (hzs : zs ∈ H) (hw : w₀ ∈ H) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓖 (fun ω => (τ ω : WithTop ℝ≥0)))
    (hζ : ∀ ω (t : ℝ≥0), t ≤ τ ω → t ∈ befSw W w₀ ω)
    (hζs : ∀ ω (t : ℝ≥0), t ≤ τ ω → t ∈ befSw W zs ω)
    {X : ℝ≥0 → Ω → ℝ} (hXf : ∀ ω (t : ℝ≥0), t ≤ τ ω →
      IsMeanFormula κ c ρ W V w₀ (fun t ω => X t ω - singExtra α β (rpath (W · ω)) t zs w₀) ω t)
    (hX : IsContLocalMartingaleBefore 𝓖 P (fun _ => ⊤) (fun t ω => X (min t (τ ω)) ω))
    (hXA : IsContLocalMartingaleBefore 𝓖 P (fun _ => ⊤)
      (fun t ω => X (min t (τ ω)) ω ^ 2 - Aexp W w₀ (min t (τ ω)) ω)) :
    IsContLocalMartingaleBefore 𝓖 P (fun _ => ⊤) (fun t ω => MartChar.martProc ρ W V (min t (τ ω)) ω -
        ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), singularDrift κ α β (rpath (W · ω)) s zs) ∧
      IsContLocalMartingaleBefore 𝓖 P (fun _ => ⊤) (fun t ω => (MartChar.martProc ρ W V (min t (τ ω)) ω -
        ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), singularDrift κ α β (rpath (W · ω)) s zs) ^ 2 -
          κ * (min t (τ ω) : ℝ≥0)) := by
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with he
  set c' : ℝ := c + Real.sqrt κ / 2 * mirrorPart α β zs w₀ with hc'
  set S : ℝ≥0 → Ω → ℝ := shiftS α β W zs w₀ with hSdef
  set X' : ℝ≥0 → Ω → ℝ := fun t ω => X t ω - S t ω with hX'def
  set r : Fin (Fintype.card ι + 1) → ℝ≥0 → Ω → ℝ := fun k t ω =>
    Fin.cases (rateK α β W zs w₀ t ω) (fun _ => 0) k with hrdef
  set Y' : ℝ≥0 → Ω → St ι × ℝ := fun t ω => (Yc W V w₀ t ω, S t ω) with hY'def
  set c2 : Fin (Fintype.card ι + 1) → ℝ≥0 → Ω → St ι × ℝ :=
    fun k t ω => (cF W w₀ ε e k t ω, r k t ω) with hc2def
  set F : (St ι × ℝ) × ℝ → ℝ := drvF κ c' ρ ∘ shiftL (St ι) with hFdef
  set O : Set ((St ι × ℝ) × ℝ) := shiftL (St ι) ⁻¹' dom κ c' ρ with hOdef
  have hdown : ∀ ω (t : ℝ≥0), t ≤ τ ω → ∀ u ≤ t, u ≤ τ ω := fun ω t ht u hu => hu.trans ht
  have hsk : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
  -- the shifted mean is the mean formula of the coupling without the singularity
  have hXf' : ∀ ω (t : ℝ≥0), t ≤ τ ω → IsMeanFormula κ c' ρ W V w₀ X' ω t := by
    intro ω t ht
    have h := hXf ω t ht
    have hs := singExtra_eq_shiftS α β (hWc ω) (hW0 ω) hzs hw (hζ ω t ht) (hζs ω t ht)
    unfold IsMeanFormula at h ⊢
    simp only [hX'def, hSdef, hc'] at h ⊢
    rw [show X t ω - shiftS α β W zs w₀ t ω =
      (X t ω - singExtra α β (rpath (W · ω)) t zs w₀) + mirrorPart α β zs w₀ by rw [hs]; ring, h]
    field_simp
    ring
  have hXf'' : ∀ ω (t : ℝ≥0), t ≤ τ ω → ∀ u ≤ t, IsMeanFormula κ c' ρ W V w₀ X' ω u :=
    fun ω t ht u hu => hXf' ω u (hdown ω t ht u hu)
  have hrc : ∀ k ω, ContinuousOn (r k · ω) (Iic (τ ω)) := by
    intro k ω
    refine Fin.cases ?_ (fun i => ?_) k
    · exact (continuousOn_rateK α β (hWc ω) hzs hw).mono fun t ht => ⟨hζ ω t ht, hζs ω t ht⟩
    · exact continuousOn_const
  have hSc : ∀ ω, ContinuousOn (S · ω) (Iic (τ ω)) := by
    intro ω
    have hclk : Continuous fun t => (clk t : ℝ) := by
      show Continuous fun t => (Ito.GenCont.clockPath id monotone_id continuous_id t : ℝ)
      simp only [Ito.GenCont.clockPath_apply, id]
      exact NNReal.continuous_coe
    have hg : Continuous fun u => r 0 (min u (τ ω)) ω :=
      (hrc 0 ω).comp_continuous (continuous_id.min continuous_const) fun u => min_le_right u (τ ω)
    have hI := Gm2.continuousOn_integral_Ioc_zero clk hclk
      (g := fun u => r 0 (min u (τ ω)) ω) (z := ⊤) hg.continuousOn
    refine (hI.mono fun t _ => WithTop.coe_lt_top t).congr fun t ht => ?_
    refine (shiftS_eq α β (hWc ω) hzs hw (hζ ω t ht) (hζs ω t ht)).trans
      (setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_)
    show r 0 u ω = r 0 (min u (τ ω)) ω
    rw [min_eq_left (hu.2.trans ht)]
  have hXc : ∀ ω, ContinuousOn (X · ω) (Iic (τ ω)) := by
    intro ω
    have h1 : ContinuousOn (X' · ω) (Iic (τ ω)) :=
      ((continuousOn_meanFormula (κ := κ) (c := c') (ρ := ρ) (hWc ω) (fun j => hVc ω j) hw).mono
        fun t ht => hζ ω t ht).congr fun t ht => hXf' ω t ht
    exact (h1.add (hSc ω)).congr fun t _ => by simp [hX'def]
  have hYc : ∀ ω, ContinuousOn (Y' · ω) (Iic (τ ω)) := fun ω =>
    ((continuousOn_Yc (hWc ω) (fun j => hVc ω j) hw).mono fun t ht => hζ ω t ht).prodMk (hSc ω)
  have hcF : ∀ k ω, ContinuousOn (cF W w₀ ε e k · ω) (Iic (τ ω)) := by
    intro k ω
    refine Fin.cases ?_ (fun i => ?_) k
    · exact (continuousOn_cT (hWc ω) hw).mono fun t ht => hζ ω t ht
    · exact continuousOn_const
  have hcc : ∀ k ω, ContinuousOn (c2 k · ω) (Iic (τ ω)) :=
    fun k ω => (hcF k ω).prodMk (hrc k ω)
  have hac : ∀ k ω, ContinuousOn (aF W w₀ (Fintype.card ι) k · ω)
      (Iic (τ ω)) := by
    intro k ω
    refine Fin.cases ?_ (fun i => ?_) k
    · exact (continuousOn_aT (hWc ω) hw).mono fun t ht => hζ ω t ht
    · exact continuousOn_const
  have ha0 : ∀ k ω (u : ℝ≥0), u ≤ τ ω → 0 ≤ aF W w₀ (Fintype.card ι) k u ω := by
    intro k ω u _
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [aF, Fin.cases_zero, aT]; positivity
    · simp [aF]
  have hUc : ∀ k ω, Continuous (Uf V ε hU hVc e k ω) := by
    intro k ω
    refine Fin.cases ?_ (fun i => ?_) k
    · show Continuous fun t => (Ito.GenCont.clockPath id monotone_id continuous_id t : ℝ)
      simp only [Ito.GenCont.clockPath_apply, id]
      exact NNReal.continuous_coe
    · show Continuous fun t => (stj (fun t => ε (e.symm i) * V (e.symm i) t ω) (hU ω _)
        (continuous_mul_path (hVc ω _)) t : ℝ)
      simp only [stj_apply]
      exact continuous_mul_path (hVc ω _)
  have hcFi : ∀ k ω (t : ℝ≥0), t ≤ τ ω →
      IntegrableOn (cF W w₀ ε e k · ω) (Ioc 0 t) (Uf V ε hU hVc e k ω).measure := fun k ω t ht =>
    integrableOn_Ioc_of_continuousOn _ ((hcF k ω).mono fun u hu => hdown ω t ht u hu.2)
  have hri : ∀ k ω (t : ℝ≥0), t ≤ τ ω →
      IntegrableOn (r k · ω) (Ioc 0 t) (Uf V ε hU hVc e k ω).measure := fun k ω t ht =>
    integrableOn_Ioc_of_continuousOn _ ((hrc k ω).mono fun u hu => hdown ω t ht u hu.2)
  -- the integral of the rate, over all integrators
  have hrsum : ∀ (g : ℝ≥0 → Ω → ℝ) ω (t : ℝ≥0),
      ∑ k, ∫ u in Ioc 0 t, r k u ω * g u ω ∂(Uf V ε hU hVc e k ω).measure =
        ∫ u in Ioc 0 t, rateK α β W zs w₀ u ω * g u ω ∂clk.measure := by
    intro g ω t
    rw [Fin.sum_univ_succ]
    simp only [hrdef, Uf, Fin.cases_zero, Fin.cases_succ, zero_mul, integral_zero,
      Finset.sum_const_zero, add_zero]
  have hY : ∀ ω (t : ℝ≥0), t ≤ τ ω → Y' t ω = Y' 0 ω +
      ∑ k, ∫ u in Ioc 0 t, c2 k u ω ∂(Uf V ε hU hVc e k ω).measure := by
    intro ω t ht
    have hp : ∀ k, ∫ u in Ioc 0 t, c2 k u ω ∂(Uf V ε hU hVc e k ω).measure =
        (∫ u in Ioc 0 t, cF W w₀ ε e k u ω ∂(Uf V ε hU hVc e k ω).measure,
          ∫ u in Ioc 0 t, r k u ω ∂(Uf V ε hU hVc e k ω).measure) := fun k =>
      integral_pair (hcFi k ω t ht) (hri k ω t ht)
    simp only [hp]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum]
      exact Yc_eq_add_sum_integral (hWc ω) hw hε hU hVc e (hζ ω t ht)
    · rw [Prod.snd_add, Prod.snd_sum]
      have h := hrsum (fun _ _ => 1) ω t
      simp only [mul_one] at h
      simp only [hY'def, hSdef]
      rw [shiftS_zero, zero_add, h]
      exact shiftS_eq α β (hWc ω) hzs hw (hζ ω t ht) (hζs ω t ht)
  have hA : ∀ ω (t : ℝ≥0), t ≤ τ ω → Aexp W w₀ t ω =
      ∑ k, ∫ u in Ioc 0 t, aF W w₀ (Fintype.card ι) k u ω ∂(Uf V ε hU hVc e k ω).measure :=
    fun ω t ht => Aexp_eq_sum_integral (hWc ω) hw hU hVc e (hζ ω t ht)
  have hdom : ∀ ω (t : ℝ≥0), t ≤ τ ω → (Yc W V w₀ t ω, X' t ω) ∈ dom κ c' ρ :=
    fun ω t ht => mem_dom_Yc hκ (hWc ω) hw (hζ ω t ht) (hXf' ω t ht)
  have hsh : ∀ ω t, shiftL (St ι) (Y' t ω, X t ω) = (Yc W V w₀ t ω, X' t ω) := fun ω t => rfl
  have hOp : ∀ ω (t : ℝ≥0), t ≤ τ ω → (Y' t ω, X t ω) ∈ O := fun ω t ht => by
    show shiftL (St ι) (Y' t ω, X t ω) ∈ dom κ c' ρ
    rw [hsh]
    exact hdom ω t ht
  have hOo : IsOpen O := (isOpen_dom κ c' ρ).preimage (shiftL (St ι)).continuous
  have hFc : ContDiffOn ℝ 3 F O :=
    (contDiffOn_drvF κ c' ρ).comp (shiftL (St ι)).contDiff.contDiffOn (mapsTo_preimage _ _)
  have hYa : ∀ t, Measurable[𝓖 t] (Y' t) := fun t =>
    (measurable_Yc hWa hWc hVa hw t).prodMk (measurable_shiftS α β hWa hWc hzs hw t)
  have hcFa : ∀ k t, Measurable[𝓖 t] (cF W w₀ ε e k t) := by
    intro k t
    refine Fin.cases ?_ (fun i => ?_) k
    · exact measurable_cT hWa hWc hw t
    · exact measurable_const
  have hra : ∀ k t, Measurable[𝓖 t] (r k t) := by
    intro k t
    refine Fin.cases ?_ (fun i => ?_) k
    · exact measurable_rateK α β hWa hWc hzs hw t
    · exact measurable_const
  have hca : ∀ k t, Measurable[𝓖 t] (c2 k t) := fun k t => (hcFa k t).prodMk (hra k t)
  have haa : ∀ k t, Measurable[𝓖 t] (aF W w₀ (Fintype.card ι) k t) := by
    intro k t
    refine Fin.cases ?_ (fun i => ?_) k
    · exact measurable_aT hWa hWc hw t
    · exact measurable_const
  have hUa : ∀ k t, Measurable[𝓖 t] fun ω => Uf V ε hU hVc e k ω t := by
    intro k t
    refine Fin.cases ?_ (fun i => ?_) k
    · exact measurable_const
    · show Measurable[𝓖 t] fun ω => ε (e.symm i) * V (e.symm i) t ω
      exact (hVa (e.symm i) t).measurable.const_mul _
  obtain ⟨h1, h2⟩ := isCLMBefore_top_residual_stopped (P := P) (𝓖 := 𝓖) (F := F) (O := O)
    (X := X) (A := Aexp W w₀) (Y := Y') (U := Uf V ε hU hVc e) (c := c2)
    (a := aF W w₀ (Fintype.card ι)) hτ hOo hFc hX hXA hXc hYc hcc hac ha0 hUc hY hA hOp hYa hca
    haa hUa
  -- the derivatives of `F` at the state
  have hpart : ∀ ω (u : ℝ≥0), u ≤ τ ω →
      (∀ (v : St ι) (s : ℝ), partialFst F (Y' u ω, X u ω) (v, s) =
          partialFst (drvF κ c' ρ) (Yc W V w₀ u ω, X' u ω) v -
            s * partialSnd (drvF κ c' ρ) (Yc W V w₀ u ω, X' u ω)) ∧
        partialSnd F (Y' u ω, X u ω) = partialSnd (drvF κ c' ρ) (Yc W V w₀ u ω, X' u ω) ∧
        partialSndSnd F (Y' u ω, X u ω) =
          partialSndSnd (drvF κ c' ρ) (Yc W V w₀ u ω, X' u ω) := fun ω u hu =>
    partials_shift (isOpen_dom κ c' ρ) (contDiffOn_drvF κ c' ρ) (p := (Y' u ω, X u ω))
      (hOp ω u hu)
  have hcancel : ∀ ω (u : ℝ≥0), u ≤ τ ω →
      rateK α β W zs w₀ u ω * partialSnd (drvF κ c' ρ) (Yc W V w₀ u ω, X' u ω) =
        -singularDrift κ α β (rpath (W · ω)) u zs := by
    intro ω u hu
    have hd := hdom ω u hu
    have hst := ang_Yc hκ hw (hζ ω u hu) (hXf' ω u hu)
    have hf : (Yc W V w₀ u ω, X' u ω).1.1 - (W u ω : ℂ) = fwdMap (rpath (W · ω)) u w₀ :=
      Yc_fst_sub hw (hζ ω u hu)
    have him : (Yc W V w₀ u ω, X' u ω).1.1.im = (fwdMap (rpath (W · ω)) u w₀).im := by
      rw [← hf]
      simp
    have hpos : 0 < (fwdMap (rpath (W · ω)) u w₀).im :=
      im_fwdMap_pos_of_lt (hWc ω) hw (hζ ω u hu)
    have hN : 0 < Complex.normSq (fwdMap (rpath (W · ω)) u w₀) :=
      Complex.normSq_pos.2 fun h => by rw [h] at hpos; simp at hpos
    rw [partialSnd_drvF hd, sin_sq_ang_of_state hd.1 hst, hf, him]
    simp only [rateK, singularDrift, fK_of_lt hw (hζ ω u hu), fK_of_lt hzs (hζs ω u hu),
      Complex.inv_im (fwdMap (rpath (W · ω)) u w₀)]
    have h4 : Real.sqrt κ ≠ 0 := hsk
    field_simp
    ring
  -- continuity of the densities of the unshifted function
  have hdc : ∀ k ω (t : ℝ≥0), t ≤ τ ω →
      ContinuousOn (fun u => Gm2.driftDensity (drvF κ c' ρ) (Yc W V w₀) X' (cF W w₀ ε e)
          (aF W w₀ (Fintype.card ι)) k u ω) (Icc 0 t) ∧
        ContinuousOn (fun u => partialSnd (drvF κ c' ρ) (Yc W V w₀ u ω, X' u ω)) (Icc 0 t) := by
    intro k ω t ht
    have hsub : Icc 0 t ⊆ Iic (τ ω) := fun u hu => hdown ω t ht u hu.2
    have hX'c : ContinuousOn (X' · ω) (Icc 0 t) :=
      ((hXc ω).mono hsub).sub ((hSc ω).mono hsub)
    have hpc : ContinuousOn (fun u => (Yc W V w₀ u ω, X' u ω)) (Icc 0 t) :=
      (((continuousOn_Yc (hWc ω) (fun j => hVc ω j) hw).mono fun u hu =>
        hζ ω u (hsub hu))).prodMk hX'c
    have hmaps : MapsTo (fun u => (Yc W V w₀ u ω, X' u ω)) (Icc 0 t) (dom κ c' ρ) :=
      fun u hu => hdom ω u (hsub hu)
    have hG3 : ContDiffOn ℝ 3 (drvF κ c' ρ) (dom κ c' ρ : Set (St ι × ℝ)) := contDiffOn_drvF κ c' ρ
    have hD1 : ContinuousOn (fun u => fderiv ℝ (drvF κ c' ρ) (Yc W V w₀ u ω, X' u ω)) (Icc 0 t) :=
      (hG3.continuousOn_fderiv_of_isOpen (isOpen_dom κ c' ρ) (by norm_num)).comp hpc hmaps
    have hD2 : ContinuousOn (fun u => fderiv ℝ (fderiv ℝ (drvF κ c' ρ))
        (Yc W V w₀ u ω, X' u ω)) (Icc 0 t) := by
      have h1 : ContDiffOn ℝ 2 (fderiv ℝ (drvF κ c' ρ)) (dom κ c' ρ : Set (St ι × ℝ)) :=
        hG3.fderiv_of_isOpen (isOpen_dom κ c' ρ) (by norm_num)
      exact (h1.continuousOn_fderiv_of_isOpen (isOpen_dom κ c' ρ) (by norm_num)).comp hpc hmaps
    refine ⟨?_, hD1.clm_apply continuousOn_const⟩
    have hF1 : ContinuousOn (fun u => partialFst (drvF κ c' ρ) (Yc W V w₀ u ω, X' u ω)
        (cF W w₀ ε e k u ω)) (Icc 0 t) := by
      unfold partialFst
      exact hD1.clm_apply ((ContinuousLinearMap.inl ℝ (St ι) ℝ).continuous.comp_continuousOn
        ((hcF k ω).mono hsub))
    have hF2 : ContinuousOn (fun u => partialSndSnd (drvF κ c' ρ) (Yc W V w₀ u ω, X' u ω))
        (Icc 0 t) := (hD2.clm_apply continuousOn_const).clm_apply continuousOn_const
    exact hF1.add ((continuousOn_const.mul hF2).mul ((hac k ω).mono hsub))
  have hres : ∀ ω (t : ℝ≥0), t ≤ τ ω →
      Gm2.residual F Y' X (Uf V ε hU hVc e) c2 (aF W w₀ (Fintype.card ι)) t ω =
        MartChar.martProc ρ W V t ω - ∫ s in (0 : ℝ)..t, singularDrift κ α β (rpath (W · ω)) s zs := by
    intro ω t ht
    have h0 : (0 : ℝ≥0) ≤ τ ω := hdown ω t ht 0 (zero_le : (0 : ℝ≥0) ≤ t)
    have hdens : ∀ k, ∫ u in Ioc 0 t, Gm2.driftDensity F Y' X c2 (aF W w₀ (Fintype.card ι)) k u ω
          ∂(Uf V ε hU hVc e k ω).measure =
        (∫ u in Ioc 0 t, Gm2.driftDensity (drvF κ c' ρ) (Yc W V w₀) X' (cF W w₀ ε e)
            (aF W w₀ (Fintype.card ι)) k u ω ∂(Uf V ε hU hVc e k ω).measure) -
          ∫ u in Ioc 0 t, r k u ω * partialSnd (drvF κ c' ρ) (Yc W V w₀ u ω, X' u ω)
            ∂(Uf V ε hU hVc e k ω).measure := by
      intro k
      have hi1 := integrableOn_Ioc_of_continuousOn (Uf V ε hU hVc e k ω) (hdc k ω t ht).1
      have hi2 : IntegrableOn (fun u => r k u ω *
          partialSnd (drvF κ c' ρ) (Yc W V w₀ u ω, X' u ω)) (Ioc 0 t)
          (Uf V ε hU hVc e k ω).measure :=
        integrableOn_Ioc_of_continuousOn _ (((hrc k ω).mono fun u hu => hdown ω t ht u hu.2).mul
          (hdc k ω t ht).2)
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hu' := hdown ω t ht u hu.2
      simp only [Gm2.driftDensity, hc2def]
      rw [(hpart ω u hu').1, (hpart ω u hu').2.2]
      ring
    have hF0 : ∀ u, F (Y' u ω, X u ω) = drvF κ c' ρ (Yc W V w₀ u ω, X' u ω) := fun u => rfl
    have hsing : ∫ u in Ioc 0 t, rateK α β W zs w₀ u ω *
          partialSnd (drvF κ c' ρ) (Yc W V w₀ u ω, X' u ω) ∂clk.measure =
        -∫ s in (0 : ℝ)..t, singularDrift κ α β (rpath (W · ω)) s zs := by
      rw [show (∫ u in Ioc 0 t, rateK α β W zs w₀ u ω *
            partialSnd (drvF κ c' ρ) (Yc W V w₀ u ω, X' u ω) ∂clk.measure) =
          ∫ u in Ioc 0 t, -singularDrift κ α β (rpath (W · ω)) u zs ∂clk.measure from
        setIntegral_congr_fun measurableSet_Ioc fun u hu => hcancel ω u (hdown ω t ht u hu.2),
        setIntegral_clk_eq_intervalIntegral, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le t.coe_nonneg] at hx
      simp only [Real.coe_toNNReal x hx.1]
    simp only [Gm2.residual, MartChar.martProc, MartChar.martValue]
    rw [hF0, hF0]
    simp only [hdens]
    rw [Finset.sum_sub_distrib,
      hrsum (fun u ω => partialSnd (drvF κ c' ρ) (Yc W V w₀ u ω, X' u ω)) ω t, hsing,
      drvF_Yc hκ (hWc ω) hw (hζ ω t ht) (hXf' ω t ht), drvF_Yc hκ (hWc ω) hw (hζ ω 0 h0) (hXf' ω 0 h0),
      drift_sum_eq hκ (hWc ω) hw hε hU hVc (fun j u => hsign ω j u) (fun j => hpath ω j) e
        (hζ ω t ht) (hXf'' ω t ht)]
    ring
  have hbr : ∀ ω (t : ℝ≥0), t ≤ τ ω →
      Gm2.bracket F Y' X (Uf V ε hU hVc e) (aF W w₀ (Fintype.card ι)) t ω = κ * t := by
    intro ω t ht
    rw [← bracket_sum_eq (κ := κ) (c := c') (ρ := ρ) (X := X') hκ (hWc ω) hw hU hVc e (hζ ω t ht)
      (hXf'' ω t ht)]
    unfold Gm2.bracket
    refine Finset.sum_congr rfl fun k _ => setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    simp only [(hpart ω u (hdown ω t ht u hu.2)).2.1]
  have e1 : (fun t ω => Gm2.residual F Y' X (Uf V ε hU hVc e) c2 (aF W w₀ (Fintype.card ι))
        (min t (τ ω)) ω) = fun t ω => MartChar.martProc ρ W V (min t (τ ω)) ω -
        ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), singularDrift κ α β (rpath (W · ω)) s zs := by
    funext t ω
    exact hres ω _ (min_le_right _ _)
  have e2 : (fun t ω => Gm2.residual F Y' X (Uf V ε hU hVc e) c2 (aF W w₀ (Fintype.card ι))
          (min t (τ ω)) ω ^ 2 -
        Gm2.bracket F Y' X (Uf V ε hU hVc e) (aF W w₀ (Fintype.card ι)) (min t (τ ω)) ω) =
      fun t ω => (MartChar.martProc ρ W V (min t (τ ω)) ω -
        ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), singularDrift κ α β (rpath (W · ω)) s zs) ^ 2 -
          κ * (min t (τ ω) : ℝ≥0) := by
    funext t ω
    rw [hres ω _ (min_le_right _ _), hbr ω _ (min_le_right _ _)]
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

end Main

end IGBlueprint.PrintedIV
