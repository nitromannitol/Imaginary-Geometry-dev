import IGBlueprint.Lib.N4_1Ind
import IGBlueprint.Lib.N25_2CM

/-! # Node 4.1, the translation clause: the shift of one normal coordinate (IG.tex 1529-1545)

"Use its normalized energy direction in the projection argument with the trace complement as
survivor. On avoidance the record is read from the orthogonal remainder. The translation changes
only the independent normal coordinate and preserves null sets."

Generic part:
* `prod_law_of_char`: if the characteristic function of `c` on every event `E ∩ {Y ∈ B}` is the
  standard Gaussian one (at rational times), then on `E` the law of `(c, Y)` is
  `N(0,1) ⊗ law(Y)`.
* `null_shift`: an event `{(c, Y) ∈ Z}` that is null on `E` stays null after `c ↦ c + s`, since
  `N(0,1)` and Lebesgue measure have the same null sets.
* `setIntegral_eq_iSup`: identities `∫_F f = ∫_F g` for the events `F ⊆ C_m` of an increasing
  family of σ-algebras pass to `F ∩ ⋂ C_m` for `F` in the supremum (Dynkin).

On a completed coupling:
* `shift_coupling`, `translate_coupling`: along the announcing stops of node 2.2, on the event that
  the stopped tracks avoid the support of a test `w`, a graph of the segment by the middle field
  still reads the segment at the shifted field `h + w`.

Transport to the middle coordinate:
* `localField_add_regular`: the shift of the field by a test `w` is the shift of the middle field
  by `w ∘ localCoord`.
* `exists_push_test`: a smooth `u` off the outer base is `w ∘ localCoord` on the middle cap for a
  test `w` of `ℍ` supported in the image of `tsupport u`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_1

open IGBlueprint InteractingSLE InteractingSLE.LocalSets LQGMetric LQGMetric.MarkovZB
  QuantumZipper.K3 QuantumZipper.Thm11Asm IGBlueprint.Lib.N2_2Integrand
open scoped RealInnerProductSpace

section Generic

variable {Ω 𝒴 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒴] {P : Measure Ω}
  [IsFiniteMeasure P] {c : Ω → ℝ} {Y : Ω → 𝒴}

/-- **A Gaussian coordinate independent of `Y` on an event**, from characteristic functions. -/
theorem prod_law_of_char (hc : Measurable c) (hY : Measurable Y) {E : Set Ω}
    (hE : MeasurableSet E)
    (hchar : ∀ B, MeasurableSet B → ∀ t : ℚ, ∫ ω in E ∩ Y ⁻¹' B, cis ((t : ℝ) * c ω) ∂P =
      Complex.exp (-(((t : ℝ) ^ 2 / 2 : ℝ) : ℂ)) * ((P (E ∩ Y ⁻¹' B)).toReal : ℂ)) :
    (P.restrict E).map (fun ω => (c ω, Y ω)) = (gaussianReal 0 1).prod ((P.restrict E).map Y) := by
  symm
  refine Measure.prod_eq fun s B hs hB => ?_
  set F := E ∩ Y ⁻¹' B with hFdef
  have hlaw : (P.restrict F).map c = (P F).toNNReal • gaussianReal 0 1 := by
    refine Measure.ext_of_charFun ?_
    refine Rat.denseRange_cast.equalizer continuous_charFun continuous_charFun (funext fun t => ?_)
    simp only [Function.comp_apply]
    rw [charFun_apply_real, integral_map hc.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)), charFun_apply_real, integral_smul_nnreal_measure,
      ← charFun_apply_real, charFun_gaussianReal]
    have h := hchar B hB t
    simp only [cis] at h
    have e : ∀ ω, Complex.exp (((t : ℝ) : ℂ) * (c ω : ℂ) * Complex.I) =
        Complex.exp ((((t : ℝ) * c ω : ℝ) : ℂ) * Complex.I) := fun ω => by push_cast; ring_nf
    simp_rw [e]
    rw [h]
    simp only [NNReal.coe_one, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul,
      one_mul, zero_sub]
    rw [NNReal.smul_def, Complex.real_smul, ENNReal.coe_toNNReal_eq_toReal, mul_comm]
    push_cast
    rfl
  have hs' := congrArg (fun μ : Measure ℝ => μ s) hlaw
  rw [Measure.map_apply hc hs, Measure.restrict_apply (hc hs), Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal (measure_ne_top P F)] at hs'
  rw [Measure.map_apply (hc.prodMk hY) (hs.prod hB),
    Measure.restrict_apply ((hc.prodMk hY) (hs.prod hB)), Measure.map_apply hY hB,
    Measure.restrict_apply (hY hB)]
  have e1 : (fun ω => (c ω, Y ω)) ⁻¹' s ×ˢ B ∩ E = c ⁻¹' s ∩ F := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_prod, hFdef]
    tauto
  have e2 : Y ⁻¹' B ∩ E = F := inter_comm _ _
  rw [e1, e2, hs', mul_comm]

/-- **A shift of the Gaussian coordinate keeps null events null.** -/
theorem null_shift (hc : Measurable c) (hY : Measurable Y) {E : Set Ω}
    (hprod : (P.restrict E).map (fun ω => (c ω, Y ω)) =
      (gaussianReal 0 1).prod ((P.restrict E).map Y))
    {Z : Set (ℝ × 𝒴)} (hZ : MeasurableSet Z) (h0 : P (E ∩ {ω | (c ω, Y ω) ∈ Z}) = 0) (s : ℝ) :
    P (E ∩ {ω | (c ω + s, Y ω) ∈ Z}) = 0 := by
  set ν := (P.restrict E).map Y
  have hcY : Measurable fun ω => (c ω, Y ω) := hc.prodMk hY
  have key : ∀ T, MeasurableSet T →
      P (E ∩ {ω | (c ω, Y ω) ∈ T}) = (gaussianReal 0 1).prod ν T := fun T hT => by
    rw [← hprod, Measure.map_apply hcY hT, Measure.restrict_apply (hcY hT), inter_comm]
    rfl
  have hZ' : MeasurableSet ((fun p : ℝ × 𝒴 => (p.1 + s, p.2)) ⁻¹' Z) :=
    ((measurable_fst.add_const s).prodMk measurable_snd) hZ
  have e : {ω | (c ω + s, Y ω) ∈ Z} =
      {ω | (c ω, Y ω) ∈ (fun p : ℝ × 𝒴 => (p.1 + s, p.2)) ⁻¹' Z} := rfl
  rw [key _ hZ, Measure.prod_apply_symm hZ] at h0
  rw [e, key _ hZ', Measure.prod_apply_symm hZ']
  have h1 := (lintegral_eq_zero_iff (measurable_measure_prodMk_right hZ)).1 h0
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hZ')).2 ?_
  filter_upwards [h1] with y hy
  have hv : volume ((fun x : ℝ => (x, y)) ⁻¹' Z) = 0 :=
    gaussianReal_absolutelyContinuous' 0 one_ne_zero hy
  have hv' : volume ((fun x : ℝ => x + s) ⁻¹' ((fun x : ℝ => (x, y)) ⁻¹' Z)) = 0 := by
    rw [measure_preimage_add_right]
    exact hv
  exact gaussianReal_absolutelyContinuous 0 one_ne_zero hv'

end Generic

/-- **Identities on the events below an increasing family pass to the supremum** (Dynkin). -/
theorem setIntegral_eq_iSup {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Ω → ℂ} (hf : Integrable f P) (hg : Integrable g P)
    {J : ℕ → MeasurableSpace Ω} (hJ : ∀ n, J n ≤ mΩ) (hmono : Monotone J) {C : ℕ → Set Ω}
    (hCm : ∀ m, MeasurableSet[J m] (C m)) (hanti : Antitone C)
    (key : ∀ m F, MeasurableSet[J m] F → F ⊆ C m → ∫ ω in F, f ω ∂P = ∫ ω in F, g ω ∂P)
    (F : Set Ω) (hF : MeasurableSet[⨆ n, J n] F) :
    ∫ ω in F ∩ ⋂ m, C m, f ω ∂P = ∫ ω in F ∩ ⋂ m, C m, g ω ∂P := by
  set D := ⋂ m, C m with hD
  have hDm : MeasurableSet D := MeasurableSet.iInter fun m => hJ m _ (hCm m)
  have basic : ∀ n F, MeasurableSet[J n] F →
      ∫ ω in F ∩ D, f ω ∂P = ∫ ω in F ∩ D, g ω ∂P := by
    intro n F hF
    have hs : ∀ m, MeasurableSet (F ∩ C m) := fun m => (hJ n _ hF).inter (hJ m _ (hCm m))
    have hanti' : Antitone fun m => F ∩ C m := fun a b hab => inter_subset_inter_right _ (hanti hab)
    have hI : (⋂ m, F ∩ C m) = F ∩ D := (inter_iInter _ _).symm
    have t1 := tendsto_setIntegral_of_antitone (μ := P) (f := f) hs hanti' ⟨0, hf.integrableOn⟩
    have t2 := tendsto_setIntegral_of_antitone (μ := P) (f := g) hs hanti' ⟨0, hg.integrableOn⟩
    rw [hI] at t1 t2
    have heq : ∀ᶠ m in atTop, ∫ ω in F ∩ C m, f ω ∂P = ∫ ω in F ∩ C m, g ω ∂P := by
      filter_upwards [eventually_ge_atTop n] with m hm
      exact key m _ ((hmono hm _ hF).inter (hCm m)) inter_subset_right
    exact tendsto_nhds_unique (t1.congr' heq) t2
  refine MeasurableSpace.induction_on_inter (m := ⨆ n, J n)
    (C := fun F _ => ∫ ω in F ∩ D, f ω ∂P = ∫ ω in F ∩ D, g ω ∂P)
    (MeasurableSpace.generateFrom_iUnion_measurableSet J).symm
    (isPiSystem_iUnion_of_monotone _ (fun n => @MeasurableSpace.isPiSystem_measurableSet Ω (J n))
      fun a b hab => fun s hs => hmono hab _ hs) (by simp) ?_ ?_ ?_ F hF
  · intro F hF
    obtain ⟨n, hn⟩ := mem_iUnion.1 hF
    exact basic n F hn
  · intro F hF hC
    have hFm : MeasurableSet F := (iSup_le hJ) _ hF
    have hD0 := basic 0 univ MeasurableSet.univ
    rw [univ_inter] at hD0
    have a1 := integral_inter_add_sdiff (μ := P) (f := f) hFm hf.integrableOn (s := D)
    have a2 := integral_inter_add_sdiff (μ := P) (f := g) hFm hg.integrableOn (s := D)
    have e1 : D ∩ F = F ∩ D := inter_comm _ _
    have e2 : D \ F = Fᶜ ∩ D := by rw [sdiff_eq, inter_comm]
    rw [e1, e2] at a1 a2
    rw [hC, hD0] at a1
    rw [← a2] at a1
    exact add_left_cancel a1
  · intro F hdisj hFm hC
    have hFm' : ∀ i, MeasurableSet (F i ∩ D) := fun i => ((iSup_le hJ) _ (hFm i)).inter hDm
    have hdisj' : Pairwise (Function.onFun Disjoint fun i => F i ∩ D) := fun i j hij =>
      (hdisj hij).mono inter_subset_left inter_subset_left
    have e : (⋃ i, F i) ∩ D = ⋃ i, F i ∩ D := iUnion_inter _ _
    rw [e]
    have h1 := hasSum_integral_iUnion hFm' hdisj' hf.integrableOn
    have h2 := hasSum_integral_iUnion hFm' hdisj' hg.integrableOn
    simp_rw [hC] at h1
    exact h1.unique h2

/-! ### The shift along one normalized test on a completed coupling -/

section Coupling

variable {q : ℝ} {N : Nest} {A : Launch}

/-- **The translation along one normalized direction** on a completed coupling. Let `ṽ` be a test
of unit energy and `G` a graph of the segment by the middle field. Along the announcing stops
of node 2.2, on the event that the stopped tracks avoid the support of `ṽ`, the graph read at the
shifted field `h + s ṽ` is still the segment. -/
theorem shift_coupling (hq : 0 < q) (hN : N.valid) (hA : A.valid N) {e : Experiment}
    {X : e.space → Stage} {h : e.space → HField} (hCC : CompletedCoupling q A.word e.law X h)
    {G : Fld N.middle.inside → Curve} (hGm : Measurable G)
    (hG : ∀ᵐ ω ∂e.law, G (A.localField N q (h ω)) = A.segment N (X ω).path) :
    ∃ τ : ℕ → e.space → ℝ≥0∞, (∀ n, ∀ᵐ ω ∂e.law, τ n ω < (X ω).life) ∧ Monotone τ ∧
      (∀ n, ∀ᵐ ω ∂e.law, H ∩ (X ω).track (τ n ω).toNNReal ⊆ pt ⁻¹' capF N A) ∧
      (∀ n, ∀ᵐ ω ∂e.law, ∀ r : ℝ≥0, r < (τ n ω).toNNReal → pt ((X ω).η r) ∉ capE N A) ∧
      ∀ v : HTest, dirPair (points hWin) v v = 1 → ∀ s : ℝ, ∀ᵐ ω ∂e.law,
        (∀ n, tsupport (v : ℂ → ℝ) ⊆ H \ (H ∩ (X ω).track (τ n ω).toNNReal)) →
          G (A.localField N q (h ω + s • regular hWin v)) = A.segment N (X ω).path := by
  have hw : A.word.ordered := hA.1.1
  set P := e.law
  set m := A.word.mean q
  obtain ⟨F, B, hC⟩ := hCC.2.1
  haveI : IsProbabilityMeasure P := hC.1
  have hhm : Measurable h := hC.2.1.2.1
  obtain ⟨-, r, -, hAt⟩ := n2_2 q A.word hq hw P F X B h hC
  obtain ⟨τ, hτ, hτζ, hmono, ⟨S, hSm, hSe⟩, htr, hhit⟩ := stopRec_of_coupling hq hN hA hCC r
  refine ⟨τ, hτζ, hmono, htr, hhit, ?_⟩
  have hPT : ∀ n, ProjectionTest P (hτ n).measurableSpace h m
      (fun ω => H \ (H ∩ (X ω).track (τ n ω).toNNReal)) :=
    fun n => (hAt (τ n) (hτ n) (hτζ n)).2.2.1
  intro v hv1
  set w : Fin 1 → HTest := ![v] with hwdef
  have h1v : ∀ i : Fin 1, w i = v := fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  have hon : OrthonormalTests w := by
    intro i j
    rw [h1v, h1v, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, if_pos rfl]
    exact hv1
  have hRm : Measurable fun ω => remainder w m (h ω) := (measurable_remainder w m).comp hhm
  set J : ℕ → MeasurableSpace e.space := fun n =>
    (hτ n).measurableSpace ⊔ observed (remainder w m ∘ h) with hJ
  have hJle : ∀ n, J n ≤ e.sigma := fun n => sup_le (hτ n).measurableSpace_le hRm.comap_le
  have hJmono : Monotone J := fun a b hab =>
    sup_le_sup_right ((hτ a).measurableSpace_mono (hτ b) (hmono hab)) _
  set c : e.space → ℝ := fun ω => coefficients w m (h ω) 0 with hc
  have hcm : Measurable c := (measurable_pi_apply 0).comp ((measurable_coefficients w m).comp hhm)
  set Yt : ℚ → e.space → ℂ := fun t ω =>
    cis (∑ i, (fun _ : Fin 1 => (t : ℝ)) i * coefficients w m (h ω) i) with hYt
  have hYc : ∀ t ω, Yt t ω = cis ((t : ℝ) * c ω) := fun t ω => by
    simp only [hYt, Fin.sum_univ_one, hc]
  have hcis : ∀ x : ℝ, ‖cis x‖ = 1 := fun x => by
    simp only [cis]
    exact Complex.norm_exp_ofReal_mul_I x
  have hint : ∀ t : ℚ, Integrable (fun ω => cis ((t : ℝ) * c ω)) P := fun t =>
    Integrable.of_bound (C := 1)
      ((Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
        (measurable_const.mul hcm)).mul_const _)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => (hcis _).le)
  set κ : ℚ → ℂ := fun t => charGaussian 0 ((t : ℝ) ^ 2) with hκ
  set Bn : ℕ → Set e.space := fun n =>
    {ω | ∀ t : ℚ, condExp (J n) P (Yt t) ω = κ t} with hBn
  have hBm : ∀ n, MeasurableSet[J n] (Bn n) := fun n => by
    simp only [hBn, setOf_forall]
    exact MeasurableSet.iInter fun t =>
      measurableSet_eq_fun stronglyMeasurable_condExp.measurable measurable_const
  set C : ℕ → Set e.space := fun k => ⋂ j ∈ Finset.range (k + 1), Bn j with hCdef
  have hCm : ∀ k, MeasurableSet[J k] (C k) := fun k =>
    Finset.measurableSet_biInter _ fun j hj =>
      hJmono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) _ (hBm j)
  have hanti : Antitone C := fun a b hab =>
    biInter_subset_biInter_left fun j hj => Finset.mem_range.2
      (lt_of_lt_of_le (Finset.mem_range.1 hj) (Nat.succ_le_succ hab))
  set E := ⋂ k, C k with hE
  have hEm : MeasurableSet E := MeasurableSet.iInter fun k => hJle k _ (hCm k)
  -- the characteristic functions on the events below the stops
  have key : ∀ t : ℚ, ∀ k Fs, MeasurableSet[J k] Fs → Fs ⊆ C k →
      ∫ ω in Fs, cis ((t : ℝ) * c ω) ∂P = ∫ ω in Fs, κ t ∂P := by
    intro t k Fs hFs hFC
    have e1 : (fun ω => cis ((t : ℝ) * c ω)) = Yt t := funext fun ω => (hYc t ω).symm
    have hintY : Integrable (Yt t) P :=
      (hint t).congr (Eventually.of_forall fun ω => (hYc t ω).symm)
    rw [e1, ← setIntegral_condExp (hJle k) hintY hFs]
    refine setIntegral_congr_fun₀ (hJle k _ hFs).nullMeasurableSet fun ω hω => ?_
    have hωC := hFC hω
    simp only [hCdef, mem_iInter] at hωC
    exact hωC k (Finset.mem_range.2 (Nat.lt_succ_self k)) t
  -- the record and the remainder
  set Y : e.space → Curve × HField := fun ω => (S ω, remainder w m (h ω)) with hYdef
  have hYJ : Measurable[⨆ n, J n] Y := by
    refine (hSm.mono (iSup_mono fun n => (le_sup_left : _ ≤ J n)) le_rfl).prodMk ?_
    exact (comap_measurable (remainder w m ∘ h)).mono
      ((le_sup_right : _ ≤ J 0).trans (le_iSup J 0)) le_rfl
  have hYm : Measurable Y := hYJ.mono (iSup_le hJle) le_rfl
  have hchar : ∀ Bs, MeasurableSet Bs → ∀ t : ℚ,
      ∫ ω in E ∩ Y ⁻¹' Bs, cis ((t : ℝ) * c ω) ∂P =
        Complex.exp (-(((t : ℝ) ^ 2 / 2 : ℝ) : ℂ)) * ((P (E ∩ Y ⁻¹' Bs)).toReal : ℂ) := by
    intro Bs hBs t
    have h1 := setIntegral_eq_iSup (hint t) (integrable_const (κ t)) hJle hJmono hCm hanti
      (key t) _ (hYJ hBs)
    rw [inter_comm, h1, setIntegral_const, measureReal_def, inter_comm]
    simp only [hκ, charGaussian, Complex.real_smul]
    push_cast
    ring_nf
  have hprod := prod_law_of_char hcm hYm hEm hchar
  -- the null event, and its shift
  have hadd : Measurable fun p : ℝ × (Curve × HField) => p.2.2 + p.1 • regular hWin v := by
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    have e1 : (fun p : ℝ × (Curve × HField) => (p.2.2 + p.1 • regular hWin v) φ) =
        fun p => p.2.2 φ + p.1 * regular hWin v φ := by
      funext p
      simp only [add_apply, smul_apply, smul_eq_mul]
    rw [e1]
    exact ((N25_2.measurable_eval φ).comp (measurable_snd.comp measurable_snd)).add
      (measurable_fst.mul_const _)
  set Z : Set (ℝ × (Curve × HField)) :=
    {p | G (A.localField N q (p.2.2 + p.1 • regular hWin v)) ≠ p.2.1} with hZdef
  have hZ : MeasurableSet Z :=
    (measurableSet_eq_fun (hGm.comp ((measurable_localField hN hA q).comp hadd))
      (measurable_fst.comp measurable_snd)).compl
  have hrem : ∀ ω, remainder w m (h ω) + c ω • regular hWin v = h ω := fun ω => by
    simp only [remainder, Fin.sum_univ_one, hc, h1v, sub_add_cancel]
  have hnull : P {ω | ¬ G (A.localField N q (h ω)) = S ω} = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [hG, hSe] with ω h1 h2
    rw [h1, h2]
  have h0 : P (E ∩ {ω | (c ω, Y ω) ∈ Z}) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) hnull
    have := hω.2
    simp only [hZdef, mem_ofPred_eq, hYdef, hrem] at this
    exact this
  intro s
  have hs := null_shift hcm hYm hprod hZ h0 s
  have hEae : ∀ᵐ ω ∂P, ω ∈ E → G (A.localField N q (h ω + s • regular hWin v)) = S ω := by
    refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) hs)
    simp only [mem_ofPred_eq, not_imp] at hω
    refine ⟨hω.1, ?_⟩
    simp only [hZdef, mem_ofPred_eq, hYdef]
    rw [add_smul, ← add_assoc, hrem]
    exact hω.2
  -- the avoidance event lies in `E`
  have hPTae : ∀ n, ∀ t : ℚ, ∀ᵐ ω ∂P,
      (∀ i, tsupport (w i : ℂ → ℝ) ⊆ H \ (H ∩ (X ω).track (τ n ω).toNNReal)) →
        condExp (J n) P (Yt t) ω = κ t := fun n t => by
    filter_upwards [hPT n 1 w hon fun _ => (t : ℝ)] with ω hω hav
    have h' := hω hav
    rw [show (∑ i : Fin 1, ((fun _ : Fin 1 => (t : ℝ)) i) ^ 2) = (t : ℝ) ^ 2 by simp] at h'
    exact h'
  filter_upwards [hEae, hSe, ae_all_iff.2 fun n => ae_all_iff.2 fun t => hPTae n t]
    with ω h1 h2 h3 hav
  rw [← h2]
  refine h1 (mem_iInter.2 fun k => ?_)
  simp only [hCdef, mem_iInter]
  intro j _ t
  exact h3 j t fun i => by rw [h1v]; exact hav j

/-- **The translation along any test**, normalized or not, on a completed coupling. -/
theorem translate_coupling (hq : 0 < q) (hN : N.valid) (hA : A.valid N) {e : Experiment}
    {X : e.space → Stage} {h : e.space → HField}
    (hCC : CompletedCoupling q A.word e.law X h)
    {G : Fld N.middle.inside → Curve} (hGm : Measurable G)
    (hG : ∀ᵐ ω ∂e.law, G (A.localField N q (h ω)) = A.segment N (X ω).path) :
    ∃ τ : ℕ → e.space → ℝ≥0∞, (∀ n, ∀ᵐ ω ∂e.law, τ n ω < (X ω).life) ∧ Monotone τ ∧
      (∀ n, ∀ᵐ ω ∂e.law, H ∩ (X ω).track (τ n ω).toNNReal ⊆ pt ⁻¹' capF N A) ∧
      (∀ n, ∀ᵐ ω ∂e.law, ∀ r : ℝ≥0, r < (τ n ω).toNNReal → pt ((X ω).η r) ∉ capE N A) ∧
      ∀ w : HTest, ∀ᵐ ω ∂e.law,
        (∀ n, tsupport (w : ℂ → ℝ) ⊆ H \ (H ∩ (X ω).track (τ n ω).toNNReal)) →
          G (A.localField N q (h ω + regular hWin w)) = A.segment N (X ω).path := by
  obtain ⟨τ, hτζ, hmono, htr, hhit, hsh⟩ := shift_coupling hq hN hA hCC hGm hG
  refine ⟨τ, hτζ, hmono, htr, hhit, fun w => ?_⟩
  have hwH : tsupport (w : ℂ → ℝ) ⊆ QuantumZipper.H := w.tsupport_subset
  have hd0 : dirPair (points hWin) w w = ‖covVec QuantumZipper.H (dirTest w)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl hwH hwH]
  by_cases hz : dirPair (points hWin) w w = 0
  · have hc0 : covVec QuantumZipper.H (dirTest w) = 0 := by
      rw [hz, eq_comm] at hd0
      exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hd0)
    have hr0 : regular hWin w = 0 := by
      refine DFunLike.ext _ _ fun φ => ?_
      rw [N2_2Integrand.regular_test, ← inner_covVec_dirTest_left QuantumZipper.isOpen_H
        subset_rfl hwH, hc0, inner_zero_left]
      rfl
    filter_upwards [hG] with ω hω _
    rw [hr0, add_zero, hω]
  · have hpos : 0 < dirPair (points hWin) w w :=
      lt_of_le_of_ne (by rw [hd0]; positivity) (Ne.symm hz)
    set s := Real.sqrt (dirPair (points hWin) w w) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hpos
    set v : HTest := s⁻¹ • w with hvdef
    have hvH : tsupport (v : ℂ → ℝ) ⊆ QuantumZipper.H :=
      (tsupport_smul_subset_right (fun _ => s⁻¹) (w : ℂ → ℝ)).trans hwH
    have hv1 : dirPair (points hWin) v v = 1 := by
      have hcv : covVec QuantumZipper.H ⇑(s⁻¹ • dirTest w) =
          s⁻¹ • covVec QuantumZipper.H ⇑(dirTest w) := by
        have := covVec_smul_add QuantumZipper.isOpen_H subset_rfl s⁻¹ (dirTest w) 0
        rwa [add_zero, covVec_zero _ QuantumZipper.isOpen_H subset_rfl, add_zero] at this
      rw [← inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl hvH hvH, hvdef, dirTest_smul',
        hcv, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hd0]
      have : s ^ 2 = dirPair (points hWin) w w := Real.sq_sqrt hpos.le
      field_simp
      linarith
    have hreg : regular hWin w = s • regular hWin v := by
      refine DFunLike.ext _ _ fun φ => ?_
      rw [show (s • regular hWin v) φ = s * regular hWin v φ from rfl,
        N2_2Integrand.regular_test, N2_2Integrand.regular_test, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hvdef]
      change w z * φ z = s * ((s⁻¹ * w z) * φ z)
      field_simp
    filter_upwards [hsh v hv1 s] with ω hω hav
    rw [hreg]
    exact hω fun n => (tsupport_smul_subset_right (fun _ => s⁻¹) (w : ℂ → ℝ)).trans (hav n)

end Coupling

/-! ### Transport of a smooth shift to the middle coordinate -/

section Transport

variable {N : Nest} {A : Launch}

/-- **A shift of the field by a test reads, in the middle coordinate, as its pull-back.** -/
theorem localField_add_regular (hN : N.valid) (hA : A.valid N) (q : ℝ) (h : HField) (w : HTest)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points N.middle.inside))
    (hwu : ∀ z ∈ points N.middle.inside, w (localCoord A.embed z) = u z) :
    A.localField N q (h + regular hWin w) = A.localField N q h + regular N.middle.inside u := by
  have hsub := middle_subset_outer hN
  obtain ⟨-, -, -, -, -, -, hd, ⟨hac, harg⟩, -⟩ := id hA
  obtain ⟨P, -, hP, hPi, -⟩ := pullAdd_eq (V := N.middle.inside) (g := fun z => -chi q * A.arg z)
    (hd.mono hsub)
    ((injOn_localCoord hA).mono hsub) (fun z hz => (embed_pt hA (hsub hz)).2)
    (fun z hz => (harg z (hsub hz)).1) (continuousOn_const.mul (hac.mono hsub))
  refine DFunLike.ext _ _ fun φ => ?_
  show pullAdd _ _ _ (h + regular hWin w) φ =
    pullAdd _ _ _ h φ + regular N.middle.inside u φ
  rw [hP, hP, N25_2.regular_apply (hu.locallyIntegrableOn N.middle.inside.isOpen.measurableSet),
    show (h + regular hWin w) (P φ) = h (P φ) + regular hWin w (P φ) from rfl,
    N2_2Integrand.regular_test, hPi]
  have e : ∫ z, w (localCoord A.embed z) * φ z = ∫ z, u z * φ z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points N.middle.inside
    · simp only [hwu z hz]
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => hz (φ.tsupport_subset h')
      simp only [h0, mul_zero]
  rw [e]
  ring

/-- **A smooth direction off the outer base is the pull-back of a test of `ℍ`**, on the middle
cap: cut it off near the compact part over the closed middle cap, weight by the Jacobian and push
it forward by the launch chart. -/
theorem exists_push_test (hN : N.valid) (hA : A.valid N) {u : ℂ → ℝ} (hu : smooth u)
    (hdisj : Disjoint (tsupport u) (Complex.ofReal '' N.outer.flat)) :
    ∃ w : HTest, (∀ z ∈ points N.middle.inside, w (localCoord A.embed z) = u z) ∧
      tsupport (w : ℂ → ℝ) ⊆ localCoord A.embed '' (tsupport u ∩ points N.outer.inside) := by
  set f := localCoord A.embed with hf
  set U := points N.outer.inside with hU
  obtain ⟨-, -, -, -, -, -, hd, ⟨-, harg⟩, -⟩ := id hA
  have hUo : IsOpen U := N.outer.inside.isOpen
  -- the compact part over the closed middle cap
  set S' := pt ⁻¹' closure (onSphere N.middle.inside) with hS'
  have hS'img : pt '' S' = closure (onSphere N.middle.inside) := by
    refine image_preimage_eq_of_subset fun y hy => ?_
    induction y using OnePoint.rec with
    | infty => exact absurd hy hN.2.1.2.2.2.2.2.2.2
    | coe z => exact ⟨z, rfl⟩
  have hS'c : IsCompact S' := by
    have h := isClosed_closure (s := onSphere N.middle.inside)
    rw [← hS'img] at h
    exact (OnePoint.isClosed_image_coe.1 h).2
  set K := tsupport u ∩ S' with hK
  have hKc : IsCompact K := hS'c.inter_left (isClosed_tsupport u)
  have hKU : K ⊆ U := by
    rintro z ⟨hzu, hzS⟩
    have h1 : pt z ∈ closure (onSphere N.outer.inside) := closure_mono hN.2.2.2.2.2.2.1 hzS
    rw [closure_eq_interior_union_frontier, (isOpen_onSphere _).interior_eq] at h1
    rcases h1 with ⟨y, hy, hyz⟩ | h1
    · rwa [← OnePoint.coe_injective hyz]
    · rw [frontier_of_valid hN.2.2.1] at h1
      rcases h1 with h1 | ⟨x, hx, hxz⟩
      · exact absurd h1 (Set.disjoint_left.1 hN.2.2.2.2.2.2.2 hzS)
      · exact absurd ⟨x, hx, OnePoint.coe_injective hxz⟩ (Set.disjoint_left.1 hdisj hzu)
  -- the cutoff
  obtain ⟨Wo, hWo, hKW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hKc hUo hKU
  obtain ⟨χ, hχ, -, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hWo hKc.isClosed hKW
  have hts : tsupport χ = closure Wo := by rw [tsupport, hsupp]
  -- the weighted direction
  have hJ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => ‖deriv f z‖ ^ 2) U :=
    (contDiff_norm_sq ℝ).comp_contDiffOn
      ((hd.analyticOnNhd hUo).deriv.contDiffOn_of_completeSpace.restrict_scalars ℝ)
  set g : ℂ → ℝ := fun z => u z * ‖deriv f z‖ ^ 2 with hg
  have hgs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g U := hu.contDiffOn.mul hJ
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => χ z * g z) := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul (hgs.contDiffAt (hUo.mem_nhds hx))
    · have hx' : x ∉ tsupport χ := fun h => hx (hWU (hts ▸ h))
      have he : (fun z => χ z * g z) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with z hz
        simp only [Pi.zero_apply] at hz
        simp only [hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hχc : HasCompactSupport χ := by
    rw [HasCompactSupport, hts]
    exact hWc
  let ψ : Test N.outer.inside :=
    ⟨fun z => χ z * g z, hψ, hχc.mul_right, tsupport_mul_subset_left.trans (hts ▸ hWU)⟩
  have hψa : ∀ z, ψ z = χ z * g z := fun z => rfl
  obtain ⟨P, hP1, -, -, hP2⟩ := pullAdd_eq (V := N.outer.inside) (g := fun _ => (0 : ℝ)) hd
    (injOn_localCoord hA) (fun z hz => (embed_pt hA hz).2) (fun z hz => (harg z hz).1)
    continuousOn_const
  have hn : ∀ z ∈ U, ‖deriv f z‖ ^ 2 ≠ 0 := fun z hz =>
    pow_ne_zero _ (norm_ne_zero_iff.2 (harg z hz).1)
  refine ⟨P ψ, fun z hz => ?_, ?_⟩
  · have hzU := middle_subset_outer hN hz
    have h2 := hP2 ψ z hzU
    rw [hψa] at h2
    by_cases huz : u z = 0
    · rw [huz]
      simp only [hg, huz, zero_mul, mul_zero] at h2
      exact (mul_eq_zero.1 h2).resolve_right (hn z hzU)
    · have hzK : z ∈ K := ⟨subset_tsupport _ huz, subset_closure ⟨z, hz, rfl⟩⟩
      rw [(hone z).1 hzK, one_mul] at h2
      exact mul_right_cancel₀ (hn z hzU) h2
  · have hTc : IsCompact (tsupport χ ∩ tsupport u) := by
      rw [hts]
      exact hWc.inter_right (isClosed_tsupport u)
    have hTU : tsupport χ ∩ tsupport u ⊆ U := fun z hz => hWU (hts ▸ hz.1)
    have hLc : IsCompact (f '' (tsupport χ ∩ tsupport u)) :=
      hTc.image_of_continuousOn (hd.continuousOn.mono hTU)
    have hsub : Function.support (P ψ : ℂ → ℝ) ⊆ f '' (tsupport χ ∩ tsupport u) := by
      intro y hy
      obtain ⟨z, hzU, rfl⟩ := hP1 ψ (subset_tsupport _ hy)
      have h2 := hP2 ψ z hzU
      rw [hψa] at h2
      have hψz : χ z * g z ≠ 0 := by
        rw [← h2]
        exact mul_ne_zero hy (hn z hzU)
      exact ⟨z, ⟨subset_tsupport _ (left_ne_zero_of_mul hψz),
        subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul hψz))⟩, rfl⟩
    exact (closure_minimal hsub hLc.isClosed).trans
      (image_mono fun z hz => ⟨hz.2, hTU hz⟩)

end Transport

end IGBlueprint.Lib.N4_1
