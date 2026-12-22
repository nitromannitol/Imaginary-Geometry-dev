import IGBlueprint.Lib.N34_2_First
import IGBlueprint.Lib.N34_2_LevelRead
import IGBlueprint.Lib.N34_2_Compose
import IGBlueprint.Lib.N34_2_Reciprocal
import IGBlueprint.Lib.N34_2_Rechart
import IGBlueprint.Lib.N34_2_SurveyProbability
import IGBlueprint.Lib.N34_2_AnglesGap
import IGBlueprint.Lib.N21_1DiskKernelsAll
import IGBlueprint.Lib.N21_2Lift
import IGBlueprint.Lib.N21_2Anchor
import IGBlueprint.Lib.N21_2NormalizeRestart
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N21_2DiskRechartEval
import IGBlueprint.Lib.N24_1PlaneWindows
import IGBlueprint.Lib.OneStrong
import IGBlueprint.Lib.N7_3OnePass

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # 34.2/31: the early conditional kernel, given the change of angle lift of card 30 -/

namespace IGBlueprint.Lib.N34_2
open IGBlueprint.Lib.OneStrong InteractingSLE.Sec2.Assembly

/-! ## Conditioning on a function of the data and of the conditioned variable -/

/-- A property holding almost surely of the pair holds for almost every conditional law. -/
theorem ae_fiber_of_given {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] {ν : Measure Ω} [IsFiniteMeasure ν]
    {F : Ω → X} {G : Ω → Y} {κ : X → Measure Y} (h : Given ν F G κ)
    {S : Set (X × Y)} (hS : MeasurableSet S) (hae : ∀ᵐ x ∂ν, (F x, G x) ∈ S) :
    ∀ᵐ x ∂ν, ∀ᵐ y ∂κ (F x), (F x, y) ∈ S := by
  set κ' := h.2.2.1.mk κ with hκ'
  have hκ'm : Measurable κ' := h.2.2.1.measurable_mk
  set T : Set X := {c | κ' c univ = 1} with hT
  have hTm : MeasurableSet T :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hκ'm)
      (measurableSet_singleton (1 : ℝ≥0∞))
  let k : Kernel X Y := ⟨fun c => if c ∈ T then κ' c else 0,
    Measurable.ite hTm hκ'm measurable_const⟩
  have : IsFiniteKernel k := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun c => ?_⟩⟩
    change (if c ∈ T then κ' c else 0) univ ≤ 1
    split_ifs with hc
    · exact le_of_eq hc
    · simp
  have hk : ∀ᵐ x ∂ν, k (F x) = κ (F x) := by
    have h1 : ∀ᵐ c ∂ν.map F, k c = κ c := by
      filter_upwards [h.2.2.1.ae_eq_mk, h.2.2.2.1] with c hc hp
      have hcT : c ∈ T := by
        change κ' c univ = 1
        rw [hκ', ← hc]
        exact hp.measure_univ
      change (if c ∈ T then κ' c else 0) = κ c
      rw [if_pos hcT, hκ', ← hc]
    exact ae_of_ae_map h.1 h1
  set f : X × Y → ℝ≥0∞ := Sᶜ.indicator 1 with hf
  have hfm : Measurable f := measurable_one.indicator hS.compl
  have h0 := IGBlueprint.Lib.N7_3OnePass.lintegral_comp_of_given h hfm
  have hl : ∫⁻ x, f (F x, G x) ∂ν = 0 := by
    refine (lintegral_congr_ae (hae.mono fun x hx => ?_)).trans lintegral_zero
    exact indicator_of_notMem (by simpa using hx) _
  rw [hl] at h0
  have hg : Measurable fun c => ∫⁻ y, f (c, y) ∂k c := Measurable.lintegral_kernel_prod_right hfm
  have h2 : ∫⁻ x, (∫⁻ y, f (F x, y) ∂k (F x)) ∂ν = 0 := by
    refine (lintegral_congr_ae (hk.mono fun x hx => ?_)).trans h0.symm
    simp only [hx]
  have h3 := (lintegral_eq_zero_iff' (hg.comp_aemeasurable h.1)).1 h2
  filter_upwards [h3, hk] with x hx hkx
  have hx' : ∫⁻ y, f (F x, y) ∂κ (F x) = 0 := by rw [← hkx]; exact hx
  have hsm : Measurable fun y => f (F x, y) := hfm.comp measurable_prodMk_left
  filter_upwards [(lintegral_eq_zero_iff hsm).1 hx'] with y hy
  by_contra hc
  have : f (F x, y) = 1 := indicator_of_mem (show (F x, y) ∈ Sᶜ from hc) _
  rw [this] at hy
  exact one_ne_zero hy

/-- A conditional law may be tested on functions of the pair, fibre by fibre. -/
theorem given_fiber {Ω X Y H Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace H] [MeasurableSpace Z]
    {ν : Measure Ω} [IsFiniteMeasure ν]
    {F : Ω → X} {G : Ω → Y} {κ : X → Measure Y} (h : Given ν F G κ)
    {Φ : X × Y → H} {Ψ : X × Y → Z} (hΦ : Measurable Φ) (hΨ : Measurable Ψ) {M : H → Measure Z}
    (hM : AEMeasurable M (ν.map fun x => Φ (F x, G x)))
    (hMp : ∀ᵐ c ∂ν.map (fun x => Φ (F x, G x)), IsProbabilityMeasure (M c))
    (hfib : ∀ᵐ x ∂ν, ∀ (A : Set H) (B : Set Z), MeasurableSet A → MeasurableSet B →
      κ (F x) {y | Φ (F x, y) ∈ A ∧ Ψ (F x, y) ∈ B}
        = ∫⁻ y in {y | Φ (F x, y) ∈ A}, M (Φ (F x, y)) B ∂κ (F x)) :
    Given ν (fun x => Φ (F x, G x)) (fun x => Ψ (F x, G x)) M := by
  set m : Ω → H := fun x => Φ (F x, G x) with hm
  have hmm : AEMeasurable m ν := hΦ.comp_aemeasurable (h.1.prodMk h.2.1)
  refine ⟨hmm, hΨ.comp_aemeasurable (h.1.prodMk h.2.1), hM, hMp, fun A B hA hB => ?_⟩
  set M' := hM.mk M with hM'
  have hM'm : Measurable M' := hM.measurable_mk
  set N : Set H := toMeasurable (ν.map m) {c | M c ≠ M' c} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : (ν.map m) N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hM.ae_eq_mk
  have hmN : ∀ᵐ x ∂ν, m x ∉ N := by
    have h1 : ∀ᵐ c ∂ν.map m, c ∉ N := by
      rw [ae_iff]
      simpa only [not_not, setOf_mem_eq] using hN0
    exact ae_of_ae_map hmm h1
  have hfibN := ae_fiber_of_given h (S := {q | Φ q ∉ N}) (hΦ hNm).compl hmN
  set g : X × Y → ℝ≥0∞ := fun q => (Φ ⁻¹' A).indicator (fun q => M' (Φ q) B) q with hg
  have hgm : Measurable g := (((Measure.measurable_coe hB).comp hM'm).comp hΦ).indicator (hΦ hA)
  set f : X × Y → ℝ≥0∞ := (Φ ⁻¹' A ∩ Ψ ⁻¹' B).indicator 1 with hf
  have hfm : Measurable f := measurable_one.indicator ((hΦ hA).inter (hΨ hB))
  have hmapm : ∀ x, m x ∉ N → M' (m x) = M (m x) := by
    intro x hx
    by_contra hc
    exact hx (subset_toMeasurable _ _ (show M (m x) ≠ M' (m x) from fun e => hc e.symm))
  have h1 : ν {x | m x ∈ A ∧ Ψ (F x, G x) ∈ B} = ∫⁻ x, f (F x, G x) ∂ν := by
    have hsm : NullMeasurableSet {x | m x ∈ A ∧ Ψ (F x, G x) ∈ B} ν :=
      (hmm.nullMeasurable hA).inter
        ((hΨ.comp_aemeasurable (h.1.prodMk h.2.1)).nullMeasurable hB)
    rw [← lintegral_indicator_one₀ hsm]
    exact lintegral_congr fun x => rfl
  have h2 : ∫⁻ x, (∫⁻ y, f (F x, y) ∂κ (F x)) ∂ν = ∫⁻ x, (∫⁻ y, g (F x, y) ∂κ (F x)) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfib, hfibN] with x hx hxN
    have hsm : Measurable fun y => Φ (F x, y) := hΦ.comp measurable_prodMk_left
    have hsm' : Measurable fun y => Ψ (F x, y) := hΨ.comp measurable_prodMk_left
    have e1 : ∫⁻ y, f (F x, y) ∂κ (F x) = κ (F x) {y | Φ (F x, y) ∈ A ∧ Ψ (F x, y) ∈ B} := by
      have hs : MeasurableSet {y | Φ (F x, y) ∈ A ∧ Ψ (F x, y) ∈ B} := (hsm hA).inter (hsm' hB)
      rw [← lintegral_indicator_one hs]
      exact lintegral_congr fun y => rfl
    have e2 : ∫⁻ y, g (F x, y) ∂κ (F x)
        = ∫⁻ y in {y | Φ (F x, y) ∈ A}, M' (Φ (F x, y)) B ∂κ (F x) := by
      have hs : MeasurableSet {y | Φ (F x, y) ∈ A} := hsm hA
      rw [← lintegral_indicator hs]
      exact lintegral_congr fun y => rfl
    rw [e1, e2, hx A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae (hxN.mono fun y hy => ?_))
    have : M' (Φ (F x, y)) = M (Φ (F x, y)) := by
      by_contra hc
      exact hy (subset_toMeasurable _ _
        (show M (Φ (F x, y)) ≠ M' (Φ (F x, y)) from fun e => hc e.symm))
    simp only [this]
  have h3 : ∫⁻ x, g (F x, G x) ∂ν = ∫⁻ x in m ⁻¹' A, M (m x) B ∂ν := by
    have hs : NullMeasurableSet (m ⁻¹' A) ν := hmm.nullMeasurable hA
    rw [← lintegral_indicator₀ hs]
    refine lintegral_congr_ae (hmN.mono fun x hx => ?_)
    by_cases hA' : m x ∈ A
    · rw [indicator_of_mem (show x ∈ m ⁻¹' A from hA')]
      change (Φ ⁻¹' A).indicator (fun q => M' (Φ q) B) (F x, G x) = _
      rw [indicator_of_mem (show (F x, G x) ∈ Φ ⁻¹' A from hA')]
      change M' (m x) B = M (m x) B
      rw [hmapm x hx]
    · rw [indicator_of_notMem (show x ∉ m ⁻¹' A from hA')]
      exact indicator_of_notMem (show (F x, G x) ∉ Φ ⁻¹' A from hA') _
  rw [h1, IGBlueprint.Lib.N7_3OnePass.lintegral_comp_of_given h hfm, h2,
    ← IGBlueprint.Lib.N7_3OnePass.lintegral_comp_of_given h hgm, h3]

/-! ## Radial paths -/

theorem measurable_radial_W : Measurable fun r : Radial => r.W :=
  measurable_fst.comp (comap_measurable fun r : Radial =>
    (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))))

theorem measurable_radial_V (i : ℕ) : Measurable fun r : Radial => r.V i :=
  (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp
    (comap_measurable fun r : Radial =>
      (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))))))

theorem measurable_radial_life : Measurable fun r : Radial => r.life :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (comap_measurable fun r : Radial =>
      (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))))))

theorem measurableSet_radial_continuous :
    MeasurableSet {r : Radial | Continuous r.W ∧ ∀ i, Continuous (r.V i)} := by
  have h : Measurable fun r : Radial => decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (comap_measurable fun r : Radial =>
        (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))))))
  have := h (measurableSet_singleton true)
  simpa only [preimage, mem_singleton_iff, decide_eq_true_eq] using this

/-- A measurable family of radial data with continuous paths is measurable. -/
theorem measurable_radial_mk {α : Type} [MeasurableSpace α] {W : α → ℝ≥0 → ℝ}
    {V : α → ℕ → ℝ≥0 → ℝ} {l : α → ℝ≥0∞} (hW : Measurable W) (hV : Measurable V)
    (hl : Measurable l) (hc : ∀ a, Continuous (W a) ∧ ∀ i, Continuous (V a i)) :
    Measurable fun a => (⟨W a, V a, l a⟩ : Radial) := by
  refine measurable_comap_iff.2 ?_
  have h : ((fun r : Radial => (r.W, r.V, r.life,
      decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) ∘ fun a => (⟨W a, V a, l a⟩ : Radial))
      = fun a => (W a, V a, l a, true) := by
    funext a
    simp only [Function.comp, decide_eq_true (hc a)]
  rw [h]
  exact hW.prodMk (hV.prodMk (hl.prodMk measurable_const))

theorem measurable_decP_eval : Measurable fun q : ℝ≥0 × (ℝ≥0 → ℝ) => decP q.2 q.1 :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (t : ℝ≥0) (g : ℝ≥0 → ℝ) => decP g t) (fun g => continuous_decP g)
    (fun t => ((measurable_pi_apply t).comp measurable_decP).stronglyMeasurable)).measurable

/-- The radial data with a constant added to the driver and the first marked point, written with
continuous versions of the paths. -/
def shiftRadial (c : ℝ) (r : Radial) : Radial :=
  ⟨fun τ => decP r.W τ + c, fun i τ => if i = 0 then decP (r.V 0) τ + c else 0, r.life⟩

theorem measurable_shiftRadial {α : Type} [MeasurableSpace α] {c : α → ℝ} {r : α → Radial}
    (hc : Measurable c) (hr : Measurable r) : Measurable fun a => shiftRadial (c a) (r a) := by
  refine measurable_radial_mk ?_ ?_ (measurable_radial_life.comp hr) fun a => ⟨?_, fun i => ?_⟩
  · exact Measurable.of_eval fun τ => (measurable_decP_eval.comp
      (measurable_const.prodMk (measurable_radial_W.comp hr))).add hc
  · refine Measurable.of_eval fun i => Measurable.of_eval fun τ => ?_
    by_cases hi : i = 0
    · simp only [hi, if_true]
      exact (measurable_decP_eval.comp
        (measurable_const.prodMk ((measurable_radial_V 0).comp hr))).add hc
    · simp only [if_neg hi]
      exact measurable_const
  · exact (continuous_decP _).add continuous_const
  · by_cases hi : i = 0
    · simp only [hi, if_true]
      exact (continuous_decP _).add continuous_const
    · simp only [if_neg hi]
      exact continuous_const

/-! ## Charts -/

theorem cis_add_turns (x : ℝ) (k : ℤ) : cis (x + k*fullTurn) = cis x := by
  unfold cis fullTurn
  push_cast
  rw [add_mul, Complex.exp_add, show (k:ℂ)*(2*π)*Complex.I = (k:ℂ)*(2*π*Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem exists_turns_fracTurn (x : ℝ) : ∃ k : ℤ, fracTurn x = x + k*fullTurn := by
  have h : Complex.exp ((fracTurn x : ℂ)*Complex.I) = Complex.exp ((x : ℂ)*Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (cis x)
    have h2 : ‖cis x‖ = 1 := by
      unfold cis; exact Complex.norm_exp_ofReal_mul_I x
    rw [h2, Complex.ofReal_one, one_mul] at h1
    exact h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨k, ?_⟩
  have := congrArg Complex.im hk
  simp at this
  unfold fullTurn
  linarith

theorem fracTurn_add_turns (x : ℝ) (k : ℤ) : fracTurn (x + k*fullTurn) = fracTurn x := by
  unfold fracTurn; rw [cis_add_turns]

theorem measurable_fracTurn : Measurable fracTurn :=
  Complex.measurable_arg.comp
    (by unfold cis; fun_prop : Continuous cis).measurable

theorem measurable_shift_window {U : Window} (c : ℝ) : Measurable fun h : Fld U => shift h c :=
  IGBlueprint.Lib.N21_2.measurable_shift_eval.comp (measurable_const.prodMk measurable_id)

theorem reduceField_shift_int {U : Window} (r : ℝ) (H : Fld U) (n : ℤ) :
    reduceField r (shift H ((n:ℝ)*r)) = reduceField r H :=
  Quot.sound ⟨-n, by
    rw [IGBlueprint.Lib.N25_2Pin.shift_shift]
    push_cast
    rw [show (n:ℝ)*r + -(n:ℝ)*r = 0 by ring, IGBlueprint.Lib.N25_2Pin.shift_zero]⟩

variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- Restarting a chart at a later level is the radial change of chart. -/
theorem rechart_diskField (e : Inward) (hx : e.chain) (s : ℝ) (t : ℝ≥0) (i : ℤ) (H : PlaneField) :
    (e.future s i).rechart p.a p.σ p.b t (e.diskField p s H) = e.diskField p (s+t) H := by
  have hDo : IsOpen D := Metric.isOpen_ball
  have h0D : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  have hdW : points dWin = D := by
    show interior D = D
    exact hDo.interior_eq
  set r := e.future s i with hr
  set F := localCoord (e.f s) with hF
  set G := localCoord (e.f (s+t)) with hG
  set R := r.inv t with hR
  have hcomp : EqOn G (F ∘ R) D := (Compose e hx s t i).1
  have hw : Continuous e.w := continuousOn_univ.1 hx.2.1.1
  have hW : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 (t : ℝ)) := by
    have h : Continuous (fun u : ℝ => e.w (s + (u.toNNReal : ℝ)) + (i : ℝ)*fullTurn) :=
      (hw.comp (continuous_const.add
        (NNReal.continuous_coe.comp continuous_real_toNNReal))).add continuous_const
    exact h.continuousOn
  have hRd : DifferentiableOn ℂ R D := IGBlueprint.Lib.radialInv_differentiableOn hW
  have hRb : BijOn R D (radialDomain r.W t) := IGBlueprint.Lib.RadGen.bijOn_radialInv hW
  have hRm : MapsTo R D D := fun z hz =>
    IGBlueprint.Lib.RadSew.radialDomain_subset_D (hRb.mapsTo hz)
  have hR0 : R 0 = 0 := IGBlueprint.Lib.radialInv_zero hW
  have hRder : deriv R 0 = (Real.exp (-(t : ℝ)) : ℂ) :=
    (IGBlueprint.Lib.radialInv_hasDerivAt_zero hW).deriv.trans
      (by rw [Complex.ofReal_exp, Complex.ofReal_neg])
  obtain ⟨hFd, hFi, hF0, hF1⟩ := chain_chart e hx s
  obtain ⟨hGd, hGi, hG0, hG1⟩ := chain_chart e hx (s+t)
  have lF : DiskLogs F (-s) := diskLogs hFd hFi hF0 hF1
  have lG : DiskLogs G (-(s+t)) := diskLogs hGd hGi hG0 hG1
  have lR : DiskLogs R (-(t : ℝ)) := diskLogs hRd hRb.injOn hR0 hRder
  have hc := diskLogs_comp lF lR lG hFd hRd hRb.injOn hRm hR0 hcomp (by ring)
  set gF : ℂ → ℝ := fun u => p.a*(logRatio D F (-s) u).im + p.b*(logRatio D F (-s) u).re
    - p.σ*(logDeriv D F (-s) u).im with hgF
  set gG : ℂ → ℝ := fun u => p.a*(logRatio D G (-(s+t)) u).im
    + p.b*(logRatio D G (-(s+t)) u).re - p.σ*(logDeriv D G (-(s+t)) u).im with hgG
  set gR : ℂ → ℝ := fun z => p.a*(logRatio D R (-(t : ℝ)) z).im
    - p.σ*(logDeriv D R (-(t : ℝ)) z).im + p.b*(logRatio D R (-(t : ℝ)) z).re with hgR
  have contg : ∀ {f : ℂ → ℂ} {v : ℝ}, DiskLogs f v → ∀ a b c : ℝ,
      ContinuousOn (fun u => a*(logRatio D f v u).im + b*(logRatio D f v u).re
        - c*(logDeriv D f v u).im) D := by
    intro f v l a b c
    have h1 := l.ratio_diff.continuousOn
    have h2 := l.deriv_diff.continuousOn
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1)).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))
  have hgFc : ContinuousOn gF D := contg lF _ _ _
  have hgRc : ContinuousOn gR D := by
    refine (contg lR p.a p.b p.σ).congr fun z _ => ?_
    simp only [hgR]; ring
  have hFm : MapsTo F (points dWin) (points (⊤ : Window)) := fun _ _ => trivial
  have hrech : r.rechart p.a p.σ p.b t (e.diskField p s H)
      = pullAdd dWin R gR (pullAdd dWin F gF (-H)) := rfl
  have hfin : e.diskField p (s+t) H = pullAdd dWin G gG (-H) := rfl
  rw [hrech, hfin, N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := dWin) (W := dWin) (hdW.symm ▸ hFd)
    (hdW.symm ▸ hFi) hFm (hdW.symm ▸ hgFc) (hdW.symm ▸ hRd) (hdW.symm ▸ hRb.injOn)
    (by rw [hdW]; exact hRm) (hdW.symm ▸ hgRc)]
  refine N4_6FieldRead.pullAdd_congr_on _ (by rw [hdW]; exact hcomp.symm) (fun z hz => ?_)
  rw [hdW] at hz
  obtain ⟨c1, c2⟩ := hc z hz
  simp only [hgF, hgG, hgR, ← c1, ← c2, Complex.add_im, Complex.add_re]
  ring

/-- Adding a constant to the plane field adds its negative to every disk chart. -/
theorem diskField_shift (e : Inward) (hx : e.chain) (s : ℝ) (H : PlaneField) (c : ℝ) :
    e.diskField p s (shift H c) = shift (e.diskField p s H) (-c) := by
  have hDo : IsOpen D := Metric.isOpen_ball
  have hdW : points dWin = D := by
    show interior D = D
    exact hDo.interior_eq
  obtain ⟨hFd, hFi, hF0, hF1⟩ := chain_chart e hx s
  have lF : DiskLogs (localCoord (e.f s)) (-s) := diskLogs hFd hFi hF0 hF1
  set F := localCoord (e.f s) with hF
  set g : ℂ → ℝ := fun u => p.a*(logRatio D F (-s) u).im + p.b*(logRatio D F (-s) u).re
    - p.σ*(logDeriv D F (-s) u).im with hg
  have hgc : ContinuousOn g D := by
    have h1 := lF.ratio_diff.continuousOn
    have h2 := lF.deriv_diff.continuousOn
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1)).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))
  have hneg : -(shift H c) = shift (-H) (-c) := by
    refine DFunLike.ext _ _ fun φ => ?_
    change -(shift H c φ) = shift (-H) (-c) φ
    rw [IGBlueprint.Lib.N21_2.shift_apply_window, IGBlueprint.Lib.N21_2.shift_apply_window]
    change -(H φ + c*mass φ) = -(H φ) + -c*mass φ
    ring
  have hFm : MapsTo F (points dWin) (points (⊤ : Window)) := fun _ _ => trivial
  change pullAdd dWin F g (-(shift H c)) = shift (pullAdd dWin F g (-H)) (-c)
  rw [hneg]
  have h := IGBlueprint.Lib.PlaneTurn.pullAdd_shift (V := dWin) (U := ⊤) (f := F) (g := g)
    (g' := g) (hdW.symm ▸ hFd) (hdW.symm ▸ hFi) hFm (hdW.symm ▸ hgc)
    (-c) 0 (fun z _ => by simp) (-H)
  rwa [sub_zero] at h

/-! ## Card 31 -/

theorem atCut_reciprocal (r : Radial) (w v ρ : ℝ) (t : ℝ≥0) :
    r.atCut (CircleWord.reciprocal w v ρ) t = CircleWord.reciprocal (r.W t) (r.V 0 t) ρ := by
  simp [Radial.atCut, CircleWord.reciprocal, List.ofFn_succ, CircleWord.ρ, CircleWord.turns]

/-- What is read on the chart before the restart. -/
abbrev ChartState (Y : Type) := ℝ × Y × CircleWord

/-- **34.2/31**, with card 30 as the hypothesis `hRet`. -/
theorem early_kernel_of_retune (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r)
    (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (hR : d.restarts P)
    (s : ℝ) (n i : ℕ) (hi : i ≤ n)
    (hRet : ∀ (w v : ℝ), w-v ∈ Icc 0 fullTurn → ∀ k : ℤ,
      let a := CircleWord.reciprocal w v p.ρ
      let b := CircleWord.reciprocal (w+k*fullTurn) (v+k*fullTurn) p.ρ
      let T := fun x : DiskPair =>
        ((⟨fun t => x.1.W t + k*fullTurn,
          fun l t => if l = 0 then x.1.V 0 t + k*fullTurn else 0,
          x.1.life⟩ : Radial), shift x.2 (-p.P - (k:ℝ)*p.r))
      (diskK p.q p.b (p.C+p.P) a).map T = diskK p.q p.b p.C b) :
    let H₀ := fun (s : ℝ) (x : Ω) (u : ℝ) =>
      let v := min u s
      (cis (-(d.e x).w v),(d.e x).w v - (d.e x).v v)
    let Y₀ := fun (s : ℝ) (x : Ω) =>
      let e := d.e x; let c := -fracTurn (-e.w s) - e.w s
      let r : Radial := ⟨fun t => e.w (s+t) + c, fun i t => if i = 0 then e.v (s+t)+c else 0,⊤⟩
      diskReduction p.r (r, shift (e.diskField p s (d.h x).rep) (-p.P))
    Given (P.restrict {x | x ∈ d.active i ∧ d.s i x < s ∧ ∀ l ≤ n, x ∈ d.active l →
      d.time i x < d.time l x ∨ (d.time i x = d.time l x ∧ i ≤ l)}) (H₀ s) (Y₀ s)
      (fun z => (diskK p.q p.b p.C
        (CircleWord.reciprocal (-(z s).1.arg) (-(z s).1.arg-(z s).2) p.ρ)).map
          (diskReduction p.r)) := by
  intro H₀ Y₀
  set E : Set Ω := {x | x ∈ d.active i ∧ d.s i x < s ∧ ∀ l ≤ n, x ∈ d.active l →
    d.time i x < d.time l x ∨ (d.time i x = d.time l x ∧ i ≤ l)} with hE
  have hq : (0:ℝ) < p.q := lt_trans (by norm_num) hK
  obtain ⟨hPp, hfin⟩ := SurveyProbability hp P d hd
  have := hfin i
  -- the conditioning on the chart `i`, restricted to the event
  obtain ⟨⟨B0, hB0, hB0e⟩, -⟩ := First P d hd 0 s n i hi
  obtain ⟨C, hC, hCB⟩ := MeasurableSpace.measurableSet_comap.1 hB0
  have hEC : d.Z i ⁻¹' C =ᵐ[d.law P i] E := by
    rw [hCB]
    exact Filter.eventuallyEqSet_iff.2 (hB0e.mono fun x hx => hx.symm)
  have hν : (d.law P i).restrict (d.Z i ⁻¹' C) = P.restrict E := by
    rw [Measure.restrict_congr_set hEC]
    change (P.restrict (d.active i)).restrict E = P.restrict E
    have hsub : E ⊆ d.active i := fun x hx => hx.1
    rw [Measure.restrict_restrict₀' (hd.2.2 i).1, inter_eq_left.2 hsub]
  set ν := P.restrict E with hνd
  have hG : Given ν (d.Z i) (fun x => (d.tail i x, d.chart i x))
      (fun z => diskK p.q p.b (p.C+p.P) z.2.2) := by
    rw [← hν]
    exact IGBlueprint.Lib.N7_3OnePass.given_restrict_preimage (hR i) hC
  have hνle : ν ≤ d.law P i := by
    rw [← hν]; exact Measure.restrict_le_self
  have hνP : ν ≤ P := Measure.restrict_le_self
  -- the facts read on the event
  obtain ⟨-, f, hf, hfe⟩ := LevelRead P d hd i
  obtain ⟨_, _, _, _, ⟨_, R, hRm, hRae⟩, _⟩ := hd.2.2 i
  have hfν : ∀ᵐ x ∂ν, f (d.Z i x) = d.s i x := ae_mono hνle hfe
  have hRν : ∀ᵐ x ∂ν, R (d.Z i x) = (d.e x).record (d.time i x) := ae_mono hνle hRae
  have hch : ∀ᵐ x ∂ν, (d.e x).chain := ae_mono hνP (hd.2.1.mono fun x hx => hx.1)
  have hlt : ∀ᵐ x ∂ν, d.s i x < s := by
    have hnm : NullMeasurableSet E P := by
      have h1 : NullMeasurableSet E (d.law P i) :=
        ((hR i).1.nullMeasurable hC).congr hEC
      have h2 : NullMeasurableSet (E ∩ d.active i) P :=
        (nullMeasurableSet_restrict (hd.2.2 i).1).1 h1
      rwa [inter_eq_left.2 (fun x (hx : x ∈ E) => hx.1)] at h2
    exact (ae_restrict_mem₀ hnm).mono fun x hx => hx.2.1
  -- measurable descriptions of the two maps
  let tm : (ChartState Y) × DiskPair → ℝ≥0 := fun q => (s - f q.1).toNNReal
  have htm : Measurable tm := ((measurable_const (a := s)).sub (hf.comp measurable_fst)).real_toNNReal
  have hWq : Measurable fun q : (ChartState Y) × DiskPair => q.2.1.W :=
    measurable_radial_W.comp (measurable_fst.comp measurable_snd)
  have hVq : Measurable fun q : (ChartState Y) × DiskPair => q.2.1.V 0 :=
    (measurable_radial_V 0).comp (measurable_fst.comp measurable_snd)
  have hevW : ∀ (g : (ChartState Y) × DiskPair → ℝ≥0), Measurable g →
      Measurable fun q : (ChartState Y) × DiskPair => decP q.2.1.W (g q) :=
    fun g hg => measurable_decP_eval.comp (hg.prodMk hWq)
  have hevV : ∀ (g : (ChartState Y) × DiskPair → ℝ≥0), Measurable g →
      Measurable fun q : (ChartState Y) × DiskPair => decP (q.2.1.V 0) (g q) :=
    fun g hg => measurable_decP_eval.comp (hg.prodMk hVq)
  let Φ : (ChartState Y) × DiskPair → ℝ → ℂ × ℝ := fun q u =>
    if min u s ≤ f q.1 then
      (cis (-((R q.1).2.2.2.1 (min u s))),
        (R q.1).2.2.2.1 (min u s) - (R q.1).2.2.2.2 (min u s))
    else
      (cis (-(decP q.2.1.W (min u s - f q.1).toNNReal)),
        decP q.2.1.W (min u s - f q.1).toNNReal - decP (q.2.1.V 0) (min u s - f q.1).toNNReal)
  have hcism : Measurable cis := (by unfold cis; fun_prop : Continuous cis).measurable
  have hΦ : Measurable Φ := by
    refine Measurable.of_eval fun u => ?_
    have hR1 : Measurable fun q : (ChartState Y) × DiskPair => (R q.1).2.2.2.1 (min u s) :=
      (measurable_pi_apply (min u s)).comp (measurable_fst.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp (hRm.comp measurable_fst)))))
    have hR2 : Measurable fun q : (ChartState Y) × DiskPair => (R q.1).2.2.2.2 (min u s) :=
      (measurable_pi_apply (min u s)).comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp (hRm.comp measurable_fst)))))
    have hτ : Measurable fun q : (ChartState Y) × DiskPair => (min u s - f q.1).toNNReal :=
      ((measurable_const (a := min u s)).sub (hf.comp measurable_fst)).real_toNNReal
    exact Measurable.ite (measurableSet_le measurable_const (hf.comp measurable_fst))
      ((hcism.comp hR1.neg).prodMk (hR1.sub hR2))
      ((hcism.comp (hevW _ hτ).neg).prodMk ((hevW _ hτ).sub (hevV _ hτ)))
  obtain ⟨F, hFm, hFe⟩ := IGBlueprint.Lib.N21_2.exists_disk_rechart_eval p
  let cq : (ChartState Y) × DiskPair → ℝ := fun q =>
    -fracTurn (-(decP q.2.1.W (tm q))) - decP q.2.1.W (tm q)
  have hcq : Measurable cq :=
    (measurable_fracTurn.comp (hevW tm htm).neg).neg.sub (hevW tm htm)
  let rq : (ChartState Y) × DiskPair → Radial := fun q =>
    ⟨fun τ => decP q.2.1.W (tm q + τ) + cq q,
      fun l τ => if l = 0 then decP (q.2.1.V 0) (tm q + τ) + cq q else 0,
      q.2.1.life - tm q⟩
  have hrq : Measurable rq := by
    refine measurable_radial_mk ?_ ?_ ?_ fun q => ⟨?_, fun l => ?_⟩
    · exact Measurable.of_eval fun τ => (hevW _ (htm.add_const τ)).add hcq
    · refine Measurable.of_eval fun l => Measurable.of_eval fun τ => ?_
      by_cases hl : l = 0
      · simp only [hl, if_true]
        exact (hevV _ (htm.add_const τ)).add hcq
      · simp only [if_neg hl]
        exact measurable_const
    · exact (measurable_radial_life.comp (measurable_fst.comp measurable_snd)).sub
        htm.coe_nnreal_ennreal
    · exact ((continuous_decP _).comp (continuous_const.add continuous_id)).add continuous_const
    · by_cases hl : l = 0
      · simp only [hl, if_true]
        exact ((continuous_decP _).comp (continuous_const.add continuous_id)).add continuous_const
      · simp only [if_neg hl]
        exact continuous_const
  have hred : Measurable fun h : DiskField =>
      reduceField p.r (restrictField punctured (shift h (-p.P))) := by
    have h1 := IGBlueprint.Lib.N24_1.measurable_diskReduction p.r
    have h2 : Measurable fun h : DiskField =>
        diskReduction p.r ((default : Radial), shift h (-p.P)) :=
      h1.comp (measurable_const.prodMk (measurable_shift_window _))
    exact measurable_snd.comp h2
  let Ψ : (ChartState Y) × DiskPair → Radial × ModField punctured p.r := fun q =>
    (rq q, reduceField p.r (restrictField punctured
      (shift (F ((enc (decP q.2.1.W), tm q), q.2.2)) (-p.P))))
  have hΨ : Measurable Ψ :=
    hrq.prodMk (hred.comp (hFm.comp
      (((measurable_enc.comp (measurable_decP.comp hWq)).prodMk htm).prodMk
        (measurable_snd.comp measurable_snd))))
  -- the tail has continuous paths, infinite life, and gaps in range
  set Good : Set ((ChartState Y) × DiskPair) := {q | (Continuous q.2.1.W ∧ ∀ l, Continuous (q.2.1.V l)) ∧
    q.2.1.life = ⊤ ∧ decP q.2.1.W (tm q) - decP (q.2.1.V 0) (tm q) ∈ Icc 0 fullTurn}
    with hGood
  have hGoodm : MeasurableSet Good := by
    have h1 : MeasurableSet {q : (ChartState Y) × DiskPair |
        Continuous q.2.1.W ∧ ∀ l, Continuous (q.2.1.V l)} :=
      (measurable_fst.comp measurable_snd) measurableSet_radial_continuous
    have h2 : MeasurableSet {q : (ChartState Y) × DiskPair | q.2.1.life = ⊤} :=
      (measurable_radial_life.comp (measurable_fst.comp measurable_snd))
        (measurableSet_singleton ⊤)
    have h3 : MeasurableSet {q : (ChartState Y) × DiskPair |
        decP q.2.1.W (tm q) - decP (q.2.1.V 0) (tm q) ∈ Icc 0 fullTurn} :=
      ((hevW tm htm).sub (hevV tm htm)) measurableSet_Icc
    exact h1.inter (h2.inter h3)
  have htail : ∀ᵐ x ∂ν, (Continuous (d.tail i x).W ∧ ∀ l, Continuous ((d.tail i x).V l)) ∧
      (d.tail i x).W = (fun t : ℝ≥0 => (d.e x).w (d.s i x + t) + (d.turn i x : ℝ)*fullTurn) ∧
      (d.tail i x).V 0 = (fun t : ℝ≥0 => (d.e x).v (d.s i x + t) + (d.turn i x : ℝ)*fullTurn) := by
    filter_upwards [hch] with x hx
    have hw : Continuous (d.e x).w := continuousOn_univ.1 hx.2.1.1
    have hv : Continuous (d.e x).v := continuousOn_univ.1 hx.2.1.2.1
    have hc : ∀ g : ℝ → ℝ, Continuous g →
        Continuous fun t : ℝ≥0 => g (d.s i x + t) + (d.turn i x : ℝ)*fullTurn := fun g hg =>
      (hg.comp (continuous_const.add NNReal.continuous_coe)).add continuous_const
    refine ⟨⟨hc _ hw, fun l => ?_⟩, rfl, rfl⟩
    by_cases hl : l = 0
    · subst hl; exact hc _ hv
    · have : (d.tail i x).V l = fun _ => 0 := by
        funext t; exact if_neg hl
      rw [this]; exact continuous_const
  have hGoodν : ∀ᵐ x ∂ν, (d.Z i x, (d.tail i x, d.chart i x)) ∈ Good := by
    filter_upwards [htail, hch, hfν, hlt] with x hx hc hfx hsx
    obtain ⟨h1, hWe, hVe⟩ := hx
    refine ⟨h1, rfl, ?_⟩
    change decP (d.tail i x).W (s - f (d.Z i x)).toNNReal
      - decP ((d.tail i x).V 0) (s - f (d.Z i x)).toNNReal ∈ Icc 0 fullTurn
    rw [decP_of_continuous h1.1, decP_of_continuous (h1.2 0), hWe, hVe]
    have h := (hc.2.1.2.2 (d.s i x + ((s - f (d.Z i x)).toNNReal : ℝ)) trivial).1
    convert h using 1
    ring
  have hfibG := ae_fiber_of_given hG hGoodm hGoodν
  -- the conditional law at the final time
  set M : (ℝ → ℂ × ℝ) → Measure (Radial × ModField punctured p.r) := fun z =>
    (diskK p.q p.b p.C (CircleWord.reciprocal (-(z s).1.arg) (-(z s).1.arg-(z s).2) p.ρ)).map
      (diskReduction p.r) with hMd
  have hdm : Measurable (diskReduction p.r) := IGBlueprint.Lib.N24_1.measurable_diskReduction p.r
  have hKD := Classical.epsilon_spec
    (IGBlueprint.Lib.N21_1Pair.exists_diskKernels_all p.q p.b p.C hq)
  -- the two maps are the ones of the card on the event
  have hΦe : (fun x => Φ (d.Z i x, (d.tail i x, d.chart i x))) =ᵐ[ν] H₀ s := by
    filter_upwards [htail, hfν, hRν] with x hx hfx hRx
    obtain ⟨h1, hWe, hVe⟩ := hx
    funext u
    change Φ (d.Z i x, (d.tail i x, d.chart i x)) u
      = (cis (-(d.e x).w (min u s)), (d.e x).w (min u s) - (d.e x).v (min u s))
    simp only [Φ, hfx, hRx]
    split_ifs with h
    · obtain ⟨k, hk⟩ := exists_turns_fracTurn ((d.e x).w (d.s i x))
      have ha : (d.e x).w (d.s i x) - fracTurn ((d.e x).w (d.s i x)) = ((-k : ℤ):ℝ)*fullTurn := by
        rw [hk]; push_cast; ring
      have hsA : (d.e x).A (d.time i x) = d.s i x := rfl
      have h4 : ((d.e x).record (d.time i x)).2.2.2.1 (min u s)
          = (d.e x).w (min u s) - ((-k : ℤ):ℝ)*fullTurn := by
        change (d.e x).w (min ((d.e x).A (d.time i x)) (min u s))
          - ((d.e x).w ((d.e x).A (d.time i x)) - fracTurn ((d.e x).w ((d.e x).A (d.time i x))))
          = _
        rw [hsA, min_eq_right h, ha]
      have h5 : ((d.e x).record (d.time i x)).2.2.2.2 (min u s)
          = (d.e x).v (min u s) - ((-k : ℤ):ℝ)*fullTurn := by
        change (d.e x).v (min ((d.e x).A (d.time i x)) (min u s))
          - ((d.e x).w ((d.e x).A (d.time i x)) - fracTurn ((d.e x).w ((d.e x).A (d.time i x))))
          = _
        rw [hsA, min_eq_right h, ha]
      rw [h4, h5]
      refine Prod.ext ?_ (by ring)
      change cis (-((d.e x).w (min u s) - ((-k : ℤ):ℝ)*fullTurn)) = cis (-(d.e x).w (min u s))
      rw [show -((d.e x).w (min u s) - ((-k : ℤ):ℝ)*fullTurn)
        = -(d.e x).w (min u s) + ((-k : ℤ):ℝ)*fullTurn by ring, cis_add_turns]
    · have hτ : d.s i x + ((min u s - d.s i x).toNNReal : ℝ) = min u s := by
        rw [Real.coe_toNNReal _ (sub_nonneg.2 (not_le.1 h).le)]; ring
      rw [decP_of_continuous h1.1, decP_of_continuous (h1.2 0), hWe, hVe]
      simp only [hτ]
      refine Prod.ext ?_ (by ring)
      change cis (-((d.e x).w (min u s) + (d.turn i x : ℝ)*fullTurn)) = cis (-(d.e x).w (min u s))
      rw [show -((d.e x).w (min u s) + (d.turn i x : ℝ)*fullTurn)
        = -(d.e x).w (min u s) + ((-(d.turn i x) : ℤ):ℝ)*fullTurn by push_cast; ring,
        cis_add_turns]
  have hΨe : (fun x => Ψ (d.Z i x, (d.tail i x, d.chart i x))) =ᵐ[ν] Y₀ s := by
    filter_upwards [htail, hch, hfν, hlt] with x hx hc hfx hsx
    obtain ⟨h1, hWe, hVe⟩ := hx
    set t : ℝ≥0 := (s - d.s i x).toNNReal with ht
    have hst : d.s i x + (t : ℝ) = s := by
      rw [ht, Real.coe_toNNReal _ (sub_nonneg.2 hsx.le)]; ring
    have htmx : tm (d.Z i x, (d.tail i x, d.chart i x)) = t := by
      change (s - f (d.Z i x)).toNNReal = t
      rw [hfx]
    have hst' : ∀ τ : ℝ≥0, d.s i x + ((t+τ : ℝ≥0) : ℝ) = s + τ := by
      intro τ; rw [NNReal.coe_add, ← add_assoc, hst]
    have hW' : ∀ τ : ℝ≥0, (d.tail i x).W (t+τ) = (d.e x).w (s+τ) + (d.turn i x : ℝ)*fullTurn := by
      intro τ; rw [hWe]; simp only [hst']
    have hV' : ∀ τ : ℝ≥0, (d.tail i x).V 0 (t+τ) = (d.e x).v (s+τ) + (d.turn i x : ℝ)*fullTurn := by
      intro τ; rw [hVe]; simp only [hst']
    have hcx : cq (d.Z i x, (d.tail i x, d.chart i x))
        = -fracTurn (-(d.e x).w s) - (d.e x).w s - (d.turn i x : ℝ)*fullTurn := by
      change -fracTurn (-(decP (d.tail i x).W (tm (d.Z i x, (d.tail i x, d.chart i x)))))
        - decP (d.tail i x).W (tm (d.Z i x, (d.tail i x, d.chart i x))) = _
      have h0 := hW' 0
      simp only [add_zero, NNReal.coe_zero] at h0
      rw [htmx, decP_of_continuous h1.1, h0,
        show -((d.e x).w s + (d.turn i x : ℝ)*fullTurn)
          = -(d.e x).w s + ((-(d.turn i x) : ℤ):ℝ)*fullTurn by push_cast; ring,
        fracTurn_add_turns]
      ring
    refine Prod.ext ?_ ?_
    · change rq (d.Z i x, (d.tail i x, d.chart i x)) = _
      change (⟨_, _, _⟩ : Radial) = ⟨_, _, _⟩
      congr 1
      · funext τ
        change decP (d.tail i x).W (tm (d.Z i x, (d.tail i x, d.chart i x)) + τ)
          + cq (d.Z i x, (d.tail i x, d.chart i x))
          = (d.e x).w (s+τ) + (-fracTurn (-(d.e x).w s) - (d.e x).w s)
        rw [htmx, hcx, decP_of_continuous h1.1, hW']
        ring
      · funext l τ
        change (if l = 0 then decP ((d.tail i x).V 0)
          (tm (d.Z i x, (d.tail i x, d.chart i x)) + τ)
          + cq (d.Z i x, (d.tail i x, d.chart i x)) else 0)
          = if l = 0 then (d.e x).v (s+τ) + (-fracTurn (-(d.e x).w s) - (d.e x).w s) else 0
        rw [htmx, hcx, decP_of_continuous (h1.2 0), hV']
        split_ifs
        · ring
        · rfl
    · change reduceField p.r (restrictField punctured (shift (F ((enc (decP (d.tail i x).W),
          tm (d.Z i x, (d.tail i x, d.chart i x))), d.chart i x)) (-p.P)))
        = reduceField p.r (restrictField punctured
          (shift ((d.e x).diskField p s (d.h x).rep) (-p.P)))
      have hF1 : F ((enc (decP (d.tail i x).W), t), d.chart i x)
          = (d.tail i x).rechart p.a p.σ p.b t (d.chart i x) := by
        rw [decP_of_continuous h1.1]
        exact hFe _ h1.1 _ _
      have hF2 : (d.tail i x).rechart p.a p.σ p.b t (d.chart i x)
          = shift ((d.e x).diskField p s (d.h x).rep) (-((d.pin i x : ℝ)*p.r)) := by
        have h := rechart_diskField (p := p) (d.e x) hc (d.s i x) t (d.turn i x) (d.field i x)
        rw [hst] at h
        exact h.trans (diskField_shift (p := p) (d.e x) hc s (d.h x).rep (d.pin i x*p.r))
      rw [htmx, hF1, hF2]
      have hsub : punctured ≤ dWin := interior_mono diff_subset
      rw [IGBlueprint.Lib.N21_2.restrict_shift hsub, IGBlueprint.Lib.N21_2.restrict_shift hsub,
        IGBlueprint.Lib.N21_2.restrict_shift hsub,
        show ∀ H : Fld punctured, shift (shift H (-((d.pin i x : ℝ)*p.r))) (-p.P)
          = shift (shift H (-p.P)) (((-(d.pin i x) : ℤ):ℝ)*p.r) from fun H => by
            rw [IGBlueprint.Lib.N25_2Pin.shift_shift, IGBlueprint.Lib.N25_2Pin.shift_shift]
            push_cast; ring_nf,
        reduceField_shift_int]
  -- the word at the final time is ordered
  have hword : ∀ᵐ x ∂ν, (d.e x).w s - (d.e x).v s ∈ Icc 0 fullTurn ∧
      -(H₀ s x s).1.arg = (d.e x).w s + (-fracTurn (-(d.e x).w s) - (d.e x).w s) ∧
      -(H₀ s x s).1.arg - (H₀ s x s).2
        = (d.e x).v s + (-fracTurn (-(d.e x).w s) - (d.e x).w s) := by
    filter_upwards [hch] with x hx
    refine ⟨(hx.2.1.2.2 s trivial).1, ?_⟩
    have h1 : (H₀ s x s).1.arg = fracTurn (-(d.e x).w s) := by
      change (cis (-(d.e x).w (min s s))).arg = _
      rw [min_self]; rfl
    have h2 : (H₀ s x s).2 = (d.e x).w s - (d.e x).v s := by
      change (d.e x).w (min s s) - (d.e x).v (min s s) = _
      rw [min_self]
    rw [h1, h2]
    constructor <;> ring
  have hH0m : AEMeasurable (H₀ s) ν :=
    ((hΦ.comp_aemeasurable (hG.1.prodMk hG.2.1)).congr hΦe)
  set word : (ℝ → ℂ × ℝ) → CircleWord := fun z =>
    CircleWord.reciprocal (-(z s).1.arg) (-(z s).1.arg - (z s).2) p.ρ with hwordd
  have hθm : Measurable fun z : ℝ → ℂ × ℝ => -(z s).1.arg :=
    (Complex.measurable_arg.comp (measurable_fst.comp (measurable_pi_apply s))).neg
  have hwm : Measurable word := (IGBlueprint.Lib.N21_3.measurable_reciprocal p.ρ).comp
    (hθm.prodMk (hθm.sub (measurable_snd.comp (measurable_pi_apply s))))
  set Sm : Set (ℝ → ℂ × ℝ) := {z | (z s).2 ∈ Icc (0:ℝ) (2*π)} with hSm
  have hSmm : MeasurableSet Sm := (measurable_snd.comp (measurable_pi_apply s)) measurableSet_Icc
  have hS0 : ∀ᵐ z ∂ν.map (fun x => Φ (d.Z i x, (d.tail i x, d.chart i x))), z ∈ Sm := by
    rw [Measure.map_congr hΦe]
    refine (ae_map_iff hH0m hSmm).2 ?_
    filter_upwards [hch] with x hx
    change (d.e x).w (min s s) - (d.e x).v (min s s) ∈ Icc (0:ℝ) (2*π)
    rw [min_self]
    exact (hx.2.1.2.2 s trivial).1
  have hMm : AEMeasurable M (ν.map fun x => Φ (d.Z i x, (d.tail i x, d.chart i x))) := by
    obtain ⟨⟨L0, hL0, hL0e⟩, -⟩ := hKD.1
    refine ⟨fun z => (L0 (word z)).map (diskReduction p.r),
      (Measure.measurable_map _ hdm).comp (hL0.comp hwm), ?_⟩
    filter_upwards [hS0] with z hz
    change (diskK p.q p.b p.C (word z)).map (diskReduction p.r) = _
    rw [hL0e (show word z ∈ {a : CircleWord | a.ordered} from ordered_recip hz)]
    rfl
  have hMp : ∀ᵐ z ∂ν.map (fun x => Φ (d.Z i x, (d.tail i x, d.chart i x))),
      IsProbabilityMeasure (M z) := by
    filter_upwards [hS0] with z hz
    have := hKD.1.2 (word z) (ordered_recip hz)
    exact (Measure.isProbabilityMeasure_map_iff hdm.aemeasurable).2 this
  -- the fibres
  have hfib : ∀ᵐ x ∂ν, ∀ (A : Set (ℝ → ℂ × ℝ)) (B : Set (Radial × ModField punctured p.r)),
      MeasurableSet A → MeasurableSet B →
      diskK p.q p.b (p.C+p.P) (d.Z i x).2.2
          {y | Φ (d.Z i x, y) ∈ A ∧ Ψ (d.Z i x, y) ∈ B}
        = ∫⁻ y in {y | Φ (d.Z i x, y) ∈ A}, M (Φ (d.Z i x, y)) B
            ∂diskK p.q p.b (p.C+p.P) (d.Z i x).2.2 := by
    filter_upwards [hfibG, hch, hfν, hlt] with x hgood hc hfx hsx
    intro A B hA hB
    set z : (ChartState Y) := d.Z i x with hz
    set t : ℝ≥0 := (s - f z).toNNReal with ht
    have htpos : (t:ℝ) = s - f z := by
      rw [ht, Real.coe_toNNReal _ (sub_nonneg.2 (hfx ▸ hsx.le))]
    have hfzs : f z < s := hfx ▸ hsx
    -- the word at the chart level
    set a : CircleWord := z.2.2 with ha
    have haw : a = CircleWord.reciprocal ((d.e x).w (d.s i x) + (d.turn i x : ℝ)*fullTurn)
        ((d.e x).v (d.s i x) + (d.turn i x : ℝ)*fullTurn) p.ρ := rfl
    have hao : a.ordered := by
      have h := (Reciprocal hp (d.e x) hc (d.s i x) (d.turn i x)).1
      exact h.1
    have hKDP := Classical.epsilon_spec
      (IGBlueprint.Lib.N21_1Pair.exists_diskKernels_all p.q p.b (p.C+p.P) hq)
    set κ := diskK p.q p.b (p.C+p.P) with hκ
    have hκa : IsProbabilityMeasure (κ a) := hKDP.1.2 a hao
    have hlife : ∀ᵐ y ∂κ a, y.1.life = ⊤ := hgood.mono fun y hy => hy.2.1
    have hstop : RecordStop (radial p.q (p.b/Real.sqrt p.q) a) Radial.past (fun _ => t) := by
      refine ⟨aemeasurable_const, fun u => ?_⟩
      by_cases h : t ≤ u
      · exact ⟨univ, @MeasurableSet.univ _ (observed fun r => Radial.past r u),
          Eventually.of_forall fun r => iff_of_true h trivial⟩
      · exact ⟨∅, @MeasurableSet.empty _ (observed fun r => Radial.past r u),
          Eventually.of_forall fun r => iff_of_false h (notMem_empty r)⟩
    obtain ⟨_, _, hmart⟩ := (hKDP.2 a hao).2.2
    have hR0 := (hmart (fun _ => t) hstop).2.2
    have hrestr : (κ a).restrict {y : DiskPair | (t:ℝ≥0∞) < y.1.life} = κ a :=
      Measure.restrict_eq_self_of_ae_mem (hlife.mono fun y hy => by
        change (t:ℝ≥0∞) < y.1.life
        rw [hy]; exact ENNReal.coe_lt_top)
    have hstr : a.strength p.q = p.a := by rw [haw]; exact IGBlueprint.Lib.N21_2.reciprocal_strength p _ _
    set Rc : DiskPair → ℝ≥0 × (_ × _ × _) × CircleWord := fun y => y.1.record a t with hRc
    set Q : DiskPair → DiskPair := fun y => (y.1.rest t, y.1.rechart p.a p.σ p.b t y.2) with hQ
    have hG0 : Given (κ a) Rc Q (fun rec => κ rec.2.2) := by
      have h := hR0
      change Given ((κ a).restrict {y : DiskPair | (t:ℝ≥0∞) < y.1.life})
        (fun y => y.1.record a t)
        (fun y => (y.1.rest t, y.1.rechart (a.strength p.q) (chi p.q) p.b t y.2))
        (fun rec => κ rec.2.2) at h
      rw [hrestr, hstr] at h
      exact h
    have hrec : ∀ y : DiskPair, (Rc y).2.2
        = CircleWord.reciprocal (y.1.W t) (y.1.V 0 t) p.ρ := by
      intro y
      change y.1.atCut a t = _
      rw [haw, atCut_reciprocal]
    -- the maps as functions of the record and of the restarted pair
    set A' : ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord → ℝ → ℂ × ℝ := fun rec u =>
      if min u s ≤ f z then
        (cis (-((R z).2.2.2.1 (min u s))), (R z).2.2.2.1 (min u s) - (R z).2.2.2.2 (min u s))
      else
        (cis (-(rec.2.1.1 (min u s - f z).toNNReal)),
          rec.2.1.1 (min u s - f z).toNNReal - rec.2.1.2.1 0 (min u s - f z).toNNReal)
      with hA'
    let c' : ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord → ℝ := fun rec =>
      -fracTurn (-rec.2.2.w) - rec.2.2.w
    let B' : (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) × DiskPair →
        Radial × ModField punctured p.r := fun q =>
      (shiftRadial (c' q.1) q.2.1,
        reduceField p.r (restrictField punctured (shift q.2.2 (-p.P))))
    have hA'm : Measurable A' := by
      refine Measurable.of_eval fun u => ?_
      by_cases h : min u s ≤ f z
      · simp only [hA', if_pos h]; exact measurable_const
      · simp only [hA', if_neg h]
        have h1 : Measurable fun rec : ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord =>
            rec.2.1.1 (min u s - f z).toNNReal :=
          (measurable_pi_apply _).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
        have h2 : Measurable fun rec : ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord =>
            rec.2.1.2.1 0 (min u s - f z).toNNReal :=
          (measurable_pi_apply _).comp ((measurable_pi_apply 0).comp
            (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))))
        exact (hcism.comp h1.neg).prodMk (h1.sub h2)
    have hwm' : Measurable fun a : CircleWord => a.w :=
      measurable_fst.comp (comap_measurable fun a : CircleWord => (a.w, a.data))
    have hc'm : Measurable c' := by
      have h1 : Measurable fun rec : ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord =>
          rec.2.2.w := hwm'.comp (measurable_snd.comp measurable_snd)
      exact (measurable_fracTurn.comp h1.neg).neg.sub h1
    have hB'm : Measurable B' :=
      (measurable_shiftRadial (hc'm.comp measurable_fst)
        (measurable_fst.comp measurable_snd)).prodMk
        (hred.comp (measurable_snd.comp measurable_snd))
    -- equality on good samples
    have hA'e : ∀ᵐ y ∂κ a, Φ (z, y) = A' (Rc y) := by
      filter_upwards [hgood] with y hy
      funext u
      by_cases h : min u s ≤ f z
      · simp only [Φ, hA', if_pos h]
      · have hτ : (min u s - f z).toNNReal ≤ t := by
          rw [ht]; exact Real.toNNReal_le_toNNReal (by linarith [min_le_right u s])
        have h1 : (Rc y).2.1.1 (min u s - f z).toNNReal = y.1.W (min u s - f z).toNNReal := by
          change y.1.W (min t (min u s - f z).toNNReal) = _
          rw [min_eq_right hτ]
        have h2 : (Rc y).2.1.2.1 0 (min u s - f z).toNNReal
            = y.1.V 0 (min u s - f z).toNNReal := by
          change y.1.V 0 (min t (min u s - f z).toNNReal) = _
          rw [min_eq_right hτ]
        have hWc : Continuous y.1.W := hy.1.1
        have hVc : Continuous (y.1.V 0) := hy.1.2 0
        simp only [Φ, hA', if_neg h]
        rw [h1, h2, decP_of_continuous hWc, decP_of_continuous hVc]
    have hB'e : ∀ᵐ y ∂κ a, Ψ (z, y) = B' (Rc y, Q y) := by
      filter_upwards [hgood] with y hy
      have hWc : Continuous y.1.W := hy.1.1
      have hVc : Continuous (y.1.V 0) := hy.1.2 0
      have htmy : tm (z, y) = t := rfl
      have hcy : cq (z, y) = c' (Rc y) := by
        change -fracTurn (-(decP y.1.W t)) - decP y.1.W t
          = -fracTurn (-(Rc y).2.2.w) - (Rc y).2.2.w
        rw [decP_of_continuous hWc, hrec]
        rfl
      have hWr : Continuous (y.1.rest t).W := hWc.comp (continuous_const.add continuous_id)
      have hVr : Continuous ((y.1.rest t).V 0) := hVc.comp (continuous_const.add continuous_id)
      refine Prod.ext ?_ ?_
      · change (⟨_, _, _⟩ : Radial) = ⟨_, _, _⟩
        congr 1
        · funext τ
          change decP y.1.W (tm (z, y) + τ) + cq (z, y)
            = decP (y.1.rest t).W τ + c' (Rc y)
          rw [htmy, hcy, decP_of_continuous hWc, decP_of_continuous hWr]
          rfl
        · funext l τ
          change (if l = 0 then decP (y.1.V 0) (tm (z, y) + τ) + cq (z, y) else 0)
            = if l = 0 then decP ((y.1.rest t).V 0) τ + c' (Rc y) else 0
          rw [htmy, hcy, decP_of_continuous hVc, decP_of_continuous hVr]
          rfl
      · change reduceField p.r (restrictField punctured
            (shift (F ((enc (decP y.1.W), tm (z, y)), y.2)) (-p.P)))
          = reduceField p.r (restrictField punctured
            (shift (y.1.rechart p.a p.σ p.b t y.2) (-p.P)))
        rw [htmy, decP_of_continuous hWc, hFe _ hWc]
    have hMe : ∀ y : DiskPair, Φ (z, y) = A' (Rc y) → M (Φ (z, y)) = M (A' (Rc y)) :=
      fun y h => by rw [h]
    -- the restarted pair has continuous paths
    have hQc : ∀ᵐ y ∂κ a, ∀ᵐ q ∂κ (Rc y).2.2, Continuous q.1.W ∧ ∀ l, Continuous (q.1.V l) := by
      have hS : MeasurableSet {q : (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) ×
          DiskPair | Continuous q.2.1.W ∧ ∀ l, Continuous (q.2.1.V l)} :=
        (measurable_fst.comp measurable_snd) measurableSet_radial_continuous
      have h := ae_fiber_of_given hG0 hS (hgood.mono fun y hy =>
        ⟨hy.1.1.comp (continuous_const.add continuous_id),
          fun l => (hy.1.2 l).comp (continuous_const.add continuous_id)⟩)
      exact h
    -- the kernel after the change of angle lift
    have hgapt : ∀ᵐ y ∂κ a, y.1.W t - y.1.V 0 t ∈ Icc 0 fullTurn := by
      filter_upwards [hgood] with y hy
      have h := hy.2.2
      have htmy : tm (z, y) = t := rfl
      rwa [htmy, decP_of_continuous hy.1.1, decP_of_continuous (hy.1.2 0)] at h
    have hinner : ∀ᵐ y ∂κ a,
        κ (Rc y).2.2 {q | B' (Rc y, q) ∈ B} = M (A' (Rc y)) B := by
      filter_upwards [hQc, hgapt] with y hyc hyg
      set w := y.1.W t with hw
      set v := y.1.V 0 t with hv
      have hbo : (CircleWord.reciprocal w v p.ρ).ordered := by
        have h := ordered_recip (θ := w) (χ := w - v) (ρ := p.ρ) hyg
        rwa [sub_sub_cancel] at h
      obtain ⟨m, hm⟩ := exists_turns_fracTurn (-w)
      have hcm : c' (Rc y) = ((-m : ℤ):ℝ)*fullTurn := by
        change -fracTurn (-(Rc y).2.2.w) - (Rc y).2.2.w = _
        rw [hrec]
        change -fracTurn (-w) - w = _
        rw [hm]; push_cast; ring
      have hcont : ∀ᵐ q ∂κ (CircleWord.reciprocal w v p.ρ),
          Continuous q.1.W ∧ ∀ l, Continuous (q.1.V l) := by
        rw [← hrec]; exact hyc
      set k : ℤ := -m with hk
      let T : DiskPair → DiskPair := fun x =>
        ((⟨fun τ => x.1.W τ + k*fullTurn,
          fun l τ => if l = 0 then x.1.V 0 τ + k*fullTurn else 0,
          x.1.life⟩ : Radial), shift x.2 (-p.P - (k:ℝ)*p.r))
      let T' : DiskPair → DiskPair := fun x =>
        (shiftRadial (k*fullTurn) x.1, shift x.2 (-p.P - (k:ℝ)*p.r))
      have hT'm : Measurable T' :=
        (measurable_shiftRadial measurable_const measurable_fst).prodMk
          ((measurable_shift_window _).comp measurable_snd)
      have hTT : T =ᵐ[κ (CircleWord.reciprocal w v p.ρ)] T' := by
        filter_upwards [hcont] with q hq'
        refine Prod.ext ?_ rfl
        change (⟨_, _, _⟩ : Radial) = ⟨_, _, _⟩
        rw [decP_of_continuous hq'.1, decP_of_continuous (hq'.2 0)]
      have hret := hRet w v hyg k
      change (κ (CircleWord.reciprocal w v p.ρ)).map T
        = diskK p.q p.b p.C (CircleWord.reciprocal (w+k*fullTurn) (v+k*fullTurn) p.ρ) at hret
      rw [Measure.map_congr hTT] at hret
      have hcomp : (fun q => B' (Rc y, q)) = diskReduction p.r ∘ T' := by
        funext q
        refine Prod.ext ?_ ?_
        · change shiftRadial (c' (Rc y)) q.1 = shiftRadial (k*fullTurn) q.1
          rw [hcm]
        · change reduceField p.r (restrictField punctured (shift q.2 (-p.P)))
            = reduceField p.r (restrictField punctured (shift q.2 (-p.P - (k:ℝ)*p.r)))
          have hsub : punctured ≤ dWin := interior_mono diff_subset
          rw [IGBlueprint.Lib.N21_2.restrict_shift hsub, IGBlueprint.Lib.N21_2.restrict_shift hsub,
            show ∀ H : Fld punctured, shift H (-p.P - (k:ℝ)*p.r)
              = shift (shift H (-p.P)) (((-k : ℤ):ℝ)*p.r) from fun H => by
                rw [IGBlueprint.Lib.N25_2Pin.shift_shift]; push_cast; ring_nf,
            reduceField_shift_int]
      have hword' : word (A' (Rc y))
          = CircleWord.reciprocal (w+k*fullTurn) (v+k*fullTurn) p.ρ := by
        have h1 : A' (Rc y) s = (cis (-w), w - v) := by
          have hτ : (min s s - f z).toNNReal = t := by rw [min_self, ht]
          have h2 : (Rc y).2.1.1 t = w := by
            change y.1.W (min t t) = _
            rw [min_self]
          have h3 : (Rc y).2.1.2.1 0 t = v := by
            change y.1.V 0 (min t t) = _
            rw [min_self]
          have h4 : ¬ min s s ≤ f z := by rw [min_self]; exact not_le.2 hfzs
          simp only [hA', if_neg h4, hτ, h2, h3]
        have h5 : (cis (-w)).arg = -w + m*fullTurn := hm
        change CircleWord.reciprocal (-(A' (Rc y) s).1.arg)
          (-(A' (Rc y) s).1.arg - (A' (Rc y) s).2) p.ρ = _
        rw [h1]
        change CircleWord.reciprocal (-(cis (-w)).arg) (-(cis (-w)).arg - (w - v)) p.ρ = _
        rw [h5]
        congr 1 <;> (rw [hk]; push_cast; ring)
      have hsB : MeasurableSet {q : DiskPair | B' (Rc y, q) ∈ B} :=
        (hB'm.comp measurable_prodMk_left) hB
      rw [hrec]
      change κ (CircleWord.reciprocal w v p.ρ) ((fun q => B' (Rc y, q)) ⁻¹' B)
        = (diskK p.q p.b p.C (word (A' (Rc y)))).map (diskReduction p.r) B
      rw [hword', ← hret, hcomp, Measure.map_apply hdm hB, Measure.map_apply hT'm (hdm hB)]
      rfl
    -- assemble the fibre
    set f0 : (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) × DiskPair → ℝ≥0∞ :=
      (((fun q => A' q.1) ⁻¹' A) ∩ (B' ⁻¹' B)).indicator 1 with hf0
    have hf0m : Measurable f0 :=
      measurable_one.indicator (((hA'm.comp measurable_fst) hA).inter (hB'm hB))
    have := hκa
    have hdis := IGBlueprint.Lib.N7_3OnePass.lintegral_comp_of_given hG0 hf0m
    have hsetL : κ a {y | Φ (z, y) ∈ A ∧ Ψ (z, y) ∈ B} = ∫⁻ y, f0 (Rc y, Q y) ∂κ a := by
      have h1 : {y | Φ (z, y) ∈ A ∧ Ψ (z, y) ∈ B} =ᵐ[κ a] {y | A' (Rc y) ∈ A ∧ B' (Rc y, Q y) ∈ B} := by
        refine Filter.eventuallyEqSet_iff.2 ?_
        filter_upwards [hA'e, hB'e] with y h1 h2
        change (Φ (z, y) ∈ A ∧ Ψ (z, y) ∈ B) ↔ (A' (Rc y) ∈ A ∧ B' (Rc y, Q y) ∈ B)
        rw [h1, h2]
      have hsm : NullMeasurableSet {y | A' (Rc y) ∈ A ∧ B' (Rc y, Q y) ∈ B} (κ a) :=
        ((hA'm.comp_aemeasurable hG0.1).nullMeasurable hA).inter
          ((hB'm.comp_aemeasurable (hG0.1.prodMk hG0.2.1)).nullMeasurable hB)
      rw [measure_congr h1, ← lintegral_indicator_one₀ hsm]
      exact lintegral_congr fun y => rfl
    have hsetR : ∫⁻ y in {y | Φ (z, y) ∈ A}, M (Φ (z, y)) B ∂κ a
        = ∫⁻ y, (∫⁻ q, f0 (Rc y, q) ∂κ (Rc y).2.2) ∂κ a := by
      have hΦs : Measurable fun y => Φ (z, y) := hΦ.comp measurable_prodMk_left
      have hs : MeasurableSet {y | Φ (z, y) ∈ A} := hΦs hA
      rw [← lintegral_indicator hs]
      refine lintegral_congr_ae ?_
      filter_upwards [hA'e, hinner] with y h1 h2
      have hsB : MeasurableSet {q : DiskPair | B' (Rc y, q) ∈ B} :=
        (hB'm.comp measurable_prodMk_left) hB
      by_cases hy : A' (Rc y) ∈ A
      · rw [indicator_of_mem (show y ∈ {y | Φ (z, y) ∈ A} by change Φ (z, y) ∈ A; rw [h1]; exact hy),
          h1, ← h2, ← lintegral_indicator_one hsB]
        refine lintegral_congr fun q => ?_
        by_cases hq' : B' (Rc y, q) ∈ B
        · rw [indicator_of_mem (show q ∈ {q | B' (Rc y, q) ∈ B} from hq'), hf0,
            indicator_of_mem (show (Rc y, q) ∈ (fun q => A' q.1) ⁻¹' A ∩ B' ⁻¹' B from ⟨hy, hq'⟩)]
          rfl
        · rw [indicator_of_notMem (show q ∉ {q | B' (Rc y, q) ∈ B} from hq'), hf0,
            indicator_of_notMem (show (Rc y, q) ∉ (fun q => A' q.1) ⁻¹' A ∩ B' ⁻¹' B from
              fun h => hq' h.2)]
      · rw [indicator_of_notMem (show y ∉ {y | Φ (z, y) ∈ A} by
          change Φ (z, y) ∉ A; rw [h1]; exact hy)]
        refine (lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun q => ?_)).symm
        exact indicator_of_notMem (show (Rc y, q) ∉ (fun q => A' q.1) ⁻¹' A ∩ B' ⁻¹' B from
          fun h => hy h.1) _
    rw [hsetL, hsetR]
    exact hdis
  have hfin' : IsFiniteMeasure ν := inferInstance
  have hmain := given_fiber hG hΦ hΨ hMm hMp hfib
  exact IGBlueprint.Lib.N7_3OnePass.given_congr_ae hmain hΦe hΨe

end IGBlueprint.Lib.N34_2
