import IGBlueprint.Lib.PrintedR4AGoInjLine
import IGBlueprint.PrintedR4ACoveredEveryStmt
import IGBlueprint.PrintedR4ASampledStmt
import IGBlueprint.Lib.PrintedR4ACoveredOfSampled
import IGBlueprint.Lib.PrintedR4ACode
import IGBlueprint.Lib.PrintedR4ACurveUnique
import IGBlueprint.Lib.PrintedR4ACoveredAll
import IGBlueprint.Lib.PrintedR4ADriveLaw
import IGBlueprint.Lib.PrintedR4ADens

/-!
# Every singular line is covered, from the sampled property

`CoveredOfAreaStmt` is reduced here to one piece, `SampledOfAreaStmt`: from the area rate of the
curve, every coupling of the field with a singular line has, near each stretch of the line off the
real line, the field and the drive of a line sampled from a comparison field.

Off the real line and before the lifetime the line has no touch with its own past, because it is
simple there: this is proved for the built coupling and carried over to every coupling by the law
of the drive (`InjOn` below).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open QuantumZipper (H fwdHull)
open InteractingSLE LQGMetric
open SupercriticalConformalCovariance.GM24 (smoothDist)

/-- A field is determined by its translate. -/
theorem translate_unique {x c : ℝ} {g g₂ h' : HField}
    (h1 : IsTranslateAddConst x c g h') (h2 : IsTranslateAddConst x c g₂ h') : g = g₂ := by
  refine DFunLike.ext _ _ fun φ => ?_
  have e : ∀ y : ℂ, Chart.pushTest (Exist.isConformal_shiftChart (-x)) φ y = φ (y + x) := by
    intro y
    rw [Exist.pushTest_shiftChart_apply, Complex.ofReal_neg, sub_neg_eq_add]
  have a := h1 φ _ e
  have b := h2 φ _ e
  linarith

/-- Traces of drives which agree before the lifetime are good together. -/
theorem traceGood_congr {w w' : ℝ≥0 → ℝ} {Z : ℝ≥0∞} (hw : w 0 = 0) (hw' : w' 0 = 0)
    (hc : ContinuousOn w {r : ℝ≥0 | (r : ℝ≥0∞) < Z})
    (e : EqOn w w' {r : ℝ≥0 | (r : ℝ≥0∞) < Z}) (h : TraceGood w Z) : TraceGood w' Z := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have et := Transfer.traceFn_eqOn e
  have hsub : ∀ t : ℝ≥0, (t : ℝ≥0∞) < Z → Icc 0 t ⊆ {r : ℝ≥0 | (r : ℝ≥0∞) < Z} :=
    fun t ht r hr => lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr.2) ht
  refine ⟨by simp [traceFn], h1.congr et.symm, fun t ht => ?_, h3.congr et⟩
  have hull : fwdHull (fun s : ℝ => w' s.toNNReal) t = fwdHull (fun s : ℝ => w s.toNNReal) t := by
    have e' : EqOn w' w {r : ℝ≥0 | (r : ℝ≥0∞) < Z} := e.symm
    obtain ⟨c, htc, hcZ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    have htc' : (t : ℝ) < c := by exact_mod_cast ENNReal.coe_lt_coe.1 htc
    refine InteractingSLE.LocalExt.fwdHull_congr_of_eqOn_of_lt t.coe_nonneg htc' fun s hs => ?_
    exact e' (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) hcZ)
  rw [hull, image_congr fun r hr => (et (hsub t ht hr)).symm]
  exact h2 t ht

/-- Two continuous paths which fill the hulls of one drive before the lifetime agree there. -/
theorem eq_trace_of_fillings {w : ℝ≥0 → ℝ} {Z : ℝ≥0∞} {g : ℝ≥0 → ℂ} (hw0 : w 0 = 0)
    (hw : ContinuousOn w {r : ℝ≥0 | (r : ℝ≥0∞) < Z}) (hg : TraceGood w Z)
    (hc : ContinuousOn g {r : ℝ≥0 | (r : ℝ≥0∞) < Z})
    (hf : ∀ t : ℝ≥0, (t : ℝ≥0∞) < Z →
      IsFilling (fwdHull (fun s : ℝ => w s.toNNReal) t) (g '' Icc 0 t)) :
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < Z → traceFn w t = g t := by
  intro t ht
  obtain ⟨c, htc, hcZ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have htc' : (t : ℝ) < c := by exact_mod_cast ENNReal.coe_lt_coe.1 htc
  obtain ⟨v, hv, hv0, hve, -⟩ := exists_drive_eqOn hw hw0 hcZ
  have hbef : ∀ s : ℝ, s ≤ c → (s.toNNReal : ℝ≥0∞) < Z := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs)) hcZ
  have hhull : ∀ s ∈ Ico (0 : ℝ) c, fwdHull v s = fwdHull (fun r : ℝ => w r.toNNReal) s := by
    intro s hs
    exact InteractingSLE.LocalExt.fwdHull_congr_of_eqOn_of_lt hs.1 hs.2 fun r hr =>
      hve ⟨hr.1, hr.2⟩
  have himg : ∀ (f : ℝ≥0 → ℂ), ∀ s : ℝ, 0 ≤ s →
      (fun r : ℝ => f r.toNNReal) '' Icc 0 s = f '' Icc 0 s.toNNReal := by
    intro f s hs
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r.toNNReal, ⟨zero_le, Real.toNNReal_le_toNNReal hr.2⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨r, ⟨r.coe_nonneg, ?_⟩, by simp⟩
      exact (NNReal.coe_le_coe.2 hr.2).trans (Real.coe_toNNReal s hs).le
  have hcont : ∀ (f : ℝ≥0 → ℂ), ContinuousOn f {r : ℝ≥0 | (r : ℝ≥0∞) < Z} →
      ContinuousOn (fun r : ℝ => f r.toNNReal) (Ico 0 (c : ℝ)) := fun f hf =>
    hf.comp continuous_real_toNNReal.continuousOn fun s hs => hbef s hs.2.le
  have key : ∀ (f : ℝ≥0 → ℂ), (∀ t : ℝ≥0, (t : ℝ≥0∞) < Z →
      IsFilling (fwdHull (fun s : ℝ => w s.toNNReal) t) (f '' Icc 0 t)) →
      ∀ s ∈ Ico (0 : ℝ) c, IsFilling (fwdHull v s) ((fun r : ℝ => f r.toNNReal) '' Icc 0 s) := by
    intro f hff s hs
    have h := hff s.toNNReal (hbef s hs.2.le)
    rw [Real.coe_toNNReal s hs.1] at h
    rw [hhull s hs, himg f s hs.1]
    exact h
  have := curve_eq_of_fillings hv hv0 (hcont _ hg.2.1) (hcont _ hc) (key _ hg.2.2.1) (key _ hf)
    (show (t : ℝ) ∈ Ico (0 : ℝ) c from ⟨t.coe_nonneg, htc'⟩)
  simpa using this

/-- **The covering of every coupling, from the sampled property.** -/
theorem covered_of_sampledOfArea (hsamp : SampledOfAreaStmt) : CoveredOfAreaStmt := by
  intro harea k α β x θ z b hk hα hz hb Ω _ P _ h η ζ hmh hlaw hSL
  obtain ⟨W, VL, VR, hD⟩ := (singularLine_iff_drive k α β b x θ z P h η ζ).1 hSL
  have hD' := hD
  obtain ⟨h₂, htr, hm₂, hpath₂, hX, hloc⟩ := hD'
  by_cases hseed : ForceWord.ThresholdCondition (flowLineRhoL k b.value b.changes x θ)
      (flowLineRhoR k b.value b.changes x θ) 0 (flowLineXL b.value b.changes x)
      (flowLineXR b.value b.changes x)
  · have hζ : ∀ᵐ ω ∂P, ζ ω = 0 := by
      filter_upwards [hpath₂] with ω hω
      obtain ⟨hS, -⟩ := hω
      by_contra h0
      have h0' : ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := by simpa [pos_iff_ne_zero] using h0
      obtain ⟨hw0, hvL, hvR, -, -, -, -, -, -, -, hthr, -⟩ := hS
      have h1 := (hthr 0 h0').1
      simp only [hw0, hvL, hvR] at h1
      exact h1 hseed
    have hV : exp (log I) ∈ points (around hWin z) := by
      rw [exp_log I_ne_zero]
      refine N25_1Fin.mem_around.2 (show 0 < (I + z).im from ?_)
      rw [add_im, I_im]
      linarith
    refine ⟨fun _ => log I, fun _ => hV, ?_⟩
    filter_upwards [hζ] with ω hω
    refine ⟨fun _ => log ((x : ℂ) - z), continuousOn_const, rfl, fun q _ hq => ?_,
      fun s t _ _ ht => ?_⟩
    · rw [hω] at hq
      exact (not_lt_zero hq).elim
    · rw [hω] at ht
      exact (not_lt_zero ht).elim
  obtain ⟨eL, eR, exL, eρL, exR, eρR⟩ := word_ofFn (flowLineXL b.value b.changes x)
    (flowLineRhoL k b.value b.changes x θ) (flowLineXR b.value b.changes x)
    (flowLineRhoR k b.value b.changes x θ) (b.word k x θ) rfl
  have hr : (b.word k x θ).ready := by
    refine ⟨?_, ?_⟩
    · show IsOrderedForceWord (b.word k x θ).xL (b.word k x θ).xR
      rw [exL, exR]
      exact ordered_cast eL eR _ _ (InteractingSLE.Theorem15.isOrderedForceWord_flowLine _ _ _)
    · rw [eρL, eρR, exL, exR, threshold_cast eL eR]
      exact hseed
  have hzx : 0 < (z - (x : ℂ)).im := by simpa using hz
  -- the built coupling, where the trace of the drive is known to be simple
  obtain ⟨Ω₁, mΩ₁, μ, hμ, hsb, h₁, W₁, WL₁, WR₁, ζ₁, hm₁, hgff₁, hloc₁, hpath₁, -⟩ :=
    Before.exists_singular_sampled_simple (k := k) (α := α) (β := β) (w := b.word k x θ)
      (z := z - x) hk.1 hk.2.le hzx hr
  have hlaw₁ : HasLawOn μ (fun ω => Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) (h₁ ω))
      (gffLaw hWin (mirrorMean b α β z)) := law_of_word hk.1 hz hb hm₁ hgff₁
  have hp := hpath₁.mono fun ω hω => hω.1
  have hl := hloc₁
  rw [exL, exR, eρL, eρR] at hp
  rw [eρL, eρR] at hl
  obtain ⟨VL₁, VR₁, hS₁, hL₁⟩ := coupling_cast eL eR hp hl
  have hD₁ : IGBlueprint.PrintedIV.SingularDrive k α β b x θ z μ
      (fun ω => Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) (h₁ ω))
      (fun ω t => traceFn (fun r => W₁ r ω) t + x) ζ₁ W₁ VL₁ VR₁ := by
    refine ⟨h₁, fun ω => translate_flowField_neg x _ (h₁ ω), hm₁, ?_, hL₁⟩
    filter_upwards [hS₁, hpath₁] with ω hω hω'
    obtain ⟨-, h0, hcont, hfill, -⟩ := hω'
    refine ⟨hω, ?_, hcont.add continuousOn_const, fun t ht => ?_⟩
    · show traceFn (fun r => W₁ r ω) 0 + (x : ℂ) = x
      rw [h0, zero_add]
    · have e : (fun s => (traceFn (fun r => W₁ r ω) s + (x : ℂ)) - (x : ℂ))
          = traceFn (fun r => W₁ r ω) := by
        funext s
        exact add_sub_cancel_right _ _
      rw [e]
      exact hfill t ht
  obtain ⟨hX₁, -⟩ := hL₁
  have hmh₁ : Measurable fun ω => Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) (h₁ ω) :=
    (Exist.measurable_flowField _ _).comp hm₁
  -- the two drives have the same law
  have hcode : P.map (Transfer.code W ζ) = μ.map (Transfer.code W₁ ζ₁) :=
    Transfer.code_law_of_drive hX₁ hX fun n ts A hA =>
      (singular_drive_law_holds k α β x θ z hk hz b hb P h η ζ W VL VR hmh hlaw hD μ _ _ ζ₁
        W₁ VL₁ VR₁ hmh₁ hlaw₁ hD₁ n ts A hA).symm
  have hzero : ∀ᵐ ω ∂P, W 0 ω = 0 ∧ ContinuousOn (fun r => W r ω)
      {r : ℝ≥0 | (r : ℝ≥0∞) < ζ ω} := by
    filter_upwards [hpath₂] with ω hω
    obtain ⟨hw0, -, -, hcw, -⟩ := hω.1
    exact ⟨hw0, hcw⟩
  have hzero₁ : ∀ᵐ ω ∂μ, W₁ 0 ω = 0 ∧ ContinuousOn (fun r => W₁ r ω)
      {r : ℝ≥0 | (r : ℝ≥0∞) < ζ₁ ω} := by
    filter_upwards [hpath₁] with ω hω
    obtain ⟨hw0, -, -, hcw, -⟩ := hω.1
    exact ⟨hw0, hcw⟩
  have hgood : ∀ᵐ ω ∂P, TraceGood (fun t => W t ω) (ζ ω) :=
    Transfer.ae_of_code_law (Transfer.measurable_code hX₁) (Transfer.measurable_code hX) hcode
      TraceGood (fun w w' T hw hw' hc _ e h => traceGood_congr hw hw' hc e h) hzero₁ hzero
      (hpath₁.mono fun ω hω => hω.2)
  -- the force points at the indices of the word
  have exL' : (b.word k x θ).xL ∘ Fin.cast eL.symm = flowLineXL b.value b.changes x := by
    rw [exL]; rfl
  have exR' : (b.word k x θ).xR ∘ Fin.cast eR.symm = flowLineXR b.value b.changes x := by
    rw [exR]; rfl
  have eρL' : (b.word k x θ).ρL ∘ Fin.cast eL.symm
      = flowLineRhoL k b.value b.changes x θ := by
    rw [eρL]; rfl
  have eρR' : (b.word k x θ).ρR ∘ Fin.cast eR.symm
      = flowLineRhoR k b.value b.changes x θ := by
    rw [eρR]; rfl
  have hp₂ := hpath₂.mono fun ω hω => hω.1
  have hl₂ : Before.LineLocal k α β (flowLineRhoL k b.value b.changes x θ)
      (flowLineRhoR k b.value b.changes x θ) (z - x) P h₂ W VL VR ζ := ⟨hX, hloc⟩
  rw [← exL', ← exR', ← eρL', ← eρR'] at hp₂
  rw [← eρL', ← eρR'] at hl₂
  obtain ⟨WL, WR, hS₂, hL₂⟩ := coupling_cast eL.symm eR.symm hp₂ hl₂
  have hh : h = fun ω => Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) (h₂ ω) := by
    funext ω
    exact translate_unique (htr ω) (translate_flowField_neg x _ (h₂ ω))
  have hlaw₂ : HasLawOn P (fun ω => Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) (h₂ ω))
      (gffLaw hWin (mirrorMean b α β z)) := hh ▸ hlaw
  have hgood₂ : ∀ᵐ ω ∂P, SingularPath (b.word k x θ).xL (b.word k x θ).xR (b.word k x θ).ρL
      (b.word k x θ).ρR (z - x) (fun t => W t ω) (fun i t => WL i t ω) (fun i t => WR i t ω)
      (ζ ω) ∧ TraceGood (fun t => W t ω) (ζ ω) := hS₂.and hgood
  have hclause := hsamp k α β x θ z b hk hα hz hb hr (harea k α β x θ z b hk hα hz hb) Ω P
    h₂ W WL WR ζ hm₂ hlaw₂ hL₂ hgood₂
  obtain ⟨u, hu, hcov⟩ := covered_of_sampled hk hα hz hb hr hm₂ hlaw₂ hgood₂ hclause
  refine ⟨u, hu, ?_⟩
  have heta : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → traceFn (fun r => W r ω) t + x = η ω t := by
    filter_upwards [hpath₂, hgood, hzero] with ω hω hg h0 t ht
    obtain ⟨-, -, hηc, hηf⟩ := hω
    have := eq_trace_of_fillings (g := fun s => η ω s - x) h0.1 h0.2 hg
      (hηc.sub continuousOn_const) hηf t ht
    rw [this, sub_add_cancel]
  filter_upwards [hcov, heta] with ω h1 h2
  rw [congrFun hh ω]
  exact covAt_congr h2 h1

/-- The covering before the cut of every line from the real point, from the area rate of the curve
and the sampled property of a coupling.  Measurability of the field follows from `SingularLine`. -/
theorem covered_before_cut_of_sampledOfArea
    (harea : ∀ (k α β x θ : ℝ) (z : ℂ) (b : Steps), flowing k → -chi k < α → 0 < z.im →
      b.valid → AreaRate k α β x θ z b)
    (hsamp : SampledOfAreaStmt)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k α β x θ : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hlaw : HasLawOn P h (gffLaw hWin (mirrorMean b α β z)))
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (hη : SingularLine k α β b x θ z P h η ζ) :
    CoveredBeforeCut k α β b x θ z P h η ζ := by
  have hm : Measurable h := by
    obtain ⟨h', W, VL, VR, htr, hm', -⟩ := hη
    have e : h = fun ω => Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) (h' ω) :=
      funext fun ω => translate_unique (htr ω) (translate_flowField_neg x _ (h' ω))
    rw [e]
    exact (Exist.measurable_flowField _ _).comp hm'
  exact covered_of_sampledOfArea hsamp harea k α β x θ z b hk hα hz hb Ω P h η ζ hm hlaw hη

end IGBlueprint.PrintedIV.R4A
