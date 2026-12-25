import IGBlueprint.Lib.PrintedR4AGoInjLine
import IGBlueprint.Lib.PrintedR4AGoStretch
import IGBlueprint.Lib.PrintedR4AGoGlue
import IGBlueprint.Lib.PrintedR4AGoGlueDet
import IGBlueprint.Lib.PrintedR4ALineExists
import InteractingSLE.Spec.Supplement.SBLuDense

/-!
# The singular line goes on

The line of the field with a logarithmic singularity is continued past its lifetime, and the
continued line is covered by countably many lines of the field off the singularity. One statement
on those lines is taken as a premise, `OffLineEnds`: a line of the field from an interior point
tends to the singularity, to a point of the real line, or to infinity.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open QuantumZipper (H fwdHull)
open InteractingSLE LQGMetric

/-- **Premise, not proved here: where one line from an interior point ends.** The line of angle `θ`
from `z + exp u`, away from `z`, starts at that point, and as its time goes to infinity it tends to
`z`, to a point of the real line, or to infinity. Positions of the line are measured from `z`. -/
def OffLineEnds : Prop :=
  ∀ (k α β θ : ℝ) (z u : ℂ), flowing k → -chi k < α → 0 < z.im → ∀ b : Steps, b.valid →
    exp u ∈ points (around hWin z) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField),
      Measurable h → HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) →
      let p := Seed.flow k α β
      let V := around hWin z
      let moved : Background := .proper V (fun w => mirrorMean b α β z (w + z))
      ∀ᵐ ω ∂P,
        let a := offGraph moved p u (θ * chi k) (moveField V z 0 (h ω))
        Tendsto a.pos (𝓝[>] 0) (𝓝 (exp u)) ∧
        (Tendsto a.pos atTop (𝓝 0) ∨
          (∃ y : ℝ, Tendsto (fun t => a.pos t + z) atTop (𝓝 (y : ℂ))) ∨
          Tendsto (fun t => ‖a.pos t‖) atTop atTop)

/-- Adding a constant and translating back the field of `flowField` is undone. -/
theorem translate_flowField_neg (x c : ℝ) (g : DistOn upperHalfPlaneOpens) :
    IsTranslateAddConst x c (Exist.flowField (-x) (-c) g) g := by
  intro φ φ' hφ
  rw [Exist.flowField_apply]
  have e : Chart.pushTest (Exist.isConformal_shiftChart (-x)) φ = φ' := by
    ext z
    rw [Exist.pushTest_shiftChart_apply, hφ, Complex.ofReal_neg, sub_neg_eq_add]
  have i : ∫ z, φ' z = ∫ z, φ z := by
    simp_rw [hφ]
    exact integral_add_right_eq_self (fun z => φ z) (x : ℂ)
  rw [e, i]
  ring

/-- A word listed from two families of points and weights has those families, up to the indices. -/
theorem word_ofFn {nL nR : ℕ} (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ) (w : Word)
    (hw : w = ⟨List.ofFn fun i => (xL i, ρL i), List.ofFn fun i => (xR i, ρR i)⟩) :
    ∃ (eL : w.left.length = nL) (eR : w.right.length = nR),
      w.xL = xL ∘ Fin.cast eL ∧ w.ρL = ρL ∘ Fin.cast eL ∧
      w.xR = xR ∘ Fin.cast eR ∧ w.ρR = ρR ∘ Fin.cast eR := by
  subst hw
  refine ⟨List.length_ofFn, List.length_ofFn, ?_, ?_, ?_, ?_⟩ <;>
    funext i <;> simp [Word.xL, Word.ρL, Word.xR, Word.ρR] <;> exact rfl

theorem threshold_cast {mL mR nL nR : ℕ} (eL : mL = nL) (eR : mR = nR) (ρL xL : Fin nL → ℝ)
    (ρR xR : Fin nR → ℝ) (w₀ : ℝ) :
    ForceWord.ThresholdCondition (ρL ∘ Fin.cast eL) (ρR ∘ Fin.cast eR) w₀ (xL ∘ Fin.cast eL)
        (xR ∘ Fin.cast eR) ↔ ForceWord.ThresholdCondition ρL ρR w₀ xL xR := by
  subst eL eR
  rfl

theorem ordered_cast {mL mR nL nR : ℕ} (eL : mL = nL) (eR : mR = nR) (xL : Fin nL → ℝ)
    (xR : Fin nR → ℝ) (h : IsOrderedForceWord xL xR) :
    IsOrderedForceWord (xL ∘ Fin.cast eL) (xR ∘ Fin.cast eR) := by
  subst eL eR
  exact h

/-- The path and the local sets of a coupling, with the force points renumbered. -/
theorem coupling_cast {mL mR nL nR : ℕ} (eL : mL = nL) (eR : mR = nR) {κ α β : ℝ}
    {ρL xL : Fin nL → ℝ} {ρR xR : Fin nR → ℝ} {z : ℂ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {h' : Ω → DistOn upperHalfPlaneOpens} {W : ℝ≥0 → Ω → ℝ}
    {WL : Fin mL → ℝ≥0 → Ω → ℝ} {WR : Fin mR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hpath : ∀ᵐ ω ∂μ, SingularPath (xL ∘ Fin.cast eL) (xR ∘ Fin.cast eR) (ρL ∘ Fin.cast eL)
      (ρR ∘ Fin.cast eR) z (fun t => W t ω) (fun i t => WL i t ω) (fun i t => WR i t ω) (ζ ω))
    (hloc : Before.LineLocal κ α β (ρL ∘ Fin.cast eL) (ρR ∘ Fin.cast eR) z μ h' W WL WR ζ) :
    ∃ (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ),
      (∀ᵐ ω ∂μ, SingularPath xL xR ρL ρR z (fun t => W t ω) (fun i t => VL i t ω)
        (fun i t => VR i t ω) (ζ ω)) ∧ Before.LineLocal κ α β ρL ρR z μ h' W VL VR ζ := by
  subst eL eR
  exact ⟨WL, WR, hpath, hloc⟩

/-- **The line goes on**, when its lifetime is zero from the start: there is nothing to continue. -/
theorem goes_on_threshold (k α β x θ : ℝ) (z : ℂ) (hk : flowing k) (hz : 0 < z.im) (b : Steps)
    (hb : b.valid)
    (hseed : ForceWord.ThresholdCondition (flowLineRhoL k b.value b.changes x θ)
      (flowLineRhoR k b.value b.changes x θ) 0 (flowLineXL b.value b.changes x)
      (flowLineXR b.value b.changes x)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (ξ : Ω → ℝ≥0 → ℂ) (T : Ω → ℝ≥0∞),
      Measurable h ∧ HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) ∧
      SingularLine k α β b x θ z P h η ζ ∧ GoesOn k α β b θ z P h η ζ ξ T ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ζ ω ≤ (t : ℝ≥0∞) → (t : ℝ≥0∞) < T ω → 0 < (ξ ω t).im) := by
  obtain ⟨Ω, mΩ, P, hP, h, η, ζ, hm, hlaw, hSL⟩ :=
    singular_line_exists_proved k α β x θ z hk hz b hb
  have hζ : ∀ᵐ ω ∂P, ζ ω = 0 := by
    have hSL' := hSL
    obtain ⟨h', W, VL, VR, -, -, hpath, -⟩ := hSL'
    filter_upwards [hpath] with ω hω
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
  refine ⟨Ω, mΩ, P, hP, h, η, ζ, η, fun _ => 0, hm, hlaw, hSL, ⟨?_, fun _ => log I,
    fun _ => hV, Eventually.of_forall fun ω B s t _ _ hlt => (not_lt_zero hlt).elim⟩,
    Eventually.of_forall fun ω t _ ht => (not_lt_zero ht).elim⟩
  filter_upwards [hζ] with ω hω
  refine ⟨hω.le, fun t ht => ?_, ?_, fun t ht => (not_lt_zero ht).elim, fun S hS hST => ?_,
    fun htop => absurd htop ENNReal.zero_ne_top⟩
  · rw [hω] at ht
  · exact fun t ht => (not_lt_zero (show (t : ℝ≥0∞) < 0 from ht)).elim
  · exact absurd (ENNReal.coe_eq_zero.1 hST) hS.ne'

/-- **The line goes on**, and is covered by lines off `z` on stretches off the real line: some space
carries the field, the line and its continuation. The premise `OffLineEnds` says where the lines
off `z` end. -/
theorem singular_line_goes_on_of_ends (hoff : OffLineEnds) (k α β x θ : ℝ) (z : ℂ)
    (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im) (b : Steps) (hb : b.valid)
    (hinf : SingularLineToInfinity k α β x θ z b)
    (hend : SingularLineEndLimit k α β x θ z b) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (ξ : Ω → ℝ≥0 → ℂ) (T : Ω → ℝ≥0∞),
      Measurable h ∧ HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) ∧
      SingularLine k α β b x θ z P h η ζ ∧ GoesOn k α β b θ z P h η ζ ξ T ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ζ ω ≤ (t : ℝ≥0∞) → (t : ℝ≥0∞) < T ω → 0 < (ξ ω t).im) := by
  by_cases hseed : ForceWord.ThresholdCondition (flowLineRhoL k b.value b.changes x θ)
      (flowLineRhoR k b.value b.changes x θ) 0 (flowLineXL b.value b.changes x)
      (flowLineXR b.value b.changes x)
  · exact goes_on_threshold k α β x θ z hk hz b hb hseed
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
  obtain ⟨Ω, mΩ, μ, hμ, -, h', W, WL, WR, ζ, hm, hgff, hloc, hpath, hsample⟩ :=
    Before.exists_singular_sampled_simple (k := k) (α := α) (β := β) (w := b.word k x θ)
      (z := z - x) hk.1 hk.2.le hzx hr
  set h : Ω → HField := fun ω => Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) (h' ω)
    with hh_def
  set η : Ω → ℝ≥0 → ℂ := fun ω t => traceFn (fun r => W r ω) t + x with hη_def
  have hmh : Measurable h := (Exist.measurable_flowField _ _).comp hm
  have hlaw : HasLawOn μ h (gffLaw hWin (mirrorMean b α β z)) := law_of_word hk.1 hz hb hm hgff
  have hSL : SingularLine k α β b x θ z μ h η ζ := by
    have hp := hpath.mono fun ω hω => hω.1
    have hl := hloc
    rw [exL, exR, eρL, eρR] at hp
    rw [eρL, eρR] at hl
    obtain ⟨VL, VR, hS, hL⟩ := coupling_cast eL eR hp hl
    refine ⟨h', W, VL, VR, fun ω => translate_flowField_neg x _ (h' ω), hm, ?_, hL⟩
    filter_upwards [hS, hpath] with ω hω hω'
    obtain ⟨-, h0, hcont, hfill, -⟩ := hω'
    refine ⟨hω, ?_, hcont.add continuousOn_const, fun t ht => ?_⟩
    · show traceFn (fun r => W r ω) 0 + (x : ℂ) = x
      rw [h0, zero_add]
    · have e : (fun s => η ω s - (x : ℂ)) = traceFn (fun r => W r ω) := by
        funext s
        exact add_sub_cancel_right _ _
      rw [e]
      exact hfill t ht
  obtain ⟨hG, F, u, hu, hgerm⟩ := germs_line (k := k) (α := α) (β := β) (x := x) (θ := θ)
    (z := z) hk hα hz hb hr hm hgff (hpath.mono fun ω hω => ⟨hω.1, hω.2.1, hω.2.2⟩)
    (fun G hG O hO hOc => (hsample G hG O hO hOc).mono fun p hp q t h1 h2 h3 h4 _ => hp q t h1 h2 h3 h4)
  have hends : ∀ᵐ ω ∂μ, ∀ i,
      let a := offGraph (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z)))
        (Seed.flow k α β) (u i) (θ * chi k) (moveField (around hWin z) z 0 (h ω))
      Tendsto a.pos atTop (𝓝 0) ∨
        (∃ y : ℝ, Tendsto (fun t => a.pos t + z) atTop (𝓝 (y : ℂ))) ∨
        Tendsto (fun t => ‖a.pos t‖) atTop atTop :=
    ae_all_iff.2 fun i =>
      (hoff k α β θ z (u i) hk hα hz b hb (hu i) Ω μ h hmh hlaw).mono fun ω hω => hω.2
  set Good : Ω → (ℝ≥0 → ℂ) × ℝ≥0∞ → Prop := fun ω gT =>
    Continued (fun i => offGraph (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z)))
      (Seed.flow k α β) (u i) (θ * chi k) (moveField (around hWin z) z 0 (h ω))) z (ζ ω)
      (fun t => traceFn (fun r => W r ω) t - (z - x)) gT.1 gT.2 with hGood
  have hex : ∀ᵐ ω ∂μ, ∃ gT, Good ω gT := by
    filter_upwards [hpath, hgerm, hends, hinf Ω μ h η ζ hmh hlaw hSL,
      hend Ω μ h η ζ hmh hlaw hSL] with ω hω hg he hi hf
    obtain ⟨hS, h0, hcont, hfill, -⟩ := hω
    obtain ⟨hcontin, hGh, hΛ⟩ := hg
    obtain ⟨hw0, -, -, hWc, -, -, -, -, -, -, hthr, hζ0, -⟩ := hS
    have hζ : 0 < ζ ω := by
      refine pos_iff_ne_zero.2 fun hzero => ?_
      exact hr.2 (hζ0 hzero)
    have eη : ∀ t : ℝ≥0, traceFn (fun r => W r ω) t - (z - x) + z = η ω t := fun t => by
      show _ = traceFn (fun r => W r ω) t + (x : ℂ)
      ring
    have hf0 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
        traceFn (fun r => W r ω) t - (z - x) ≠ 0 ∧
          0 ≤ (traceFn (fun r => W r ω) t - (z - x) + z).im := by
      intro t ht
      have hle : ∀ s : ℝ≥0, s ≤ t → (s : ℝ≥0∞) < ζ ω := fun s hs =>
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) ht
      refine ⟨fun hc => ?_, ?_⟩
      · have hc' : traceFn (fun r => W r ω) t = z - x := sub_eq_zero.1 hc
        obtain ⟨⟨y, hy, hcc⟩, -⟩ := hfill t ht
        refine (hthr t ht).2 (by_contra fun hn => ?_)
        have h1 : z - x ∈ connectedComponentIn
            (QuantumZipper.H \ (traceFn (fun r => W r ω) '' Icc 0 t)) y := by
          rw [hcc]
          exact ⟨hzx, hn⟩
        exact (connectedComponentIn_subset _ _ h1).2 ⟨t, ⟨zero_le, le_rfl⟩, hc'⟩
      · have hgen : IsGeneratingTrace (fun r => W r ω) t (traceFn fun r => W r ω) := by
          refine ⟨h0, hcont.mono fun s hs => hle s (ENNReal.coe_le_coe.1 hs), fun s hs => ?_⟩
          exact hfill s (hle s (ENNReal.coe_lt_coe.1 hs).le)
        have him := InteractingSLE.Theorem14.SB.LuM.im_nonneg_of_isGeneratingTrace_le hgen
          (hWc.mono fun s hs => hle s (ENNReal.coe_le_coe.1 hs)) hw0 le_rfl
        rw [eη]
        show 0 ≤ (traceFn (fun r => W r ω) t + (x : ℂ)).im
        simpa using him
    have hc₀ : exp (log (-(z - x))) = traceFn (fun r => W r ω) 0 - (z - x) := by
      rw [h0, zero_sub, exp_log]
      refine neg_ne_zero.2 fun hc => ?_
      rw [hc] at hzx
      exact lt_irrefl _ hzx
    have hv : θ * chi k / (sd k).σ * (sd k).σ = θ * chi k :=
      div_mul_cancel₀ _ (σ_ne (good hk) hk.2)
    obtain ⟨g, T, hgT⟩ := exists_continued (p := Seed.flow k α β) (hk := hk) (hG := hG) (F := F)
      (w := 0) hv hGh hcontin (z := z)
      (fun y => N25_1Fin.mem_around.trans Iff.rfl) hζ
      (f := fun t => traceFn (fun r => W r ω) t - (z - x)) (hcont.sub continuousOn_const) hf0 hc₀
      (fun Λ hΛc hΛe hΛ0 r hr0 hrT him => hΛ Λ hΛc hΛe hΛ0 r hr0 hrT (by
        have := him
        rw [eη] at this
        simpa [hη_def] using this))
      (fun htop => by simpa only [eη] using hi htop)
      (fun S hS hSζ => by simpa only [eη] using hf S hS hSζ) he
    exact ⟨(g, T), hgT⟩
  set gT : Ω → (ℝ≥0 → ℂ) × ℝ≥0∞ := fun ω => Classical.epsilon (Good ω) with hgT_def
  have hgT : ∀ᵐ ω ∂μ, Good ω (gT ω) := hex.mono fun ω hω => Classical.epsilon_spec hω
  set ξ : Ω → ℝ≥0 → ℂ := fun ω t => (gT ω).1 t + z with hξ_def
  refine ⟨Ω, mΩ, μ, hμ, h, η, ζ, ξ, fun ω => (gT ω).2, hmh, hlaw, hSL, ⟨?_, u, hu, ?_⟩, ?_⟩
  · filter_upwards [hgT] with ω hω
    obtain ⟨c1, c2, c3, c4, c5, c6, -, -⟩ := hω
    refine ⟨c1, fun t ht => ?_, c3.add continuousOn_const, fun t ht => ⟨fun hc => ?_, (c4 t ht).2⟩,
      c5, c6⟩
    · show (gT ω).1 t + z = traceFn (fun r => W r ω) t + (x : ℂ)
      rw [c2 t ht]
      ring
    · exact (c4 t ht).1 (by
        have : (gT ω).1 t + z = z := hc
        simpa using this)
  · filter_upwards [hgT] with ω hω
    obtain ⟨-, -, -, -, -, -, c7, -⟩ := hω
    intro C B s t hs hst htT him _ hpos
    obtain ⟨i, s', t', hs', hst', hpiece⟩ := c7 s t hs hst htT him
    refine ⟨i, s', t', hst', fun q hq => lt_of_lt_of_le hs' hq.1, ?_⟩
    have e : B.piece s t = arc (fun m => (gT ω).1 m.toNNReal) s t := by
      show arc B.pos s t = _
      refine arc_congr hst.le fun m hm => ?_
      rw [hpos m hm]
      exact add_sub_cancel_right _ _
    rw [e, ← hpiece]
    rfl
  · filter_upwards [hgT] with ω hω
    exact hω.2.2.2.2.2.2.2

end IGBlueprint.PrintedIV.R4A
