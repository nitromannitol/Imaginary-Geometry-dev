import IGBlueprint.Lib.N2_5Coord
import IGBlueprint.Lib.OnGood

/-!
# Node 2.5 through the good set: the seed coordinate is adapted

On an evolution whose path conditions hold for **every** `ω`, the seed coordinate has an adapted
version: `seedV W ζ t ω = rightImg (W·ω frozen at t, on {t < ζ}) 0 t`, measurable for `𝓕 t` by
`MartChar.measurable_rightImg_realPath` with the constant filtration `𝓕 t` (`adaptedBefore_seedV`).
Every evolution of a run becomes such an evolution after restriction to a full-measure good set
(`IGBlueprint.Lib.OnGood`), and node 2.5 is an almost-sure statement, so it passes back.

* `seedRightEvery`, `seedLeftEvery`: the seed mark on an everywhere-good evolution, from
  `SeedNoDefectStatement`;
* `ae_ne_core`: the uncovered case of node 2.5 on an everywhere-good evolution;
* `ae_ne_of_runs_uncovered_good`, `n2_5_of_noDefect`: node 2.5 from `SeedNoDefectStatement`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_5

open IGBlueprint InteractingSLE InteractingSLE.MartChar.RealFlow

section Adapt

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The driver frozen at `t` on `{t < ζ}`, and `0` elsewhere. -/
def frzP (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (t : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  fun s ω => if (t : ℝ≥0∞) < ζ ω then W (min s t) ω else 0

/-- The adapted version of the seed image. -/
def seedV (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) : ℝ≥0 → Ω → ℝ :=
  fun t ω => rightImg (Bessel.realPath (frzP W ζ t) ω) 0 t

theorem seedV_eq {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {t : ℝ≥0} {ω : Ω}
    (h : (t : ℝ≥0∞) < ζ ω) : seedV W ζ t ω = seedImg (fun s => W s ω) t := by
  have e : Bessel.realPath (frzP W ζ t) ω = frz (fun s => W s ω) t := by
    funext r
    simp only [Bessel.realPath, frzP, frz, h, ↓reduceIte]
  simp only [seedV, seedImg]
  rw [e]

theorem seedV_zero {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {ω : Ω} (h0 : W 0 ω = 0) :
    seedV W ζ 0 ω = 0 := by
  by_cases h : ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω
  · rw [seedV_eq h]
    exact seedImg_zero (w := fun s => W s ω) h0
  · have e : Bessel.realPath (frzP W ζ 0) ω = fun _ => 0 := by
      funext r
      simp only [Bessel.realPath, frzP, h, ↓reduceIte]
    simp only [seedV]
    rw [e, NNReal.coe_zero]
    exact rightImg_zero continuous_const rfl le_rfl

/-- **The seed image is adapted** when the driver is continuous before `ζ` for every `ω`. -/
theorem adaptedBefore_seedV {𝓕 : Filtration ℝ≥0 mΩ} {ζ : Ω → ℝ≥0∞} {W : ℝ≥0 → Ω → ℝ}
    (hW : AdaptedBefore 𝓕 ζ W)
    (hc : ∀ ω, ContinuousOn (fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω}) :
    AdaptedBefore 𝓕 ζ (seedV W ζ) := by
  intro t A hA
  have hE : MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ζ ω} := by
    simpa using hW t univ MeasurableSet.univ
  have hYa : ∀ s, Measurable[𝓕 t] (frzP W ζ t s) := by
    intro s B hB
    have e : frzP W ζ t s ⁻¹' B = {ω | (t : ℝ≥0∞) < ζ ω}.ite
        {ω | ((min s t : ℝ≥0) : ℝ≥0∞) < ζ ω ∧ W (min s t) ω ∈ B} {ω | (0 : ℝ) ∈ B} := by
      ext ω
      show frzP W ζ t s ω ∈ B ↔
        ((((min s t : ℝ≥0) : ℝ≥0∞) < ζ ω ∧ W (min s t) ω ∈ B) ∧ (t : ℝ≥0∞) < ζ ω) ∨
          ((0 : ℝ) ∈ B ∧ ¬ (t : ℝ≥0∞) < ζ ω)
      by_cases h : (t : ℝ≥0∞) < ζ ω
      · have hu : ((min s t : ℝ≥0) : ℝ≥0∞) < ζ ω :=
          lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) h
        have hf : frzP W ζ t s ω = W (min s t) ω := by simp only [frzP, h, ↓reduceIte]
        rw [hf]
        constructor
        · intro hx
          exact Or.inl ⟨⟨hu, hx⟩, h⟩
        · rintro (⟨⟨_, hx⟩, _⟩ | ⟨_, hn⟩)
          · exact hx
          · exact absurd h hn
      · have hf : frzP W ζ t s ω = 0 := by simp only [frzP, h, ↓reduceIte]
        rw [hf]
        constructor
        · intro hx
          exact Or.inr ⟨hx, h⟩
        · rintro (⟨_, hn⟩ | ⟨hx, _⟩)
          · exact absurd hn h
          · exact hx
    rw [e]
    exact hE.ite (𝓕.mono (min_le_right s t) _ (hW (min s t) B hB)) (MeasurableSet.const _)
  have hYc : ∀ ω, Continuous (frzP W ζ t · ω) := by
    intro ω
    by_cases h : (t : ℝ≥0∞) < ζ ω
    · have e : (frzP W ζ t · ω) = fun s => W (min s t) ω := funext fun s => by
        simp only [frzP, h, ↓reduceIte]
      rw [e]
      exact (hc ω).comp_continuous (continuous_id.min continuous_const) fun s =>
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) h
    · have e : (frzP W ζ t · ω) = fun _ => 0 := funext fun s => by
        simp only [frzP, h, ↓reduceIte]
      rw [e]
      exact continuous_const
  have hm : Measurable[𝓕 t] (seedV W ζ t) :=
    MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 (𝓕 t) (𝓕.le t))
      (W := frzP W ζ t) hYa hYc 0 t
  exact hE.inter (hm hA)

end Adapt

/-- **The seed mark on the right**, on an evolution whose path conditions hold everywhere. -/
theorem seedRightEvery (hD : SeedNoDefectStatement) (κ : ℝ) (hκ : 0 < κ) {nL nR : ℕ}
    (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
    (hord : IsOrderedForceWord xL xR) (hpos : ∀ i, 0 < xR i) {Ω : Type} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hall : ∀ ω, IsIntegratedSLEPath κ xL xR ρL ρR (fun t => W t ω) (fun i t => VL i t ω)
      (fun i t => VR i t ω) (fun t => B t ω) (ζ ω)) :
    ∃ V : ℝ≥0 → Ω → ℝ, IsIntegratedSLEEvolution κ xL
      (Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) ρL (Fin.cons (0 : ℝ) ρR : Fin (nR + 1) → ℝ) P 𝓕 W VL
      (Fin.cons V VR : Fin (nR + 1) → ℝ≥0 → Ω → ℝ) B ζ := by
  refine ⟨seedV W ζ, evolution_cons hE (adaptedBefore_seedV hE.2.1 fun ω => (hall ω).2.2.2.1) ?_⟩
  filter_upwards [hD κ hκ xL xR ρL ρR hord hpos P 𝓕 W VL VR B ζ hE] with ω hDω
  exact seedPath_congr (seedPath_of (hall ω) (fun i => (hpos i).le) hDω)
    (seedV_zero (hall ω).1) fun t ht => seedV_eq ht

/-- **The seed mark on the left**, by reflection. -/
theorem seedLeftEvery (hD : SeedNoDefectStatement) (κ : ℝ) (hκ : 0 < κ) {nL nR : ℕ}
    (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
    (hord : IsOrderedForceWord xL xR) (hneg : ∀ i, xL i < 0) {Ω : Type} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hall : ∀ ω, IsIntegratedSLEPath κ xL xR ρL ρR (fun t => W t ω) (fun i t => VL i t ω)
      (fun i t => VR i t ω) (fun t => B t ω) (ζ ω)) :
    ∃ V : ℝ≥0 → Ω → ℝ, IsIntegratedSLEEvolution κ
      (Fin.cons (0 : ℝ) xL : Fin (nL + 1) → ℝ) xR (Fin.cons (0 : ℝ) ρL : Fin (nL + 1) → ℝ) ρR P 𝓕 W
      (Fin.cons V VL : Fin (nL + 1) → ℝ≥0 → Ω → ℝ) VR B ζ := by
  have hpos' : ∀ i, 0 < (-xL) i := fun i => by
    rw [Pi.neg_apply]
    exact neg_pos.2 (hneg i)
  obtain ⟨V, hE2⟩ := seedRightEvery hD κ hκ (-xR) (-xL) ρR ρL (ordered_reflect hord) hpos' P 𝓕
    (-W) (fun i => -VR i) (fun i => -VL i) (-B) ζ hE.reflect fun ω => (hall ω).reflect
  have hE3 := hE2.reflect
  refine ⟨-V, ?_⟩
  convert hE3 using 1
  all_goals first
    | (funext i
       induction i using Fin.cases with
       | zero => simp
       | succ j => simp)
    | simp

/-- **The uncovered case of node 2.5 on an everywhere-good evolution.** -/
theorem ae_ne_core (hD : SeedNoDefectStatement) {q : ℝ} {w : Word} {s : Side} {x : ℝ}
    (hq : 0 < q) (hw : w.ordered) (hsep : x ∈ s.ray) (hnone : ¬ ∃ y ∈ w.sites s, |y| < |x|)
    (hn : crit q < w.cum s |x|) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ)
    (hall : ∀ ω, IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (fun t => W t ω)
      (fun i t => VL i t ω) (fun i t => VR i t ω) (fun t => B t ω) (ζ ω))
    {η : Ω → ℝ≥0 → ℂ} (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → η ω t ≠ (x : ℂ) := by
  have hc : crit q = q / 2 - 4 := rfl
  cases s with
  | right =>
    have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hsep
    have hxa : |x| = x := abs_of_pos hx0
    have hpos : ∀ i, 0 ≤ w.xR i := hw.2.2.2
    have hcum : ∀ r, w.cum .right r =
        ∑ i : Fin w.right.length, if |w.xR i| ≤ r then w.ρR i else 0 := fun r => rfl
    have hS : q / 2 - 4 < ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ x), w.ρR i := by
      rw [Finset.sum_filter, ← hc]
      convert hn using 1
      rw [hcum, hxa]
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      rw [abs_of_nonneg (hpos i)]
    have hno : ∀ i, ¬ w.xR i < x := by
      intro i hi
      have hmem : w.xR i ∈ w.sites .right :=
        ⟨(w.right.get i).2, by
          show w.right.get i ∈ w.right
          exact List.mem_iff_get.2 ⟨i, rfl⟩⟩
      exact hnone ⟨w.xR i, hmem, by rw [abs_of_nonneg (hpos i), hxa]; exact hi⟩
    have hpos' : ∀ i, 0 < w.xR i := fun i => lt_of_lt_of_le hx0 (not_lt.1 (hno i))
    obtain ⟨V, hE'⟩ := seedRightEvery hD q hq w.xL w.xR w.ρL w.ρR hw hpos' P 𝓕 W VL VR B ζ hE hall
    have hS2 : q / 2 - 4 < ∑ i ∈ univ.filter
        (fun i => (Fin.cons (0 : ℝ) w.xR : Fin (w.right.length + 1) → ℝ) i ≤ x),
        (Fin.cons (0 : ℝ) w.ρR : Fin (w.right.length + 1) → ℝ) i := by
      rw [sum_cons_zero w.right.length w.xR w.ρR (fun r => r ≤ x)]
      exact hS
    have hcov : InteractingSLE.Supp7.G12.RightCovered2
        (Fin.cons (0 : ℝ) w.xR : Fin (w.right.length + 1) → ℝ)
        (Fin.cons (0 : ℝ) w.ρR : Fin (w.right.length + 1) → ℝ) x := by
      refine ⟨⟨0, by rw [Fin.cons_zero]; exact hx0⟩, ?_⟩
      rw [sum_cons_zero_eq_zero w.right.length w.xR w.ρR (fun r => r < x) hno]
      norm_num
    exact InteractingSLE.Supp7.G12.ae_trace_ne_of_rightCovered2 hq (ordered_cons_zero_right hw)
      hE' hη hx0 hS2 hcov
  | left =>
    have hx0 : x < 0 := by simpa [Side.ray, Side.sign] using hsep
    have hxa : |x| = -x := abs_of_neg hx0
    have hneg : ∀ i, w.xL i ≤ 0 := hw.2.1
    have hcum : ∀ r, w.cum .left r =
        ∑ i : Fin w.left.length, if |w.xL i| ≤ r then w.ρL i else 0 := fun r => rfl
    have hS : q / 2 - 4 < ∑ i ∈ Finset.univ.filter (fun i => x ≤ w.xL i), w.ρL i := by
      rw [Finset.sum_filter, ← hc]
      convert hn using 1
      rw [hcum, hxa]
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      rw [abs_of_nonpos (hneg i)]
      constructor <;> intro h <;> linarith
    have hno : ∀ i, ¬ x < w.xL i := by
      intro i hi
      have hmem : w.xL i ∈ w.sites .left :=
        ⟨(w.left.get i).2, by
          show w.left.get i ∈ w.left
          exact List.mem_iff_get.2 ⟨i, rfl⟩⟩
      exact hnone ⟨w.xL i, hmem, by rw [abs_of_nonpos (hneg i), hxa]; linarith⟩
    have hneg' : ∀ i, w.xL i < 0 := fun i => lt_of_le_of_lt (not_lt.1 (hno i)) hx0
    obtain ⟨V, hE'⟩ := seedLeftEvery hD q hq w.xL w.xR w.ρL w.ρR hw hneg' P 𝓕 W VL VR B ζ hE hall
    have hS2 : q / 2 - 4 < ∑ i ∈ univ.filter
        (fun i => x ≤ (Fin.cons (0 : ℝ) w.xL : Fin (w.left.length + 1) → ℝ) i),
        (Fin.cons (0 : ℝ) w.ρL : Fin (w.left.length + 1) → ℝ) i := by
      rw [sum_cons_zero w.left.length w.xL w.ρL (fun r => x ≤ r)]
      exact hS
    have hcov : InteractingSLE.Supp7.G12.LeftCovered2
        (Fin.cons (0 : ℝ) w.xL : Fin (w.left.length + 1) → ℝ)
        (Fin.cons (0 : ℝ) w.ρL : Fin (w.left.length + 1) → ℝ) x := by
      refine ⟨⟨0, by rw [Fin.cons_zero]; exact hx0⟩, ?_⟩
      rw [sum_cons_zero_eq_zero w.left.length w.xL w.ρL (fun r => x < r) hno]
      norm_num
    exact InteractingSLE.Supp7.G12.ae_trace_ne_of_leftCovered2 hq (ordered_cons_zero_left hw)
      hE' hη hx0 hS2 hcov

/-- **The uncovered case of node 2.5 on an experiment**, through the good set. -/
theorem ae_ne_of_runs_uncovered_good (hD : SeedNoDefectStatement) {q : ℝ} {w : Word} {s : Side}
    {x : ℝ} (hq : 0 < q) (hw : w.ordered) (hsep : x ∈ s.ray)
    (hnone : ¬ ∃ y ∈ w.sites s, |y| < |x|) (hn : crit q < w.cum s |x|) {e : Experiment}
    {X : e.space → Stage} (hR : Runs q w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (x : ℂ) := by
  obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
  haveI := hP
  obtain ⟨G, hG, hPG, hGp⟩ := OnGood.exists_good hE.2.2.2.2
  haveI := OnGood.isProbabilityMeasure_onG hG hPG
  have hE' := OnGood.evolution_onG hG hPG hE
  have htr := (OnGood.ae_onG_iff hG hPG (p := fun ω =>
    IsGeneratingTrace (fun t => (X ω).W t) (X ω).life (X ω).η)).2
    (by filter_upwards [hae] with ω hω using hω.2.1)
  have h := ae_ne_core hD hq hw hsep hnone hn hE' (fun y => hGp y.1 y.2)
    (η := fun y => (X y.1).η) htr
  exact (OnGood.ae_onG_iff hG hPG (p := fun ω =>
    ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ (x : ℂ))).1 h

/-- **Node 2.5** (the statement of `n2_5` in S02Path.lean) from `SeedNoDefectStatement`. -/
theorem n2_5_of_noDefect (hD : SeedNoDefectStatement) (q : ℝ) (w : Word) (s : Side) (x : ℝ)
    (hq : 0 < q) (hw : w.ordered) (hx : x ∈ w.sites s) (hsep : x ∈ s.ray)
    (hprev : w.nearerLegal s x) (hn : crit q < w.cum s |x|) :
    ∀ᵐ a ∂stageLaw q w, ∀ t, a.toDrive.swallows x t → a.η t ≠ (x : ℂ) := by
  by_cases hcov : ∃ y ∈ w.sites s, |y| < |x|
  · exact n2_5_covered q w s x hq hw hsep hcov hprev hn
  · have hμ : IsStageLaw q w (stageLaw q w) :=
      Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hq hw)
    filter_upwards [ae_of_runs hμ x fun e X hR =>
      ae_ne_of_runs_uncovered_good hD hq hw hsep hcov hn hR] with a ha t ht
    exact ha t ht.2.1

end IGBlueprint.Lib.N2_5

