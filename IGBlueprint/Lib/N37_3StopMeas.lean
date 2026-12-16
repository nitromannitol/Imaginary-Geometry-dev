import IGBlueprint.Lib.N37_3Pull
import InteractingSLE.Spec.Sec4.Special4History
import InteractingSLE.Spec.Sec4.HistBorel

/-!
# Node 37.3, item 3 at the stop: the stopped driver is measurable for `𝓕_τ`

For a stopping time `τ < ζ` of the driving filtration of a killed driving process with continuous
paths:
* `measurableSet_stopped_of_null`: measurable null sets lie in `𝓕_τ` (the filtration is the usual
  augmentation);
* `measurable_untopD_stop`: the stop `τ` read in `ℝ≥0` is `𝓕_τ`-measurable;
* **`measurable_stopped_W`**: `ω ↦ W_{t ∧ τ}(ω)` is `𝓕_τ`-measurable (it is, off a null set, the
  driver read from the history through `τ`, Leo's `histPath_stopHistory`);
* **`condExp_cexp_active_stop'`**: item 3 at the stop with these inputs discharged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (zeroGFFTestCov)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3

section Hist

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {nL nR : ℕ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
  {hX : InteractingSLE.IsMeasurableKilledDriving W VL VR ζ} {τ : Ω → WithTop ℝ≥0}

theorem measurableSet_stopped_of_null
    (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ) {N : Set Ω}
    (hN : MeasurableSet N) (h0 : P N = 0) : MeasurableSet[hτ.measurableSpace] N := by
  refine ⟨le_iSup (fun t => InteractingSLE.drivingFiltration P hX t) 0 _
    (InteractingSLE.Ito.measurableSet_usualAugmentation_of_null hN h0 0), fun i => ?_⟩
  have hm : MeasurableSet (N ∩ {ω | τ ω ≤ i}) :=
    hN.inter ((InteractingSLE.drivingFiltration P hX).le i _ (hτ i))
  exact InteractingSLE.Ito.measurableSet_usualAugmentation_of_null hm
    (measure_mono_null inter_subset_left h0) i

theorem measurable_untopD_stop (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ) :
    Measurable[hτ.measurableSpace] fun ω => (τ ω).untopD 0 := by
  refine measurable_of_Iic fun a => ?_
  have e : (fun ω => (τ ω).untopD 0) ⁻¹' Iic a =
      {ω | τ ω ≤ a} ∪ ⋂ n : ℕ, {ω | τ ω ≤ (n : ℝ≥0)}ᶜ := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    cases hτω : τ ω with
    | top =>
      simp only [WithTop.untopD_top, zero_le, true_iff]
      exact Or.inr fun n => by simp
    | coe x =>
      simp only [WithTop.untopD_coe, WithTop.coe_le_coe]
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · exact absurd (Nat.le_ceil x) (h ⌈x⌉₊)
  rw [e]
  exact (hτ.measurableSet_le' a).union
    (MeasurableSet.iInter fun n => (hτ.measurableSet_le' (n : ℝ≥0)).compl)

/-- The killed history through `τ`. -/
def histThrough (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : InteractingSLE.LawUnique.HistorySpace nL nR :=
  (((τ ω).untopD 0 : ℝ≥0) , fun p =>
    if (InteractingSLE.LawUnique.dyadicTime p : WithTop ℝ≥0) ≤ τ ω then
      (InteractingSLE.LawUnique.killedHistory W VL VR ζ ω).2 p else 0)

theorem measurable_histThrough (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ) :
    Measurable[hτ.measurableSpace] (histThrough W VL VR ζ τ) := by
  have hs := measurable_untopD_stop hτ
  have hsnd : ∀ p : ℕ × ℕ, Measurable[hτ.measurableSpace]
      fun ω => (histThrough W VL VR ζ τ ω).2 p := by
    intro p B hB
    have hle : MeasurableSet[hτ.measurableSpace]
        {ω | (InteractingSLE.LawUnique.dyadicTime p : WithTop ℝ≥0) ≤ τ ω} := by
      have h := InteractingSLE.Sec4.measurableSet_stopped_le_inter hτ
        (d := InteractingSLE.LawUnique.dyadicTime p) (E := univ) MeasurableSet.univ
      rwa [inter_univ] at h
    have hsample := InteractingSLE.Sec4.measurableSet_stopped_le_inter hτ
      (InteractingSLE.Ito.le_usualAugmentation (InteractingSLE.killedDrivingFiltration hX) P
        (InteractingSLE.LawUnique.dyadicTime p) _
        (InteractingSLE.Sec4.measurable_killedSample hX p hB))
    have e : (fun ω => (histThrough W VL VR ζ τ ω).2 p) ⁻¹' B =
        ({ω | (InteractingSLE.LawUnique.dyadicTime p : WithTop ℝ≥0) ≤ τ ω} ∩
          (fun ω => (InteractingSLE.LawUnique.killedHistory W VL VR ζ ω).2 p) ⁻¹' B) ∪
        ({ω | (InteractingSLE.LawUnique.dyadicTime p : WithTop ℝ≥0) ≤ τ ω}ᶜ ∩
          {_ω | (0 : InteractingSLE.LawUnique.DrivingValue nL nR) ∈ B}) := by
      ext ω
      simp only [histThrough, mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
      by_cases h : (InteractingSLE.LawUnique.dyadicTime p : WithTop ℝ≥0) ≤ τ ω
      · rw [if_pos h]
        exact ⟨fun hb => Or.inl ⟨h, hb⟩, fun hh => hh.elim (fun h2 => h2.2) (fun h2 => absurd h h2.1)⟩
      · rw [if_neg h]
        exact ⟨fun hb => Or.inr ⟨h, hb⟩, fun hh => hh.elim (fun h2 => absurd h2.1 h) (fun h2 => h2.2)⟩
    rw [e]
    exact hsample.union (hle.compl.inter
      (@MeasurableSet.const Ω hτ.measurableSpace ((0 : InteractingSLE.LawUnique.DrivingValue nL nR) ∈ B)))
  let _ : MeasurableSpace Ω := hτ.measurableSpace
  exact (measurable_coe_nnreal_ennreal.comp hs).prodMk (measurable_pi_iff.2 hsnd)

/-- **The stopped driver is `𝓕_τ`-measurable.** -/
theorem measurable_stopped_W (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ)
    (hζ : Measurable ζ) (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t => W t ω)
    (hτζ : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω) (t : ℝ≥0) :
    Measurable[hτ.measurableSpace] fun ω => W (min t ((τ ω).untopD 0)) ω := by
  set s : Ω → ℝ≥0 := fun ω => (τ ω).untopD 0 with hsdef
  have hs : Measurable[hτ.measurableSpace] s := measurable_untopD_stop hτ
  have hsm : Measurable s := hs.mono hτ.measurableSpace_le le_rfl
  have hjoint : Measurable (Function.uncurry fun (t : ℝ≥0) ω => W t ω) :=
    measurable_uncurry_of_continuous_of_measurable hWc hWm
  have hgm : Measurable fun ω => W (min t (s ω)) ω :=
    hjoint.comp ((measurable_const.min hsm).prodMk measurable_id)
  have hτm : Measurable fun ω => (τ ω : ℝ≥0∞) := by
    have h := measurable_coe_nnreal_ennreal.comp hsm
    have hT : MeasurableSet {ω | τ ω = ⊤} := by
      have e : {ω | τ ω = ⊤} = ⋂ n : ℕ, {ω | τ ω ≤ (n : ℝ≥0)}ᶜ := by
        ext ω
        simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
        cases hτω : τ ω with
        | top => simp
        | coe x =>
          simp only [WithTop.coe_ne_top, false_iff, not_forall, not_not]
          exact ⟨⌈x⌉₊, WithTop.coe_le_coe.2 (by exact_mod_cast Nat.le_ceil x)⟩
      rw [e]
      exact MeasurableSet.iInter fun n =>
        ((InteractingSLE.drivingFiltration P hX).le _ _ (hτ (n : ℝ≥0))).compl
    have e : (fun ω => (τ ω : ℝ≥0∞)) = fun ω => if τ ω = ⊤ then ⊤ else ((s ω : ℝ≥0) : ℝ≥0∞) := by
      funext ω
      cases hτω : τ ω with
      | top => rfl
      | coe x =>
        rw [if_neg WithTop.coe_ne_top]
        show ((x : ℝ≥0) : ℝ≥0∞) = (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞)
        rw [hτω]
        rfl
    rw [e]
    exact Measurable.ite hT measurable_const h
  set N : Set Ω := {ω | ¬ ((τ ω : ℝ≥0∞) < ζ ω)} with hNdef
  have hNm : MeasurableSet N := (measurableSet_lt hτm hζ).compl
  have hN0 : P N = 0 := ae_iff.1 hτζ
  have heq : ∀ ω ∉ N, W (min t (s ω)) ω =
      InteractingSLE.Sec4.histPath (histThrough W VL VR ζ τ ω) t := by
    intro ω hω
    have hlt : (τ ω : ℝ≥0∞) < ζ ω := not_not.1 hω
    have hne : τ ω ≠ ⊤ := fun h => by rw [h] at hlt; exact not_top_lt hlt
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 hne
    have hsx : s ω = x := by
      show WithTop.untopD 0 (τ ω) = x
      rw [← hx]
      rfl
    have hlt' : ((fun _ : InteractingSLE.LawUnique.HistorySpace nL nR => s ω)
        (InteractingSLE.LawUnique.killedHistory W VL VR ζ ω) : ℝ≥0∞) < ζ ω := by
      show ((s ω : ℝ≥0) : ℝ≥0∞) < ζ ω
      rw [hsx]
      rw [← hx] at hlt
      exact hlt
    have hH : histThrough W VL VR ζ τ ω = InteractingSLE.Sec4.stopHistory (fun _ => s ω)
        (InteractingSLE.LawUnique.killedHistory W VL VR ζ ω) := by
      unfold histThrough InteractingSLE.Sec4.stopHistory
      refine Prod.ext rfl (funext fun p => ?_)
      simp only [← hx, hsx, WithTop.coe_le_coe]
    rw [hH, InteractingSLE.Sec4.histPath_stopHistory hlt' (hWc ω).continuousOn t]
  intro B hB
  have e : (fun ω => W (min t (s ω)) ω) ⁻¹' B =
      (Nᶜ ∩ (fun ω => InteractingSLE.Sec4.histPath (histThrough W VL VR ζ τ ω) t) ⁻¹' B) ∪
        (N ∩ (fun ω => W (min t (s ω)) ω) ⁻¹' B) := by
    ext ω
    by_cases hω : ω ∈ N
    · simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hω, not_true_eq_false,
        false_and, true_and, false_or]
    · simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, hω, not_false_eq_true,
        true_and, false_and, or_false, heq ω hω]
  rw [e]
  refine MeasurableSet.union ?_ ?_
  · exact (measurableSet_stopped_of_null hτ hNm hN0).compl.inter
      (((InteractingSLE.Sec4.measurable_histPath_apply t).comp (measurable_histThrough hτ)) hB)
  · exact measurableSet_stopped_of_null hτ (hNm.inter (hgm hB))
      (measure_mono_null inter_subset_left hN0)

end Hist

section Stop

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ} {A : Ω → Stage} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

/-- **Item 3 at the stop of IG I's coupling**, with only path continuity and measurability of the
stage readings as inputs. -/
theorem condExp_cexp_active_stop'
    (hC : InteractingSLE.IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕 (fun t ω => (A ω).W t) VL VR B
      ζ h)
    (hX : InteractingSLE.IsMeasurableKilledDriving (fun t ω => (A ω).W t) VL VR ζ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ)
    (hτζ : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω)
    (hW : ∀ ω, Continuous (A ω).toDrive.realDriver) (hW0 : ∀ ω, (A ω).W 0 = 0)
    (hζ : Measurable ζ) (hWm : ∀ t, Measurable fun ω => (A ω).W t)
    {u : Ω → ℂ → ℝ}
    (hu : ∀ ω, InteractingSLE.IsBoundedHarmonicExtension
      (InteractingSLE.forceBoundaryData κ ρL ρR
        (fun i => VL i ((τ ω).untopD 0) ω - (A ω).W ((τ ω).untopD 0))
        (fun i => VR i ((τ ω).untopD 0) ω - (A ω).W ((τ ω).untopD 0)))
      (InteractingSLE.forceJumpSet (fun i => VL i ((τ ω).untopD 0) ω - (A ω).W ((τ ω).untopD 0))
        (fun i => VR i ((τ ω).untopD 0) ω - (A ω).W ((τ ω).untopD 0)))
      (u ω))
    (φ : HTest) :
    P[fun ω => Complex.exp (Complex.I * ((A ω).active κ (h ω) ((τ ω).untopD 0) φ : ℂ)) |
        hτ.measurableSpace] =ᵐ[P]
      fun ω => Complex.exp (Complex.I * ((∫ w, u ω w * φ w : ℝ) : ℂ) -
        (((1 / 2 : ℝ) * zeroGFFTestCov QuantumZipper.H φ φ : ℝ) : ℂ)) :=
  condExp_cexp_active_stop hC hX hτ hτζ hW hW0 (measurable_untopD_stop hτ)
    (measurable_stopped_W hτ hζ hWm (fun ω => continuous_W_of_realDriver (hW ω)) hτζ) hu φ

end Stop

end IGBlueprint.Lib.N37_3
