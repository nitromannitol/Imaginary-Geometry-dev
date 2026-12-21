import InteractingSLE.Spec.Sec2.Assembly3Cont
import InteractingSLE.Spec.Sec2.AssemblyUnique
import InteractingSLE.Spec.Sec2.Assembly2Exist

/-! A local force evolution may stop on a continuation threshold. At a
nonthreshold endpoint it can be continued by the strong Markov construction;
at a threshold its live horizon is already maximal. The choice is made
from the stopped state, so the resulting killed process is adapted. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open InteractingSLE Sec2 Sec2.Assembly2
open QuantumZipper.StrongMarkov
namespace IGBlueprint.Lib.N4_1

variable {nL nR : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℝ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {T : Ω → ℝ≥0}

def closedLife (q : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  if GoodWord ρL ρR (contWord W VL VR T ω) then
    (T ω : ℝ≥0∞) + contLife q ρL ρR W VL VR B T ω else T ω

set_option maxHeartbeats 700000 in
theorem measurableSet_closedState (hWa : Adapted F W) (hLa : ∀ i, Adapted F (VL i))
    (hRa : ∀ j, Adapted F (VR j)) (hBa : Adapted F B)
    (hWc : ∀ ω, Continuous (W · ω)) (hLc : ∀ i ω, Continuous (VL i · ω))
    (hRc : ∀ j ω, Continuous (VR j · ω)) (hBc : ∀ ω, Continuous (B · ω))
    (hT : IsStoppingTime F fun ω => (T ω : WithTop ℝ≥0))
    (t : ℝ≥0) {D : Set (ℝ × (Fin nL → ℝ) × (Fin nR → ℝ))} (hD : MeasurableSet D) :
    MeasurableSet[F t] {ω | (t : ℝ≥0∞) < closedLife q ρL ρR W VL VR B T ω ∧
      contState q ρL ρR W VL VR B T t ω ∈ D} := by
  let G := {ω | GoodWord ρL ρR (contWord W VL VR T ω)}
  have hG : MeasurableSet[hT.measurableSpace] G :=
    measurable_contWord hWa hLa hRa hWc hLc hRc hT measurableSet_goodWord
  have hGt : MeasurableSet[F t] (G ∩ {ω | T ω ≤ t}) := by
    have h := ((hT.measurableSet G).1 hG).2 t
    simpa only [WithTop.coe_le_coe] using h
  have hTt : MeasurableSet[F t] {ω | t < T ω} := by
    have h := (hT t).compl
    simpa only [Set.compl_setOf,not_le,WithTop.coe_lt_coe] using h
  let A := {ω | t < T ω ∧ (W t ω,fun i => VL i t ω,fun j => VR j t ω) ∈ D}
  let C := {ω | (t : ℝ≥0∞) < (T ω : ℝ≥0∞)+contLife q ρL ρR W VL VR B T ω ∧
        contState q ρL ρR W VL VR B T t ω ∈ D}
  have hA : MeasurableSet[F t] A := by
    let _ : MeasurableSpace Ω := F t
    exact hTt.inter ((hWa t).prodMk
      ((measurable_pi_iff.2 fun i => hLa i t).prodMk (measurable_pi_iff.2 fun j => hRa j t)) hD)
  have hC : MeasurableSet[F t] C := measurableSet_contState hWa hLa hRa hWc hLc hRc hBa hBc hT t hD
  have he : {ω | (t : ℝ≥0∞) < closedLife q ρL ρR W VL VR B T ω ∧
      contState q ρL ρR W VL VR B T t ω ∈ D} = A ∪ ((G ∩ {ω | T ω ≤ t}) ∩ C) := by
    ext ω
    by_cases h : t < T ω
    · have ht : (t : ℝ≥0∞) < T ω := ENNReal.coe_lt_coe.2 h
      have hζ : (t : ℝ≥0∞) < closedLife q ρL ρR W VL VR B T ω := by
        unfold closedLife
        split_ifs <;> exact ht.trans_le (by first | exact le_self_add | exact le_rfl)
      simp [hζ,A,C,G,h,not_le.2 h,contState,concatAt_of_lt h]
    · have ht := not_lt.1 h
      have ht' : (T ω : ℝ≥0∞) ≤ t := ENNReal.coe_le_coe.2 ht
      by_cases hg : GoodWord ρL ρR (contWord W VL VR T ω)
      · simp [A,C,G,h,ht,hg,closedLife]
      · simp [A,C,G,h,ht,hg,closedLife,not_lt_of_ge ht']
  rw [he]
  exact hA.union (hGt.inter hC)

set_option maxHeartbeats 1000000 in
theorem integrated_closed_horizon (hq : 0 < q) (hB : IsFilteredBrownianReal F B P)
    (hWa : Adapted F W) (hLa : ∀ i, Adapted F (VL i)) (hRa : ∀ j, Adapted F (VR j))
    (hWc : ∀ ω, Continuous (W · ω)) (hLc : ∀ i ω, Continuous (VL i · ω))
    (hRc : ∀ j ω, Continuous (VR j · ω)) (hBc : ∀ ω, Continuous (B · ω))
    (hT : IsStoppingTime F fun ω => (T ω : WithTop ℝ≥0)) (hT0 : ∀ ω, 0 < T ω)
    (hp : ∀ᵐ ω ∂P, IsSLEPathUpTo q xL xR ρL ρR (W · ω) (fun i t => VL i t ω)
      (fun j t => VR j t ω) (B · ω) (T ω))
    (he : ∀ᵐ ω ∂P, GoodWord ρL ρR (contWord W VL VR T ω) ∨
      ForceWord.ThresholdCondition ρL ρR 0 (contWord W VL VR T ω).1 (contWord W VL VR T ω).2) :
    let X := contState q ρL ρR W VL VR B T
    IsIntegratedSLEEvolution q xL xR ρL ρR P F
      (fun t ω => (X t ω).1) (fun i t ω => (X t ω).2.1 i) (fun j t ω => (X t ω).2.2 j)
      B (closedLife q ρL ρR W VL VR B T) := by
  let X := contState q ρL ρR W VL VR B T
  let ζ := closedLife q ρL ρR W VL VR B T
  have hstate := measurableSet_closedState (q := q) (ρL := ρL) (ρR := ρR)
    hWa hLa hRa hB.2.1 hWc hLc hRc hBc hT
  refine ⟨hB,fun t A hA => hstate t (measurable_fst hA),
    fun i t A hA => hstate t (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) hA),
    fun j t A hA => hstate t (((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)) hA),?_⟩
  have hξ := measurable_contWord hWa hLa hRa hWc hLc hRc hT
  have hgp := ae_mem_of_strongMarkov hB hBc hT hξ (measurableSet_goodPair (a := q) (ρL := ρL) (ρR := ρR))
    (ae_mem_goodPair hq hB hBc)
  filter_upwards [hp,he,hgp] with ω hp he hgp
  have hc : ContinuousAt (fun t => (W t ω,fun i => VL i t ω,fun j => VR j t ω)) (T ω) :=
    ((hWc ω).prodMk ((continuous_pi fun i => hLc i ω).prodMk (continuous_pi fun j => hRc j ω))).continuousAt
  have hBc' := (hBc ω).continuousAt (x := T ω)
  rcases he with hg | ht
  · obtain ⟨h0,hN⟩ := hgp hg
    have hgc : Continuous (smPath B T ω) := ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
    have h₂ := isIntegratedSLEPath_maxCode_of_good (a := q) hg hgc h0 hN
    rw [closedLife,if_pos hg]
    exact hp.isIntegratedSLEPath_concat_closed (hT0 ω) hc hBc' h₂ fun _ => rfl
  · have hg : ¬ GoodWord ρL ρR (contWord W VL VR T ω) := fun hg => hg.2.2 ht
    have h₂ := isIntegratedSLEPath_of_threshold (a := q) ht (smPath B T ω)
    have h := hp.isIntegratedSLEPath_concat_closed (hT0 ω) hc hBc' h₂ fun _ => rfl
    rw [add_zero] at h
    rw [closedLife,if_neg hg]
    have hlt (u : ℝ≥0) (hu : (u : ℝ≥0∞) < T ω) : u < T ω := ENNReal.coe_lt_coe.1 hu
    have hw (u : ℝ≥0) (hu : u < T ω) : (X u ω).1 =
        concatAt (T ω) (W · ω) (W (T ω) ω) (fun _ => 0) u := by
      simp [X,contState,concatAt_of_lt hu]
    have hL (u : ℝ≥0) (hu : u < T ω) (i : Fin nL) : (X u ω).2.1 i =
        concatAt (T ω) (VL i · ω) (W (T ω) ω) (fun _ => (contWord W VL VR T ω).1 i) u := by
      simp [X,contState,concatAt_of_lt hu]
    have hR (u : ℝ≥0) (hu : u < T ω) (j : Fin nR) : (X u ω).2.2 j =
        concatAt (T ω) (VR j · ω) (W (T ω) ω) (fun _ => (contWord W VL VR T ω).2 j) u := by
      simp [X,contState,concatAt_of_lt hu]
    exact Sec2.Assembly.isIntegratedSLEPath_congr h (hw 0 (hT0 ω)) (hL 0 (hT0 ω)) (hR 0 (hT0 ω))
      (fun u hu => hw u (hlt u hu)) (fun u hu => hL u (hlt u hu))
      (fun u hu => hR u (hlt u hu)) (fun _ _ => rfl)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.integrated_closed_horizon
