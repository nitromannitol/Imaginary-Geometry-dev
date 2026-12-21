import IGBlueprint.Lib.N4_1ImageRecord
import IGBlueprint.Lib.N4_1ImageLocalPath
import InteractingSLE.Spec.Sec2.Assembly3Cont
import InteractingSLE.Spec.Ito.FiltrationBasic

/-! Continue a compact image evolution using the same inverse-clock Brownian
motion. The continued law agrees with the actual image through the stopped
capacity, so ordinary SLE uniqueness applies to its stopped observations. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open InteractingSLE InteractingSLE.ZhanGT4 Sec2 Sec2.Assembly2
open QuantumZipper.StrongMarkov
namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {nL nR : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : Ω → ℝ≥0} {p : ∀ ω, SharedSlab (Fin nL ⊕ Fin nR) (σ ω)}
    {R : Ω → ℝ → ℝ}

def imageLife (p : ∀ ω, SharedSlab (Fin nL ⊕ Fin nR) (σ ω)) (ω : Ω) : ℝ≥0 :=
  ((p ω).s (σ ω)).toNNReal

def imageRead (p : ∀ ω, SharedSlab (Fin nL ⊕ Fin nR) (σ ω)) (Y : Ω → ℝ → ℝ)
    (u : ℝ≥0) (ω : Ω) : ℝ := Y ω (min (u : ℝ) ((p ω).s (σ ω)))

theorem imageLife_coe (ω : Ω) : (imageLife p ω : ℝ) = (p ω).s (σ ω) :=
  Real.coe_toNNReal _ ((p ω).clock_mem (right_mem_Icc.2 (σ ω).coe_nonneg)).1

theorem imageLife_pos (hσ : ∀ ω, 0 < σ ω) (ω : Ω) : 0 < imageLife p ω := by
  have he := imageClock_strictMono (p := p) ω (hσ ω)
  have h0 : imageClock p ω 0 = 0 := by simp [imageClock,cut,(p ω).start]
  have hs : imageClock p ω (σ ω) = (p ω).s (σ ω) := by simp [imageClock,cut]
  rw [h0,hs] at he
  exact Real.toNNReal_pos.2 he

theorem imageRead_cont {Y : Ω → ℝ → ℝ} (hY : ∀ ω, ContinuousOn (Y ω) (Icc 0 ((p ω).s (σ ω))))
    (ω : Ω) : Continuous (imageRead p Y · ω) := by
  have hs := ((p ω).clock_mem (right_mem_Icc.2 (σ ω).coe_nonneg)).1
  exact (hY ω).comp_continuous (NNReal.continuous_coe.min continuous_const)
    (fun u => ⟨le_min u.coe_nonneg hs,min_le_right _ _⟩)

theorem imageRead_eq {Y : Ω → ℝ → ℝ} {ω : Ω} {u : ℝ≥0} (hu : u ≤ imageLife p ω) :
    imageRead p Y u ω = Y ω u := by
  have h := NNReal.coe_le_coe.2 hu
  rw [imageLife_coe] at h
  exact congrArg (Y ω) (min_eq_left h)

theorem imageV_cont (ω : Ω) (i : Fin nL ⊕ Fin nR) :
    ContinuousOn (fun u => (p ω).V u i) (Icc 0 ((p ω).s (σ ω))) := by
  have h := intervalIntegral.continuousOn_primitive_interval' ((p ω).image_force i).1 left_mem_uIcc
  rw [uIcc_of_le ((p ω).clock_mem (right_mem_Icc.2 (σ ω).coe_nonneg)).1] at h
  exact (continuousOn_const.add h).congr fun u hu => ((p ω).image_force i).2.1 u hu

set_option maxHeartbeats 1000000 in
theorem exists_image_continuation {q : ℝ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
    (hq : 0 < q) (ho : Observed 𝓕 p R) (hσ : ∀ ω, 0 < σ ω)
    (hτ : ∀ u, IsStoppingTime 𝓕 (invClock (imageClock p) u))
    (hm : ∀ u v, u ≤ v → ∀ ω, invClock (imageClock p) u ω ≤ invClock (imageClock p) v ω)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓕 hτ hm) B P)
    (hBc : ∀ ω, Continuous (B · ω))
    (hp : ∀ᵐ ω ∂P, IsSLEPathUpTo q xL xR ρL ρR (fun t => (p ω).W t)
      (fun i t => (p ω).V t (.inl i)) (fun j t => (p ω).V t (.inr j)) (B · ω) (imageLife p ω))
    (hg : ∀ᵐ ω ∂P, GoodWord ρL ρR
      (fun i => (p ω).V ((p ω).s (σ ω)) (.inl i) - (p ω).W ((p ω).s (σ ω)),
       fun j => (p ω).V ((p ω).s (σ ω)) (.inr j) - (p ω).W ((p ω).s (σ ω)))) :
    ∃ (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
      (ζ : Ω → ℝ≥0∞),
      IsIntegratedSLEEvolution q xL xR ρL ρR P
        (usualAugmentation (Zhan.Retarget.timeChangeFilt 𝓕 hτ hm) P) W VL VR B ζ ∧
      ∀ᵐ ω ∂P, (imageLife p ω : ℝ≥0∞) < ζ ω ∧
        ∀ u ≤ imageLife p ω, W u ω = (p ω).W u ∧
          (∀ i, VL i u ω = (p ω).V u (.inl i)) ∧ (∀ j, VR j u ω = (p ω).V u (.inr j)) := by
  let F := Zhan.Retarget.timeChangeFilt 𝓕 hτ hm
  let G := usualAugmentation F P
  let S := imageLife p
  let W := imageRead p (fun ω => (p ω).W)
  let VL (i : Fin nL) := imageRead p (fun ω u => (p ω).V u (.inl i))
  let VR (j : Fin nR) := imageRead p (fun ω u => (p ω).V u (.inr j))
  have hS : IsStoppingTime G fun ω => (S ω : WithTop ℝ≥0) :=
    fun u => Ito.le_usualAugmentation F P u _ (image_lifetime_stopping ho.stop hτ hm u)
  have hW : Adapted G W := fun u =>
    (adapted_image_read hτ hm ho.W (fun ω => (p ω).image_cont) u).mono (Ito.le_usualAugmentation F P u) le_rfl
  have hL (i : Fin nL) : Adapted G (VL i) := fun u =>
    (adapted_image_read hτ hm (ho.V (.inl i)) (fun ω => imageV_cont ω (.inl i)) u).mono (Ito.le_usualAugmentation F P u) le_rfl
  have hR (j : Fin nR) : Adapted G (VR j) := fun u =>
    (adapted_image_read hτ hm (ho.V (.inr j)) (fun ω => imageV_cont ω (.inr j)) u).mono (Ito.le_usualAugmentation F P u) le_rfl
  have hWc : ∀ ω, Continuous (W · ω) := imageRead_cont fun ω => (p ω).image_cont
  have hLc : ∀ i ω, Continuous (VL i · ω) := fun i => imageRead_cont (fun ω => imageV_cont ω (.inl i))
  have hRc : ∀ j ω, Continuous (VR j · ω) := fun j => imageRead_cont (fun ω => imageV_cont ω (.inr j))
  have hpath : ∀ᵐ ω ∂P, IsSLEPathUpTo q xL xR ρL ρR (W · ω) (fun i u => VL i u ω)
      (fun j u => VR j u ω) (B · ω) (S ω) := by
    filter_upwards [hp] with ω h
    have hle (u : ℝ≥0) (hu : (u : ℝ≥0∞) < (S ω : ℝ≥0∞)) : u ≤ imageLife p ω := (ENNReal.coe_lt_coe.1 hu).le
    exact isSLEPathUpTo_congr h (imageRead_eq bot_le) (fun _ => imageRead_eq bot_le)
      (fun _ => imageRead_eq bot_le) (fun u hu => imageRead_eq (hle u hu))
      (fun u hu _ => imageRead_eq (hle u hu)) (fun u hu _ => imageRead_eq (hle u hu)) (fun _ _ => rfl)
  have hgood : ∀ᵐ ω ∂P, GoodWord ρL ρR (contWord W VL VR S ω) := by
    filter_upwards [hg] with ω h
    have hWs : W (S ω) ω = (p ω).W ((p ω).s (σ ω)) := (imageRead_eq (Y := fun ω => (p ω).W) le_rfl).trans (congrArg (p ω).W (imageLife_coe ω))
    have hLs (i : Fin nL) : VL i (S ω) ω = (p ω).V ((p ω).s (σ ω)) (.inl i) := (imageRead_eq (Y := fun ω u => (p ω).V u (.inl i)) le_rfl).trans (congrArg (fun u => (p ω).V u (.inl i)) (imageLife_coe ω))
    have hRs (j : Fin nR) : VR j (S ω) ω = (p ω).V ((p ω).s (σ ω)) (.inr j) := (imageRead_eq (Y := fun ω u => (p ω).V u (.inr j)) le_rfl).trans (congrArg (fun u => (p ω).V u (.inr j)) (imageLife_coe ω))
    simpa only [contWord,hWs,hLs,hRs] using h
  have hBG : IsFilteredBrownianReal G B P := Ito.isFilteredBrownianReal_usualAugmentation hB
  let X := contState q ρL ρR W VL VR B S
  let ζ := fun ω => (S ω : ℝ≥0∞) + contLife q ρL ρR W VL VR B S ω
  have hE := Sec2.Assembly3.isIntegratedSLEEvolution_contClosed hq hBG hBc hW hL hR hWc hLc hRc hpath hS (imageLife_pos hσ) hgood
  refine ⟨fun u ω => (X u ω).1,fun i u ω => (X u ω).2.1 i,fun j u ω => (X u ω).2.2 j,ζ,hE,?_⟩
  have hξ := measurable_contWord hW hL hR hWc hLc hRc hS
  have hgp := ae_mem_of_strongMarkov hBG hBc hS hξ (measurableSet_goodPair (a := q) (ρL := ρL) (ρR := ρR))
    (ae_mem_goodPair hq hBG hBc)
  filter_upwards [hgood,hgp] with ω hg hgp
  obtain ⟨h0,hN⟩ := hgp hg
  have hc : Continuous (smPath B S ω) := ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have htail := isIntegratedSLEPath_maxCode_of_good (a := q) hg hc h0 hN
  have hζ : (S ω : ℝ≥0∞) < ζ ω := by
    exact ENNReal.lt_add_right ENNReal.coe_ne_top (ne_of_gt h0)
  refine ⟨hζ,fun u hu => ⟨?_,?_,?_⟩⟩
  · change concatAt (S ω) (W · ω) (W (S ω) ω) _ u = _
    rw [concatAt_of_le' (show W (S ω) ω + _ = W (S ω) ω by rw [contCode,htail.1,add_zero]) hu]
    exact imageRead_eq hu
  · intro i
    change concatAt (S ω) (VL i · ω) (W (S ω) ω) _ u = _
    rw [concatAt_of_le' (show W (S ω) ω + _ = VL i (S ω) ω by rw [contCode,htail.2.1 i]; simp only [contWord]; ring) hu]
    exact imageRead_eq hu
  · intro j
    change concatAt (S ω) (VR j · ω) (W (S ω) ω) _ u = _
    rw [concatAt_of_le' (show W (S ω) ω + _ = VR j (S ω) ω by rw [contCode,htail.2.2.1 j]; simp only [contWord]; ring) hu]
    exact imageRead_eq hu

end IGBlueprint.Lib.N4_1.SharedSlab

#print axioms IGBlueprint.Lib.N4_1.SharedSlab.exists_image_continuation
