import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1RefSucc
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1_WallLevels
import IGBlueprint.Lib.N21_2PlaneCode
import Mathlib.Probability.Kernel.CondDistrib

/-! The reference conditional law of the wall ray given the field near the trial disk
(Node 27.1, piece 12a). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open RefLaw RefSucc
open IGBlueprint.Lib.N21_2 (PlaneCode encodePlane decodePlane)

namespace Items

/-- A half-plane field, to carry the sigma algebra of the field near the trial disk. -/
structure NearTrial where
  val : Fld hWin

instance : MeasurableSpace NearTrial :=
  MeasurableSpace.comap NearTrial.val (nearFld trialDisk)

namespace Transfer

variable {k : ℝ}

private theorem setLI_map {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {f : β → ℝ≥0∞} {g : α → β} {s : Set β} (hs : MeasurableSet s) (hf : Measurable f)
    (hg : Measurable g) : ∫⁻ y in s, f y ∂μ.map g = ∫⁻ x in g ⁻¹' s, f (g x) ∂μ :=
  setLIntegral_map hs hf hg

theorem refKernel (hk : flowing k) (e : Side) :
    ∃ W, refConditional k e W := by
  have h22 : H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
  have hp : (Seed.flow k 0 0).good := flow_good' hk
  have hU : properData (around hWin Complex.I) (fun _ => e.sign * lam k) := properData_aroundI _
  have : IsProbabilityMeasure (wallLaw k e) := isProb_maximal h22 hp hU
  set X : MaxPair (around hWin Complex.I) → ℕ → PlaneCode :=
    fun x n => encodePlane (x.1 n) with hX
  set Y : MaxPair (around hWin Complex.I) → NearTrial := fun x => ⟨moveI x.2⟩ with hY
  have hXm : Measurable X := by
    refine measurable_pi_iff.2 fun n => ?_
    exact IGBlueprint.Lib.N21_2.measurable_encodePlane.comp
      ((measurable_pi_apply n).comp measurable_fst)
  have hle : nearFld trialDisk ≤ (inferInstance : MeasurableSpace (Fld hWin)) := nearFld_le _
  have hmY : Measurable fun x : MaxPair (around hWin Complex.I) => moveI x.2 :=
    measurable_moveI_snd
  have hYm : Measurable Y := by
    refine measurable_comap_iff.2 ?_
    exact fun s hs => hmY (hle s hs)
  have hmk : @Measurable (Fld hWin) NearTrial (nearFld trialDisk) _ NearTrial.mk := by
    refine measurable_comap_iff.2 ?_
    exact @measurable_id (Fld hWin) (nearFld trialDisk)
  set κ := condDistrib X Y (wallLaw k e) with hκ
  set dec : (ℕ → PlaneCode) → Ray := fun c n => decodePlane (c n) with hdec
  have hdm : Measurable dec := measurable_pi_iff.2 fun n =>
    IGBlueprint.Lib.N21_2.measurable_decodePlane.comp (measurable_pi_apply n)
  let W : HField → Measure Ray := fun h => (κ (NearTrial.mk h)).map dec
  refine ⟨W, fun h => ?_, fun B hB => ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff hdm.aemeasurable).2 inferInstance
  have hWB : ∀ h : Fld hWin, W h B = κ (NearTrial.mk h) (dec ⁻¹' B) := fun h =>
    Measure.map_apply hdm hB
  have hC : MeasurableSet (dec ⁻¹' B) := hdm hB
  have hg : @Measurable (Fld hWin) ℝ≥0∞ (nearFld trialDisk) _
      (fun h => κ (NearTrial.mk h) (dec ⁻¹' B)) := (κ.measurable_coe hC).comp hmk
  have hmeas : Measurable[nearFld trialDisk] (fun h : Fld hWin => W h B) := by
    simp only [hWB]
    exact hg
  refine ⟨hmeas, fun A hA => ?_⟩
  have hA' : MeasurableSet (NearTrial.val ⁻¹' A) := ⟨A, hA, rfl⟩
  have htrim : @Measure.map (Fld hWin) NearTrial (nearFld trialDisk) _ NearTrial.mk
      ((gffLaw hWin (fun _ => e.sign * lam k)).trim hle) = (wallLaw k e).map Y := by
    refine Measure.ext fun s hs => ?_
    obtain ⟨t, ht, rfl⟩ := hs
    rw [Measure.map_apply hmk ⟨t, ht, rfl⟩, Measure.map_apply hYm ⟨t, ht, rfl⟩]
    change (gffLaw hWin (fun _ => e.sign * lam k)).trim hle t =
      wallLaw k e ((fun x => moveI x.2) ⁻¹' t)
    rw [trim_measurableSet_eq hle ht, ← map_wallLaw h22 hk e,
      Measure.map_apply measurable_moveI_snd (hle t ht)]
    rfl
  have h1 := congrArg (fun m => m ((NearTrial.val ⁻¹' A) ×ˢ (dec ⁻¹' B)))
    (compProd_map_condDistrib (μ := wallLaw k e) hYm.aemeasurable hXm.aemeasurable)
  rw [← hκ, Measure.compProd_apply_prod hA' hC,
    Measure.map_apply (hYm.prodMk hXm) (hA'.prod hC)] at h1
  have hlhs : ∫⁻ h in A, W h B ∂gffLaw hWin (fun _ => e.sign * lam k) =
      ∫⁻ y in NearTrial.val ⁻¹' A, κ y (dec ⁻¹' B) ∂(wallLaw k e).map Y := by
    rw [← htrim, show ∫⁻ y in NearTrial.val ⁻¹' A, κ y (dec ⁻¹' B)
          ∂@Measure.map (Fld hWin) NearTrial (nearFld trialDisk) _ NearTrial.mk
            ((gffLaw hWin (fun _ => e.sign * lam k)).trim hle) =
        @lintegral (Fld hWin) (nearFld trialDisk)
          (@Measure.restrict (Fld hWin) (nearFld trialDisk)
            ((gffLaw hWin (fun _ => e.sign * lam k)).trim hle) A)
          (fun h => κ (NearTrial.mk h) (dec ⁻¹' B)) from
        @setLI_map (Fld hWin) NearTrial (nearFld trialDisk) _
          ((gffLaw hWin (fun _ => e.sign * lam k)).trim hle) _ _ _ hA' (κ.measurable_coe hC) hmk]
    rw [restrict_trim hle _ hA, lintegral_trim hle hg]
    exact lintegral_congr fun h => hWB h
  rw [hlhs, h1]
  refine measure_congr ?_
  have hc : ∀ᵐ x ∂wallLaw k e, ∀ n, x.1 n ∈ N20_0.planeCont :=
    (WallLevels h22 hk e).mono fun x hx n => (hx n).1
  filter_upwards [hc] with x hx
  have hdx : dec (X x) = x.1 := funext fun n =>
    IGBlueprint.Lib.N21_2.decodePlane_encode (hx n)
  change (moveI x.2 ∈ A ∧ dec (X x) ∈ B) = (moveI x.2 ∈ A ∧ x.1 ∈ B)
  rw [hdx]

end Transfer
end Items
end IGBlueprint.Lib.N27_1.Q025
