import IGBlueprint.Lib.N4_1RecordImageReads
import IGBlueprint.Lib.N4_1ImageClockRead
import IGBlueprint.Lib.N4_1CanonicalImageSampling

/-! Sampling the canonical old-clock image observations at the inverse
capacity clock gives the exact image driver and each retained force
through the closed image horizon. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type} {w : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {nL nR mL mR : ℕ}

set_option maxHeartbeats 500000 in
theorem record_sampled_image_eq (hc : ∀ ω, Continuous (w · ω)) (h0 : ∀ ω, w 0 ω=0)
    {a l r : ℝ} (hl : l<0) (hr : 0<r) (hra : r<a) {K : Set ℂ} (hK : IsHPHull K)
    {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (p : ∀ ω, ProtectedChartGeometry (fun t : ℝ => w t.toNNReal ω) (σ ω) a l r K φ)
    (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR)
    (hInv : let I := fun t ω => recordImageClock a K (w · ω) (min t (σ ω))
      let J := extendedRecordClock I σ
      ∀ ω u, I (invClockT J u ω) ω=min (u:ℝ) (I (σ ω) ω)) :
    let I := fun t ω => recordImageClock a K (w · ω) (min t (σ ω))
    let J := extendedRecordClock I σ
    let S := fun ω => (I (σ ω) ω).toNNReal
    let U := fun t ω => recordImageValue a K (w · ω) (min t (σ ω))
    let V := fun i t ω => recordImageMark a K xL xR eL eR (w · ω) (min t (σ ω)) i
    let c := recordImageValue a K (fun _ => 0) 0
    ∀ ω, S ω=((p ω).s ((p ω).C (σ ω))).toNNReal ∧
      U 0 ω=c ∧ c=(p ω).U 0 ∧
      ∀ u≤S ω, U (invClockT J u ω) ω=(p ω).U u ∧
        ∀ i, V i (invClockT J u ω) ω=
          chartImageForces (σ ω) ((p ω).s ∘ (p ω).C)
            (fun t => canonicalChart a K (w · ω) t.toNNReal)
            (fun t => retainedRecordForces xL xR eL eR (w · ω) t.toNNReal) u i := by
  intro I J S U V c ω
  let s := (p ω).s ∘ (p ω).C
  have hread := (p ω).record_image_reads (hc ω) (h0 ω) hl hr hra hK hφ xL xR eL eR
  have hI : I (σ ω) ω=s (σ ω) := by
    change recordImageClock a K (w · ω) (min (σ ω) (σ ω))=_
    rw [min_self]
    exact (hread (σ ω) le_rfl).1
  have hS : S ω=(s (σ ω)).toNNReal := congrArg Real.toNNReal hI
  have hSreal : (S ω:ℝ)=s (σ ω) := by
    rw [hS]
    exact ((p ω).image_clock).2.2.2 (σ ω) ⟨bot_le,le_rfl⟩
  have hU0 : U 0 ω=c := by
    simp only [U,c,recordImageValue,zero_min,h0 ω]
    rw [canonicalChart_at_zero (h0 ω)]
  have hs0 : s 0=0 := by
    change (p ω).s ((p ω).C 0)=0
    rw [show (p ω).C 0=0 from clk_zero _,(p ω).szero]
  have hc0 : c=(p ω).U 0 := by
    rw [←hU0]
    have he := (hread 0 bot_le).2.1
    change recordImageValue a K (w · ω) 0=(p ω).U (s (0:ℝ≥0)) at he
    rw [NNReal.coe_zero,hs0] at he
    simpa only [U,zero_min] using he
  refine ⟨hS,hU0,hc0,?_⟩
  intro u hu
  let t := min (invClockT J u ω) (σ ω)
  have ht : t≤σ ω := min_le_right _ _
  have hcap : (u:ℝ)≤I (σ ω) ω := by
    rw [hI,←hSreal]
    exact NNReal.coe_le_coe.2 hu
  have hst : s t=u := by
    have hh := hInv ω u
    rw [min_eq_left hcap] at hh
    change recordImageClock a K (w · ω) t=u at hh
    exact (hread t ht).1.symm.trans hh
  obtain ⟨_,hU,hV⟩ := hread t ht
  change recordImageValue a K (w · ω) t=(p ω).U (s t) at hU
  change ∀ i, recordImageMark a K xL xR eL eR (w · ω) t i=
    chartImageForces (σ ω) s (fun t => canonicalChart a K (w · ω) t.toNNReal)
      (fun t => retainedRecordForces xL xR eL eR (w · ω) t.toNNReal) (s t) i at hV
  rw [hst] at hU hV
  exact ⟨hU,hV⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.record_sampled_image_eq
