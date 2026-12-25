import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.N24_3ActualPocketBanks
import IGBlueprint.Lib.N26_1FinLabel

/-!
# The banks of a path at all times up to its exit

The law of a path stopped at its exit from a window says at the exit time `T` that the mean given
the path is harmonic off the path and has the right limits on the parts cut off. Here the same is
read off at each earlier time `s`. In the unbounded part of the complement of the path at the time
`s` the mean is given by the chart. The path never enters again a part which is cut off at the
time `s`, so the mean and its limits there are the same at the times `s` and `T`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.ProperBanks
open IGBlueprint IGBlueprint.Lib

variable {e : PlaneRay} {s r T : ℝ}

/-- Up to the time `T` the path stays in the closure of each earlier domain. -/
theorem tip_closure (hg : e.geometricTo T) (hsr : s ≤ r) (hr : r ≤ T) :
    pt (e.η r) ∈ closure (e.domain s) := by
  have ht : e.atTip r := (hg.2.2.2 r hr).2.1
  have htip := ArcNonconstancy.mapsTo_closure ht.1.1
    (ArcNonconstancy.unitCircle_subset (SectorSeparation.cpt_mem_unitCircle (e.w r)))
  rw [ht.2] at htip
  exact closure_mono (N21_3.unboundedComp_anti (N21_3.trace_mono e hsr)) htip

/-- The parts cut off at the time `s` form an open set. -/
theorem isOpen_lost (hg : e.geometricTo T) (hsT : s ≤ T) :
    IsOpen (e.outside s \ e.exterior s) := by
  have hr : reciprocalDisk (e.trace s) s (e.inv s) := (hg.2.2.2 s hsT).2.1.1
  have hK : IsClosed (e.trace s) :=
    N21_3.isClosed_trace e s hg.1 (hg.2.2.1.mono (Iic_subset_Iic.2 hsT))
  exact N21_3.isOpen_compl_diff_planePart hK hr.1.1.2.1.1

/-- The path up to the time `T` does not enter a part which is cut off at the time `s`. -/
theorem lost_subset (hg : e.geometricTo T) (hsT : s ≤ T) :
    e.outside s \ e.exterior s ⊆ e.outside T \ e.exterior T := by
  rintro z ⟨hz, hzs⟩
  refine ⟨fun hzT => ?_, fun h => hzs (N22_1Fin.exterior_anti e hsT h)⟩
  rcases hzT with rfl | ⟨r, hr, rfl⟩
  · exact hz (N21_3.zero_mem_trace e s)
  · rcases le_or_gt r s with h | h
    · exact hz (mem_insert_of_mem _ ⟨r, mem_Iic.2 h, rfl⟩)
    · have hO : IsOpen (pt '' (e.outside s \ e.exterior s)) :=
        OnePoint.isOpenMap_coe _ (isOpen_lost hg hsT)
      obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := mem_closure_iff.1
        (tip_closure hg h.le (mem_Iic.1 hr)) _ hO (mem_image_of_mem pt ⟨hz, hzs⟩)
      exact hw.2 hy

/-- Off the exterior at the time `s` the mean is the same at the times `s` and `T`. -/
theorem mean_lost (hsT : s ≤ T) (p : Seed) {z : ℂ} (hz : z ∉ e.exterior s) :
    e.mean p s z = e.mean p T z := by
  have hzT : z ∉ e.exterior T := fun h => hz (N22_1Fin.exterior_anti e hsT h)
  unfold PlaneRay.mean
  rw [ite_eq_right hz, ite_eq_right hzT]

/-- **The banks at the time `T` give the banks at each earlier time.** -/
theorem hasBanks_earlier {p : Seed} (hg : e.geometricTo T) (hsT : s ≤ T)
    (hb : e.hasBanks p T) : e.hasBanks p s := by
  have hr : reciprocalDisk (e.trace s) s (e.inv s) := (hg.2.2.2 s hsT).2.1.1
  have hE : IsOpen (e.exterior s) := hr.1.1.2.1.1.preimage OnePoint.continuous_coe
  have hlost := lost_subset hg hsT
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · by_cases hzs : z ∈ e.exterior s
    · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2
        (N24_3.actual_exterior_mean_harmonic hr p z hzs)
      filter_upwards [hE.mem_nhds hzs] with w hw
      unfold PlaneRay.mean
      exact ite_eq_left hw
    · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hb.1 z (hlost ⟨hz, hzs⟩).1)
      filter_upwards [(isOpen_lost hg hsT).mem_nhds ⟨hz, hzs⟩] with w hw
      exact mean_lost hsT p hw.2
  · rw [mean_lost hsT p hz.2]
    exact hb.2 z (hlost hz)

/-- **The banks at all times up to the exit.** -/
theorem exit_hasBanks (p : Seed) (_hp : p.good) (U : Window) (m : ℂ → ℝ)
    (_hU : properData U m) (V : Window) (hV : exitWindow V U) (J : Measure (ExitPair U))
    (hJ : ExitPrescription p m V J) :
    ∀ᵐ x ∂J, ∀ s ≤ x.1.exitTime V, x.1.hasBanks p s := by
  have hadm : ∀ᵐ x ∂J, N22_1Fin.Adm p V x.1 := hJ.2.1
  obtain ⟨M, hM, -⟩ := hJ.2.2 (fun e => e.exitTime V) (N26_1Fin.exitStop_exit hV hJ)
  filter_upwards [hM, hadm] with x hx hxa s hs
  exact hasBanks_earlier hxa.2.1.1 hs hx.1

end IGBlueprint.PrintedIV.ProperBanks
