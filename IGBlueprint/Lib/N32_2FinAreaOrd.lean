import IGBlueprint.Lib.N32_2FinDefs
import IGBlueprint.Lib.N32_1Fin
import IGBlueprint.Lib.N31_7FinFork

/-!
# Node 32.2, step 7, part 3: the order of two dyadic points is an event

`lt_meas`: from the recovery clause of node 32.1, for the canonical rays from an enumeration of the dyadic points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_2Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N29_11Fin (sd_r)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

open scoped Classical in
theorem lt_meas (hk : flowing k) (hF : PlaneVersion (sd k) F) {u v : ℂ} (hu : u ∈ dyadicSeeds ⊤) (hv : v ∈ dyadicSeeds ⊤) :
    NullMeasurableSet {h | Lt (rays F (π / 2) h) u v} (plaw (sd k)) := by
  obtain ⟨q, hqi, hq⟩ := N31_7Fin.exists_enum_inj
  have hq' : range q = dyadicSeeds ⊤ := hq
  obtain ⟨i, rfl⟩ : u ∈ range q := hq' ▸ hu
  obtain ⟨j, rfl⟩ : v ∈ range q := hq' ▸ hv
  choose L _ hL hL' using fun i => exists_ray_sample hk hF (π / 2) (q i)
  choose R _ hR _ using fun i => exists_ray_sample hk hF (-π / 2) (q i)
  have fam : ∀ (θ : ℝ) (A : ℕ → PlaneField → Ray), (∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (q i) θ id (A i)) →
      planeSamples k θ (plaw (sd k)) q id fun h i => A i h := fun θ A hA => by
    have : SameField (.plane (sd k).r) k (plaw (sd k)) q (fun _ => θ) id fun h i => A i h :=
      ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, hA⟩
    rw [sd_r hk] at this
    exact this
  have hd : distinctDense q := ⟨by show Dense (range q); rw [hq']; exact dense_dy, hqi⟩
  obtain ⟨hA, f, hf, hfe⟩ := (N32_1Fin.n32_1 k (plaw (sd k)) q id (fun h i => L i h) (fun h i => R i h)
    ⟨hd, fam _ L hL, fam _ R hR⟩).2.1
  have h1 : AEMeasurable (fun h => f (geometries ⊤ q fun i => L i h) i j) (plaw (sd k)) :=
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)).comp_aemeasurable hA
  refine (h1.nullMeasurableSet_preimage (measurableSet_singleton true)).congr ?_
  filter_upwards [hfe, worldStep hk hF (dyadicSeeds ⊤) N31_2Fin.dy_countable, ae_all_iff.2 hL'] with h h2 W h3
  choose J hJ using h3
  have h4 := leftOrder_eq shiftStep W hqi hq'.subset hJ
  refine propext ?_
  show f (geometries ⊤ q fun i => L i h) i j = true ↔ Lt (rays F (π / 2) h) (q i) (q j)
  rw [h2, h4]
  exact decide_eq_true_iff

end IGBlueprint.Lib.N32_2Fin
