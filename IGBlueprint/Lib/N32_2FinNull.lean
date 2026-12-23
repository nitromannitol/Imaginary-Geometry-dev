import IGBlueprint.Lib.N32_2FinAsm
import IGBlueprint.Lib.N31_7FinDim
import InteractingSLE.WangWu.BridgeTrace

/-!
# Node 32.2: the rays have area zero, and the order is measurable

`nullStep`: the step `NullStep`, from the dimension of a ray (28.4). `orderStep`: the step `OrderStep`, from 32.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_2Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N29_11Fin (sd_r)

/-- **Step `NullStep`.** -/
theorem nullStep : NullStep := by
  intro k hk F hF θ u
  filter_upwards [N31_7Fin.dimStep hk hF θ u] with h hh
  refine InteractingSLE.volume_eq_zero_of_dimH_lt_two (hh.trans_le ?_)
  rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **Step `OrderStep`.** -/
theorem orderStep : OrderStep := by
  classical
  intro k hk F hF u hu v hv
  obtain ⟨q, hqi, hq⟩ := N31_7Fin.exists_enum_inj
  obtain ⟨i, rfl⟩ : u ∈ range q := by rw [hq]; exact hu
  obtain ⟨j, rfl⟩ : v ∈ range q := by rw [hq]; exact hv
  choose L _ hL hL' using fun i => exists_ray_sample hk hF (π / 2) (q i)
  choose R _ hR _ using fun i => exists_ray_sample hk hF (-π / 2) (q i)
  have fam : ∀ (θ : ℝ) (A : ℕ → PlaneField → Ray), (∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (q i) θ id (A i)) →
      planeSamples k θ (plaw (sd k)) q id fun h i => A i h := fun θ A hA => by
    have : SameField (.plane (sd k).r) k (plaw (sd k)) q (fun _ => θ) id fun h i => A i h :=
      ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, hA⟩
    rw [sd_r hk] at this
    exact this
  have hz : distinctDense q := ⟨by show Dense (range q); rw [hq]; exact dense_dy, hqi⟩
  obtain ⟨-, ⟨h1, f, hf, h2⟩, -⟩ := N32_1Fin.n32_1 k (plaw (sd k)) q id (fun h i => L i h) (fun h i => R i h)
    ⟨hz, fam _ L hL, fam _ R hR⟩
  have h3 : AEMeasurable (fun h => orderCode (leftOrder k q fun i => L i h) i j) (plaw (sd k)) := by
    have h4 : Measurable fun c : ℕ → ℕ → Bool => c i j := (measurable_pi_apply j).comp (measurable_pi_apply i)
    refine ((h4.comp hf).comp_aemeasurable h1).congr ?_
    filter_upwards [h2] with h hh
    exact congrFun (congrFun hh i) j
  refine (h3.nullMeasurable (measurableSet_singleton true)).congr ?_
  filter_upwards [worldStep hk hF (range q) (countable_range q), ae_all_iff.2 hL'] with h W hJ
  choose J hJ using hJ
  refine propext ?_
  show orderCode (leftOrder k q fun i => L i h) i j = true ↔ Lt (rays F (π / 2) h) (q i) (q j)
  rw [leftOrder_eq shiftStep W hqi Subset.rfl hJ]
  unfold orderCode
  rw [decide_eq_true_eq]

end IGBlueprint.Lib.N32_2Fin
