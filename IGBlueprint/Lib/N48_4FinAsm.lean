import IGBlueprint.Lib.N48_4FinDefs
import IGBlueprint.Lib.N48_4FinEnt

/-!
# Node 48.4: the assembly

`cells_from`: `ordinaryCells` from the three steps. `cells_of`: the steps are proved.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N34_5Fin (Open34_4)
open IGBlueprint.Lib.N36_2Fin (Open34_5)

variable {K : ℝ} {G : HGraph}

/-- **`ordinaryCells`** from 34.4, 34.5 and the statements about the filling. -/
theorem cells_from (s1 : CatStep) (s2 : OccStep) (s3 : EntStep) (h4 : Open34_4) (h5 : Open34_5) (hK : narrow K) (hG : Inp K G) (u : ℂ) :
    ordinaryCells K u := by
  have hk := N36_2Fin.flw hK.1
  have hp := good hk
  have hr := N21_2.seed_r_pos hp
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨X, hX, hC⟩ := s1 h4 h5 K G hK hG
  have hm := (N21_2.measurable_rep hr).aemeasurable (μ := wpField (sd (dual K)).r)
  have hpl : (wpField (sd (dual K)).r).map ModField.rep = plaw (sd (dual K)) := (N28_3.plane_background_law hp).symm
  have hXm : AEMeasurable (fun h : WPField (sd (dual K)).r => X h.rep) (wpField (sd (dual K)).r) := by
    have h1 := measurable_fst.comp_aemeasurable hX.1.1
    rw [← hpl] at h1
    exact h1.comp_aemeasurable hm
  have hF : ∀ᵐ h ∂wpField (sd (dual K)).r, Fac (X h.rep) := hC.mono fun _ h => h.2
  have hL : ∀ᵐ h ∂wpField (sd (dual K)).r, ∃ n, Low K h (X h.rep) n := hC.mono fun _ h => h.1.low
  have hS := seed_eq hK
  obtain ⟨hE, hEX⟩ := s3 K X hK hX _ hS
  have hmv : HasLawOn (wpField (sd (dual K)).r) (fun h => reduceField (sd (dual K)).r (moveField ⊤ u 0 h.rep)) (wpField (sd (dual K)).r) :=
    ⟨((measurable_nf _ u 0).comp (N21_2.measurable_rep hr)).aemeasurable, map_nf hr u 0⟩
  have hq2 : (sd (dual K)).exteriorSeed K = ⟨K, K - 6, 0⟩ := hS.trans (inv_seed hK0)
  refine ⟨s2 K _ hK hXm hF hL, ?_, ?_, ?_, hmv, ?_, ?_⟩
  · show ((sd (dual K)).exteriorSeed K).ρ = _; rw [hq2]
  · show ((sd (dual K)).exteriorSeed K).b = _; rw [hq2]
  · show ((sd (dual K)).exteriorSeed K).r = _; rw [hS]; exact (N34_5Fin.Ok.period_eq hk).1
  · have h1 := hE.1
    have h2 := hE.2
    rw [← hmv.2] at h1
    refine ⟨h1.comp_aemeasurable hmv.1, ?_⟩
    rw [← h2]
    conv_rhs => rw [← hmv.2]
    exact (AEMeasurable.map_map_of_aemeasurable h1 hmv.1).symm
  · have h1 : ∀ᵐ h ∂wpField (sd (dual K)).r,
        (∃ j, ((planeVersion ((sd (dual K)).exteriorSeed K) (exteriorCoordinate (sd (dual K)) K h)).logInward j).packedPath =
          lowStrip K (sd (dual K)) h.rep) ∧
        (planeVersion ((sd (dual K)).exteriorSeed K) (exteriorCoordinate (sd (dual K)) K h)).path.map (translate u ∘ invert) =
          (lowStrip K (sd (dual K)) h.rep).map (translate u ∘ expPacked) := by
      filter_upwards [hEX, hF, hL] with h a1 F ⟨n, a2⟩
      have a3 : planeVersion ((sd (dual K)).exteriorSeed K) (exteriorCoordinate (sd (dual K)) K h) = X h.rep := a1
      rw [a3, a2.eq0]
      exact ⟨⟨n, packed_strip _ _⟩, (strip_phys F.cont F.lo F.hi F.exp n (N5_2.continuous_translate u)).symm⟩
    rw [← hmv.2] at h1
    exact ae_of_ae_map hmv.1 h1

theorem catStep : CatStep := fun h4 h5 _ _ hK hG => by
  obtain ⟨X, h1, h2, h3⟩ := cat_ae h4 h5 hK hG
  exact ⟨X, ⟨h1, h2⟩, h3⟩

theorem occStep : OccStep := fun _ _ hK hX hF hL => occ_low hK hX hF hL

theorem entStep : EntStep := fun _ _ hK hX _ hq => ent_law hK hX.1 hX.2 hq

/-- **`ordinaryCells`** from 34.4, 34.5 and what is used of 48.1 and 48.3. -/
theorem cells_of (h4 : Open34_4) (h5 : Open34_5) (hK : narrow K) (hG : Inp K G) (u : ℂ) : ordinaryCells K u :=
  cells_from catStep occStep entStep h4 h5 hK hG u

end IGBlueprint.Lib.N48_4Fin
