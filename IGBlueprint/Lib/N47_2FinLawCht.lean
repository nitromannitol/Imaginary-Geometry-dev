import IGBlueprint.Lib.N47_2FinLawSpl
import IGBlueprint.Lib.N47_2FinLawMak
import IGBlueprint.Lib.N29_8PlaneMeasRel
import IGBlueprint.Lib.N29_7FinPhase

/-!
# Node 47.2, step `MeaStep`: the chart of a code, preparations

`lim_all`: if the map of a code is holomorphic and injective and `tn` lifts its secants, the condition `ChtRel.arg` holds at all points if it
holds at the points of a dense sequence. The spaces of the codes are Polish (`Cht.cp_compact` and so on), and the projection of a closed
set along a compact space is closed (`Cht.cl_ex`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2FinLaw.Cht

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_8Plane (Hs ext0 meas_ex ext0_eq)

/-- The points `z + 1/(m+1)`. -/
theorem step_mem {z : ℂ} (hz : z ∈ H) (m : ℕ) : z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) ∈ H := (N29_8Plane.right ⟨z, hz⟩ m).2

theorem step_ne (z : ℂ) (m : ℕ) : z ≠ z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) := fun e => by
  have h1 : (((1 / ((m : ℝ) + 1) : ℝ)) : ℂ) = 0 := by linear_combination -e
  have h2 : (1 / ((m : ℝ) + 1) : ℝ) = 0 := by exact_mod_cast h1
  have h3 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  exact h3.ne' h2

theorem step_lim (z : ℂ) : Tendsto (fun m : ℕ => z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 z) := by
  have h := ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).const_add z
  simpa using h

/-- **The lift of the derivative is the limit of the lift of the secants at all points, if this is so on a dense sequence.** -/
theorem lim_all (c : Cod) (hf : DifferentiableOn ℂ c.f H) (hi : InjOn c.f H) (hp : PairLift H c.f c.tn)
    (hd : ∀ i : ℕ, Tendsto (fun m : ℕ => c.tn (denseSeq Hs i) ((denseSeq Hs i : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ))) atTop
      (𝓝 (c.ar (denseSeq Hs i)))) :
    ∀ z ∈ H, Tendsto (fun m : ℕ => c.tn z (z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ))) atTop (𝓝 (c.ar z)) := by
  obtain ⟨Θ, h1, -, h3⟩ := N29_7Fin.turn_diag hf hi hp
  have h4 : ∀ z ∈ H, Tendsto (fun m : ℕ => c.tn z (z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ))) atTop (𝓝 (Θ (z, z))) := fun z hz => by
    have h5 : Tendsto (fun m : ℕ => (z, z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ))) atTop (𝓝[H ×ˢ H] (z, z)) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds (step_lim z), Eventually.of_forall fun m => ⟨hz, step_mem hz m⟩⟩
    exact ((h1 (z, z) ⟨hz, hz⟩).tendsto.comp h5).congr fun m => (h3 _ ⟨hz, step_mem hz m⟩ (step_ne z m)).symm
  have hA : Continuous fun z : Hs => Θ ((z : ℂ), (z : ℂ)) :=
    h1.comp_continuous (by fun_prop) fun z => ⟨z.2, z.2⟩
  have hB : Continuous fun z : Hs => c.ar z := c.2.1.2.continuous.congr fun z => (ext0_eq _ z.2).symm
  have h6 : (fun z : Hs => Θ ((z : ℂ), (z : ℂ))) = fun z : Hs => c.ar z :=
    hA.ext_on (denseRange_denseSeq Hs) hB (by
      rintro _ ⟨i, rfl⟩
      exact tendsto_nhds_unique (h4 _ (denseSeq Hs i).2) (hd i))
  intro z hz
  have h7 : Θ (z, z) = c.ar z := congrFun h6 ⟨z, hz⟩
  exact h7 ▸ h4 z hz

/-! ### The spaces -/

theorem cp_compact : CompactSpace Cp := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
theorem ch_loc : LocallyCompactSpace Ch := (isClosed_closure (s := H)).isClosedEmbedding_subtypeVal.locallyCompactSpace
theorem dm_loc : LocallyCompactSpace Dm := by
  have := ch_loc
  exact (isOpen_ne_fun (continuous_fst (X := Ch) (Y := Ch)) continuous_snd).isOpenEmbedding_subtypeVal.locallyCompactSpace
theorem ic_loc : LocallyCompactSpace Ic := (isLocallyClosed_Ico (a := (0 : ℝ)) (b := 1)).locallyCompactSpace

attribute [local instance] cp_compact ch_loc dm_loc ic_loc CurveBorel.sph_secondCountable

/-- The pairs of different points of the closed half of the sphere. -/
abbrev Dp := {q : Cp × Cp // q.1 ≠ q.2}

theorem dp_loc : LocallyCompactSpace Dp :=
  (isOpen_ne_fun (continuous_fst (X := Cp) (Y := Cp)) continuous_snd).isOpenEmbedding_subtypeVal.locallyCompactSpace

/-- **The projection of a closed set along a compact space is closed.** -/
theorem cl_ex {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] {S : Set (X × Y)} (hS : IsClosed S) :
    IsClosed {x | ∃ y, (x, y) ∈ S} := by
  have e : {x | ∃ y, (x, y) ∈ S} = Prod.fst '' S := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => ⟨(x, y), hy, rfl⟩, fun ⟨⟨x', y⟩, hy, e⟩ => ⟨y, by cases e; exact hy⟩⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ hS

end IGBlueprint.Lib.N47_2FinLaw.Cht
