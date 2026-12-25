import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.N28_2FinFine

/-!
# The separator of a ray sampled in a window is passive up to its exit, for every `ρ`
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin

/-- Under the exit law of a window the separator is passive up to the exit. -/
theorem ae_exit_passive {p : Seed} (hp : p.good) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) :
    ∀ᵐ y ∂exitJoint p m V U, y.1.passiveTo (y.1.exitTime V) := by
  obtain ⟨O, hO, hVO⟩ := exists_outer hU hV
  obtain ⟨T, M₀, S⟩ := exists_setup hp hU hV.1 hO.2.2 hVO
  rw [← eq_exitJoint (uniqueExit p hp U m hU V hV) S.prescription]
  refine S.ae_law (R := fun y => y.1.passiveTo (y.1.exitTime V)) ?_
  filter_upwards [S.ae_of_plane S.hleave, S.ae_of_plane S.hcan] with x h1 h2
  show (ray V T M₀ x).passiveTo ((ray V T M₀ x).exitTime V)
  have hsp : SamePast x.1.1 (x.1.1.exitRay V) (x.1.1.exitTime V) := SamePast.absolute _ _
  have hT := exitTime_congr hsp h1.1 le_rfl
  have h3 : (x.1.1.exitRay V).passiveTo ((x.1.1.exitRay V).exitTime V) := by
    rw [hT]
    exact hsp.passiveTo (h2.2 _).2
  exact IGBlueprint.Lib.N26_1Fin.passiveTo_addIndex _ (lvl T M₀ x) h3

/-- The same for every stage of a ray sampled in a proper window. -/
theorem ae_sample_passive {Ω : Type} [MeasurableSpace Ω] {b : Background} {p : Seed} (hp : p.good)
    (hb : b.fits p) (hbU : b.U ≠ ⊤) {P : Measure Ω} {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U}
    {γ : Ω → Ray} (hs : RaySample b p P z θ h γ) :
    ∀ᵐ x ∂P, ∀ n, (γ x n).passiveTo (Ray.endTime (around b.U z) (γ x) n) := by
  obtain ⟨hz, -, hs⟩ := hs
  rcases bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hs' : HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * p.σ) (h x)))
        (maximal p (around U z) fun w => m (w + z) + θ * p.σ) := by
      have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
      exact hs'
    have hV := IGBlueprint.Lib.N30_2Around.properData_around (θ * p.σ) h1 hU h3 h2 hz
    have hE := exitLaws_of IGBlueprint.Lib.N22_1Fin.n22_1_of hp hV
    have h4 : ∀ᵐ y ∂maximal p (around U z) (fun w => m (w + z) + θ * p.σ), ∀ n,
        (y.1 n).passiveTo (Ray.endTime (around U z) y.1 n) := ae_all_iff.2 fun n => by
      have h5 := ae_exit_passive hp hV (hE.ex.1 n).1
      rw [← (hE.max.2.2 n).2] at h5
      exact ae_of_ae_map (hE.max.2.2 n).1 h5
    rw [← hs'.2] at h4
    exact ae_of_ae_map hs'.1 h4
  · exact absurd rfl hbU

end IGBlueprint.PrintedP5
