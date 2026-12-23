import IGBlueprint.Lib.N78_MkvTxt
import IGBlueprint.Lib.N43_1FinHalf
import IGBlueprint.Lib.N43_1FinGr
import IGBlueprint.Lib.N27_6FinPla
import IGBlueprint.S28Graph
import IGBlueprint.S27Arrival

/-!
# Node 78.1, the Markov step: `RayGraphStep`

The complete ray, with its integer, is a function of the absolute field. This is `ray_known` of node 43.1 (from 27.3 and 28.3), read at the origin. It does not use
`RayIndexStep`, and it holds in every proper window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mri

open IGBlueprint
open IGBlueprint.Lib.N28_2Fin (decR encR measurable_decR measurable_encR decR_encR)

theorem fits_of {k : ℝ} {U : Window} {m : ℂ → ℝ} (hU : properData U m) : (Background.proper U m).fits (.flow k 0 0) :=
  ⟨.inl ⟨hU.1, hU.2.2.2.1, hU.2.2.2.2, rfl⟩, hU.2.1, fun h => absurd h hU.2.2.2.1⟩

/-- The rays of the maximal pair are regular. -/
theorem maximal_rg {k : ℝ} (hk : flowing k) {U : Window} {m : ℂ → ℝ} (hU : properData U m) :
    ∀ᵐ x ∂maximal (.flow k 0 0) U m, N25_1Fin.Rg (.flow k 0 0) (around U 0) x.1 :=
  N43_1Fin.ae_rg_one (PlaneTurn.flow_good hk) (fits_of hU) (N27_6Fin.sample_max hU)

/-- The maximal pair is the graph of a function of the field. -/
theorem exists_ray {k : ℝ} (hk : flowing k) {U : Window} {m : ℂ → ℝ} (hU : properData U m) :
    ∃ F : Fld U → Ray, Measurable F ∧ (gffLaw U m).map (fun f : Fld U => (F f, f)) = maximal (.flow k 0 0) U m ∧ ∀ᵐ x ∂maximal (.flow k 0 0) U m, F x.2 = x.1 := by
  obtain ⟨F, hF, hs⟩ := N43_1Fin.ray_known IGBlueprint.n27_3 IGBlueprint.n28_3 hk hU.1 hU.2.2.2.1 hU.2.1 hU.2.2.2.2 hU.2.2.1 0
  have key : ∀ (V : Window) (_ : V = U) (c : ℝ) (_ : c = 0) (m' : ℂ → ℝ) (_ : m' = m),
      HasLawOn (gffLaw U m) (fun f : Fld U => (F f, moveField V 0 c f)) (maximal (.flow k 0 0) V m') →
        (gffLaw U m).map (fun f : Fld U => (F f, f)) = maximal (.flow k 0 0) U m := by
    rintro V rfl c rfl m' rfl h
    rw [← h.2]
    congr 1
    funext f
    rw [N27_5.moveField_zero_window]
  have hlaw : (gffLaw U m).map (fun f : Fld U => (F f, f)) = maximal (.flow k 0 0) U m :=
    key _ (N25_6Fin.around_zero U) _ (zero_mul _) _ (by funext w; show m (w + 0) + 0 * _ = m w; rw [add_zero, zero_mul, add_zero])
      (Eq.mp (ite_eq_right (c := U = ⊤) hU.2.2.2.1) hs.2.2)
  have h1 : ∀ᵐ x ∂maximal (.flow k 0 0) U m, encR (F x.2) = encR x.1 := by
    rw [← hlaw]
    refine (ae_map_iff (hF.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (measurable_encR.comp (hF.comp measurable_snd)) (measurable_encR.comp measurable_fst))).2 (.of_forall fun f => rfl)
  have h2 : ∀ᵐ x ∂maximal (.flow k 0 0) U m, decR (encR (F x.2)) = x.1 := by
    filter_upwards [h1, maximal_rg hk hU] with x h2 h3
    rw [h2]
    exact decR_encR fun n => (h3.adm n).good
  have hp : Measurable fun f : Fld U => (F f, f) := hF.prodMk measurable_id
  have hF' : Measurable fun y => decR (encR (F y)) := measurable_decR.comp (measurable_encR.comp hF)
  have hp' : Measurable fun f : Fld U => (decR (encR (F f)), f) := hF'.prodMk measurable_id
  refine ⟨fun y => decR (encR (F y)), hF', ?_, h2⟩
  conv_lhs => rw [show gffLaw U m = (maximal (.flow k 0 0) U m).map Prod.snd by
    rw [← hlaw, Measure.map_map measurable_snd hp]; exact Measure.map_id.symm]
  show ((maximal (.flow k 0 0) U m).map Prod.snd).map (fun f : Fld U => (decR (encR (F f)), f)) = _
  rw [Measure.map_map hp' measurable_snd]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [h2] with x hx
  exact Prod.ext hx rfl

/-- **The whole ray is a function of its field.** -/
theorem rayGraphStep : E3.RayGraphStep := fun _ hk _ _ hU =>
  let ⟨F, hF, _, h⟩ := exists_ray hk hU
  ⟨measurable_snd.aemeasurable, F, hF, h⟩

end IGBlueprint.Lib.N78_Mri
