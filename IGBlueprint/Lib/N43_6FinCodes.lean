import IGBlueprint.Lib.N43_6FinDefs
import IGBlueprint.Lib.N27_1Q16
import IGBlueprint.Lib.N43_2FinAsm

/-!
# Node 43.6: the exit laws of the half-plane ray, given its field

`codesStep`: this is `N27_1Q16.kernel_codes` for the ray `halfRay`, which is a function of the field, so that its conditional
law is a point mass, and for the mean of the boundary data in place of zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR Fine)
open IGBlueprint.Lib.N22_1Fin (rayCode Good)
open IGBlueprint.Lib.N28_4Fin (cw)
open IGBlueprint.Lib.N27_1Q4 (rayKer)

/-- **The exit laws of the ray of the field.** -/
theorem codesStep : CodesStep := by
  intro k θ b z hp hk hb hz
  obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
  have hbm := N25_6Fin.mean_spec hb
  have hPl : IsProbabilityMeasure b.law := N43_2Fin.isProb_law hk hb
  have hst : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  have h1 : PolishSpace C(ℝ, ℝ) := LQGMetric.polishSpace_continuousMap _ _
  have h2 : PolishSpace C(ℝ, ℂ) := LQGMetric.polishSpace_continuousMap _ _
  have hfits := N43_1Fin.half_fits hb (k := k)
  obtain ⟨hFm, hs⟩ := N43_2Fin.version (θ := θ) hk hb hz
  set F : HField → Ray := halfRay k θ b z with hF
  have hfine : ∀ᵐ u ∂b.law, Fine (around hWin z) (F u) := N43_2Fin.ae_fine_half (θ := θ) hk hb hz
  have hrg : ∀ᵐ u ∂b.law, N25_1Fin.Rg (.flow k 0 0) (around hWin z) (F u) := N43_1Fin.ae_rg_one hp hfits hs
  have hcode : ∀ᵐ u ∂b.law, ∀ a c, (0 : ℂ) ∈ points (cw a) → IsConnected (points (cw a)) →
      insideCompactly (cw a) (cw c) → (∀ w ∈ closure (points (cw c)), w + z ∈ points hWin) →
        Measure.dirac (rayCode (Ray.stop (around hWin z) (cw a) (F u))) =
          rayKer hp (cw a) (cw c) (moveField (cw c) z (θ * chi k) u) := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun c => ?_
    by_cases hab : (0 : ℂ) ∈ points (cw a) ∧ IsConnected (points (cw a)) ∧ insideCompactly (cw a) (cw c) ∧
        ∀ w ∈ closure (points (cw c)), w + z ∈ points hWin
    swap
    · exact ae_of_all _ fun u g1 g2 g3 g4 => absurd ⟨g1, g2, g3, g4⟩ hab
    obtain ⟨h0, hac, hVO, hbU⟩ := hab
    have hO : insideCompactly (cw c) (around hWin z) :=
      ⟨N28_4Fin.compact_cw c, fun w hw => N25_1Fin.mem_around.2 (hbU w hw)⟩
    have hV : insideCompactly (cw a) (around hWin z) := ⟨hVO.1, hVO.2.trans (subset_closure.trans hO.2)⟩
    have hOU : cw c ≤ around hWin z := subset_closure.trans hO.2
    have hlaw := N27_3K1.sample_law hHt hs
    have h3 := N27_1Q4.proper_given hp h0 hac hVO
      (N30_2Around.properData_around (θ * chi k) hHG hHt hHc hbm.1 hs.1) hO hlaw
    have h4 : N21_2Fin.GivenL b.law (fun x => moveField (around hWin z) z (θ * chi k) (id x))
        (fun x => rayCode (Ray.stop (around hWin z) (cw a) (F x)))
        ((rayKer hp (cw a) (cw c)).comap (restrictField (cw c)) (N25_2.measurable_restrictField hOU)) :=
      N21_2Fin.givenL_of_given h3 (ae_of_all _ fun _ => rfl)
    have h5 := N27_1Q10.given_inv measurable_id.aemeasurable (N28_2Fin.measurable_moveField N28_2Fin.around_maps)
      (N28_2Fin.measurable_moveField N28_2Fin.maps_around)
      (fun g => N27_1Q4.move_inv N28_2Fin.around_maps N28_2Fin.maps_around g) h4
    -- the same law as a point mass
    obtain ⟨T, hTm, hTe⟩ := N25_1Fin.aemeasurable_stop hrg h0 hV
    have hR : Measurable fun u : HField => rayCode (T (F u)) := N22_1Fin.measurable_rayCode.comp (hTm.comp hFm)
    have h6 : N21_2Fin.GivenL b.law id (fun u => rayCode (T (F u))) (Kernel.deterministic (fun u => rayCode (T (F u))) hR) := by
      refine N21_2Fin.givenL_of_map_eq measurable_id.aemeasurable hR.aemeasurable ?_
      rw [Measure.map_id, Measure.compProd_deterministic]; rfl
    have h7 := h5.congr Filter.EventuallyEq.rfl
      (hTe.mono fun x hx => congrArg rayCode hx : _ =ᵐ[b.law] fun x => rayCode (T (F x)))
    have h8 := N27_5FinLR.givenL_unique h6 h7
    rw [Measure.map_id] at h8
    filter_upwards [h8, hTe] with u hu hu' _ _ _ _
    rw [hu', ← Kernel.deterministic_apply hR u]
    refine hu.trans ?_
    exact congrArg (rayKer hp (cw a) (cw c)) (N29_12Fin.restrict_moveField hOU N28_2Fin.around_maps u)
  filter_upwards [hfine, hrg, hcode] with u h3 h4 h5
  exact ⟨h3, fun n => (h4.adm n).good, h5⟩

end IGBlueprint.Lib.N43_6Fin
