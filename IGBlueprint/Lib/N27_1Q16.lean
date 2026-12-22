import IGBlueprint.Lib.N27_1Q10Ac
import IGBlueprint.Lib.N27_3K1
import IGBlueprint.Lib.N27_3FinMeas
import IGBlueprint.Lib.N27_5FinLR
import IGBlueprint.Lib.N28_4FinWin
import IGBlueprint.Lib.N29_12FinTest
import IGBlueprint.Lib.N43_1FinGr
import IGBlueprint.S22
import IGBlueprint.S23

/-!
# Node 27.1, piece Q16: the conditional law of a member, read in rational windows

`kernel_codes`: for almost every field, the conditional law of a member is carried by fine rays, and the exit rays
from all rational windows have the laws `rayKer`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR Fine)
open IGBlueprint.Lib.N22_1Fin (rayCode)
open IGBlueprint.Lib.N28_4Fin (cw)
open IGBlueprint.Lib.N27_1Q4 (rayKer)

namespace IGBlueprint.Lib.N27_1Q16

/-- A property of almost every pair holds for almost every point under almost every conditional law. No
measurability of the property is needed. -/
theorem ae_kernel {Ω X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → X} {c : Ω → Y} (hh : Measurable h) (hc : Measurable c) {κ : Kernel X Y} [IsMarkovKernel κ]
    (hκ : N21_2Fin.GivenL P h c κ) {p : X × Y → Prop} (hp : ∀ᵐ x ∂P, p (h x, c x)) :
    ∀ᵐ u ∂P.map h, ∀ᵐ s ∂κ u, p (u, s) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have h1 : ∀ᵐ y ∂P.map fun x => (h x, c x), p y := N27_3Fin.ae_map_of_ae (hh.prodMk hc) hp
  rw [hκ.map_eq] at h1
  exact Measure.ae_ae_of_ae_compProd h1

set_option linter.unusedVariables false in
/-- **The conditional law of a member**: fine rays, with the laws `rayKer` of the exit rays from all rational
windows. -/
theorem kernel_codes {k : ℝ} (hk : flowing k) (hp : (Seed.flow k 0 0).good) {U : Window} (hU : N27_3K1.Dom U 0)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {z : ℂ}
    {θ : ℝ} {h : Ω → Fld U} (hh : Measurable h) (hl : P.map h = gffLaw U 0) {c : Ω → RayStd} (hc : Measurable c)
    (hs : RaySample (.proper U 0) (.flow k 0 0) P z θ h fun x => decR (c x)) {κ : Kernel (Fld U) RayStd}
    [IsMarkovKernel κ] (hκ : N21_2Fin.GivenL P h c κ) :
    ∀ᵐ u ∂P.map h, (∀ᵐ s ∂κ u, Fine (around U z) (decR s)) ∧
      ∀ a b, (0 : ℂ) ∈ points (cw a) → IsConnected (points (cw a)) → insideCompactly (cw a) (cw b) →
        (∀ w ∈ closure (points (cw b)), w + z ∈ points U) →
        (κ u).map (fun s => rayCode (Ray.stop (around U z) (cw a) (decR s))) =
          rayKer hp (cw a) (cw b) (moveField (cw b) z (θ * chi k) u) := by
  have hF : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have h1 : PolishSpace C(ℝ, ℝ) := LQGMetric.polishSpace_continuousMap _ _
  have h2 : PolishSpace C(ℝ, ℂ) := LQGMetric.polishSpace_continuousMap _ _
  have hS : StandardBorelSpace RayStd := inferInstance
  have hfits : (Background.proper U 0).fits (.flow k 0 0) :=
    ⟨.inl ⟨hU.1, hU.2.2.1, hU.2.2.2, rfl⟩, hU.2.1, fun h => absurd h hU.2.2.1⟩
  have hfine : ∀ᵐ x ∂P, Fine (around U z) (decR (c x)) :=
    N28_2Fin.ae_fine IGBlueprint.n22_1 IGBlueprint.n23_1 hp hk.2 hfits hs
  have hrg : ∀ᵐ x ∂P, N25_1Fin.Rg (.flow k 0 0) (around U z) (decR (c x)) := N43_1Fin.ae_rg_one hp hfits hs
  refine (ae_kernel hh hc hκ (p := fun y => Fine (around U z) (decR y.2)) hfine).and
    (ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_)
  by_cases hab : (0 : ℂ) ∈ points (cw a) ∧ IsConnected (points (cw a)) ∧ insideCompactly (cw a) (cw b) ∧
      ∀ w ∈ closure (points (cw b)), w + z ∈ points U
  swap
  · exact ae_of_all _ fun u g1 g2 g3 g4 => absurd ⟨g1, g2, g3, g4⟩ hab
  obtain ⟨h0, hac, hVO, hbU⟩ := hab
  have hO : insideCompactly (cw b) (around U z) :=
    ⟨N28_4Fin.compact_cw b, fun w hw => N25_1Fin.mem_around.2 (hbU w hw)⟩
  have hV : insideCompactly (cw a) (around U z) := ⟨hVO.1, hVO.2.trans (subset_closure.trans hO.2)⟩
  have hm : ∀ w ∈ points (cw b), w + z ∈ points U := fun w hw => hbU w (subset_closure hw)
  -- the conditional law of the code of the stopped ray
  have hOU : cw b ≤ around U z := subset_closure.trans hO.2
  have hlaw := N27_3K1.sample_law hU.2.2.1 hs
  have h3 := N27_1Q4.proper_given hp h0 hac hVO
    (N30_2Around.properData_around (θ * chi k) hU.1 hU.2.2.1 hU.2.1 hU.2.2.2 hs.1) hO hlaw
  have h4 : N21_2Fin.GivenL P (fun x => moveField (around U z) z (θ * chi k) (h x))
      (fun x => rayCode (Ray.stop (around U z) (cw a) (decR (c x))))
      ((rayKer hp (cw a) (cw b)).comap (restrictField (cw b)) (N25_2.measurable_restrictField hOU)) :=
    N21_2Fin.givenL_of_given h3 (ae_of_all _ fun _ => rfl)
  have h5 := N27_1Q10.given_inv hh.aemeasurable (N28_2Fin.measurable_moveField N28_2Fin.around_maps)
    (N28_2Fin.measurable_moveField N28_2Fin.maps_around)
    (fun g => N27_1Q4.move_inv N28_2Fin.around_maps N28_2Fin.maps_around g) h4
  -- the same law as an image of `κ`
  obtain ⟨F, hFm, hFe⟩ := N25_1Fin.aemeasurable_stop hrg h0 hV
  have hR : Measurable fun s : RayStd => rayCode (F (decR s)) :=
    N22_1Fin.measurable_rayCode.comp (hFm.comp N28_2Fin.measurable_decR)
  have h6 : N21_2Fin.GivenL P h (fun x => rayCode (F (decR (c x)))) (κ.map fun s => rayCode (F (decR s))) :=
    hκ.output (T := fun y => rayCode (F (decR y.2))) (hR.comp measurable_snd)
      (ae_of_all _ fun x => (Kernel.map_apply κ hR (h x)).symm)
  have h7 := h5.congr Filter.EventuallyEq.rfl
    (hFe.mono fun x hx => congrArg rayCode hx : _ =ᵐ[P] fun x => rayCode (F (decR (c x))))
  have : IsMarkovKernel (κ.map fun s => rayCode (F (decR s))) := Kernel.IsMarkovKernel.map _ hR
  have h8 := ae_kernel hh hc hκ
    (p := fun y => Ray.stop (around U z) (cw a) (decR y.2) = F (decR y.2)) hFe
  filter_upwards [N27_5FinLR.givenL_unique h6 h7, h8] with u hu hu' _ _ _ _
  rw [Measure.map_congr (hu'.mono fun s hs => congrArg rayCode hs :
    (fun s => rayCode (Ray.stop (around U z) (cw a) (decR s))) =ᵐ[κ u] fun s => rayCode (F (decR s))),
    ← Kernel.map_apply κ hR, hu]
  exact congrArg (rayKer hp (cw a) (cw b)) (N29_12Fin.restrict_moveField hOU N28_2Fin.around_maps u)

end IGBlueprint.Lib.N27_1Q16
