import IGBlueprint.Lib.N26_3_ReadIndex

/-! 26.3: the absolute record at the exit is a reading of the translated geometry. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem read_absolute {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {k θ : ℝ} {z : ℂ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hk : flowing k) (hf : b.fits (.flow k 0 0)) (hu : b.U ≠ ⊤)
    (hs : RaySample b (.flow k 0 0) P z θ h γ)
    (hd : ∀ᵐ x ∂P, divergent b.U (Ray.geometry b.U z (γ x))) (n : ℕ) :
    let V := around b.U z
    Recovers P (fun x => Ray.geometry b.U z (γ x))
      (fun x => (Ray.endTime V (γ x) n, (γ x n).absolute (Ray.endTime V (γ x) n))) := by
  intro V
  obtain ⟨hA, I, hI, hIe⟩ := read_index hk hf hu hs hd
  obtain ⟨hV, hE, hJ, -⟩ := proper_sample hk hf hu hs
  have hp : (Seed.flow k 0 0).good := N26_1.flow_seed_good hk
  have hUniq : N26_1.ExitUniquePremise (Seed.flow k 0 0) (around b.U z)
      (fun w => b.m (w + z) + θ * (Seed.flow k 0 0).σ) :=
    fun W hW => ((n22_1 _ _ _ hp hV).1 W hW).1
  have hlaw := hs.2.2
  rw [if_neg hu] at hlaw
  have hW := (hE.1 n).1
  have hJ' := N26_1.exitJoint_spec_of_premise hUniq hW
  have hPass := N26_1.exitJoint_passive_ae hp hV hW (hE.1 (n + 1)).1 (hE.1 n).2 hUniq
  have hτ := N26_1.geometricExit_to_exitStop (N26_1.exitTime_geometricExit hJ')
  obtain ⟨-, f, hf', hfe⟩ := N26_1.recovers_noLift_of_prefix hJ' hPass hτ
  have hproj := hJ.2.2 n
  have hG : Measurable (fun y : MaxPair (around b.U z) => (y.1 n, y.2)) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd
  have hmap := AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hlaw.1
  rw [hlaw.2, hproj.2] at hmap
  have hcomp := hG.comp_aemeasurable hlaw.1
  have hfe' := hfe
  rw [hmap] at hfe'
  have hpull := ae_of_ae_map hcomp hfe'
  let R := fun Z : OpenPath => f (shiftCode (-z) Z n)
  have hR : Measurable R :=
    hf'.comp ((measurable_pi_apply n).comp (shift_code (-z)).1)
  refine ⟨hA, fun Z => ((R Z).1, (R Z).2.addIndex (I Z n)),
    (measurable_fst.comp hR).prodMk (N26_1.measurable_addIndex.comp
      ((measurable_snd.comp hR).prodMk ((measurable_pi_apply n).comp hI))), ?_⟩
  filter_upwards [hpull, hIe] with x hx hix
  have hZ : shiftCode (-z) (Ray.geometry b.U z (γ x)) = Ray.code V (γ x) :=
    (shift_code z).2 (Ray.code V (γ x))
  have hRx : R (Ray.geometry b.U z (γ x)) = (Ray.endTime V (γ x) n,
      (γ x n).noLift (Ray.endTime V (γ x) n)) := by
    show f (shiftCode (-z) (Ray.geometry b.U z (γ x)) n) = _
    rw [hZ]
    exact hx
  rw [hRx, hix]
  exact Prod.ext rfl (N26_1.noLift_addIndex_eq_absolute _ _)

end IGBlueprint.Lib.N26_3
