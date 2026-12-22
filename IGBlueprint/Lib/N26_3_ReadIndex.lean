import IGBlueprint.Lib.N26_3_MoveCapacity
import IGBlueprint.Lib.N26_3_MoveCode
import IGBlueprint.Lib.N26_3_LargeRead
import IGBlueprint.Lib.N26_1ModeRecovery

/-! 26.3: the index sequence is a reading of the translated geometry. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem read_index {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {k θ : ℝ} {z : ℂ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hk : flowing k) (hf : b.fits (.flow k 0 0)) (hu : b.U ≠ ⊤)
    (hs : RaySample b (.flow k 0 0) P z θ h γ)
    (hd : ∀ᵐ x ∂P, divergent b.U (Ray.geometry b.U z (γ x))) :
    let V := around b.U z
    Recovers P (fun x => Ray.geometry b.U z (γ x)) (fun x => Ray.indices V (γ x)) := by
  intro V
  obtain ⟨hV, hE, hJ, hgood⟩ := proper_sample hk hf hu hs
  have hp : (Seed.flow k 0 0).good := N26_1.flow_seed_good hk
  have hUniq : N26_1.ExitUniquePremise (Seed.flow k 0 0) (around b.U z)
      (fun w => b.m (w + z) + θ * (Seed.flow k 0 0).σ) :=
    fun W hW => ((n22_1 _ _ _ hp hV).1 W hW).1
  have hlaw := hs.2.2
  rw [if_neg hu] at hlaw
  have hr := N26_1.recovers_indices_of_exitUnique hk hV hUniq hE hJ
  have hdiv : ∀ᵐ x ∂P, divergent V (Ray.code V (γ x)) := by
    filter_upwards [hd, hgood] with x hx hg
    have e : (fun n => capacity b.U (Ray.geometry b.U z (γ x) n).finiteTrace) =
        fun n => capacity V (Ray.code V (γ x) n).finiteTrace := by
      funext n
      have h1 : (Ray.geometry b.U z (γ x) n).finiteTrace =
          (fun w => w + z) '' (γ x n).trace (Ray.endTime V (γ x) n) :=
        (move_trace (hg n).2 z).1
      have h2 : (Ray.code V (γ x) n).finiteTrace = (γ x n).trace (Ray.endTime V (γ x) n) :=
        N26_1.prefixTo_finiteTrace_eq (hg n).2
      rw [h1, h2]
      exact move_capacity hu z _
    unfold divergent at hx ⊢
    rwa [e] at hx
  have h := read_restricted hlaw hdiv hr
  obtain ⟨ha, g, hg, he⟩ := h
  have hs1 := (shift_code z).1
  refine ⟨hs1.comp_aemeasurable ha, fun Z => g (shiftCode (-z) Z),
    hg.comp (shift_code (-z)).1, ?_⟩
  filter_upwards [he] with x hx
  show g (shiftCode (-z) (shiftCode z (Ray.code V (γ x)))) = Ray.indices V (γ x)
  rw [(shift_code z).2]
  exact hx

end IGBlueprint.Lib.N26_3
