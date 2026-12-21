import IGBlueprint.Lib.N42_1Spec
import IGBlueprint.Lib.N42_1Result
import IGBlueprint.Lib.N42_1CutLawCongr

/-! A single deterministic bound on the length of the outward program
follows from the two-step progress condition along its actual stages.
The same deterministic stage then supplies the full result cut law. -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1UniformTermination

open N42_1Result

/-- Progress along the actual sequence suffices for the termination
bound, including a step that holds an instruction through a threshold. -/
theorem uniform_end {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField}
    (hp : ∀ n, let c := Outward.atStage k b u h n
      let d := Outward.atStage k b u h (n+1)
      let e := Outward.atStage k b u h (n+2)
      ¬c.ended u → d.ended u ∨ rank b u d<rank b u c ∨ e.ended u ∨ rank b u e<rank b u c) :
    (Outward.atStage k b u h (2*(u.length+b.changes.card+1))).ended u := by
  let c := Outward.atStage k b u h
  let r (n : ℕ) := rank b u (c n)
  have hex (R : ℕ) : ∀ n, r n=R → ∃ m, m≤2*(R+1) ∧ (c (n+m)).ended u := by
    induction R using Nat.strong_induction_on with
    | h R ih =>
      intro n hn
      by_cases hdone : (c n).ended u
      · exact ⟨0,Nat.zero_le _,by simpa using hdone⟩
      rcases hp n hdone with hd|hd|he|he
      · exact ⟨1,by omega,hd⟩
      · have hlt : r (n+1)<R := by change rank b u (c (n+1))<R;simpa only [←hn] using hd
        obtain ⟨m,hm,hEnd⟩ := ih (r (n+1)) hlt (n+1) rfl
        refine ⟨1+m,by omega,?_⟩
        simpa only [Nat.add_assoc] using hEnd
      · exact ⟨2,by omega,he⟩
      · have hlt : r (n+2)<R := by change rank b u (c (n+2))<R;simpa only [←hn] using he
        obtain ⟨m,hm,hEnd⟩ := ih (r (n+2)) hlt (n+2) rfl
        refine ⟨2+m,by omega,?_⟩
        simpa only [Nat.add_assoc] using hEnd
  obtain ⟨m,hm,hEnd⟩ := hex (r 0) 0 rfl
  have hEnd' : (c m).ended u := by simpa only [zero_add] using hEnd
  let N := 2*(u.length+b.changes.card+1)
  have hmN : m≤N := by
    have hr : r 0≤u.length+b.changes.card := rank_bound b u (c 0)
    dsimp [N]
    omega
  have hf : Outward.step k u (c m)=c m := step_of_ended hEnd'
  have he : c N=c m := by
    conv_lhs => rw [←Nat.sub_add_cancel hmN]
    unfold c Outward.atStage
    rw [Function.iterate_add_apply]
    exact Function.iterate_fixed hf (N-m)
  change (c N).ended u
  rw [he]
  exact hEnd'

/-- The frozen result equals that one uniformly bounded stage almost
surely, so the cut law for all finite stages includes the final law. -/
theorem result_cutLaw {k : ℝ} {b : Steps} {u : BoundaryPlan}
    (hEnd : ∀ᵐ h ∂b.law, (Outward.atStage k b u h (2*(u.length+b.changes.card+1))).ended u)
    (hStage : ∀ n,N42_1Spec.cutLaw k b (fun h => Outward.atStage k b u h n)) :
    N42_1Spec.cutLaw k b (Outward.result k b u) := by
  let N := 2*(u.length+b.changes.card+1)
  have he : (fun h => Outward.atStage k b u h N)=ᵐ[b.law] Outward.result k b u :=
    hEnd.mono fun h hh=>(result_eq_atStage hh).symm
  exact N42_1CutLawCongr.cutLaw_congr k b he (hStage N)

end IGBlueprint.Lib.N42_1UniformTermination

#print axioms IGBlueprint.Lib.N42_1UniformTermination.uniform_end
#print axioms IGBlueprint.Lib.N42_1UniformTermination.result_cutLaw
