import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1Nested
import IGBlueprint.Lib.N22_1Sequence
import IGBlueprint.Lib.N22_1SequenceUnique

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0

theorem maximal_of_consistent {p : Seed} {U : Window} {m : ℂ→ℝ} {V : ℕ→Window}
    (hV : ∀ n,exitWindow (V n) U ∧ insideCompactly (V n) (V (n+1)))
    (μ : ℕ→Measure (ExitPair U)) (hμ : ∀ n, ExitPrescription p m (V n) (μ n))
    (hc : ∀ n, HasLawOn (μ (n+1)) (exitRestrict (V n)) (μ n)) :
    ∃! J : Measure ((ℕ→PlaneRay)×Fld U), IsProbabilityMeasure J ∧
      (∀ᵐ x∂J,∀ n,(x.1 n).stoppedAt (V n) ∧ (x.1 (n+1)).exitRay (V n)=x.1 n) ∧
      ∀ n,HasLawOn J (fun x=>(x.1 n,x.2)) (μ n) := by
  haveI (n : ℕ) : IsProbabilityMeasure (μ n) := (hμ n).1.1
  have hcont := fun n=>exit_continuous (hμ n)
  let r (n : ℕ) (e : PlaneRay) := e.exitRay (V n)
  obtain ⟨J,hJ,hJm,hJc⟩ := exists_ray_field_sequence μ r hcont (fun n=>(hc n).1) (fun n=>(hc n).2)
  letI := hJ
  have hcoord (n : ℕ) : Measurable (fun x : (ℕ→PlaneRay)×Fld U=>(x.1 n,x.2)) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd
  have hProps {L : Measure ((ℕ→PlaneRay)×Fld U)} (hL : ∀ n,L.map (fun x=>(x.1 n,x.2))=μ n) :
      ∀ᵐ x∂L,∀ n,x.1 n∈planeCont ∧ (x.1 n).stoppedAt (V n) ∧ Tendsto (x.1 n).η atBot (𝓝 0) := by
    apply ae_all_iff.2
    intro n
    have hh : ∀ᵐ z∂(μ n),z.1∈planeCont ∧ z.1.stoppedAt (V n) ∧ Tendsto z.1.η atBot (𝓝 0) := by
      filter_upwards [hcont n,(hμ n).2.1] with z hz hw
      exact ⟨hz,hw.1,hw.2.1.1.1⟩
    exact ae_of_ae_map (hcoord n).aemeasurable ((hL n).symm ▸ hh)
  have hJstop : ∀ᵐ x∂J,∀ n,(x.1 n).stoppedAt (V n) ∧ (x.1 (n+1)).exitRay (V n)=x.1 n := by
    filter_upwards [hProps hJm,hJc] with x hx hy n
    exact ⟨(hx n).2.1,hy n⟩
  refine ⟨J,⟨hJ,hJstop,fun n=>⟨(hcoord n).aemeasurable,hJm n⟩⟩,?_⟩
  intro K hK
  letI := hK.1
  have hmono : Monotone (fun n=>points (V n)) := monotone_nat_of_le_succ fun n=>subset_closure.trans (hV n).2.2
  have hAll {L : Measure ((ℕ→PlaneRay)×Fld U)} (hL : ∀ n,L.map (fun x=>(x.1 n,x.2))=μ n)
      (hLc : ∀ᵐ x∂L,∀ n,(x.1 n).stoppedAt (V n) ∧ (x.1 (n+1)).exitRay (V n)=x.1 n) :
      ∀ᵐ x∂L,∀ n m,n ≤ m → (x.1 m).exitRay (V n)=x.1 n := by
    filter_upwards [hProps hL,hLc] with x hx hy
    intro n k hnk
    induction k with
    | zero=>obtain rfl:=Nat.eq_zero_of_le_zero hnk;exact (hy 0).1.2.2
    | succ k ih=>
      rcases eq_or_lt_of_le hnk with h|h
      · subst n;exact (hy (k+1)).1.2.2
      · have hn : n ≤ k := Nat.lt_succ_iff.mp h
        have hh := exitRay_nested (e:=x.1 (k+1)) (V:=V n) (O:=V k) (W:=V (k+1))
          (hV n).1.1 (hV k).1.1 (hmono hn) (hmono (Nat.le_succ k))
          (hy (k+1)).1 (hx (k+1)).1.1.2 (hx (k+1)).2.2
        rw [(hy k).2] at hh
        exact hh.symm.trans (ih hn)
  exact ray_field_sequence_unique μ (fun n _ e=>e.exitRay (V n)) (fun n=>(hK.2.2 n).2) hJm
    (fun n k _=>(aemeasurable_exitRay measurable_fst (hcont k) (V n)).prodMk measurable_snd.aemeasurable)
    (hAll (fun n=>(hK.2.2 n).2) hK.2.1) (hAll hJm hJstop)

end IGBlueprint.Lib.N22_1
