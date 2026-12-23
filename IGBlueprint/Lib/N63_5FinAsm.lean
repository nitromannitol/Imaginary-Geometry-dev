import IGBlueprint.Lib.N63_5FinDefs
import IGBlueprint.Lib.N63_1FinAsm
import IGBlueprint.Lib.N36_2FinWid

/-!
# Node 63.5: the assembly

`bare_prof`: the empty word has a stopped profile. `statement_of`: the node from the steps, 67.1, 63.1, 50.2 and the
inputs of 50.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Rays Cln)

variable {K : ℝ}

theorem bare_prof (hK : narrow K) : Word.bare.stoppedProfile K := by
  refine ⟨N36_2Fin.bare_legal, fun e r _ => ?_⟩
  rw [N36_2Fin.bare_cum']
  refine ⟨by norm_num, ?_⟩
  unfold avoid; linarith [hK.1]

/-- **The clauses of one host** from the two steps. -/
theorem host_of {d : Host} (h : ∀ s, Hit d s) (hb : Bef d) (s : Side) :
    let A := (stoppedArm d.K .bare d.q d.g s).map d.inC
    A.Prefix (actualArm d s) ∧ A.finish = attachment d s ∧
      A.Prefix (d.b.arm d.j s) ∧
      (matchingAccess d.K .bare d.q d.g s).vertex = exchange (common d (foot d s)) ∧
      ∀ h : ℕ, pt (d.b.label h) ∈ d.D → h ≠ d.j →
        let v := value (InverseOn d.inC half (pt (d.b.label h)))
        let g := exchangeSigned d.K d.g
        (stoppedPrecedes d.K .bare d.g v d.q ↔
          stoppedPrecedes d.K (criticalPair d.K) g (localCoord exchange d.q) (localCoord exchange v)) :=
  ⟨(h s).pre, (h s).fin, (h s).arm, (h s).vertex, fun n hn hj => iff_of_true (hb n hn hj).1 (hb n hn hj).2⟩

/-- **The node**, from the steps. -/
theorem statement_of (S : All) (I : Inp) (h50 : N63_1Fin.Open50_2) (h63 : N63_1Fin.Statement) (h66 : Used66_3) (h67 : Open67_1) : Statement := by
  intro Ω _ P K B hK hB
  refine ⟨fun u hu => (h67 K .bare u hK (bare_prof hK) hu).2.2, ?_⟩
  have h1 := S.jnt I h50 h66 h67
  have h2 := S.hit I h50 h63 h1
  have h3 := S.ord I h50 h63 h66 h67 h2
  filter_upwards [N63_1Fin.of_cln (Φ := fun d => (∀ s, Hit d s) ∧ Bef d) hK (fun z L R hR => by
    filter_upwards [h2 K z L R hK hR, h3 K z L R hK hR] with h a b i j hc
    exact ⟨a i j hc, b i j hc⟩) hB] with x h i j d hc
  exact host_of (h i j hc).1 (h i j hc).2

end IGBlueprint.Lib.N63_5Fin
