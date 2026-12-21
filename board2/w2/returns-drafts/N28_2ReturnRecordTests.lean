import IGBlueprint.Lib.N28_2GateRecord
import IGBlueprint.Lib.N28_2RecordGraph

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- At all side records of a fixed ordered gate, the very same
reference graph is valid. The countable covering event is imposed
before selecting a landing or an accumulating sequence of landings. -/
theorem ae_return_record_graphs {p : Seed} (hp : p.good) (hk : p.q<4)
    (hc : p.ρ<avoid p.q) {g : GatePair} {e : Side}
    (hg : g.ordered p.q e) (hheight : e.sign*g.height p.q=p.r) :
    ∃ G : Fld (hCap 2) → Curve, Measurable G ∧
      (∀ᵐ x ∂localReference p.q (Word.one e.opp 0 p.ρ), G x.2=x.1) ∧
      ∃ (B : ℕ → Set HField) (R : ℕ → HField → RecordCap),
        ∀ᵐ h ∂g.steps.law,
          (∀ i, h ∈ B i → (R i h).valid e (g.first p.q h) (g.second p.q h) ∧
            G ((R i h).field p.q g.β h)=(R i h).segment (g.second p.q h)) ∧
          ∀ q ∈ (g.first p.q h).gateContacts (g.second p.q h),
            ∃ i, h ∈ B i ∧ (R i h).covers (g.first p.q h) (g.second p.q h) q.1 q.2 := by
  obtain ⟨⟨_,G,hG,hGraph⟩,B,R,hR,hCov⟩ := return_gate_sideGraph hp hk hc hg hheight
  have hAll (i : ℕ) : ∀ᵐ h ∂g.steps.law, h ∈ B i →
      (R i h).valid e (g.first p.q h) (g.second p.q h) ∧
      G ((R i h).field p.q g.β h)=(R i h).segment (g.second p.q h) := by
    obtain ⟨hBi,hObs,hAC,hValid⟩ := hR i
    apply (ae_restrict_iff' hBi).1
    exact hValid.and (ae_of_ae_map hObs (hAC.ae_le hGraph))
  exact ⟨G,hG,hGraph,B,R,(ae_all_iff.2 hAll).and hCov⟩

/-- For a normalized actual opening the reference observation is
literally the one-force side-record observation. -/
theorem return_opening_reference {p : Seed} {e : Side} {o : Opening}
    (hR : o.R=1) (hw : o.word=Word.one e.opp 0 p.ρ) :
    HEq (o.reference p.q) (localReference p.q (Word.one e.opp 0 p.ρ)) := by
  rcases o with ⟨a,z,R,x⟩
  change R=1 at hR
  subst R
  unfold Opening.reference localReference
  rw [hw]
  norm_num

end IGBlueprint.Lib.N28_2
