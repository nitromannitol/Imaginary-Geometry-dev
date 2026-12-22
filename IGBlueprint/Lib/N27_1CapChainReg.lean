import IGBlueprint.Lib.N27_1CapChainExit
import IGBlueprint.Lib.N27_1RegChain

/-! Node 27.1 (board draft, igc-c2): **the cap chain of the exit law at every radial-clock cap
stop, with the cap conditions asked at regular stop data and the reading asked a.e.**

This is `CapChainExit.ae_cap_chain` with the two changes a measurable selection forces
(`CapSelect`): the opening and cap-geometry conditions are asked only at regular stop data
(`RadCap.Reg`), where the chart read is the actual chart, and the reading of the selection rule is
asked to be a.e. measurable on the cap event (`readOn`), which is what `CapSelect.hφ_cover` gives.
The step itself is `RegChain.ae_exit_chain_step_on_reg`; the stops are `RadCap.capSeq`, whose
measurability on good rays comes from `RadCap.chainStop_capSeq`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapChainReg

/-- **The cap chain step at every radial-clock cap stop, conditions at regular data.** -/
theorem ae_cap_chain_reg (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {p : Seed}
    (hp : p.good) (hpk : p.q = k) (hrep : ExitPassive.CandidateRep p m V U)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    {N : Nest} (hN : N.valid) {A : Set (ℝ × PlaneRay)} (hA : MeasurableSet A)
    {o : ℝ × PlaneRay → Opening}
    (ho : ∀ x ∈ A, RadCap.Reg x → (o x).a = x.2.lifted p.ρ x.1 ∧ (o x).usable N ∧
      (o x).unforced ∧
      MapsTo (localCoord (x.2.inv x.1) ∘ (o x).f) (closure (points N.outer.inside)) (points V) ∧
      (o x).word.ready)
    {Dc : ℝ × PlaneRay → Fld N.middle.inside → Curve}
    (hDc : Measurable fun z : (ℝ × PlaneRay) × Fld N.middle.inside => Dc z.1 z.2)
    (hDmod : ∀ x ∈ A, ∀ᵐ c ∂paired k (o x).word,
      Dc x ((N4_6.idLaunch (o x).word).localField N k c.2) =
        (N4_6.idLaunch (o x).word).segment N c.1)
    {Gc : Curve × ℂ → Sph}
    (hGc : ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ z ∈ closure D, Gc (c, z) = e.inv s (pt z))
    {R : ℝ × PlaneRay → ℝ}
    {F : (x : ℝ × PlaneRay) → Curve → C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R x}, Sph)}
    (hgeom : ∀ x ∈ A, RadCap.Reg x → 0 < (o x).z.im ∧
      (∀ w ∈ closure (points N.inner.inside), ‖w‖ ≤ R x) ∧
      (o x).z ∉ closure (points N.inner.inside) ∧
      MapsTo (localCoord (x.2.inv x.1) ∘ (o x).f) (closure (points N.inner.inside)) (points V) ∧
      ∀ z ∈ points N.middle.inside, 0 < z.im ∧ z ≠ (o x).z)
    (hFe : ∀ x ∈ A, ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
        c.trace = pt '' e.trace s → c.run 0 = pt 0 →
          ∀ w : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R x},
            F x c w = e.inv s (pt ((o x).f (value (w : Sph)))))
    (hinv : Measurable fun z : (ℝ × PlaneRay) × ℂ => (o z.1).inv z.2)
    (hlen : Measurable (RadCap.capLen o N)) {σ0 : PlaneRay → ℝ}
    (hσ0 : RadStop.ChainStop ((exitJoint p m V U).map Prod.fst) σ0)
    (h0 : ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, σ0 a ≤ a.exitTime V) (n : ℕ)
    (c0 : Curve × Fld N.middle.inside)
    (hφ : AEMeasurable (fun z : (ℝ × PlaneRay) × ExitPair U => readOn A o N p c0 z.1 z.2)
      ((exitJoint p m V U).map fun y => (stopData (RadCap.capSeq σ0 A o N n) y, id y))) :
    ∀ᵐ y ∂exitJoint p m V U, stopData (RadCap.capSeq σ0 A o N n) y ∈ A →
      CapStepState.chainState y.1 (fun j => RadCap.capSeq σ0 A o N j y.1) (n + 1) =
        capStepDecoder (U := U) (CapRead.capChart Gc (o (stopData (RadCap.capSeq σ0 A o N n) y)))
          (CapRead.capTerm Gc (o (stopData (RadCap.capSeq σ0 A o N n) y)) N p)
          (Dc (stopData (RadCap.capSeq σ0 A o N n) y))
          (F (stopData (RadCap.capSeq σ0 A o N n) y))
          (y.2, CapStepState.chainState y.1 (fun j => RadCap.capSeq σ0 A o N j y.1) n) := by
  have hrule : RadCap.CapRule o N p.ρ V A := fun x hx hreg =>
    ⟨(hgeom x hx hreg).1, (hgeom x hx hreg).2.2.1, (ho x hx hreg).1, (hgeom x hx hreg).2.2.2.1⟩
  have hstop := RadCap.exitStop_capSeq hp hrep hrule hN.1 hV0 hb hA hinv hlen hσ0 h0 n
  have hτm := (RadCap.chainStop_capSeq hp hrep hrule hN.1 hV0 hb hA hinv hlen hσ0 h0 n).meas
  have hstep := RegChain.ae_exit_chain_step_on_reg h22 hk hIT hU hV hp hpk hrep hV0 hb
    (τs := fun a j => RadCap.capSeq σ0 A o N j a)
    (fun a j => RadCap.capSeq_mono σ0 A o N a j) n hstop hτm hN hA ho hDc hDmod c0 hφ hGc
    hgeom hFe
  have hae := RadCap.ae_capSeq hp hrep hrule hN.1 hV0 hb h0
  have hnext : ∀ᵐ y ∂exitJoint p m V U, RadStop.frz (RadCap.capSeq σ0 A o N n) y.1 ∈ A →
      RadCap.capSeq σ0 A o N (n + 1) y.1 = RadCap.capSeq σ0 A o N n y.1 +
        ((o (RadStop.frz (RadCap.capSeq σ0 A o N n) y.1)).exitClock N
          (y.1.inward (RadCap.capSeq σ0 A o N n y.1)) : ℝ) :=
    ae_of_ae_map measurable_fst.aemeasurable (hae.mono fun a ha hA => ((ha n).2.2 hA).2)
  filter_upwards [hstep, hnext] with y h1 h2 hyA
  exact h1 hyA (h2 hyA)

end CapChainReg

end IGBlueprint.Lib.N27_1
