import IGBlueprint.Lib.N27_1CodeJoint
import IGBlueprint.Lib.N4_6Receiving

/-! Node 27.1 (board draft, igc-c2): **one bare opening graph decodes both sides.**

The ray-side cover cap chain (`CodeJoint.ae_cap_chain_joint_of`) and the chordal restarts
(`N4_6.RestartInt`) need only the specification `atOpening N k .bare Gb` of their decoder. One
graph from `N4_6.exists_atOpening` therefore serves both:

* `exists_common_bare_graph`: a measurable `Gb` with `atOpening N k .bare Gb` and
  `RestartInt N k Gb`;
* `ae_cap_chain_common`: with that `Gb`, the ray cap chain decodes through `Gb` under the exit law,
  and `Gb` is the chordal restart graph at every valid prefix stop under every coupled chordal law
  of a ready word.

This settles the *decoder* half of (G2): the graph is literally common. What remains of (G2) is the
*input* half, that the chordal restarted local field at the matching chordal stop is the ray-side
cap input `pullAdd W (capChart …) (capTerm …) h` read at the same state. That is the field identity
(G2-id). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CommonGraph

/-- **A bare opening graph that is also the chordal restart graph.** -/
theorem exists_common_bare_graph {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid) :
    ∃ Gb : Fld N.middle.inside → Curve, atOpening N k .bare Gb ∧ N4_6.RestartInt N k Gb := by
  obtain ⟨Gb, hGb⟩ := N4_6.exists_atOpening hk (launch41_of hk) N4_6.ready_bare hN
  exact ⟨Gb, hGb, N4_6.restartInt_of hk (launch41_of hk) hN (markovInt_all hk N) hGb⟩

/-- **The ray cap chain and the chordal restarts through one graph.** -/
theorem ae_cap_chain_common (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {p : Seed}
    (hp : p.good) (hpk : p.q = k) (hrep : ExitPassive.CandidateRep p m V U)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    {N : Nest} (hN : N.valid) {cv : CapSelect.Cover} (hc : cv.Valid N V U)
    (hG : ∀ i, cv.G i ⊆ CoverWords.wordSet (cv.T i) ∩ CapChainBare.farSet N (cv.T i))
    {Gc : Curve × ℂ → Sph} (hGcm : Measurable Gc) (hGc : FieldRead.PrefixChartRead Gc)
    {ι : ℝ × PlaneRay → ℕ} (hι : Measurable ι)
    (hsel : ∀ x ∈ cv.event Gc p.ρ, x ∈ cv.sel Gc p.ρ (ι x))
    {σ0 : PlaneRay → ℝ} (hσ0 : RadStop.ChainStop ((exitJoint p m V U).map Prod.fst) σ0)
    (h0 : ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, σ0 a ≤ a.exitTime V) :
    ∃ Gb : Fld N.middle.inside → Curve, N4_6.RestartInt N k Gb ∧
      ∃ Fi : (i : ℕ) → (ℝ × PlaneRay) × Curve →
        C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R}, Sph),
      (∀ i, Measurable (Fi i)) ∧
      (∀ i (θ : ℝ × PlaneRay) (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
        c.trace = pt '' e.trace s → c.run 0 = pt 0 →
        ∀ w : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R},
          Fi i (θ, c) w = e.inv s (pt ((CapOpening.opening p.ρ (cv.T i) θ).f (value (w : Sph))))) ∧
      ∀ (n : ℕ) (c0 : Curve × Fld N.middle.inside), ∀ᵐ y ∂exitJoint p m V U,
        stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
          (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y ∈ cv.event Gc p.ρ →
        CapStepState.chainState y.1 (fun j => RadCap.capSeq σ0 (cv.event Gc p.ρ)
            (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N j y.1) (n + 1) =
          capStepDecoder (U := U)
            (CapRead.capChart Gc (CapOpening.opening p.ρ (cv.T (ι (stopData (RadCap.capSeq σ0
              (cv.event Gc p.ρ) (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
            (CapRead.capTerm Gc (CapOpening.opening p.ρ (cv.T (ι (stopData (RadCap.capSeq σ0
              (cv.event Gc p.ρ) (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)) N p)
            Gb
            (fun c => Fi (ι (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y, c))
            (y.2, CapStepState.chainState y.1 (fun j => RadCap.capSeq σ0 (cv.event Gc p.ρ)
              (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N j y.1) n) := by
  obtain ⟨Gb, hGb, hR⟩ := exists_common_bare_graph hk hN
  exact ⟨Gb, hR, CodeJoint.ae_cap_chain_joint_of h22 hk hIT hU hV hp hpk hrep hV0 hb hN hc hG
    hGcm hGc hι hsel hσ0 h0 hGb⟩

/-- **A universal bare graph.** One measurable `Gb` that is an opening graph, the chordal restart
graph, and a decoder of every valid launch matching the bare identity launch, whatever its embed
(Lib `N4_6Receiving.reference_graph`). The last clause is the chordal-side decoder for the
launches `B_c`
with embed `fwd_c ∘ E_c` at matching chordal stops (DESIGN 10:43Z). Their local field is the
ray-side cap input, so the decoder needs no normalisation. -/
theorem exists_universal_bare_graph {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid) :
    ∃ Gb : Fld N.middle.inside → Curve, atOpening N k .bare Gb ∧ N4_6.RestartInt N k Gb ∧
      ∀ B : Launch, B.valid N → (N4_6.idLaunch .bare).matchesOn N k B →
        ∀ᵐ z ∂paired k B.word, Gb (B.localField N k z.2) = B.segment N z.1 := by
  obtain ⟨G, hGm, hG⟩ := N4_6Receiving.reference_graph hk (launch41_of hk) hN
    (N4_6.idLaunch_valid hN N4_6.ready_bare) (N4_6.idLaunch_matches N k .bare)
  have hA : atOpening N k .bare G := by
    refine ⟨hGm, ?_⟩
    have h1 := hG (N4_6.idLaunch .bare) (N4_6.idLaunch_valid hN N4_6.ready_bare)
      (N4_6.idLaunch_matches N k .bare)
    filter_upwards [h1, N4_1.ae_paired_geom hk N4_6.ready_bare.1] with x hx hg
    rw [← N4_6.localField_id hN k .bare, hx]
    exact N4_6.segment_id hN N4_6.ready_bare hg.1 hg.2
  exact ⟨G, hA, N4_6.restartInt_of hk (launch41_of hk) hN (markovInt_all hk N) hA, hG⟩

end CommonGraph

end IGBlueprint.Lib.N27_1
