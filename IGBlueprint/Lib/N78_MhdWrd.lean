import IGBlueprint.Lib.N78_MhdDef
import IGBlueprint.Lib.N78_1FinMov

/-!
# Node 78.1, `held_diff`: the open statements it rests on

Each `Prop` has the words of the theorem named beside it (`MeansFlowRoot.lean`, `chambers_exist`: `PiecesGlue.lean`, commit 4cd8a48a), with its
hypotheses as a `∀`. None of them is proved from `held_diff`, `means_data` or `held_locallyIntegrable`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mhd

open IGBlueprint IGBlueprint.E3

/-- The words of `chambers_exist`. -/
def ChambersExist : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ),
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
      ∃ (C : Cells p.q (heldDomain (z.1.outer, z.1, z.2.1)) (fun B => pairDomain (z.1, pairAt j z.2.2 B))
          (κ (z.1, z.2.2))) (ch : C.ι → Chamber), Canon z.1 p z.2.2 (!j) C ch

/-- The words of `corr_cell`. -/
def CorrCell : Prop := ∀ (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) {V : Set ℂ} {W : Curve → Set ℂ} {ν : Measure Curve} (C : Cells p.q V W ν)
    (ch : C.ι → Chamber) (hC : Canon I p A second C ch),
    ∀ᵐ B ∂ν, ∀ i, ∀ᵐ x ∂volume.restrict (C.U i), cellCorr p I A second B x =
      flowMean p.q (C.w i) (cellPiece I (ch i) B) (C.g i x) - (C.w i).mean p.q (C.g i x)

/-- The words of `corr_off`. -/
def CorrOff : Prop := ∀ (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (j : Bool) (F A : Curve)
    (hA : HeldCross I j F A) (hF : F.trace ∩ I.region = inRegion I A ∩ I.region) (o : OuterObservation)
    {ν : Measure Curve} (C : Cells p.q (heldDomain (o, I, F)) (fun B => pairDomain (I, pairAt j A B)) ν)
    (ch : C.ι → Chamber) (hC : Canon I p A (!j) C ch),
    ∀ᵐ B ∂ν, ∀ᵐ x ∂(volume : Measure ℂ), x ∉ ⋃ i, C.U i → cellCorr p I A (!j) B x = 0

/-- The words of `chamberWord_cum_bound`. -/
def CumBound : Prop := ∀ (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second),
    ∃ M : ℝ, ∀ D ∈ I.disks A second, ∀ v : Word,
      ChamberWord p I A second D v → ∀ s r, |v.cum s r| ≤ M

/-- The words of `flowMean_sq`. -/
def FlowMeanSq : Prop := ∀ (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 4) (M : ℝ),
    ∃ K : ℝ≥0, ∀ w : Word, w.ready →
    (∀ s r, |w.cum s r| ≤ M) → ∀ S : Set Sph, IsClosed S → ∃ N : Curve × ℂ → ℝ, Measurable N ∧
      (∀ᵐ c ∂(paired q w).map (fun x => x.1.through S), ∀ᵐ z ∂volume.restrict QuantumZipper.H,
        N (c, z) = flowMean q w c z - w.mean q z) ∧
      ∀ z ∈ QuantumZipper.H,
        ∫⁻ c, ENNReal.ofReal (N (c, z) ^ 2) ∂(paired q w).map (fun x => x.1.through S) ≤ K

/-- The words of `pair_agree_off`. -/
def AgreeOff : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ),
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    ∀ᵐ B ∂κ (z.1, z.2.2), ∀ᵐ x ∂(volume : Measure ℂ), x ∉ pairDomain (z.1, pairAt j z.2.2 B) →
      pairValue p z.1 false (pairAt j z.2.2 B) x = pairValue p z.1 true (pairAt j z.2.2 B) x

/-- The words of `pair_agree_boundary`. -/
def AgreeBoundary : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ),
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    ∀ᵐ B ∂κ (z.1, z.2.2), ∀ w ∈ pairDomain (z.1, pairAt j z.2.2 B), ∃ φ : ℂ → ℂ,
      QuantumZipper.K3.IsConformalOnto φ QuantumZipper.H
        (connectedComponentIn (pairDomain (z.1, pairAt j z.2.2 B)) w) ∧
      (∃ C : ℝ, ∀ ζ ∈ QuantumZipper.H, |pairValue p z.1 false (pairAt j z.2.2 B) (φ ζ) -
        pairValue p z.1 true (pairAt j z.2.2 B) (φ ζ)| ≤ C) ∧
      ∃ E : Finset ℝ, ∀ x : ℝ, x ∉ E → Tendsto (fun ζ => pairValue p z.1 false (pairAt j z.2.2 B) (φ ζ) -
        pairValue p z.1 true (pairAt j z.2.2 B) (φ ζ)) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0)

/-- The words of `pair_harmonic`. -/
def PairHarmonic : Prop := ∀ (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (X : DirectedPair) (hX : I.ordered X)
    (h1 : pole ∉ X.1.trace) (h2 : pole ∉ X.2.trace),
    Harmonic (pairDomain (I, X)) (pairValue p I false X)

/-- The words of `pair_harmonic_second`. -/
def PairHarmonicSecond : Prop := ∀ (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (X : DirectedPair) (hX : I.ordered X)
    (h1 : pole ∉ X.1.trace) (h2 : pole ∉ X.2.trace),
    Harmonic (pairDomain (I, X)) (pairValue p I true X)

/-- The words of `held_aemeasurable`. -/
def HeldMeasurable : Prop := ∀ (p : PairParameters) (hp : p.good) (j : Bool) (M : Measure Held) [SFinite M]
    (h : ∀ᵐ z ∂M, z.2.1.marked ∧ HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2)),
    AEMeasurable (fun w : Held × ℂ => heldValue p w.1.2.1 (heldCross w.1.2.1 j w.1.2.2) (!j) w.2)
      (M.prod volume)

/-- The words of `pair_aemeasurable`. -/
def PairMeasurable : Prop := ∀ (p : PairParameters) (hp : p.good) (M : Measure (AnnularCut × DirectedPair)) [SFinite M]
    (h : ∀ᵐ w ∂M, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace),
    AEMeasurable (fun w : (AnnularCut × DirectedPair) × ℂ => pairValue p w.1.1 false w.1.2 w.2)
      (M.prod volume)

/-- The words of `seen_success`. -/
def SeenSuccess : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool),
    ∀ᵐ z ∂(onSuccess (S.R δ u D)).map (seenOf j), z.1.marked ∧ HeldPath z.1 z.2.2 (!j) ∧
      heldCross z.1 j z.2.1 = z.2.2

/-- The words of `held_trace`. -/
def HeldTrace : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (j : Bool),
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      (pr (S.trial δ u D ω).full j).trace ∩ (S.trial δ u D ω).data.region =
        inRegion (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) ∩ (S.trial δ u D ω).data.region

end IGBlueprint.Lib.N78_Mhd
