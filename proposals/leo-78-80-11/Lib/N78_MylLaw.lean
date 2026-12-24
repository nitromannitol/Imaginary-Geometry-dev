import IGBlueprint.Lib.N78_MylTxt
import IGBlueprint.Lib.N78_MokLnd
import IGBlueprint.Lib.N78_1FinMov
import IGBlueprint.Lib.N78_2Support

/-!
# Node 78.1: `cross_law` from `cross_exists`

`proposals/w1-decorlaw-root/DL78/Cross.lean, commit 949428d3c760, by w1`, proofs unchanged. `CrossExists` is the text of `cross_exists` with all arguments bound; `crossLaw_of_exists` is `CrossLaw` of
`N78_1FinMov` from it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

theorem first_match (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A B : Curve) (s : Bool)
    (hcross : I.crossing (if s then (A, B) else (B, A))) (D : Chamber) (hD : D ∈ I.disks A s)
    (e : (closure D.U ∩ I.oneEdge).Nonempty) : I.firstMatch D s B := by
  have hBo : I.ordered (if s then (A, B) else (B, A)) := hcross.1
  have hBr : B.finish ∈ I.receive s := by
    cases s
    · exact hcross.2.1
    · exact hcross.2.2
  obtain ⟨hBs, hBst, hBfin, hB1⟩ := partner hBo
  have f1 := chamberPart I hI hs A B s hcross D hD e
  obtain ⟨hBen, hBen1⟩ := passesPart I hI hs A B s hBo D hD e
  obtain ⟨hBrun, hBτ⟩ := IGBlueprint.Piece.entrance (s := s) hBen hBen1 hBfin
  have hlv : B.firstTime {D.leave} = 1 := by
    refine ft_eq_one fun t ht htl => not_mem_of_ft_eq_one hB1 ht ?_
    rw [mem_singleton_iff] at htl
    rw [htl]
    exact f1.1
  have hpiece : D.piece B = B.part (B.firstTime {D.enter}) 1 := by
    show B.part (B.firstTime {D.enter}) (B.firstTime {D.leave}) = _
    rw [hlv]
  have hQf : (B.part (B.firstTime {D.enter}) 1).finish = B.finish := N1_1J.part_finish _ _ _
  have hQ1 : (B.part (B.firstTime {D.enter}) 1).firstTime I.oneEdge = 1 := by
    refine ft_eq_one fun t ht => ?_
    rcases ht.1.lt_or_eq with h0 | h0
    · have hmem' : (B.part (B.firstTime {D.enter}) 1).run t ∈
          (B.part (B.firstTime {D.enter}) 1).openTrace := ⟨t, ⟨h0, ht.2⟩, rfl⟩
      rw [N4_5B.openTrace_part hBs (ft_nonneg _ _) hBτ le_rfl] at hmem'
      obtain ⟨u, hu, hu'⟩ := hmem'
      rw [← hu']
      refine not_mem_of_ft_eq_one hB1 ⟨?_, ?_⟩
      · exact add_nonneg (ft_nonneg _ _) (mul_nonneg (by linarith) hu.1.le)
      · nlinarith [hu.2, hBτ]
    · have hs0 : (B.part (B.firstTime {D.enter}) 1).run t = D.enter := by
        rw [← h0]
        exact (N1_1J.part_start _ _ _).trans hBrun
      rw [hs0]
      exact hBen1
  unfold AnnularCut.firstMatch
  simp only [hpiece]
  refine ⟨hQf ▸ hBr, ⟨hQf ▸ hBr, fun z hz => hz.1, hQ1⟩, ?_⟩
  exact lastInside I hI hs A B s hcross D hD e

theorem tests_crossing (I : AnnularCut) (A : Curve) (s : Bool) :
    Tests I A s ⊆ {B : Curve | B.finish ∈ I.receive s} := by
  intro B hB
  have h := hB.2
  cases s
  · exact h.2.1
  · exact h.2.2

theorem tests_eq (I : AnnularCut) (hI : I.marked) (hs : I.separated) (p : PairParameters) (A : Curve) (s : Bool)
    (hA : A.finish ∈ I.receive (!s)) (ν : Measure Curve) (hF : FlowPart I p A s ν) :
    Tests I A s =ᵐ[ν] {B : Curve | B.finish ∈ I.receive s} := by
  obtain ⟨-, ⟨D, hD, e, -⟩, -, hord⟩ := hF
  refine Filter.eventuallyEq_set.2 ?_
  filter_upwards [hord] with B hB
  refine ⟨fun h => tests_crossing I A s h, fun h => ?_⟩
  have hc : I.crossing (if s then (A, B) else (B, A)) := by
    cases s
    · exact ⟨hB, h, hA⟩
    · exact ⟨hB, hA, h⟩
  exact ⟨⟨D, hD, first_match I hI hs A B s hc D hD e⟩, hc⟩

/-- **The text of `cross_exists`.** -/
def CrossExists : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ),
    ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          ∃ (ρ0 : Measure (AnnularCut × Curve)) (κ : AnnularCut × Curve → Measure Curve),
            IsFiniteMeasure ρ0 ∧ (∀ w, IsProbabilityMeasure (κ w)) ∧ AEMeasurable κ ρ0 ∧
            (∀ (A : Set (AnnularCut × Curve)) (B : Set Curve), MeasurableSet A → MeasurableSet B →
              (S.R δ u D) {x | ((x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
                ∫⁻ w in A, κ w (B ∩ {B : Curve | B.finish ∈ w.1.receive (!j)}) ∂ρ0) ∧
            ∀ᵐ w ∂ρ0, CutHeld p j w ∧ FlowPart w.1 p w.2 (!j) (κ w)

variable (p : PairParameters) (P : Measure DirectedPair)

/-- `cross_law` with `Tests` replaced by the landing on the receiver (`first_match`, `tests_eq`). -/
theorem cross_land (hex : CrossExists) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ) :
    ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          ∃ (ρ0 : Measure (AnnularCut × Curve)) (κ : AnnularCut × Curve → Measure Curve),
            IsFiniteMeasure ρ0 ∧ (∀ w, IsProbabilityMeasure (κ w)) ∧
            AEMeasurable (fun w => (κ w).restrict {B : Curve | B.finish ∈ w.1.receive (!j)}) ρ0 ∧
            (∀ (A : Set (AnnularCut × Curve)) (B : Set Curve), MeasurableSet A → MeasurableSet B →
              (S.R δ u D) {x | ((x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
                ∫⁻ w in A, κ w (B ∩ {B : Curve | B.finish ∈ w.1.receive (!j)}) ∂ρ0) ∧
            ∀ᵐ w ∂ρ0, 0 < κ w {B : Curve | B.finish ∈ w.1.receive (!j)} →
              w.1.marked ∧ w.1.separated ∧ w.2.finish ∈ w.1.receive j ∧ FlowPart w.1 p w.2 (!j) (κ w) := by
  intro J hJ e S D htr j
  obtain ⟨ρ0, κ, hρ, hκ, hκm, hid, hgood⟩ := hex p P hp hP u hu δ hm hf ht J hJ e S D htr j
  refine ⟨ρ0, κ, hρ, hκ, lands_measurable j κ hκ ρ0 hκm (hgood.mono fun w h => h.1.1), hid, ?_⟩
  filter_upwards [hgood] with w hw _
  refine ⟨hw.1.1, hw.1.2.1, ?_, hw.2⟩
  obtain ⟨B, hB, hBw⟩ := hw.1.2.2.2.1
  rw [← hBw]
  cases j
  · exact hB.2.1
  · exact hB.2.2

/-- The statement of `cross_law` of PiecesMove.lean. -/
theorem cross_law_of_land (hex : CrossExists) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ) :
    ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
          ∃ (ρ0 : Measure (AnnularCut × Curve)) (κ : AnnularCut × Curve → Measure Curve),
            IsFiniteMeasure ρ0 ∧ (∀ w, IsProbabilityMeasure (κ w)) ∧
            AEMeasurable (fun w => (κ w).restrict (Tests w.1 w.2 (!j))) ρ0 ∧
            (∀ (A : Set (AnnularCut × Curve)) (B : Set Curve), MeasurableSet A → MeasurableSet B →
              (S.R δ u D) {x | ((x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
                ∫⁻ w in A, κ w (B ∩ Tests w.1 w.2 (!j)) ∂ρ0) ∧
            ∀ᵐ w ∂ρ0, 0 < κ w (Tests w.1 w.2 (!j)) → FlowPart w.1 p w.2 (!j) (κ w) := by
  intro J hJ e S D htr j
  obtain ⟨ρ0, κ, h1, h2, h3, h4, h5⟩ := cross_land p P hex hp hP u hu δ hm hf ht J hJ e S D htr j
  have key : ∀ᵐ w ∂ρ0, Tests w.1 w.2 (!j) =ᵐ[κ w] {B : Curve | B.finish ∈ w.1.receive (!j)} := by
    filter_upwards [h5] with w hw
    rcases eq_or_ne (κ w {B : Curve | B.finish ∈ w.1.receive (!j)}) 0 with h0 | h0
    · exact (ae_eq_empty.2 (measure_mono_null (tests_crossing _ _ _) h0)).trans (ae_eq_empty.2 h0).symm
    · obtain ⟨hI, hs, hA, hF⟩ := hw (pos_iff_ne_zero.2 h0)
      exact tests_eq w.1 hI hs p w.2 (!j) (by rwa [Bool.not_not]) (κ w) hF
  refine ⟨ρ0, κ, h1, h2, ?_, ?_, ?_⟩
  · refine h3.congr ?_
    filter_upwards [key] with w hw
    exact (Measure.restrict_congr_set hw).symm
  · intro A B hA hB
    rw [h4 A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [key] with w hw
    exact measure_congr (ae_eq_set_inter (ae_eq_refl _) hw.symm)
  · filter_upwards [h5] with w hw h
    exact (hw (h.trans_le (measure_mono (tests_crossing _ _ _)))).2.2.2

/-- `CrossLaw` of `N78_1FinMov`. -/
theorem crossLaw_of_exists (hex : CrossExists) : CrossLaw := fun p P hp hP u hu δ hm hf ht => cross_law_of_land p P hex hp hP u hu δ hm hf ht

end IGBlueprint.E3
