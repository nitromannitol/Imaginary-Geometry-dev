import MoT.S13XE
import MoT.Sk11Def
import MoT.S13XC

/-!
# 11.C4, part A: the first cut of one bead in the mirror `z ↦ -z̄`

`firstCut_mirror`: if `SLE_k(a-2; b-2)` cuts the wedge of weight `a + b` into independent wedges of weights `a` and `b` with equal lengths along
the chord (`Sk11.FirstCut γ a b`), then the same holds with `a` and `b` exchanged. The reflection of one bead (field, piece, lengths, marked disk)
is that of 13.X (`S13XA` to `S13XE`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11C4

open MoT.Anc MoT.S13X MoT.Sk11

variable {γ : ℝ}

/-- The mirror of a field with one curve. -/
def mB (p : HField × Curve) : HField × Curve := (Anc.flip p.1, p.2.map mirror)

theorem mB_mB (p : HField × Curve) : mB (mB p) = p := Prod.ext (flip_flip _) (mir_mir _)

theorem measurable_mB : Measurable mB := measurable_flip.prodMap measurable_mir

/-- The mirrored pair of pieces, with the sides exchanged. -/
def mPair (q : Side → Piece) : Side → Piece := fun s => mP (q s.opp)

theorem piecesOf_mir {c : Curve} {q : Side → Piece} (h : PiecesOf c q) : PiecesOf (c.map mirror) (mPair q) := fun s => by
  have h1 := piece_mir (fun t => walls_mir s.opp t fun _ => c) (h s.opp)
  rwa [opp_opp] at h1

theorem pieceField_mir {A : Side → Curve} {p : Piece} (hp : IsPiece half A p) (h : HField) :
    pieceField γ (Anc.flip h) (mP p) = Anc.flip (pieceField γ h p) := field_mir (piece_conf hp) h

/-- Equal lengths along the chord, in the mirror. -/
theorem pieceMatch_mir {h : HField} {c : Curve} {q : Side → Piece} (hq : PiecesOf c q)
    (H : PieceMatch γ (Anc.flip h) (mPair q)) : PieceMatch γ h q := by
  have eL : ∀ s, bankLen γ (pieceField γ (Anc.flip h) (mPair q .left)) s = bankLen γ (pieceField γ h (q .right)) s.opp := fun s => by
    rw [← bankLen_flip, ← pieceField_mir (hq .right)]; rfl
  have eR : ∀ s, bankLen γ (pieceField γ (Anc.flip h) (mPair q .right)) s = bankLen γ (pieceField γ h (q .left)) s.opp := fun s => by
    rw [← bankLen_flip, ← pieceField_mir (hq .left)]; rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  simp only [eL, eR] at h1 h2 h3 h4 h5
  exact ⟨fun x hx x' hx' => (eq_comm.trans (h1 x' hx' x hx)).trans eq_comm, h3, h2, h5, h4⟩

/-- The wedge with its chord in the mirror. -/
theorem cutLaw_mir (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : γ ^ 2 / 2 ≤ a + b) :
    (cutLaw γ a b).map mB = cutLaw γ b a := by
  have p1 : IsProbabilityMeasure (adjLaw (γ ^ 2) (a - 2) (b - 2)) :=
    Lib.StageLaw.isProbabilityMeasure_chordal (k_pos hγ) (Lib.N7_1.legal_adj (by linarith) (by linarith)).1
  have h : (adjLaw (γ ^ 2) (a - 2) (b - 2)).map (fun c : Curve => c.map mirror) = adjLaw (γ ^ 2) (b - 2) (a - 2) :=
    Lib.N3_2.adj_mirror (γ ^ 2) (b - 2) (a - 2) (k_pos hγ)
  unfold cutLaw
  rw [← h, add_comm b a]
  conv_rhs => rw [← thick_flip hγ hab]
  exact (Measure.map_prod_map _ _ measurable_flip measurable_mir).symm

/-- The marked disk of a thick wedge is symmetric. -/
theorem beadLaw_mir (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) : (beadLaw γ W).map (bF γ) = beadLaw γ W := by
  unfold beadLaw
  conv_rhs => rw [← thick_flip hγ hW]
  rw [Measure.map_map measurable_bF (Bead.measurable_of γ), Measure.map_map (Bead.measurable_of γ) measurable_flip]
  rfl

/-- **The first cut in the mirror**: the two weights are exchanged. -/
theorem firstCut_mirror (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : γ ^ 2 / 2 ≤ a) (hb : γ ^ 2 / 2 ≤ b) (H : FirstCut γ a b) : FirstCut γ b a := by
  have hk := k_pos hγ
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have e : (cutLaw γ b a).map mB = cutLaw γ a b := cutLaw_mir hγ hb0 ha0 (by linarith)
  have qa : IsProbabilityMeasure (beadLaw γ a) := by unfold beadLaw; infer_instance
  have qb : IsProbabilityMeasure (beadLaw γ b) := by unfold beadLaw; infer_instance
  obtain ⟨⟨Φ, ⟨hΦ, hlaw⟩, hval⟩, hrules⟩ := H
  rw [← e] at hΦ hval hrules
  have hg : Measurable (Prod.map (bF γ) (bF γ) ∘ Prod.swap) := (measurable_bF.prodMap measurable_bF).comp measurable_swap
  have hΦ' : AEMeasurable (Φ ∘ mB) (cutLaw γ b a) := hΦ.comp_measurable measurable_mB
  refine ⟨⟨(Prod.map (bF γ) (bF γ) ∘ Prod.swap) ∘ (Φ ∘ mB), ⟨hg.comp_aemeasurable hΦ', ?_⟩, ?_⟩, ?_⟩
  · rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hΦ',
      ← AEMeasurable.map_map_of_aemeasurable hΦ measurable_mB.aemeasurable, e, hlaw,
      ← Measure.map_map (measurable_bF.prodMap measurable_bF) measurable_swap, Measure.prod_swap,
      ← Measure.map_prod_map _ _ measurable_bF measurable_bF, beadLaw_mir hγ ha, beadLaw_mir hγ hb]
  · filter_upwards [ae_of_ae_map measurable_mB.aemeasurable hval] with p hp q hq
    have h1 := hp (mPair q) (piecesOf_mir hq)
    have h2 : pieceField γ (mB p).1 (mPair q .left) = Anc.flip (pieceField γ p.1 (q .right)) := pieceField_mir (hq .right) p.1
    have h3 : pieceField γ (mB p).1 (mPair q .right) = Anc.flip (pieceField γ p.1 (q .left)) := pieceField_mir (hq .left) p.1
    simp only [Function.comp, h1, h2, h3, Prod.swap, Prod.map, bF_of, S13X.flip_flip]
  · filter_upwards [ae_of_ae_map measurable_mB.aemeasurable hrules] with p hp q hq
    exact pieceMatch_mir hq (hp (mPair q) (piecesOf_mir hq))

end MoT.S11C4
