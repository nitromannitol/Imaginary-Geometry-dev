import MoTWeld.Defs
import MoT.S08S1
import MoT.S16C4
import MoT.S16C3BA
import MoT.Sk16C1
import MoT.GEN

/-!
# The beads start after time `0`, end before time `1`, and there are infinitely many

The labels of the thin wedge are dense in `(0,∞)`, and the beads of the cut cone are those of the wedge in the same order. So one field with a good
list exists for almost every curve. The components and their times depend on the curve only, so the conclusion holds for every field and every list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT.Anc
open scoped Real Classical

namespace MoT.Weld.SlitPieces

/-- The occupied entries have neither a first nor a last label, and there is one. -/
def Open (r : RawChain HField) : Prop :=
  (∃ m, (r m).isSome) ∧ ∀ m, (r m).isSome →
    (∃ m', (r m').isSome ∧ lab r m' < lab r m) ∧ ∃ m', (r m').isSome ∧ lab r m < lab r m'

theorem open_thin {γ W : ℝ} (h : Rng γ W) : ∀ᵐ r ∂rawWedge γ W, Open r := by
  have e : rawWedge γ W = thinRaw γ W := by
    unfold rawWedge; exact ite_eq_right (not_le.2 h.2.2)
  rw [e]
  filter_upwards [GEN.ae_thin h.1 h.2.1 h.2.2] with r hr
  obtain ⟨h1, -, h3, -⟩ := hr
  refine ⟨?_, fun m hm => ⟨?_, ?_⟩⟩
  · obtain ⟨i, hi, -⟩ := h3 0 1 le_rfl one_pos
    exact ⟨i, hi⟩
  · obtain ⟨i, hi, hl⟩ := h3 0 (lab r m) le_rfl (h1 m hm).1
    exact ⟨i, hi, hl.2⟩
  · obtain ⟨i, hi, hl⟩ := h3 (lab r m) (lab r m + 1) (h1 m hm).1.le (lt_add_one _)
    exact ⟨i, hi, hl.1⟩

theorem Open.same {γ : ℝ} {r r' : RawChain HField} (h : Open r) (e : S16C3B.SameBeads γ r r') : Open r' := by
  obtain ⟨e, -, h2⟩ := e
  obtain ⟨⟨i, hi⟩, h1⟩ := h
  refine ⟨⟨_, (e ⟨i, hi⟩).2⟩, fun m hm => ?_⟩
  obtain ⟨x, hx⟩ := e.surjective ⟨m, hm⟩
  have hx' : (e x : ℕ) = m := congrArg Subtype.val hx
  obtain ⟨⟨j, hj, hl⟩, k, hk, hl'⟩ := h1 x x.2
  refine ⟨⟨_, (e ⟨j, hj⟩).2, ?_⟩, _, (e ⟨k, hk⟩).2, ?_⟩
  · have := (h2 ⟨j, hj⟩ x).1 hl
    rwa [hx'] at this
  · have := (h2 x ⟨k, hk⟩).1 hl'
    rwa [hx'] at this

/-- A set of occupied entries without a last label is infinite. -/
theorem Open.infinite {r : RawChain HField} (h : Open r) : {m | (r m).isSome}.Infinite := fun hf => by
  obtain ⟨m, hm, hmax⟩ := hf.exists_maximalFor (lab r) _ h.1
  obtain ⟨m', h1, h2⟩ := (h.2 m hm).2
  exact absurd (hmax h1 h2.le) (not_le.2 h2)

/-- For almost every curve there are a field and a list with the geometry of the slit and without first or last bead. -/
theorem ae_model {γ W : ℝ} (h : Rng γ W) : ∀ᵐ c ∂wpTrace (γ ^ 2) (W - 2) 0, S13C0.OnceDense c ∧
    ∃ (h₀ : PlaneField) (d₀ : CutData), IsSlitCut γ (h₀, fun _ => c) d₀ ∧ Sk16.SlitGeometry c d₀ ∧ Open d₀.out := by
  obtain ⟨hγ, hW, hW'⟩ := h
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hs : IsProbabilityMeasure (wpTrace (γ ^ 2) (W - 2) 0) := by
    have := (N73_1Fin.wp_law (ρ := W - 2) 0 hk (by linarith)).1
    unfold wpTrace; infer_instance
  have m1 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have : SFinite (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)) := by unfold oneCurve; infer_instance
  have a1 : ∀ᵐ q ∂coneSlit γ W, ∃ r, Open r ∧ plainBeads γ r = coneCut γ q := by
    have h1 := S16C3B.ae_wedge_rep hγ hW (open_thin ⟨hγ, hW, hW'⟩)
    have h2 := Sk16.n16_C1 hγ hW
    rw [← h2.2] at h1
    exact ae_of_ae_map h2.1 h1
  have a2 : ∀ᵐ q ∂coneSlit γ W, ∃ d₀, IsSlitCut γ q d₀ ∧ Sk16.SlitGeometry (q.2 0) d₀ ∧ Open d₀.out := by
    filter_upwards [a1, (S08S1.slit_pieces hγ hW).1, S16C4.incidences hγ hW] with q ⟨r, hr, e⟩ ⟨⟨d, hd⟩, h2⟩ h3
    exact ⟨d, hd, h3 d hd, hr.same (S16C3B.sameBeads (e.trans (h2 d hd)))⟩
  have a3 : ∀ᵐ h₀ ∂coneField γ W, ∀ᵐ c ∂oneCurve (wpTrace (γ ^ 2) (W - 2) 0),
      ∃ d₀, IsSlitCut γ (h₀, c) d₀ ∧ Sk16.SlitGeometry (c 0) d₀ ∧ Open d₀.out := Measure.ae_ae_of_ae_prod a2
  obtain ⟨h₀, a4⟩ := a3.exists
  filter_upwards [S08S1.ae_onceDense hk (by nlinarith [hγ.1, hγ.2]) hW, ae_of_ae_map m1.aemeasurable a4] with c b1 ⟨d₀, b2⟩
  exact ⟨b1, h₀, d₀, b2⟩

/-- An occupied entry of a list is a piece. -/
theorem piece_of {γ : ℝ} {h : PlaneField} {c : Curve} {d : CutData} (hd : IsSlitCut γ (h, fun _ => c) d) {m : ℕ} (hm : (d.out m).isSome) :
    IsPiece planeRegion (slitWalls fun _ => c) (d.piece m) := by
  obtain ⟨⟨l, g⟩, hx⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l', h', c', h1, h2, -⟩ := hd.1 m l g hx
  obtain ⟨-, h3⟩ := S13C0.single_eq h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
  exact h2

/-- Every piece is in the list, up to the chart. -/
theorem entry_of {γ : ℝ} {h : PlaneField} {c : Curve} {d : CutData} (hd : IsSlitCut γ (h, fun _ => c) d) {p : Piece}
    (hp : IsPiece planeRegion (slitWalls fun _ => c) p) : ∃ m, (d.out m).isSome ∧ (d.piece m).U = p.U := by
  obtain ⟨m, h1, -, h2⟩ := hd.2.2.1 0 0 h (fun _ => c) rfl p hp
  exact ⟨m, h1, h2⟩

/-- **Every bead starts after time `0` and ends before time `1`**, on both banks, and there are infinitely many beads. -/
theorem curveEnds :
    ∀ γ W : ℝ, Rng γ W → ∀ᵐ c ∂wpTrace (γ ^ 2) (W - 2) 0, ∀ (h : PlaneField) (d : CutData),
    IsSlitCut γ (h, fun _ => c) d →
      (∀ m, (d.out m).isSome → ∀ s, 0 < (d.piece m).a s ∧ (d.piece m).b s < 1) ∧ {m | (d.out m).isSome}.Infinite := by
  intro γ W hR
  filter_upwards [ae_model hR] with c ⟨hc, h₀, d₀, hd₀, geo, ho⟩ h d hd
  have hK : pole ∉ planeRegion := by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h
  refine ⟨fun m hm s => ?_, ?_⟩
  · have hp := piece_of hd hm
    obtain ⟨i, hi, hU⟩ := entry_of hd₀ hp
    obtain ⟨-, -, -, -, -, ea, eb⟩ := S13C0.determined (S13C0.goodWalls_slit (c := fun _ => c) hc) hp (piece_of hd₀ hi) hU.symm hK
    obtain ⟨⟨j, hj, hl⟩, k, hk, hl'⟩ := ho.2 i hi
    have pj := ((piece_of hd₀ hj).2 s).2
    have pk := ((piece_of hd₀ hk).2 s).2
    rw [ea, eb]
    exact ⟨(pj.1.trans_lt pj.2.1).trans_le (geo.apart j i hj hi hl s), (geo.apart i k hi hk hl' s).trans_lt (pk.2.1.trans_le pk.2.2.1)⟩
  · choose f hf hfU using fun i : {i | (d₀.out i).isSome} => entry_of hd (piece_of hd₀ i.2)
    have hinj : Function.Injective f := fun i j e => by
      have hU : (d₀.piece i).U = (d₀.piece j).U := by rw [← hfU i, ← hfU j, e]
      obtain ⟨i0, i1, -⟩ := hd₀
      have hx : ∀ k : ℕ, (d₀.out k).isSome → d₀.idx k = 0 := fun k hk => by
        obtain ⟨⟨l, g⟩, hx⟩ := Option.isSome_iff_exists.1 hk
        obtain ⟨l', h', c', h1, -⟩ := i0 k l g hx
        exact (S13C0.single_eq h1).1
      exact Subtype.ext (i1 i j i.2 j.2 ((hx i i.2).trans (hx j j.2).symm) hU)
    have : Infinite {i | (d₀.out i).isSome} := ho.infinite.to_subtype
    exact (infinite_range_of_injective hinj).mono (by rintro _ ⟨i, rfl⟩; exact hf i)

end MoT.Weld.SlitPieces
