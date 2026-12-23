import IGBlueprint.Lib.N79_1FedCht
import IGBlueprint.Lib.N79_1FedCon
import IGBlueprint.Lib.N24_2FinClass
import IGBlueprint.Lib.N80_3FinLocMrk
import IGBlueprint.Lib.N80_3FinFolTip

/-!
# `follows_edge` of node 79.1: the good radial paths

`Rn p I r`: what is used of a path of the reference word. `ae_rn`: almost every path of the disk kernel is good.
`fibre_rn`: the conditioning lemma for the reference word, for events which are asked only of good paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- What is used of a path of the reference word. -/
structure Rn (p : PairParameters) (I : AnnularCut) (r : Radial) : Prop where
  gp : Gp p.q (0/Real.sqrt p.q) (refWord p I) r
  run : N80_3Fin.Loc.Run ((refRay I).w I.time) ((refRay I).w I.time - refForce I) r
  cont : Continuous (radialCoverTip r.W)
  inj : Function.Injective (radialCoverTip r.W)
  exp : ∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t
  leg : ∀ s, (r.atCut (refWord p I) s).legal

variable {p : PairParameters} {I : AnnularCut} {L : CircleWord → Measure DiskPair}

theorem rho_gt (hp : p.good) : -2 < p.ρ := by
  have hr0 : 0 < p.r := hp.2.1.trans hp.2.2
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have := div_pos hr0 hl
  have e : p.ρ = p.r / lam p.q - 2 := by
    unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
  rw [e]; linarith

theorem ref_word_eq (p : PairParameters) (I : AnnularCut) :
    N80_3Fin.Col.refWord p.ρ ((refRay I).w I.time) ((refRay I).w I.time - refForce I) = refWord p I := by
  unfold N80_3Fin.Col.refWord refWord
  rw [sub_sub_cancel]

theorem gap_mem (hI : I.marked) (hs : I.separated) (ht : TipRead I) : (refRay I).w I.time - refForce I ∈ Ioo 0 fullTurn := by
  have h := (ref_force_mem hI ht).2 hs
  exact ⟨by linarith [h.2], by show _ < 2 * π; linarith [h.1]⟩

theorem ref_legal (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) : (refWord p I).legal := by
  rw [← ref_word_eq]; exact N80_3Fin.Col.word_legal (gap_mem hI hs ht) (rho_gt hp)

theorem ae_path (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) :
    ∀ᵐ r ∂radial p.q (0/Real.sqrt p.q) (refWord p I), Rn p I r := by
  have hl := ref_legal hp hI hs ht
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls hl
  have hg := gap_mem hI hs ht
  have hx : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := ⟨by have := hg.2; unfold fullTurn at this; linarith, by linarith [hg.1]⟩
  have h1 := N80_3Fin.Loc.ae_run (w := (refRay I).w I.time) hp.1.1 (rho_gt hp) hg
  rw [ref_word_eq] at h1
  have h1' : ∀ᵐ r ∂radial p.q (0/Real.sqrt p.q) (refWord p I),
      N80_3Fin.Loc.Run ((refRay I).w I.time) ((refRay I).w I.time - refForce I) r := by rwa [zero_div]
  have h2 := N79_1RefTail.ae_tip_reciprocal (μ := 0/Real.sqrt p.q) (w := (refRay I).w I.time) (v := refForce I) hp.1 (rho_gt hp) hx
  filter_upwards [ae_rg (μ := 0/Real.sqrt p.q) hp.1.1 hε hcl, h1', h2] with r a1 a2 a3
  exact ⟨a1.gp, a2, a3.2.1, a3.2.2.1, a3.2.2.2.1, fun s => legal_of_cls hε (a1.good.cut s)⟩

/-- **Almost every path of the disk kernel is good.** -/
theorem ae_rn (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hL : DiskKernels p.q 0 (refC p) L) :
    ∀ᵐ y ∂L (refWord p I), Rn p I y.1 :=
  ae_of_ae_map measurable_fst.aemeasurable (by
    rw [(hL.2 _ (ref_legal hp hI hs ht).1).1.1]; exact ae_path hp hI hs ht)

end IGBlueprint.Lib.N79_1Fed
