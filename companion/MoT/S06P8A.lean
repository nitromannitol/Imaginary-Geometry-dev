import MoT.S06P8AD
import MoT.S06P8AC
import MoT.S04C2E

/-!
# Piece 6.P8a: the lists of a Poisson chain (text 09-marks 280 to 310)

The independence is `S04C2E.lists` (4.C2f, first part) for the sets `level γ (ρ - n)`, "the maximum is at least
`ρ - n`", of mass `e^{-c(ρ-n)}`; the law of one mark is `map_cond` (4.B2f, 6.O2, 6.O2L); the entries are compared in `S06P8AC`.
6.O2L is `S06P1B.lateral_mode_zero`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P8A

open Anc6 Sk06

variable {γ w c : ℝ}

/-- The drift of the beads of a thin wedge is negative. -/
theorem drift_pos (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) : 0 < -wedgeDrift γ w := by
  unfold wedgeDrift
  rw [neg_pos]
  exact div_neg_of_neg_of_pos (by linarith) hγ.1

/-- **4.C2f for the level `ρ`**: the marks which reach `ρ`, in the order of the labels, are independent with the normalized law. -/
theorem law_nthIn (γ : ℝ) (hc : 0 < c) (ρ : ℝ) :
    HasLawOn (poissonSeq (S04J0.labelled (beadMeasure γ c))) (fun r => Sk04.nthIn r (level γ ρ))
      (Measure.infinitePi fun _ : ℕ => (cond (beadMeasure γ c) (level γ ρ)).map some) := by
  have : SigmaFinite (beadMeasure γ c) := SRO3.sigmaFinite_bead γ hc
  have hU : ⋃ n : ℕ, level γ (ρ - n) = univ := eq_univ_of_forall fun h => mem_iUnion.2 <| by
    obtain ⟨n, hn⟩ := exists_nat_ge (ρ - peak γ h)
    exact ⟨n, by show ρ - n ≤ peak γ h; linarith⟩
  have hs : ∑' n : ℕ, (beadMeasure γ c (level γ (ρ - n)))⁻¹ < ⊤ := by
    have e : ∀ n : ℕ, (beadMeasure γ c (level γ (ρ - n)))⁻¹ = ENNReal.ofReal (Real.exp (c * ρ) * Real.exp (-c) ^ n) := fun n => by
      rw [bead_level γ hc, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2; ring
    simp only [e]
    exact ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))).mul_left _).tsum_ofReal_lt_top
  have h := (MoT.S04C2E.lists (ν := beadMeasure γ c) (A := fun n : ℕ => level γ (ρ - n)) (fun n => measurableSet_level γ _)
    (fun m n hmn h (hh : ρ - m ≤ peak γ h) => by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      show ρ - n ≤ peak γ h
      linarith)
    (fun n => by rw [bead_level γ hc]; exact ENNReal.ofReal_pos.2 (Real.exp_pos _))
    (fun n => by rw [bead_level γ hc]; exact ENNReal.ofReal_lt_top)
    (by rw [hU, compl_univ, measure_empty]) hs).1 0
  simpa using h

theorem entry {r : RawChain HField} {i : ℕ} (hi : (r i).isSome) : r i = some (lab r i, fieldAt r i) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hi
  simp [lab, fieldAt, hq]

/-- An entry of the list of a level, read as a mark. -/
def readMark (γ ρ : ℝ) (o : Option HField) : Fld quantumStrip := o.elim 0 (atHit γ ρ)

theorem measurable_readMark (γ ρ : ℝ) : Measurable (readMark γ ρ) := S04J0.measurable_elim 0 (measurable_atHit γ ρ)

/-- Almost surely every entry `k` of the list of the level `ρ` exists, it is the `k`-th bead which reaches `ρ`, and gives the `k`-th mark. -/
theorem ae_lists (γ : ℝ) (hc : 0 < c) (ρ : ℝ) : ∀ᵐ r ∂poissonSeq (S04J0.labelled (beadMeasure γ c)), ∀ k,
    (∃ i, IsPick γ ρ r k i) ∧ chainMark γ ρ r k = readMark γ ρ (Sk04.nthIn r (level γ ρ) k) := by
  have : SigmaFinite (beadMeasure γ c) := SRO3.sigmaFinite_bead γ hc
  obtain ⟨m1, m2⟩ := law_nthIn γ hc ρ
  have hP : IsProbabilityMeasure (cond (beadMeasure γ c) (level γ ρ)) :=
    cond_isProbabilityMeasure_of_finite (by rw [bead_level γ hc]; exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
      (by rw [bead_level γ hc]; exact ENNReal.ofReal_ne_top)
  have hP' : IsProbabilityMeasure ((cond (beadMeasure γ c) (level γ ρ)).map some) := inferInstance
  have hS : MeasurableSet {o : Option HField | o.isSome} := by
    have e : {o : Option HField | o.isSome} = some '' univ := by ext o; cases o <;> simp
    rw [e]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, MeasurableSet.univ, rfl⟩)
  have h1 : ∀ᵐ x ∂Measure.infinitePi fun _ : ℕ => (cond (beadMeasure γ c) (level γ ρ)).map some, ∀ k, (x k).isSome := ae_all_iff.2 fun k =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => (cond (beadMeasure γ c) (level γ ρ)).map some) k).quasiMeasurePreserving.ae
      ((ae_map_iff measurable_some.aemeasurable hS).2 (ae_of_all _ fun _ => rfl))
  rw [← m2] at h1
  filter_upwards [ae_of_ae_map m1 h1, S04J0.ae_mark (beadMeasure γ c) (ae_reaches γ hc ρ), S04J0.ae_labels_ne (beadMeasure γ c)] with r a1 a2 a3 k
  have hr : GoodLab r := ⟨fun i hi => (a2 i _ _ (entry hi)).1.le, fun i j hi hj h => a3 i j _ _ _ (entry hi) (by rw [h]; exact entry hj)⟩
  obtain ⟨i, b1, b2, b3, b4, b5⟩ := chainMark_eq (γ := γ) (ρ := ρ) hr (fun i hi => (a2 i _ _ (entry hi)).2.1) (a1 k)
  refine ⟨⟨i, b1⟩, ?_⟩
  rw [b5, b4, (a2 i _ _ (entry b2)).2.2 b3]
  rfl

/-- **The marks of one level** are independent with the law `Q_ρ`. -/
theorem law_marks (γ : ℝ) (hc : 0 < c) (ρ : ℝ) :
    HasLawOn (poissonSeq (S04J0.labelled (beadMeasure γ c))) (fun r k => chainMark γ ρ r k) (Measure.infinitePi fun _ : ℕ => hitLaw γ c ρ) := by
  obtain ⟨m1, m2⟩ := law_nthIn γ hc ρ
  have hP : IsProbabilityMeasure (cond (beadMeasure γ c) (level γ ρ)) :=
    cond_isProbabilityMeasure_of_finite (by rw [bead_level γ hc]; exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
      (by rw [bead_level γ hc]; exact ENNReal.ofReal_ne_top)
  have hP' : IsProbabilityMeasure ((cond (beadMeasure γ c) (level γ ρ)).map some) := inferInstance
  have hm : Measurable fun (x : ℕ → Option HField) k => readMark γ ρ (x k) :=
    measurable_pi_iff.2 fun k => (measurable_readMark γ ρ).comp (measurable_pi_apply k)
  have he : (fun r k => chainMark γ ρ r k) =ᵐ[poissonSeq (S04J0.labelled (beadMeasure γ c))]
      fun r => (fun (x : ℕ → Option HField) k => readMark γ ρ (x k)) (Sk04.nthIn r (level γ ρ)) :=
    (ae_lists γ hc ρ).mono fun r hr => funext fun k => (hr k).2
  refine ⟨(hm.comp_aemeasurable m1).congr he.symm, (Measure.map_congr he).trans ?_⟩
  refine (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable m1).symm.trans ?_
  rw [m2, Measure.infinitePi_map_pi (fun _ : ℕ => (cond (beadMeasure γ c) (level γ ρ)).map some) fun _ => measurable_readMark γ ρ]
  congr 1
  funext k
  rw [Measure.map_map (measurable_readMark γ ρ) measurable_some]
  exact map_cond γ hc ρ

/-- **6.P8a, the lists of a Poisson chain.** (1) `Q_ρ` is the law of a Borel function. (2) Almost surely each level `0, -1, -2, …` has infinitely many beads which reach it, listed in
the order of the labels. (3) The marks of one level are independent with the law `Q_ρ`. -/
theorem lists : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2),
    (∀ ρ : ℝ, AEMeasurable (fun p : TwoSided × HField => toStrip γ (radField γ (Anc.firstDown 2 (-wedgeDrift γ w) ρ p.1) p.2)) (fieldSample hWin latH)) ∧
    (∀ᵐ r ∂thinRaw γ w, ∀ n k : ℕ, ∃ i, IsPick γ (-(n : ℝ)) r k i) ∧
    ∀ ρ : ℝ, HasLawOn (thinRaw γ w) (fun r k => chainMark γ ρ r k) (Measure.infinitePi fun _ : ℕ => hitLaw γ (-wedgeDrift γ w) ρ) := by
  intro γ w hγ hw hw'
  have hc := drift_pos hγ hw'
  exact ⟨aemeasurable_hit γ hc, ae_all_iff.2 fun n => (ae_lists γ hc (-(n : ℝ))).mono fun r hr k => (hr k).1, law_marks γ hc⟩

end MoT.S06P8A
