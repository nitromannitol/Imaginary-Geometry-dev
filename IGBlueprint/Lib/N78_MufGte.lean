import IGBlueprint.Lib.N78_MufGat
import IGBlueprint.Lib.N78_MufTxt
import IGBlueprint.Lib.N74_0FinDefs
import IGBlueprint.Lib.N78_SexDbl
import IGBlueprint.Lib.N77_1FinPairMea

/-!
# Node 78.1, `LawStep`: the gates are visited once by the moving path

`gates_double`: almost surely, each path visits the entrance of each of its lenses exactly two times. `gate_once`: so the other path, given this one, visits
these points exactly once (`N78_SexDbl.visited_once`). `heldWord`: the parameters for which `pairComponents` holds for the held path `j`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin IGBlueprint.E3
open IGBlueprint.Lib.N78_SexFin (Double)

attribute [-instance] IGBlueprint.curveTopology

theorem resampling_exch {p : PairParameters} {P : Measure DirectedPair} (hP : OrderedResampling p P) : OrderedResampling p.swap (P.map Prod.swap) := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 h1, ?_,
    N74_0Fin.cond_swap measurable_fst measurable_snd h4, ?_⟩
  · refine (MeasurableEquiv.prodComm (α := Curve) (β := Curve)).measurableEmbedding.ae_map_iff.2 ?_
    exact h2.mono fun x hx => ⟨hx.2, hx.1⟩
  · rw [N74_0Fin.swap_swap]
    exact N74_0Fin.cond_swap measurable_snd measurable_fst h3

theorem gates_first {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) :
    ∀ᵐ x ∂P, ∀ m ∈ lensIdx x.1, Double x.1 (lensGate x.1 m) := by
  have hP' : OrderedResampling' p P := hP
  have hProb := hP'.1
  have hrev : OrderedResampling p.swap (P.map directedReverse) := resampling_rev hp hP'
  have hL' : ∀ᵐ x ∂P, Lined (invertedReverse x.1) := by
    have h1 := ae_of_ae_map measurable_fst.aemeasurable (N78_TipSingle.ae_lined (P := P.map directedReverse) hrev)
    exact ae_of_ae_map meas_dir.aemeasurable h1
  have h1 := ae_all_iff.2 fun s : ℚ => N78_SexOpg.pick_not_after hp hP (s : ℝ) (J := Iio (s : ℝ)) (fun x hx => hx) sSup fun μ _ => N78_SexOpn.aem_last (s : ℝ)
  have h2 : ∀ᵐ x ∂P, ∀ q t : ℚ, N78_SexOpn.firstRep q t (N77_5RayMeas.rayη (invertedReverse x.1)) ≠ 0 →
      ∀ w > (t : ℝ), N77_5RayMeas.rayη (invertedReverse x.1) w ≠ N78_SexOpn.firstRep q t (N77_5RayMeas.rayη (invertedReverse x.1)) :=
    ae_all_iff.2 fun q => ae_all_iff.2 fun t => ae_of_ae_map meas_dir.aemeasurable
      (N78_SexOpg.pick_not_after (good_swap hp) hrev (t : ℝ) (J := Ioo (q : ℝ) t) (fun x hx => hx.2) sInf fun μ _ => N78_SexOpn.aem_first q t)
  filter_upwards [hL', h1, h2, N77_1Fin.lifts_ordered p P hP] with x a1 a2 a3 a4 m hm
  exact entry_double a4 a1 a2 a3 (lensAt_spec hm).1.1

theorem gates_double {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) (j : Bool) :
    ∀ᵐ x ∂P, ∀ m ∈ lensIdx (pr x j), Double (pr x j) (lensGate (pr x j) m) := by
  cases j
  · exact gates_first hp hP
  · exact ae_of_ae_map (f := Prod.swap) (p := fun x : DirectedPair => ∀ m ∈ lensIdx x.1, Double x.1 (lensGate x.1 m)) measurable_swap.aemeasurable
      (gates_first (good_swap hp) (resampling_exch hP))

/-- **The other path visits a double point once.** -/
theorem gate_once {p : PairParameters} (hp : p.good) {A : Curve} {M : Measure Curve} [IsProbabilityMeasure M] (h : pairComponents p A M)
    (hpr : ∀ᵐ B ∂M, B ∈ properCurves) {y : Sph} (hy : Double A y) : ∀ᵐ B ∂M, ∃ τ : ℝ, B.times y = {τ} := by
  rcases hy with rfl | ⟨z, hz, rfl, t, t', htt, hA⟩
  · filter_upwards [hpr] with B hB
    obtain ⟨hs, hf, hdis⟩ := hB
    refine ⟨0, Subset.antisymm (fun t ht => ?_) (singleton_subset_iff.2 ⟨unitInterval.zero_mem, hs⟩)⟩
    by_contra hne
    rcases ht.1.2.lt_or_eq with h1 | h1
    · exact disjoint_left.1 hdis ⟨t, ⟨lt_of_le_of_ne ht.1.1 (Ne.symm hne), h1⟩, rfl⟩ (Or.inl ht.2)
    · have h2 := ht.2
      rw [h1] at h2
      exact OnePoint.coe_ne_infty _ (h2.symm.trans hf)
  · exact N78_SexDbl.visited_once hp h hz htt hA

/-- The parameters of the conditional law given the path `j`. -/
def heldPar (p : PairParameters) (j : Bool) : PairParameters := if j then p.swap else p

theorem heldPar_good {p : PairParameters} (hp : p.good) (j : Bool) : (heldPar p j).good := by
  cases j
  · exact hp
  · exact good_swap hp

theorem heldPar_q (p : PairParameters) (j : Bool) : (heldPar p j).q = p.q := by cases j <;> rfl

/-- **The law of the moving path given the held one**, as a Markov kernel, for both `j`. -/
theorem held_law {p : PairParameters} {P : Measure DirectedPair} (hP : OrderedResampling p P) (j : Bool) : ∃ K : Kernel Curve Curve, IsMarkovKernel K ∧
    P.map (fun x => (pr x j, pr x (!j))) = P.map (fun x => pr x j) ⊗ₘ K ∧ ∀ᵐ A ∂P.map (fun x => pr x j), pairComponents (heldPar p j) A (K A) := by
  have : IsProbabilityMeasure P := hP.1
  have key : ∀ {q : PairParameters} {Q : Measure DirectedPair} [IsProbabilityMeasure Q], Conditional Q Prod.fst Prod.snd (pairComponents q) →
      ∃ K : Kernel Curve Curve, IsMarkovKernel K ∧ Q = Q.map Prod.fst ⊗ₘ K ∧ ∀ᵐ A ∂Q.map Prod.fst, pairComponents q A (K A) := by
    intro q Q _ ⟨K, hG, hK⟩
    have : Nonempty Curve := ⟨default⟩
    obtain ⟨κ, h1, h2, h3⟩ := N1_1.map_pair_eq_compProd hG
    refine ⟨κ, h1, Eq.trans ?_ h3, ?_⟩
    · exact Measure.map_id.symm
    · filter_upwards [hK, h2] with A a b
      rw [b]; exact a
  cases j
  · obtain ⟨K, h1, h2, h3⟩ := key hP.2.2.1
    refine ⟨K, h1, Eq.trans ?_ h2, h3⟩
    exact Measure.map_id
  · have hE := resampling_exch hP
    have : IsProbabilityMeasure (P.map Prod.swap) := hE.1
    obtain ⟨K, h1, h2, h3⟩ := key hE.2.2.1
    have e : (P.map Prod.swap).map Prod.fst = P.map fun x => pr x true := Measure.map_map measurable_fst measurable_swap
    rw [e] at h2 h3
    exact ⟨K, h1, h2, h3⟩

end IGBlueprint.Lib.N78_Muf
