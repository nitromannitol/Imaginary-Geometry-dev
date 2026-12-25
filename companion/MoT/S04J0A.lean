import MoT.S04J0
import MoT.POIA

/-!
# Points of the explicit sample

For `r` with the law `poissonSeq μ`: almost every property of `μ` holds for all listed points; a set of infinite intensity contains a listed point; if no value
of a label has positive intensity, then the labels of different entries are different.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S04J0

variable {X : Type} [MeasurableSpace X] [Inhabited X]

omit [Inhabited X] in
theorem pointMeasure_eq_zero {r : ℕ → Option X} {A : Set X} (hA : MeasurableSet A) :
    pointMeasure r A = 0 ↔ ∀ n x, r n = some x → x ∉ A := by
  rw [pointMeasure_apply _ hA, ENNReal.tsum_eq_zero]
  refine forall_congr' fun n => ?_
  cases h : r n <;> simp

/-- What holds almost everywhere for the intensity holds for all listed points. -/
theorem ae_points (μ : Measure X) [SigmaFinite μ] {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ r ∂poissonSeq μ, ∀ n x, r n = some x → p x := by
  obtain ⟨B, hB, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 := POIA.lintegral_lintegral (isPoisson_poissonSeq μ) (f := B.indicator 1) (measurable_one.indicator hBm)
  simp only [lintegral_indicator_one hBm, hB0] at h1
  have h2 := (lintegral_eq_zero_iff ((Measure.measurable_coe hBm).comp measurable_pointMeasure)).1 h1
  filter_upwards [h2] with r hr n x hx
  by_contra hp
  exact (pointMeasure_eq_zero hBm).1 hr n x hx (hB hp)

/-- A set of infinite intensity contains a listed point. -/
theorem ae_exists_point (μ : Measure X) [SigmaFinite μ] {A : Set X} (hA : MeasurableSet A) (h : μ A = ⊤) :
    ∀ᵐ r ∂poissonSeq μ, ∃ n x, r n = some x ∧ x ∈ A := by
  have h1 := POIA.void (isPoisson_poissonSeq μ) hA
  rw [h, POIA.nexp_top] at h1
  rw [ae_iff]
  refine measure_mono_null (fun r hr => ?_) h1
  exact (pointMeasure_eq_zero hA).2 fun n x hx hxA => hr ⟨n, x, hx, hxA⟩

omit [Inhabited X] in
/-- Two independent variables have different labels, if the label of the second has no atoms. -/
theorem ae_ne_of_indep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → X} {f : X → ℝ}
    (hf : Measurable f) (hU : Measurable U) (hV : Measurable V) (hi : IndepFun U V P) (h0 : ∀ t, P.map V (f ⁻¹' {t}) = 0) :
    ∀ᵐ ω ∂P, f (U ω) ≠ f (V ω) := by
  have hS : MeasurableSet {q : X × X | f q.1 = f q.2} := measurableSet_eq_fun (hf.comp measurable_fst) (hf.comp measurable_snd)
  have : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  have h1 : P.map (fun ω => (U ω, V ω)) {q : X × X | f q.1 = f q.2} = 0 := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).1 hi, Measure.prod_apply hS]
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    have : Prod.mk x ⁻¹' {q : X × X | f q.1 = f q.2} = f ⁻¹' {f x} := by ext y; simp [eq_comm]
    rw [this, h0]
  rw [Measure.map_apply (hU.prodMk hV) hS] at h1
  rw [ae_iff]
  simpa using h1

/-- The law of the piece `i` of the sample. -/
def pieceLaw (μ : Measure X) [SFinite μ] (i : ℕ) : Measure (ℕ × (ℕ → X)) :=
  (poissonMeasure (sfiniteSeq μ i univ).toNNReal).prod (Measure.infinitePi fun _ : ℕ => prb (sfiniteSeq μ i))

instance (μ : Measure X) [SFinite μ] (i : ℕ) : IsProbabilityMeasure (pieceLaw μ i) := by unfold pieceLaw; infer_instance

theorem map_eval (μ : Measure X) [SFinite μ] (i : ℕ) : (poissonSample μ).map (fun ω => ω i) = pieceLaw μ i :=
  (measurePreserving_eval_infinitePi (pieceLaw μ) i).map_eq

/-- The law of one point of the sample. -/
theorem map_point (μ : Measure X) [SFinite μ] (i j : ℕ) :
    (pieceLaw μ i).map (fun q => q.2 j) = prb (sfiniteSeq μ i) := by
  have h : (fun q : ℕ × (ℕ → X) => q.2 j) = (fun x : ℕ → X => x j) ∘ Prod.snd := rfl
  rw [h, ← Measure.map_map (measurable_pi_apply j) measurable_snd, pieceLaw, Measure.map_snd_prod, measure_univ, one_smul]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => prb (sfiniteSeq μ i)) j).map_eq

/-- An empty piece has no points. -/
theorem ae_empty_piece (μ : Measure X) [SFinite μ] {i : ℕ} (h : sfiniteSeq μ i univ = 0) : ∀ᵐ ω ∂poissonSample μ, (ω i).1 = 0 := by
  have h1 : ∀ᵐ q ∂pieceLaw μ i, q.1 = 0 := by
    have h2 : ∀ᵐ k ∂poissonMeasure (sfiniteSeq μ i univ).toNNReal, k = 0 := by
      rw [h, ENNReal.toNNReal_zero, ae_iff]
      exact (prob_compl_eq_zero_iff (measurableSet_singleton 0)).2 (by simp [poissonMeasure_singleton])
    exact Measure.quasiMeasurePreserving_fst.ae h2
  rw [← map_eval] at h1
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h1

theorem prb_atom {μ : Measure X} [SFinite μ] {f : X → ℝ} (h0 : ∀ t, μ (f ⁻¹' {t}) = 0) {i : ℕ} (h : sfiniteSeq μ i univ ≠ 0) (t : ℝ) :
    prb (sfiniteSeq μ i) (f ⁻¹' {t}) = 0 := by
  rw [prb, ite_eq_right (by push Not; exact ⟨h, measure_ne_top _ _⟩), Measure.smul_apply,
    measure_mono_null_measure (sfiniteSeq_le μ i) (h0 t), smul_zero]
  where measure_mono_null_measure {m m' : Measure X} (h : m ≤ m') {A : Set X} (h' : m' A = 0) : m A = 0 :=
    le_antisymm ((h A).trans h'.le) zero_le

/-- **Different entries have different labels**, if no value of the label has positive intensity. -/
theorem ae_label_injective (μ : Measure X) [SigmaFinite μ] {f : X → ℝ} (hf : Measurable f) (h0 : ∀ t, μ (f ⁻¹' {t}) = 0) :
    ∀ᵐ r ∂poissonSeq μ, ∀ n m x y, r n = some x → r m = some y → f x = f y → n = m := by
  have hpt : ∀ i j : ℕ, Measurable fun ω : PoissonSample X => (ω i).2 j := fun i j =>
    (measurable_pi_apply j).comp (measurable_pi_apply i).snd
  have hlaw : ∀ i j, (poissonSample μ).map (fun ω => (ω i).2 j) = prb (sfiniteSeq μ i) := fun i j => by
    have hq : Measurable fun q : ℕ × (ℕ → X) => q.2 j := (measurable_pi_apply j).comp measurable_snd
    rw [← map_point μ i j, ← map_eval]
    exact (Measure.map_map hq (measurable_pi_apply (X := fun _ : ℕ => ℕ × (ℕ → X)) i)).symm
  have hindep : ∀ i j i' j' : ℕ, (i, j) ≠ (i', j') →
      IndepFun (fun ω : PoissonSample X => (ω i).2 j) (fun ω => (ω i').2 j') (poissonSample μ) := by
    intro i j i' j' hne
    by_cases hi : i = i'
    · subst hi
      have hj : j ≠ j' := fun h => hne (by rw [h])
      have h1 : IndepFun (fun x : ℕ → X => x j) (fun x => x j') (Measure.infinitePi fun _ : ℕ => prb (sfiniteSeq μ i)) :=
        (iIndepFun_infinitePi (P := fun _ : ℕ => prb (sfiniteSeq μ i)) (X := fun _ x => x) fun _ => measurable_id).indepFun hj
      rw [indepFun_iff_map_prod_eq_prod_map_map (hpt i j).aemeasurable (hpt i j').aemeasurable, hlaw, hlaw]
      have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply j).aemeasurable (measurable_pi_apply j').aemeasurable).1 h1
      have e : ∀ l, (Measure.infinitePi fun _ : ℕ => prb (sfiniteSeq μ i)).map (fun x => x l) = prb (sfiniteSeq μ i) := fun l =>
        (measurePreserving_eval_infinitePi (fun _ : ℕ => prb (sfiniteSeq μ i)) l).map_eq
      rw [e, e] at h2
      rw [← h2]
      have h3 : (poissonSample μ).map (fun ω => (ω i).2) = Measure.infinitePi fun _ : ℕ => prb (sfiniteSeq μ i) := by
        have : (fun ω : PoissonSample X => (ω i).2) = Prod.snd ∘ fun ω => ω i := rfl
        rw [this, ← Measure.map_map measurable_snd (measurable_pi_apply i), map_eval, pieceLaw, Measure.map_snd_prod, measure_univ, one_smul]
      rw [← h3, Measure.map_map (by fun_prop) (measurable_pi_apply i).snd]
      rfl
    · have h1 : iIndepFun (fun i (ω : PoissonSample X) => ω i) (poissonSample μ) :=
        iIndepFun_infinitePi (P := pieceLaw μ) (X := fun _ x => x) fun _ => measurable_id
      have hq : ∀ l, Measurable fun q : ℕ × (ℕ → X) => q.2 l := fun l => (measurable_pi_apply l).comp measurable_snd
      exact (h1.indepFun hi).comp (hq j) (hq j')
  have key : ∀ᵐ ω ∂poissonSample μ, ∀ n m x y, samplePoints ω n = some x → samplePoints ω m = some y → f x = f y → n = m := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    by_cases hnm : n = m
    · exact .of_forall fun _ _ _ _ _ _ => hnm
    have hne : ((Nat.unpair n).1, (Nat.unpair n).2) ≠ ((Nat.unpair m).1, (Nat.unpair m).2) := fun h =>
      hnm (Nat.pairEquiv.symm.injective h)
    by_cases hz : sfiniteSeq μ (Nat.unpair m).1 univ = 0
    · filter_upwards [ae_empty_piece μ hz] with ω hω x y _ hy
      simp [samplePoints, hω] at hy
    · filter_upwards [ae_ne_of_indep hf (hpt _ _) (hpt _ _) (hindep _ _ _ _ hne) fun t => by rw [hlaw]; exact prb_atom h0 hz t]
        with ω hω x y hx hy hxy
      simp only [samplePoints] at hx hy
      split_ifs at hx hy
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      exact absurd hxy hω
  have hS : poissonSeq μ = (poissonSample μ).map samplePoints := rfl
  have hE : ∀ n m, MeasurableSet {r : ℕ → Option X | ∀ x y, r n = some x → r m = some y → f x = f y → n = m} := by
    intro n m
    by_cases hnm : n = m
    · simp [hnm]
    have hF : Measurable fun o : Option X => o.elim (0 : ℝ) f := measurable_elim 0 hf
    have hN : MeasurableSet ({none} : Set (Option X)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    have e : {r : ℕ → Option X | ∀ x y, r n = some x → r m = some y → f x = f y → n = m} =
        ((fun r => r n) ⁻¹' {none} ∪ (fun r => r m) ⁻¹' {none}) ∪ {r | (r n).elim 0 f = (r m).elim 0 f}ᶜ := by
      ext r
      simp only [mem_ofPred_eq, mem_union, mem_preimage, mem_singleton_iff, mem_compl_iff]
      cases h1 : r n <;> cases h2 : r m <;> simp [hnm]
    rw [e]
    exact ((measurable_pi_apply n hN).union (measurable_pi_apply m hN)).union
      (measurableSet_eq_fun (hF.comp (measurable_pi_apply n)) (hF.comp (measurable_pi_apply m))).compl
  rw [hS]
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => (ae_map_iff measurable_samplePoints.aemeasurable (hE n m)).2 ?_
  filter_upwards [key] with ω h using h n m

end MoT.S04J0
