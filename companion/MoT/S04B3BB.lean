import MoT.POIA

/-!
# B3b, part B: counts of a Poisson process of marks

`prob_Ev`: the probability that the first label with mark in `A` lies in a given small interval and has its mark in `B`; `exists_mark`, `null_of_marks`: sets of
positive measure have a mark, sets without mark are null.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal

namespace MoT.S04B3B

variable {S : Type*} [MeasurableSpace S]

theorem mark_apply (J : Set ℝ≥0) (m : ℝ≥0 → S) {T : Set (ℝ≥0 × S)} (hT : MeasurableSet T) :
    markMeasure J m T = ∑' v : J, T.indicator 1 ((v : ℝ≥0), m v) := by
  rw [markMeasure, Measure.sum_apply _ hT]
  exact tsum_congr fun v => Measure.dirac_apply' _ hT

theorem mark_zero {J : Set ℝ≥0} {m : ℝ≥0 → S} {T : Set (ℝ≥0 × S)} (hT : MeasurableSet T) :
    markMeasure J m T = 0 ↔ ∀ v ∈ J, (v, m v) ∉ T := by
  rw [mark_apply J m hT, ENNReal.tsum_eq_zero]
  simp

theorem mark_one {J : Set ℝ≥0} {m : ℝ≥0 → S} {T : Set (ℝ≥0 × S)} (hT : MeasurableSet T) (h : markMeasure J m T = 1) :
    ∃ v ∈ J, (v, m v) ∈ T ∧ ∀ v' ∈ J, (v', m v') ∈ T → v' = v := by
  have h0 : ¬ ∀ v ∈ J, (v, m v) ∉ T := fun h1 => by rw [(mark_zero hT).2 h1] at h; exact zero_ne_one h
  push Not at h0
  obtain ⟨v, hv, hvT⟩ := h0
  refine ⟨v, hv, hvT, fun v' hv' hvT' => ?_⟩
  by_contra hne
  have h2 : ∑ w ∈ ({⟨v, hv⟩, ⟨v', hv'⟩} : Finset J), T.indicator (1 : ℝ≥0 × S → ℝ≥0∞) ((w : ℝ≥0), m w) ≤ 1 := by
    rw [← h, mark_apply J m hT]; exact ENNReal.sum_le_tsum _
  rw [Finset.sum_pair (by simpa using fun e => hne e.symm), indicator_of_mem hvT, indicator_of_mem hvT'] at h2
  norm_num at h2

theorem leb_Iio (t : ℝ≥0) : leb (Iio t) = t := by
  rw [leb, Measure.map_apply measurable_real_toNNReal measurableSet_Iio, Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iio)]
  have h : Real.toNNReal ⁻¹' Iio t ∩ Ici 0 = Ico (0 : ℝ) t := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ici, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [← Real.coe_toNNReal x h2]; exact_mod_cast h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal x h1]; exact h2, h1⟩
  rw [h, Real.volume_Ico, sub_zero, ENNReal.ofReal_coe_nnreal]

theorem leb_Ico (s t : ℝ≥0) : leb (Ico s t) = (t - s : ℝ≥0) := by
  have h : Ico s t = Iio t \ Iio s := by ext x; simp
  rcases le_total s t with hst | hst
  · rw [h, measure_sdiff (Iio_subset_Iio hst) measurableSet_Iio.nullMeasurableSet (by rw [leb_Iio]; exact ENNReal.coe_ne_top), leb_Iio, leb_Iio,
      ENNReal.coe_sub]
  · rw [Ico_eq_empty (not_lt.2 hst), measure_empty, tsub_eq_zero_of_le hst, ENNReal.coe_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem prob_count {N : Ω → Measure S} {M : Measure S} (h : IsPoisson N M P) {A : Set S} (hA : MeasurableSet A) (hM : M A ≠ ⊤) (j : ℕ) :
    P {ω | N ω A = j} = poissonMeasure (M A).toNNReal {j} := by
  have h1 := h.law A hA hM
  have h2 : P {ω | N ω A = j} = P.map (fun ω => N ω A) {(j : ℝ≥0∞)} := by
    rw [Measure.map_apply_of_aemeasurable h1.aemeasurable (measurableSet_singleton _)]; rfl
  rw [h2, h1.map_eq, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  congr 1; ext k; simp

/-- The event: no label before `k e` with mark in `A`, in `[k e, (k+1) e)` exactly one label with mark in `B` and none with mark in `A \ B`. -/
def Ev (N : Ω → Measure (ℝ≥0 × S)) (A B : Set S) (e : ℝ≥0) (k : ℕ) : Set Ω :=
  {ω | N ω (Iio (k * e) ×ˢ A) = 0 ∧ N ω (Ico (k * e) ((k + 1) * e) ×ˢ B) = 1 ∧ N ω (Ico (k * e) ((k + 1) * e) ×ˢ (A \ B)) = 0}

variable {N : Ω → Measure (ℝ≥0 × S)} {n : Measure S} {A B : Set S} {e : ℝ≥0}

theorem prob_Ev [SFinite n] (h : IsPoisson N (leb.prod n) P) (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A) {α β : ℝ≥0}
    (hα : n A = α) (hβ : n B = β) (k : ℕ) :
    P (Ev N A B e k) = ENNReal.ofReal (Real.exp (-(e * α)) ^ k * (e * β * Real.exp (-(e * α)))) ∧ NullMeasurableSet (Ev N A B e k) P := by
  have hβα : β ≤ α := by rw [← ENNReal.coe_le_coe, ← hα, ← hβ]; exact measure_mono hBA
  have hd : n (A \ B) = (α - β : ℝ≥0) := by
    rw [measure_sdiff hBA hB.nullMeasurableSet (by rw [hβ]; exact ENNReal.coe_ne_top), hα, hβ, ENNReal.coe_sub]
  have he : ((k : ℝ≥0) + 1) * e - k * e = e := by rw [add_mul, one_mul, add_tsub_cancel_left]
  let T : Fin 3 → Set (ℝ≥0 × S) := ![Iio (k * e) ×ˢ A, Ico (k * e) ((k + 1) * e) ×ˢ B, Ico (k * e) ((k + 1) * e) ×ˢ (A \ B)]
  let I : Fin 3 → ℝ≥0 := ![k * e * α, e * β, e * (α - β)]
  let j : Fin 3 → ℕ := ![0, 1, 0]
  have hT : ∀ i, MeasurableSet (T i) := by
    intro i; fin_cases i
    · exact measurableSet_Iio.prod hA
    · exact measurableSet_Ico.prod hB
    · exact measurableSet_Ico.prod (hA.diff hB)
  have hI : ∀ i, (leb.prod n) (T i) = I i := by
    intro i; fin_cases i
    · show (leb.prod n) (Iio (k * e) ×ˢ A) = (k * e * α : ℝ≥0)
      rw [Measure.prod_prod, leb_Iio, hα, ← ENNReal.coe_mul]
    · show (leb.prod n) (Ico (k * e) ((k + 1) * e) ×ˢ B) = (e * β : ℝ≥0)
      rw [Measure.prod_prod, leb_Ico, hβ, he, ENNReal.coe_mul]
    · show (leb.prod n) (Ico (k * e) ((k + 1) * e) ×ˢ (A \ B)) = (e * (α - β) : ℝ≥0)
      rw [Measure.prod_prod, leb_Ico, hd, he, ENNReal.coe_mul]
  have hf : ∀ i, (leb.prod n) (T i) ≠ ⊤ := fun i => by rw [hI]; exact ENNReal.coe_ne_top
  have hdis : Pairwise (Function.onFun Disjoint T) := by
    have d1 : Disjoint (T 0) (T 1) := Set.disjoint_left.2 fun x h1 h2 => absurd h1.1 (not_lt.2 h2.1.1)
    have d2 : Disjoint (T 0) (T 2) := Set.disjoint_left.2 fun x h1 h2 => absurd h1.1 (not_lt.2 h2.1.1)
    have d3 : Disjoint (T 1) (T 2) := Set.disjoint_left.2 fun x h1 h2 => h2.2.2 h1.2
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | exact d1 | exact d2 | exact d3 | exact d1.symm | exact d2.symm | exact d3.symm
  have hind := h.indep 3 T hT hf hdis
  have hE : Ev N A B e k = ⋂ i ∈ (Finset.univ : Finset (Fin 3)), (fun ω => N ω (T i)) ⁻¹' {(j i : ℝ≥0∞)} := by
    ext ω
    simp only [Finset.mem_univ, iInter_true, mem_iInter, mem_preimage, mem_singleton_iff, Fin.forall_fin_succ, Fin.forall_fin_zero]
    simp [Ev, T, j]
  have hm : ∀ i, AEMeasurable (fun ω => N ω (T i)) P := fun i => (h.law (T i) (hT i) (hf i)).aemeasurable
  constructor
  · rw [hE, hind.measure_inter_preimage_eq_mul Finset.univ fun i _ => measurableSet_singleton _]
    have hp : ∀ i, P ((fun ω => N ω (T i)) ⁻¹' {(j i : ℝ≥0∞)}) = ENNReal.ofReal (Real.exp (-(I i)) * (I i) ^ (j i) / (j i).factorial) := fun i => by
      have h1 := prob_count h (hT i) (hf i) (j i)
      rw [hI, ENNReal.toNNReal_coe] at h1
      exact h1.trans (poissonMeasure_singleton _ _)
    simp only [hp]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity, Fin.prod_univ_three]
    congr 1
    simp only [I, j, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one, Nat.factorial, Nat.cast_one, mul_one, div_one,
      NNReal.coe_mul, NNReal.coe_sub hβα, NNReal.coe_natCast]
    rw [← Real.exp_nat_mul]
    have e1 : Real.exp (-(k * e * α : ℝ)) * (Real.exp (-(e * β : ℝ)) * (e * β)) * Real.exp (-(e * (α - β) : ℝ)) =
        (Real.exp (-(k * e * α : ℝ)) * (Real.exp (-(e * β : ℝ)) * Real.exp (-(e * (α - β) : ℝ)))) * (e * β) := by ring
    refine Eq.trans (by simp) (e1.trans ?_)
    have e2 : Real.exp (k * -(e * α : ℝ)) * (e * β * Real.exp (-(e * α : ℝ))) = Real.exp (k * -(e * α : ℝ) + -(e * α : ℝ)) * (e * β) := by
      rw [Real.exp_add]; ring
    rw [e2, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  · rw [hE]
    exact Finset.nullMeasurableSet_biInter _ fun i _ => (hm i).nullMeasurable (measurableSet_singleton _)

instance : SigmaFinite leb :=
  ⟨⟨{ set := fun k : ℕ => Iio (k : ℝ≥0)
      set_mem := fun _ => trivial
      finite := fun k => by rw [leb_Iio]; exact ENNReal.coe_lt_top
      spanning := iUnion_eq_univ_iff.2 fun x => exists_nat_gt x }⟩⟩

theorem leb_univ : leb univ = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  rw [← leb_Iio r]; exact measure_mono (subset_univ _)

/-- A set of positive measure almost surely contains a mark. -/
theorem exists_mark [SigmaFinite n] {J : Ω → Set ℝ≥0} {m : Ω → ℝ≥0 → S} (h : IsPoisson (fun ω => markMeasure (J ω) (m ω)) (leb.prod n) P)
    (hA : MeasurableSet A) (h0 : n A ≠ 0) : ∀ᵐ ω ∂P, ∃ v ∈ J ω, m ω v ∈ A := by
  have h1 := POIA.void h (MeasurableSet.univ.prod hA)
  rw [Measure.prod_prod, leb_univ, ENNReal.top_mul h0, POIA.nexp_top] at h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with ω hω
  by_contra hc
  push Not at hc
  exact hω ((mark_zero (MeasurableSet.univ.prod hA)).2 fun v hv h2 => hc v hv h2.2)

/-- A Borel set which almost surely contains no mark has measure zero. -/
theorem null_of_marks [SigmaFinite n] {J : Ω → Set ℝ≥0} {m : Ω → ℝ≥0 → S} (h : IsPoisson (fun ω => markMeasure (J ω) (m ω)) (leb.prod n) P)
    [IsProbabilityMeasure P] (hA : MeasurableSet A) (h0 : ∀ᵐ ω ∂P, ∀ v ∈ J ω, m ω v ∉ A) : n A = 0 := by
  by_contra hc
  obtain ⟨ω, ⟨v, hv, h1⟩, h2⟩ := ((exists_mark h hA hc).and h0).exists
  exact h2 v hv h1

end MoT.S04B3B
