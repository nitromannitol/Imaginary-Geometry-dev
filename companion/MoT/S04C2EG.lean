import MoT.S04C2ED
import MoT.S04C0A
import MoT.S04C2EC

/-!
# The labelled collection is a Borel function of its lists

`A 0 ⊆ A 1 ⊆ …` with `∑ 1/ν(A m) < ∞`. The place of an entry in the list for `A m`, divided by `ν(A m)`, tends to its label (`lab_lim`): the variances of the
normalized counts are summable, so the counts converge at all rational labels (`ae_counts`), and the places are between counts. In the list for `A m` the
entry number `k` of the list for `A n` is found as the entry number `k` among those with mark in `A n` (`Nice.isNth_asChain`). `Phi` puts this together; an entry is
taken from the first list which contains it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Sk04
open scoped NNReal ENNReal Classical

namespace MoT.S04C2E

/-! ## The counts -/

/-- Normalized Poisson counts with summable variances converge. -/
theorem ae_tendsto_count {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℕ → Ω → ℝ≥0∞} {a : ℕ → ℝ≥0} (ha : ∀ n, 0 < a n)
    (hs : Summable fun n => ((a n : ℝ))⁻¹) (s : ℝ≥0) (h : ∀ n, HasLaw (c n) ((poissonMeasure (s * a n)).map fun k : ℕ => (k : ℝ≥0∞)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (c n ω).toReal / a n) atTop (𝓝 (s : ℝ)) := by
  let Y : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (((c n ω).toReal / a n - s) ^ 2)
  have hYm : ∀ n, AEMeasurable (Y n) P := fun n =>
    ((((h n).aemeasurable.ennreal_toReal.div_const _).sub_const _).pow_const 2).ennreal_ofReal
  have hI : ∀ n, ∫⁻ ω, Y n ω ∂P = ENNReal.ofReal (s * ((a n : ℝ))⁻¹) := by
    intro n
    have ha' : (0 : ℝ) < a n := ha n
    have h2 : ∀ ω, Y n ω = ENNReal.ofReal (1 / (a n : ℝ) ^ 2) * ENNReal.ofReal (((c n ω).toReal - ((s * a n : ℝ≥0) : ℝ)) ^ 2) := by
      intro ω
      change ENNReal.ofReal (((c n ω).toReal / a n - s) ^ 2) = _
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [NNReal.coe_mul]
      field_simp
    simp_rw [h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, S04C0.lintegral_count_sq (h n), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [NNReal.coe_mul]
    field_simp
  have hT : ∫⁻ ω, ∑' n, Y n ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum hYm]
    simp_rw [hI]
    exact (hs.mul_left _).tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hYm) hT] with ω hω
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)
  have h3 : Tendsto (fun n => ((c n ω).toReal / a n - s) ^ 2) atTop (𝓝 0) :=
    h2.congr fun n => ENNReal.toReal_ofReal (by positivity)
  have h4 := h3.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h4
  exact tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 h4)

variable {A : ℕ → Set HField}

theorem ae_counts (ν : Measure HField) [SigmaFinite ν] (hA : ∀ n, MeasurableSet (A n)) (h0 : ∀ n, 0 < ν (A n)) (h1 : ∀ n, ν (A n) < ⊤)
    (hs : ∑' n, (ν (A n))⁻¹ < ⊤) : ∀ᵐ r ∂poissonSeq (inten ν), ∀ q : ℚ≥0, (∀ m, (upto r (A m) (q : ℝ)).Finite) ∧
      Tendsto (fun m => ((upto r (A m) (q : ℝ)).ncard : ℝ) / (ν (A m)).toReal) atTop (𝓝 (q : ℝ)) := by
  refine ae_all_iff.2 fun q => ?_
  have hB : ∀ m, MeasurableSet (Iic (q : ℝ) ×ˢ A m) := fun m => measurableSet_Iic.prod (hA m)
  have hM : ∀ m, inten ν (Iic (q : ℝ) ×ˢ A m) = (((q : ℝ≥0) * (ν (A m)).toNNReal : ℝ≥0) : ℝ≥0∞) := fun m => by
    rw [inten_upto, ENNReal.coe_mul, ENNReal.coe_toNNReal (h1 m).ne]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  have hsum : Summable fun m => (((ν (A m)).toNNReal : ℝ))⁻¹ := by
    have := ENNReal.summable_toReal hs.ne
    simp only [ENNReal.toReal_inv] at this
    exact this
  have hc := ae_tendsto_count (P := poissonSeq (inten ν)) (c := fun m r => pointMeasure r (Iic (q : ℝ) ×ˢ A m)) (a := fun m => (ν (A m)).toNNReal)
    (fun m => ENNReal.toNNReal_pos (h0 m).ne' (h1 m).ne) hsum (q : ℝ≥0) fun m => by
      have h := (S04J0.isPoisson_poissonSeq (inten ν)).law _ (hB m) (by rw [hM]; exact ENNReal.coe_ne_top)
      rwa [hM, ENNReal.toNNReal_coe] at h
  have hf : ∀ᵐ r ∂poissonSeq (inten ν), ∀ m, (upto r (A m) (q : ℝ)).Finite := ae_all_iff.2 fun m =>
    ae_finite_count (inten ν) (hB m) (by rw [hM]; exact ENNReal.coe_ne_top)
  filter_upwards [hc, hf] with r h2 h3
  refine ⟨h3, (h2.congr fun m => ?_)⟩
  rw [pointMeasure_encard r (hB m), show ({n | ∃ x ∈ Iic (q : ℝ) ×ˢ A m, r n = some x} : Set ℕ) = upto r (A m) q from rfl, ← (h3 m).cast_ncard_eq]
  simp only [ENat.toENNReal_coe, ENNReal.toReal_natCast]
  rfl

/-- The places, divided by the masses, tend to the label. -/
theorem lab_lim {r : RawChain HField} {a : ℕ → ℝ} (ha : ∀ m, 0 < a m) (hc : ∀ q : ℚ≥0, (∀ m, (upto r (A m) (q : ℝ)).Finite) ∧
      Tendsto (fun m => ((upto r (A m) (q : ℝ)).ncard : ℝ) / a m) atTop (𝓝 (q : ℝ))) {i : ℕ} (hi : 0 < lab r i) :
    Tendsto (fun m => (rk r (A m) i : ℝ) / a m) atTop (𝓝 (lab r i)) := by
  have hnn : ∀ q : ℚ, (0 : ℝ) < q → ∃ p : ℚ≥0, (p : ℝ) = q := fun q hq => ⟨⟨q, by exact_mod_cast hq.le⟩, rfl⟩
  have hup : ∀ (q : ℚ≥0) (m : ℕ), lab r i ≤ q → below r (A m) i ⊆ upto r (A m) q := fun q m hq j hj =>
    mem_upto.2 ⟨below_sub _ _ _ hj, hj.2.2.le.trans hq⟩
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn (max_lt hb hi)
    obtain ⟨p, hp⟩ := hnn q ((le_max_right _ _).trans_lt h1)
    obtain ⟨Q, hQ⟩ := exists_rat_gt (lab r i)
    obtain ⟨p', hp'⟩ := hnn Q (hi.trans hQ)
    filter_upwards [(hc p).2.eventually_const_lt (show b < (p : ℝ) by rw [hp]; exact (le_max_left _ _).trans_lt h1)] with m hm
    refine hm.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.2 (ncard_le_ncard (fun j hj => ?_) ?_)) (ha m).le)
    · have h3 := mem_upto.1 hj
      exact ⟨h3.1.1, h3.1.2, h3.2.trans_lt (by rw [hp]; exact h2)⟩
    · exact ((hc p').1 m).subset (hup p' m (by rw [hp']; exact hQ.le))
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hb
    obtain ⟨p, hp⟩ := hnn q (hi.trans h1)
    filter_upwards [(hc p).2.eventually_lt_const (show (p : ℝ) < b by rw [hp]; exact h2)] with m hm
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.2 (ncard_le_ncard ?_ ((hc p).1 m))) (ha m).le) hm
    exact hup p m (by rw [hp]; exact h1.le)

/-! ## The map -/

/-- The label read from the lists `x`, for the entry `k` of the list `n`; `a m` is the mass of `A m`. -/
def rdLab (A : ℕ → Set HField) (a : ℕ → ℝ) (n k : ℕ) (x : ℕ → ℕ → Option HField) : ℝ :=
  (liminf (fun m => ENNReal.ofReal ((idx (asChain (x m)) (A n) k : ℝ) / a m)) atTop).toReal

/-- The labelled collection read from the lists: the entry `(n, k)` is the entry `k` of the list `n`, if its mark is in `A n` and in no earlier set. -/
def Phi (A : ℕ → Set HField) (a : ℕ → ℝ) (x : ℕ → ℕ → Option HField) : RawChain HField := fun N =>
  if x N.unpair.1 N.unpair.2 ∈ some '' disjointed A N.unpair.1 then
    some (rdLab A a N.unpair.1 N.unpair.2 x, (x N.unpair.1 N.unpair.2).elim 0 id) else none

theorem measurable_asChain : Measurable asChain :=
  measurable_pi_iff.2 fun j => (measurable_option_map (f := fun h : HField => ((j : ℝ), h)) (measurable_const.prodMk measurable_id)).comp (measurable_pi_apply j)

theorem measurable_Phi (hA : ∀ n, MeasurableSet (A n)) (a : ℕ → ℝ) : Measurable (Phi A a) := by
  refine measurable_pi_iff.2 fun N => ?_
  have hx : Measurable fun x : ℕ → ℕ → Option HField => x N.unpair.1 N.unpair.2 := (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hS : MeasurableSet (some '' disjointed A N.unpair.1 : Set (Option HField)) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, MeasurableSet.disjointed hA _, rfl⟩)
  refine Measurable.ite (hx hS) (measurable_some.comp (Measurable.prodMk ?_ ((S04J0.measurable_elim 0 measurable_id).comp hx))) measurable_const
  refine Measurable.ennreal_toReal (Measurable.liminf fun m => ?_)
  have h1 : Measurable fun x : ℕ → ℕ → Option HField => idx (asChain (x m)) (A N.unpair.1) N.unpair.2 :=
    (measurable_idx (hA _) _).comp (measurable_asChain.comp (measurable_pi_apply m))
  exact (((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp h1).div_const _).ennreal_ofReal

/-- **`Phi` gives back the collection from its lists.** -/
theorem phi_same {r : RawChain HField} {a : ℕ → ℝ} (hm : Monotone A) (ha : ∀ m, 0 < a m) (hN : ∀ m, Nice r (A m))
    (hinj : ∀ n m, (r n).isSome → (r m).isSome → lab r n = lab r m → n = m) (hr : ∀ i, (r i).isSome → 0 < lab r i ∧ fieldAt r i ∈ ⋃ n, A n)
    (hc : ∀ q : ℚ≥0, (∀ m, (upto r (A m) (q : ℝ)).Finite) ∧ Tendsto (fun m => ((upto r (A m) (q : ℝ)).ncard : ℝ) / a m) atTop (𝓝 (q : ℝ))) :
    SamePoints (Phi A a fun n => nthIn r (A n)) r := by
  have key : ∀ n i, i ∈ ent r (A n) → fieldAt r i ∈ disjointed A n → Phi A a (fun n => nthIn r (A n)) (Nat.pair n (rk r (A n) i)) = r i := by
    intro n i hi hd
    have h1 : rdLab A a n (rk r (A n) i) (fun n => nthIn r (A n)) = lab r i := by
      have h2 : Tendsto (fun m => ENNReal.ofReal ((idx (asChain (nthIn r (A m))) (A n) (rk r (A n) i) : ℝ) / a m)) atTop (𝓝 (ENNReal.ofReal (lab r i))) := by
        refine (ENNReal.tendsto_ofReal (lab_lim ha hc (hr i hi.1).1)).congr' ?_
        filter_upwards [eventually_ge_atTop n] with m hnm
        have h3 := ((nice_asChain _ _).isNth.1 ((hN m).isNth_asChain (hm hnm) hi).1)
        have h4 := (nice_asChain (nthIn r (A m)) (A n)).idx_rk h3.1
        rw [h3.2] at h4
        rw [h4]
      rw [rdLab, h2.liminf_eq, ENNReal.toReal_ofReal (hr i hi.1).1.le]
    have h5 := (hN n).nthIn_rk hi
    simp only [Phi, Nat.unpair_pair, h5, h1]
    rw [ite_eq_left ⟨_, hd, rfl⟩, some_eq hi.1]; rfl
  have hex : ∀ i : {i // (r i).isSome}, ∃ n, fieldAt r i ∈ disjointed A n := fun i => by
    have := (hr i i.2).2
    rw [← iUnion_disjointed] at this
    exact mem_iUnion.1 this
  choose n hn using hex
  have hent : ∀ i : {i // (r i).isSome}, i.1 ∈ ent r (A (n i)) := fun i => ⟨i.2, disjointed_subset A _ (hn i)⟩
  let G : {i // (r i).isSome} → {N // (Phi A a (fun n => nthIn r (A n)) N).isSome} := fun i =>
    ⟨Nat.pair (n i) (rk r (A (n i)) i), by rw [key _ _ (hent i) (hn i)]; exact i.2⟩
  have hG : ∀ i, Phi A a (fun n => nthIn r (A n)) (G i).1 = r i := fun i => key _ _ (hent i) (hn i)
  have hb : Function.Bijective G := by
    refine ⟨fun i j hij => ?_, fun ⟨N, hN'⟩ => ?_⟩
    · have h1 : r i = r j := by rw [← hG i, ← hG j, hij]
      exact Subtype.ext (hinj i j i.2 j.2 (by simp only [lab, h1]))
    · have h1 : nthIn r (A N.unpair.1) N.unpair.2 ∈ some '' disjointed A N.unpair.1 := by
        by_contra h
        rw [Phi, ite_eq_right h] at hN'; simp at hN'
      obtain ⟨h, hd, he⟩ := h1
      obtain ⟨i, hi, hk, rfl⟩ := (hN _).nthIn_eq_some.1 he.symm
      refine ⟨⟨i, hi.1⟩, Subtype.ext ?_⟩
      have h2 : n ⟨i, hi.1⟩ = N.unpair.1 := by
        by_contra hne
        exact disjoint_left.1 (disjoint_disjointed A hne) (hn ⟨i, hi.1⟩) hd
      change Nat.pair (n ⟨i, hi.1⟩) (rk r (A (n ⟨i, hi.1⟩)) i) = N
      rw [h2, hk, Nat.pair_unpair]
  refine samePoints_symm ⟨Equiv.ofBijective G hb, fun i => ?_⟩
  have h := hG i
  exact Option.some.inj (by rw [Option.some_get, Option.some_get]; exact h.symm)

end MoT.S04C2E
