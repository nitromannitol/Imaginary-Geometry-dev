import MoT.S04C2ED
import MoT.S04J1
import MoT.S04C2EC

/-!
# The marks in the order of the labels are independent

`ν(A) ∈ (0,∞)`. The explicit collection `mk (T, y)`: the labels `T` are Poisson of intensity `ν(A) ds`, and `y` is an independent sequence of independent marks of law
`ν( · | A)`. It is a Poisson collection of intensity `ds ⊗ ν|_A` (`isPoisson_mk`). Given `T` the list is `y ∘ σ` with an injective `σ` depending on `T` only
(`exists_perm`), so its law is that of `y` (`map_mk`). The law of the list depends on the intensity only (4.J1, `S04J1.law_of_samePoints`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Sk04
open scoped NNReal ENNReal Classical

namespace MoT.S04C2E

variable {A : Set HField}

theorem Nice.surj {r : RawChain HField} (H : Nice r A) (hi : (ent r A).Infinite) (k : ℕ) : ∃ i ∈ ent r A, rk r A i = k := by
  have h1 : (rk r A '' ent r A).Infinite := hi.image H.rk_inj
  obtain ⟨_, ⟨i, hi, rfl⟩, hk⟩ := h1.exists_gt k
  exact H.exists_rk hi hk

/-- The labels `T` with the marks `y`. -/
def mk (q : (ℕ → Option ℝ) × (ℕ → HField)) : RawChain HField := fun n => (q.1 n).map fun t => (t, q.2 n)

theorem measurable_mk : Measurable mk := by
  refine measurable_pi_iff.2 fun n => ?_
  have e : (fun q : (ℕ → Option ℝ) × (ℕ → HField) => mk q n) =
      fun q => if (q.1 n).isSome then some ((q.1 n).elim 0 id, q.2 n) else none := by
    funext q; simp only [mk]; cases q.1 n <;> rfl
  rw [e]
  refine Measurable.ite (measurable_fst (measurableSet_isSome n)) (measurable_some.comp ?_) measurable_const
  exact ((S04J0.measurable_elim 0 measurable_id).comp ((measurable_pi_apply n).comp measurable_fst)).prodMk ((measurable_pi_apply n).comp measurable_snd)

/-- Facts on the labels: different, finitely many up to each bound, not bounded. -/
structure GoodLab (T : ℕ → Option ℝ) : Prop where
  inj : ∀ n m x, T n = some x → T m = some x → n = m
  fin : ∀ k : ℕ, {n | ∃ x ∈ Iic (k : ℝ), T n = some x}.Finite
  inf : ∀ k : ℕ, ∃ n x, T n = some x ∧ x ∈ Ioi (k : ℝ)

theorem mk_ent {T : ℕ → Option ℝ} {y : ℕ → HField} (hy : ∀ n, y n ∈ A) {n : ℕ} : n ∈ ent (mk (T, y)) A ↔ (T n).isSome := by
  simp only [ent, mk, fieldAt, mem_ofPred_eq]
  cases T n <;> simp [hy n]

theorem mk_lab (T : ℕ → Option ℝ) (y : ℕ → HField) (n : ℕ) : lab (mk (T, y)) n = (T n).getD 0 := by
  simp only [lab, mk]; cases T n <;> rfl

theorem nice_mk {T : ℕ → Option ℝ} (h : GoodLab T) {y : ℕ → HField} (hy : ∀ n, y n ∈ A) : Nice (mk (T, y)) A ∧ (ent (mk (T, y)) A).Infinite := by
  have hs : ∀ n, (T n).isSome → T n = some ((T n).getD 0) := fun n hn => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hn
    rw [hx]; rfl
  refine ⟨⟨fun i hi j hj hij => ?_, fun i _ => ?_⟩, fun hf => ?_⟩
  · rw [mk_lab, mk_lab] at hij
    exact h.inj i j _ (hs i ((mk_ent hy).1 hi)) (by rw [hij]; exact hs j ((mk_ent hy).1 hj))
  · obtain ⟨k, hk⟩ := exists_nat_ge (lab (mk (T, y)) i)
    refine (h.fin k).subset fun j hj => ⟨_, ?_, hs j ((mk_ent hy).1 (below_sub _ _ _ hj))⟩
    rw [← mk_lab T y]; exact hj.2.2.le.trans hk
  · obtain ⟨M, hM⟩ := (hf.image (lab (mk (T, y)))).bddAbove
    obtain ⟨k, hk⟩ := exists_nat_ge M
    obtain ⟨n, x, hx, hkx⟩ := h.inf k
    have h1 := hM (mem_image_of_mem _ ((mk_ent (T := T) hy (n := n)).2 (by rw [hx]; rfl)))
    rw [mk_lab, hx] at h1
    exact absurd (h1.trans hk) (not_le.2 hkx)

/-- Given the labels, the list is the sequence of marks in another order. -/
theorem exists_perm {T : ℕ → Option ℝ} (h : GoodLab T) (hne : A.Nonempty) :
    ∃ σ : ℕ → ℕ, Function.Injective σ ∧ ∀ y : ℕ → HField, (∀ n, y n ∈ A) → lst (mk (T, y)) A = fun k => some (y (σ k)) := by
  obtain ⟨a, ha⟩ := hne
  have H0 := nice_mk h (y := fun _ => a) fun _ => ha
  choose σ hσ hk using H0.1.surj H0.2
  refine ⟨σ, fun i j hij => by rw [← hk i, ← hk j, hij], fun y hy => ?_⟩
  have H := nice_mk h hy
  have he : ∀ n, n ∈ ent (mk (T, y)) A ↔ n ∈ ent (mk (T, fun _ => a)) A := fun n => by rw [mk_ent hy, mk_ent fun _ => ha]
  funext k
  rw [H.1.lst_eq]
  refine H.1.nthIn_eq_some.2 ⟨σ k, (he _).2 (hσ k), ?_, ?_⟩
  · refine Eq.trans ?_ (hk k)
    rw [rk, rk, below_eq, below_eq]
    congr 1; ext j
    simp only [mem_ofPred_eq, he, mk_lab]
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((mk_ent hy).1 ((he _).2 (hσ k)))
    simp [fieldAt, mk, hx]

/-! ## The law -/

variable (ν : Measure HField) [SigmaFinite ν]

/-- The intensity of the labels. -/
def labInt (A : Set HField) : Measure ℝ := (ν A).toNNReal • volume.restrict (Ioi (0 : ℝ))

instance : SigmaFinite (labInt ν A) := by unfold labInt; infer_instance

/-- The labels and the marks. -/
def expl (A : Set HField) : Measure ((ℕ → Option ℝ) × (ℕ → HField)) := (poissonSeq (labInt ν A)).prod (Measure.infinitePi fun _ : ℕ => cond ν A)

omit [SigmaFinite ν] in
theorem ae_goodLab (h0 : ν A ≠ 0) (h1 : ν A ≠ ⊤) : ∀ᵐ T ∂poissonSeq (labInt ν A), GoodLab T := by
  have ha : ((ν A).toNNReal : ℝ≥0∞) ≠ 0 := by rw [ENNReal.coe_toNNReal h1]; exact h0
  have e : ∀ B, labInt ν A B = ((ν A).toNNReal : ℝ≥0∞) * volume.restrict (Ioi (0 : ℝ)) B := fun B => rfl
  have h2 := S04J0.ae_label_injective (labInt ν A) (f := id) measurable_id fun t => by
    rw [e, preimage_id, Measure.restrict_apply (measurableSet_singleton t), measure_mono_null inter_subset_left (measure_singleton t), mul_zero]
  have h3 : ∀ᵐ T ∂poissonSeq (labInt ν A), ∀ k : ℕ, {n | ∃ x ∈ Iic (k : ℝ), T n = some x}.Finite := ae_all_iff.2 fun k =>
    ae_finite_count _ measurableSet_Iic (by
      rw [e, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Real.volume_Ioc]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
  have h4 : ∀ᵐ T ∂poissonSeq (labInt ν A), ∀ k : ℕ, ∃ n x, T n = some x ∧ x ∈ Ioi (k : ℝ) := ae_all_iff.2 fun k =>
    S04J0.ae_exists_point _ measurableSet_Ioi (by
      rw [e, Measure.restrict_apply measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi k.cast_nonneg), Real.volume_Ioi, ENNReal.mul_top ha])
  filter_upwards [h2, h3, h4] with T h2 h3 h4 using ⟨fun n m x hn hm => h2 n m x x hn hm rfl, h3, h4⟩

omit [SigmaFinite ν] in
theorem map_mk (hA : MeasurableSet A) (h0 : ν A ≠ 0) (h1 : ν A ≠ ⊤) :
    (expl ν A).map (fun q => lst (mk q) A) = Measure.infinitePi fun _ : ℕ => (cond ν A).map some := by
  have : IsProbabilityMeasure (cond ν A) := cond_isProbabilityMeasure_of_finite h0 h1
  have : IsProbabilityMeasure ((cond ν A).map (some : HField → Option HField)) := (Measure.isProbabilityMeasure_map_iff measurable_some.aemeasurable).2 inferInstance
  have hF : Measurable fun q => lst (mk q) A := (measurable_lst hA).comp measurable_mk
  have hne : A.Nonempty := nonempty_of_measure_ne_zero h0
  have hy : ∀ᵐ y ∂Measure.infinitePi fun _ : ℕ => cond ν A, ∀ n, y n ∈ A := ae_all_iff.2 fun n =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => cond ν A) n).quasiMeasurePreserving.ae (ae_cond_mem hA)
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hF hB, expl, Measure.prod_apply (hF hB)]
  have key : ∀ᵐ T ∂poissonSeq (labInt ν A), (Measure.infinitePi fun _ : ℕ => cond ν A) (Prod.mk T ⁻¹' ((fun q => lst (mk q) A) ⁻¹' B)) =
      (Measure.infinitePi fun _ : ℕ => (cond ν A).map some) B := by
    filter_upwards [ae_goodLab ν h0 h1] with T hT
    obtain ⟨σ, hσ, h⟩ := exists_perm hT hne
    have hm : Measurable fun (y : ℕ → HField) (k : ℕ) => some (y (σ k)) :=
      measurable_pi_iff.2 fun k => measurable_some.comp (measurable_pi_apply _)
    have hi : iIndepFun (fun (k : ℕ) (y : ℕ → HField) => some (y (σ k))) (Measure.infinitePi fun _ : ℕ => cond ν A) :=
      (iIndepFun_infinitePi (P := fun _ : ℕ => cond ν A) (X := fun _ => (some : HField → Option HField)) fun _ => measurable_some).precomp hσ
    have h3 : ∀ k, (Measure.infinitePi fun _ : ℕ => cond ν A).map (fun y : ℕ → HField => some (y (σ k))) = (cond ν A).map some := fun k => by
      have h4 := Measure.map_map (μ := Measure.infinitePi fun _ : ℕ => cond ν A) measurable_some (measurable_pi_apply (σ k))
      rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => cond ν A) (σ k)).map_eq] at h4
      exact h4.symm
    have h2 : (Measure.infinitePi fun _ : ℕ => cond ν A).map (fun (y : ℕ → HField) (k : ℕ) => some (y (σ k))) =
        Measure.infinitePi fun _ : ℕ => (cond ν A).map some := (hi.map_fun_eq_infinitePi_map fun k => measurable_some.comp (measurable_pi_apply (σ k))).trans (congrArg Measure.infinitePi (funext h3))
    rw [← h2, Measure.map_apply hm hB]
    refine measure_congr (hy.mono fun y hy => propext ?_)
    change lst (mk (T, y)) A ∈ B ↔ _
    rw [h y hy]; rfl
  rw [lintegral_congr_ae key, lintegral_const, measure_univ, mul_one]

/-- The information of the labels. -/
abbrev labSig : MeasurableSpace ((ℕ → Option ℝ) × (ℕ → HField)) := MeasurableSpace.comap Prod.fst inferInstance

theorem isPoisson_mk (h0 : ν A ≠ 0) (h1 : ν A ≠ ⊤) :
    Lev.IsPoisson (fun q => pointMeasure (mk q)) (inten (ν.restrict A)) (expl ν A) := by
  have : IsProbabilityMeasure (cond ν A) := cond_isProbabilityMeasure_of_finite h0 h1
  have hpm := S04J0.measurable_pointMeasure (X := ℝ)
  let E : ℕ → Set ((ℕ → Option ℝ) × (ℕ → HField)) := fun i => {q | (q.1 i).isSome}
  have hle : labSig ≤ Prod.instMeasurableSpace := measurable_fst.comap_le
  have hE : ∀ i, MeasurableSet[labSig] (E i) := fun i =>
    ⟨{T | (T i).isSome}, measurableSet_isSome i, rfl⟩
  have hx : ∀ i, Measurable[labSig]
      fun q : (ℕ → Option ℝ) × (ℕ → HField) => (q.1 i).elim 0 id := fun i =>
    Measurable.comp (g := fun T : ℕ → Option ℝ => (T i).elim 0 id) ((S04J0.measurable_elim (0 : ℝ) measurable_id).comp (measurable_pi_apply i))
      (comap_measurable Prod.fst)
  have hP : Lev.IsPoisson (fun q : (ℕ → Option ℝ) × (ℕ → HField) => pointMeasure q.1) (labInt ν A) (expl ν A) := by
    refine POIA.isPoisson_of_identDistrib (S04J0.isPoisson_poissonSeq (labInt ν A)) ⟨hpm.aemeasurable, (hpm.comp measurable_fst).aemeasurable, ?_⟩
    have := Measure.map_map (μ := expl ν A) hpm measurable_fst
    rw [expl, Measure.map_fst_prod, measure_univ, one_smul] at this
    exact this
  have hP' : Lev.IsPoisson (fun q => Measure.sum fun i => (E i).indicator (fun q => Measure.dirac ((q.1 i).elim 0 id)) q) (labInt ν A) (expl ν A) := by
    convert hP using 2 with q
    unfold pointMeasure
    congr 1; funext i
    cases h : q.1 i <;> simp [E, indicator, h]
  have hc := POIA.isPoisson_marked (P := expl ν A) hle (K := Kernel.const ℝ (cond ν A)) hE hx (y := fun i q => q.2 i)
    (fun i => (measurable_pi_apply i).comp measurable_snd) hP' ?_
  · have e : labInt ν A ⊗ₘ Kernel.const ℝ (cond ν A) = inten (ν.restrict A) := by
      rw [Measure.compProd_const, labInt, inten, ProbabilityTheory.cond]
      have e1 : ((ν A).toNNReal • volume.restrict (Ioi (0 : ℝ)) : Measure ℝ) = ν A • volume.restrict (Ioi (0 : ℝ)) := by
        conv_rhs => rw [← ENNReal.coe_toNNReal h1]
        rfl
      rw [e1, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ENNReal.mul_inv_cancel h0 h1, one_smul]
    rw [e] at hc
    convert hc using 2 with q
    unfold pointMeasure
    congr 1; funext i
    cases h : q.1 i <;> simp [E, indicator, h, mk]
  · rintro F B hB _ ⟨G, hG, rfl⟩ -
    simp only [Kernel.const_apply]
    have e : (Prod.fst ⁻¹' G ∩ {q : (ℕ → Option ℝ) × (ℕ → HField) | ∀ i ∈ F, q.2 i ∈ B i}) = G ×ˢ (F : Set ℕ).pi B := by
      ext q; simp [Set.mem_pi]
    rw [e, setLIntegral_const, expl, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => hB i]
    have e2 : (Prod.fst ⁻¹' G : Set ((ℕ → Option ℝ) × (ℕ → HField))) = G ×ˢ univ := by ext; simp
    rw [e2, Measure.prod_prod, measure_univ, mul_one, mul_comm]

/-- The entries with mark in `A`. -/
def filt (A : Set HField) (r : RawChain HField) : RawChain HField := fun n => (r n).bind fun x => if x ∈ (univ : Set ℝ) ×ˢ A then some x else none

theorem filt_eq {r : RawChain HField} {n : ℕ} : n ∈ ent (filt A r) A ↔ n ∈ ent r A := by
  simp only [ent, filt, fieldAt, mem_ofPred_eq]
  cases r n with
  | none => simp
  | some x => by_cases h : x.2 ∈ A <;> simp [h]

theorem filt_ent {r : RawChain HField} {n : ℕ} (h : n ∈ ent r A) : filt A r n = r n := by
  have h1 := some_eq h.1
  have h2 := h.2
  rw [filt, h1]; simp [h2]

theorem nice_filt {r : RawChain HField} (H : Nice r A) : Nice (filt A r) A ∧ nthIn (filt A r) A = nthIn r A := by
  have he : ent (filt A r) A = ent r A := ext fun _ => filt_eq
  have hl : ∀ n ∈ ent r A, lab (filt A r) n = lab r n ∧ fieldAt (filt A r) n = fieldAt r n := fun n hn => by
    simp only [lab, fieldAt, filt_ent hn, and_self]
  have hb : ∀ i ∈ ent r A, below (filt A r) A i = below r A i := fun i hi => by
    rw [below_eq, below_eq, he]
    ext j
    exact and_congr_right fun hj => by rw [(hl j hj).1, (hl i hi).1]
  have H' : Nice (filt A r) A := by
    refine ⟨fun i hi j hj h => ?_, fun i hi => ?_⟩
    · rw [he] at hi hj
      rw [(hl i hi).1, (hl j hj).1] at h
      exact H.inj hi hj h
    · rw [he] at hi
      rw [hb i hi]; exact H.fin i hi
  refine ⟨H', funext fun k => Option.ext fun h => ?_⟩
  rw [H'.nthIn_eq_some, H.nthIn_eq_some, he]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [rk, hb i hi, (hl i hi).2]; rfl

theorem measurable_filt (hA : MeasurableSet A) : Measurable (filt A) := by
  refine measurable_pi_iff.2 fun n => ?_
  have h : Measurable fun x : ℝ × HField => if x ∈ (univ : Set ℝ) ×ˢ A then some x else none :=
    Measurable.ite (MeasurableSet.univ.prod hA) measurable_some measurable_const
  have e : (fun r : RawChain HField => filt A r n) = (fun o : Option (ℝ × HField) => o.elim none fun x => if x ∈ (univ : Set ℝ) ×ˢ A then some x else none) ∘
      fun r : RawChain HField => r n := by
    funext r; simp only [filt, Function.comp]; cases r n <;> rfl
  rw [e]; exact (S04J0.measurable_elim none h).comp (measurable_pi_apply n)

theorem pointMeasure_filt (hA : MeasurableSet A) (r : RawChain HField) : pointMeasure (filt A r) = (pointMeasure r).restrict (univ ×ˢ A) := by
  have hS : MeasurableSet ((univ : Set ℝ) ×ˢ A) := MeasurableSet.univ.prod hA
  ext B hB
  rw [Measure.restrict_apply hB, S04J0.pointMeasure_apply _ hB, S04J0.pointMeasure_apply _ (hB.inter hS)]
  refine tsum_congr fun n => ?_
  simp only [filt]
  cases r n with
  | none => rfl
  | some x => by_cases h : x ∈ (univ : Set ℝ) ×ˢ A <;> simp only [Option.bind_some, h, ite_true, ite_false, Option.elim, indicator, mem_inter_iff, and_true, and_false]

/-- **The marks in `A`, listed in the order of the labels, are independent with the law `ν( · | A)`.** -/
theorem hasLaw_nthIn (hA : MeasurableSet A) (h0 : ν A ≠ 0) (h1 : ν A ≠ ⊤) :
    HasLawOn (poissonSeq (inten ν)) (fun r => nthIn r A) (Measure.infinitePi fun _ : ℕ => (cond ν A).map some) := by
  have hl := measurable_lst hA
  have hf := measurable_filt hA
  have hae : (fun r => nthIn r A) =ᵐ[poissonSeq (inten ν)] fun r => lst (filt A r) A :=
    (ae_nice ν hA h1).mono fun r H => by dsimp only; rw [(nice_filt H).1.lst_eq, (nice_filt H).2]
  have hP : Lev.IsPoisson (fun r => pointMeasure (filt A r)) (inten (ν.restrict A)) (poissonSeq (inten ν)) := by
    have h := POIA.isPoisson_restrict (S04J0.isPoisson_poissonSeq (inten ν)) (MeasurableSet.univ.prod hA)
    rw [← Measure.prod_restrict, Measure.restrict_univ] at h
    simpa only [pointMeasure_filt hA] using h
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have a1 := S04J1.law_of_samePoints hf.aemeasurable hP hl fun r s h => lst_same h
  have a2 := S04J1.law_of_samePoints measurable_mk.aemeasurable (isPoisson_mk ν h0 h1) hl fun r s h => lst_same h
  refine ⟨⟨_, hl.comp hf, hae⟩, ?_⟩
  rw [Measure.map_congr hae, ← map_mk ν hA h0 h1]
  exact a1.2.trans a2.2.symm

end MoT.S04C2E
