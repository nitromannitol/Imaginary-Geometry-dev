import MoT.S15A6G
import MoT.S15A61
import MoT.S15A52A
import MoT.S15A4B

/-!
# 15.A62, part H: the records of the Poisson family for a high constant

`poisson_limit`: if `ν` is absolutely continuous with respect to the law of the labelled family of the thin wedge, then the records of the family
with `b` added, `b` uniform on `[N, 2N]`, tend to the records of the thin wedge. (The records are read from the labels below `δ`, the germ at label
`0` is trivial, and adding a constant does not change the law of the wedge.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.GermZeroOne (IsTrivialSigma)
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A6

open MoT.Anc MoT.Sk15

variable {γ w L : ℝ}

theorem meas_raise : Measurable fun q : RawChain HField × ℝ => raise q.2 q.1 := by
  refine measurable_pi_iff.2 fun n => ?_
  have h0 : Measurable fun q : RawChain HField × ℝ => q.1 n := (measurable_pi_apply n).comp measurable_fst
  have h1 : MeasurableSet {q : RawChain HField × ℝ | q.1 n = none} := h0 (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl))
  have h2 : Measurable fun q : RawChain HField × ℝ => (q.1 n).elim (0 : ℝ × HField) id := (S04J0.measurable_elim 0 measurable_id).comp h0
  have h3 : Measurable fun q : RawChain HField × ℝ => if q.1 n = none then (none : Option (ℝ × HField)) else
      some (((q.1 n).elim (0 : ℝ × HField) id).1, shift ((q.1 n).elim (0 : ℝ × HField) id).2 q.2) :=
    Measurable.ite h1 measurable_const (measurable_some.comp ((measurable_fst.comp h2).prodMk
      (Lib.N25_2.measurable_shiftMap.comp ((measurable_snd.comp h2).prodMk measurable_snd))))
  refine (congrArg Measurable (funext fun q => ?_)).mpr h3
  show (q.1 n).map _ = _
  cases h : q.1 n <;> simp

theorem meas_labelsBelow (δ : ℝ) : Measurable (labelsBelow δ) :=
  measurable_pi_iff.2 fun n => Measurable.ite (measurableSet_lt (S15A4.meas_lab n) measurable_const) (measurable_pi_apply n) measurable_const

theorem labelsBelow_below {δ δ' : ℝ} (h : δ' ≤ δ) (r : RawChain HField) : labelsBelow δ' (labelsBelow δ r) = labelsBelow δ' r := by
  funext n
  by_cases h1 : lab r n < δ
  · exact labelsBelow_congr (ite_eq_left h1)
  · have h2 : labelsBelow δ r n = none := ite_eq_right h1
    have h3 : labelsBelow δ' r n = none := ite_eq_right fun h' => h1 (h'.trans_le h)
    rw [h3]; unfold labelsBelow at h2 ⊢; simp only [h2, ite_self]

/-- The record of the family with `b` added. -/
def recf (γ L : ℝ) (q : RawChain HField × ℝ) : Chain (Bead γ) := record γ L (plainBeads γ (raise q.2 q.1))

theorem meas_recf (γ L : ℝ) : Measurable (recf γ L) := (S15A4.meas_record γ L).comp ((measurable_plainBeads γ).comp meas_raise)

theorem meas_tot0 (γ : ℝ) : Measurable fun q : RawChain HField × ℝ =>
    ENNReal.ofReal (Real.exp (γ / 2 * q.2)) * ∑' j, entry (essLen γ .left) q.1 j :=
  ((Real.measurable_exp.comp (measurable_snd.const_mul _)).ennreal_ofReal).mul
    (Measurable.tsum fun j => (S15A4.meas_entry (S15A4.meas_essLen γ .left) j).comp measurable_fst)

/-- `1/(n+1)`. -/
def dl (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem dl_pos (n : ℕ) : 0 < dl n := by unfold dl; positivity

theorem dl_anti : Antitone dl := fun m n hmn => by
  unfold dl
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)

/-- What is seen of the labels below `1/(n+1)`. -/
@[instance_reducible] def lowS (n : ℕ) : MeasurableSpace (RawChain HField) := MeasurableSpace.comap (labelsBelow (dl n)) inferInstance

theorem lowS_le (n : ℕ) : lowS n ≤ (inferInstance : MeasurableSpace (RawChain HField)) := (meas_labelsBelow _).comap_le

theorem lowS_anti : Antitone lowS := fun m n hmn => by
  have h : labelsBelow (dl n) = labelsBelow (dl n) ∘ labelsBelow (dl m) := funext fun r => (labelsBelow_below (dl_anti hmn) r).symm
  unfold lowS
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (meas_labelsBelow _).comap_le

theorem lowS_trivial (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) : IsTrivialSigma (⨅ n, lowS n) (thinRaw γ w) := by
  refine ((trivial_germs hγ).2.1 w hw hw').mono (le_iInf fun δ => ?_)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt δ.2
  refine (iInf_le _ n).trans ?_
  have h : labelsBelow δ.1 = labelsBelow δ.1 ∘ labelsBelow δ.1 := funext fun r => (labelsBelow_below le_rfl r).symm
  have h' : labelsBelow (dl n) = labelsBelow (dl n) ∘ labelsBelow δ.1 := funext fun r => (labelsBelow_below (show dl n ≤ δ.1 from hn.le) r).symm
  show MeasurableSpace.comap _ _ ≤ _
  rw [h', ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (meas_labelsBelow _).comap_le

theorem thin_eq (hw' : w < γ ^ 2 / 2) : rawWedge γ w = thinRaw γ w := ite_eq_right (not_le.2 hw')

instance prob_thin (γ w : ℝ) : IsProbabilityMeasure (thinRaw γ w) := by unfold thinRaw; infer_instance

/-- For the Poisson family itself the records have the law of those of the wedge, for every height. -/
theorem wedge_mean (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {f : Chain (Bead γ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) {N : ℝ} (hN : 0 < N) :
    ∫ q, f (recf γ L q) ∂(thinRaw γ w).prod (heightLaw N) = ∫ c, f (record γ L c) ∂wedge γ w := by
  have := S15A52.height_prob hN
  have hi : Integrable (fun q => f (recf γ L q)) ((thinRaw γ w).prod (heightLaw N)) :=
    Integrable.of_bound (hf.comp (meas_recf γ L)).aestronglyMeasurable C (ae_of_all _ fun q => hC _)
  rw [integral_prod_symm _ hi]
  have h1 : ∀ b : ℝ, ∫ r, f (recf γ L (r, b)) ∂thinRaw γ w = ∫ c, f (record γ L c) ∂wedge γ w := fun b => by
    have h2 := MoT.GEN.wedge_shift hγ hw b
    rw [thin_eq hw'] at h2
    have h3 : Measurable fun c => f (record γ L c) := hf.comp (S15A4.meas_record γ L)
    rw [← h2.2]
    exact (integral_map h2.1 h3.aestronglyMeasurable).symm
  simp only [h1, integral_const, probReal_univ, one_smul]

theorem meas_pair {Ω Y : Type} {G : MeasurableSpace Ω} [MeasurableSpace Y] {g : Ω → Y} (hg : Measurable[G] g) :
    Measurable[G.prod inferInstance] fun q : Ω × ℝ => (g q.1, q.2) := by
  let _ : MeasurableSpace Ω := G
  exact (hg.comp measurable_fst).prodMk measurable_snd

/-- **The records of the Poisson family for a high constant.** -/
theorem poisson_limit (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {f : Chain (Bead γ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hC0 : 0 < C) (hC : ∀ x, |f x| ≤ C) {ν : Measure (RawChain HField)} [IsProbabilityMeasure ν] (hν : ν ≪ thinRaw γ w) :
    Tendsto (fun N => ∫ q, f (recf γ L q) ∂ν.prod (heightLaw N)) atTop (𝓝 (∫ c, f (record γ L c) ∂wedge γ w)) := by
  have hTV := (trivial_germs hγ).2.2 _ _ (thinRaw γ w) ν lowS inferInstance inferInstance hν lowS_anti lowS_le (lowS_trivial hγ hw hw')
  have hm : ∀ n, Measurable[(lowS n).prod inferInstance] fun q : RawChain HField × ℝ => (labelsBelow (dl n) q.1, q.2) := fun n =>
    meas_pair (comap_measurable (labelsBelow (dl n)))
  have key : ∀ (n : ℕ) (r : RawChain HField) (b : ℝ), ENNReal.ofReal L ≤ tot γ (dl n) b r →
      f (recf γ L (r, b)) = f (recf γ L (labelsBelow (dl n) r, b)) := fun n r b h => by
    have h1 := record_small (J := univ) (fun n _ _ => mem_univ n) h
    rw [restr_univ] at h1
    exact congrArg f h1
  let S : ℕ → Set (RawChain HField × ℝ) := fun n => {q | ENNReal.ofReal L ≤ tot γ (dl n) q.2 q.1}
  have e : ∀ n, S n = (fun q : RawChain HField × ℝ => (labelsBelow (dl n) q.1, q.2)) ⁻¹' {q | ENNReal.ofReal L ≤
      ENNReal.ofReal (Real.exp (γ / 2 * q.2)) * ∑' j, entry (essLen γ .left) q.1 j} := fun n => by
    ext q; exact iff_of_eq (congrArg (ENNReal.ofReal L ≤ ·) (tot_scale γ (dl n) q.2 q.1))
  have hB := measurableSet_le (measurable_const (a := ENNReal.ofReal L)) (meas_tot0 γ)
  have htot : ∀ n, MeasurableSet[(lowS n).prod inferInstance] (S n) := fun n => by rw [e]; exact hm n hB
  have htot' : ∀ n, MeasurableSet (S n) := fun n => by rw [e]; exact meas_pair (meas_labelsBelow (dl n)) hB
  have hT := (hf.comp (meas_recf γ L))
  have h := S15A52.transfer (μ := thinRaw γ w) (ν := ν) lowS_le hTV (T := fun q => f (recf γ L q)) hC0 (fun q => hC _)
    (fun N _ => hT.aestronglyMeasurable) (fun N _ => hT.aestronglyMeasurable)
    (R := fun n q => f (recf γ L (labelsBelow (dl n) q.1, q.2)))
    (S := S)
    (fun n => hT.comp (hm n)) (fun n q => hC _) htot (fun n => ae_of_all _ fun r b h => key n r b h) (fun n => ae_of_all _ fun r b h => key n r b h)
    fun δ hδ => Eventually.of_forall fun n => by
      have h1 := S15A52.fail_tendsto (μ := thinRaw γ w) (S := S n) (htot' n)
        ((tot_large hγ hw hw').mono fun r hr => hr (dl n) (dl_pos n) L)
      exact (h1.eventually (gt_mem_nhds hδ)).mono fun N hN => hN.le
  have h2 := h.add_const (∫ c, f (record γ L c) ∂wedge γ w)
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [wedge_mean hγ hw hw' hf hC hN, sub_add_cancel]

end MoT.S15A6
