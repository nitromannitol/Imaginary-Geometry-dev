import IGBlueprint.Lib.N14_1FinTrcTrfRst
import MoT.S13KG
import MoT.S15A4C
import MoT.S08IK
import MoT.S33P1Def
import MoT.S33P3AC
import MoT.S15A51B
import MoT.Sk24Def
import MoT.Sk24tDef

/-!
# 24.N12, part A: measurability, and the integral against the bead with a tag

`lint_mark`: the integral against `Sk24.markBead`. `measurable_dilTag`: a Borel map which is `atTag` for a tag on the right bank.
`ae_mark`: a bead almost surely has its length, and a dilation does not change the lengths of its banks.
(`ringNo` and `ring_fin` are as in the join file `Sk24tJoinA`, which must not be imported here.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N12

open MoT.Anc MoT.For MoT.Sk24t MoT.Sk24

variable {γ : ℝ}

/-! ## Constants -/

theorem range_two (hγ : Zip.Range γ) : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_pos.2 two_pos).trans hγ.1, hγ.2⟩

theorem lamS_eq (hγ : Zip.Range γ) : γ / 2 * lamS γ = γ / 2 - cDr γ := by
  have := (range_two hγ).1.ne'
  unfold lamS cDr wedgeDrift
  field_simp
  ring

theorem lamS_pos (hγ : Zip.Range γ) : 0 < lamS γ := by
  have h0 := (range_two hγ).1
  have h2 := (range_two hγ).2
  unfold lamS wedgeDrift
  have : 0 < 2 - γ ^ 2 / 2 := by nlinarith
  positivity

theorem cDr_pos (hγ : Zip.Range γ) : 0 < cDr γ := by
  have h0 := (range_two hγ).1
  have h1 : √2 < γ := hγ.1
  have h3 : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (zero_le_two (α := ℝ))
    nlinarith [Real.sqrt_nonneg 2]
  unfold cDr wedgeDrift
  rw [← neg_div]
  exact div_pos (by linarith) h0

/-! ## The length as a kernel -/

theorem measurable_bank (γ : ℝ) (s : Side) : Measurable fun h : HField => bankTotal γ h s := by
  simp_rw [bankTotal_eq]
  exact (Measure.measurable_coe (measurable_const_mul _ measurableSet_Ioi)).comp (S33P1.measurable_qLen γ)

theorem qLen_props (γ : ℝ) (h : HField) : qLen γ h ({0}ᶜ : Set ℝ)ᶜ = 0 ∧ ∀ K, IsCompact K → K ⊆ {0}ᶜ → qLen γ h K < ⊤ := by
  unfold qLen qLenOn
  split_ifs with H
  · exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
  · simp

/-- A cut of the line without `0` into countably many sets which stay away from `0` and `∞`. -/
def ringNo (x : ℝ) : ℕ := if x = 0 then 0 else ⌊|x|⌋₊ + ⌊|x|⁻¹⌋₊

theorem measurable_ringNo : Measurable ringNo :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    ((Nat.measurable_floor.comp measurable_norm).add (Nat.measurable_floor.comp measurable_norm.inv))

theorem ring_fin (γ : ℝ) (h : HField) (n : ℕ) : qLen γ h (ringNo ⁻¹' {n}) < ⊤ := by
  have hsub : ringNo ⁻¹' {n} ⊆ ({0}ᶜ : Set ℝ)ᶜ ∪ (Metric.closedBall 0 ((n : ℝ) + 1) ∩ {x | ((n : ℝ) + 1)⁻¹ ≤ |x|}) := by
    intro x hx
    by_cases h0 : x = 0
    · exact Or.inl (by simp [h0])
    · right
      have hx' : ⌊|x|⌋₊ + ⌊|x|⁻¹⌋₊ = n := by
        have : ringNo x = n := hx
        rwa [ringNo, ite_eq_right h0] at this
      have hp : 0 < |x| := abs_pos.2 h0
      have h1 : |x| < n + 1 := (Nat.lt_floor_add_one _).trans_le (by
        have : ⌊|x|⌋₊ ≤ n := by omega
        have : (⌊|x|⌋₊ : ℝ) ≤ n := by exact_mod_cast this
        linarith)
      have h2 : |x|⁻¹ < n + 1 := (Nat.lt_floor_add_one _).trans_le (by
        have : ⌊|x|⁻¹⌋₊ ≤ n := by omega
        have : (⌊|x|⁻¹⌋₊ : ℝ) ≤ n := by exact_mod_cast this
        linarith)
      refine ⟨by simpa using h1.le, ?_⟩
      exact (inv_le_comm₀ (by positivity) hp).2 h2.le
  refine lt_of_le_of_lt ((measure_mono hsub).trans (measure_union_le _ _)) (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · rw [(qLen_props γ h).1]; exact ENNReal.zero_lt_top
  · refine (qLen_props γ h).2 _ ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_abs)) ?_
    rintro x ⟨-, hx⟩ h0
    have h0' : x = 0 := h0
    have : ((n : ℝ) + 1)⁻¹ ≤ 0 := by simpa [h0'] using hx
    exact absurd this (not_le.2 (by positivity))

theorem bank_right (γ : ℝ) (h : HField) : bankLen γ h .right = (qLen γ h).restrict (Ioi 0) := by
  unfold bankLen
  rw [show (fun x : ℝ => Side.right.sign * x) = id from funext fun x => by simp [Side.sign], Measure.map_id]

theorem measurable_mark (γ : ℝ) : Measurable fun h : HField => (bankLen γ h .right).map fun x => (h, x) := by
  obtain ⟨κ, h1, h2⟩ := S33P3A.exists_ker (S33P1.measurable_qLen γ) measurable_ringNo
  have h2 : ∀ k, κ k = qLen γ k := fun k => h2 k (ring_fin γ k)
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h3 : ∀ h : HField, (bankLen γ h .right).map (fun x => (h, x)) s = κ h (Prod.mk h ⁻¹' (s ∩ {q | 0 < q.2})) := fun h => by
    have m1 : Measurable fun x : ℝ => (h, x) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply m1 hs, bank_right, Measure.restrict_apply (m1 hs), h2]
    rfl
  simp only [h3]
  exact Kernel.measurable_kernel_prodMk_left (hs.inter (measurableSet_lt measurable_const measurable_snd))

theorem lint_mark (γ c : ℝ) {f : HField × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂markBead γ c = ∫⁻ h, ∫⁻ t in Ioi (0 : ℝ), f (h, t) ∂qLen γ h ∂beadMeasure γ c := by
  rw [markBead, Measure.lintegral_bind (measurable_mark γ).aemeasurable hf.aemeasurable]
  refine lintegral_congr fun h => ?_
  have m1 : Measurable fun t : ℝ => (h, t) := measurable_const.prodMk measurable_id
  rw [lintegral_map hf m1, bank_right]

/-! ## The chart with the tag at `e` -/

/-- A Borel map, equal to `atTag γ v` for `t > 0`. -/
def dilTag (γ v : ℝ) (q : HField × ℝ) : HField := chg γ hWin (mulChart ((Real.exp (Real.log q.2 - v) : ℝ) : ℂ)) q.1

theorem measurable_dilTag (γ v : ℝ) : Measurable (dilTag γ v) := by
  have m1 : Measurable fun q : HField × ℝ => (q.1, Real.log q.2 - v) :=
    measurable_fst.prodMk ((Real.measurable_log.comp measurable_snd).sub_const v)
  have h : dilTag γ v = (fun q : HField × ℝ => chg γ hWin (mulChart (Real.exp q.2 : ℝ)) q.1) ∘ fun q : HField × ℝ => (q.1, Real.log q.2 - v) := rfl
  rw [h]
  exact (S13K.measurable_dil γ).comp m1

theorem dilTag_eq (v : ℝ) (h : HField) {t : ℝ} (ht : 0 < t) : dilTag γ v (h, t) = atTag γ v (h, t) := by
  unfold dilTag atTag
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log ht]

theorem measurable_tagFld (γ a v : ℝ) : Measurable fun q : HField × ℝ => tagFld γ a v q.1 q.2 :=
  S08I.measurable_shiftBy ((S11ZG.measurable_add_fld _).comp measurable_fst) measurable_snd

/-! ## Lengths of the banks of the bead -/

theorem ae_reads (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) : ∀ᵐ h ∂beadMeasure γ c, LengthReadings γ h := by
  have h1 := ((MoT.Sk03.text_fields hγ).2.2.2.2.2.2.1 c hc).2
  filter_upwards [(MoT.Sk03.lem3_1 hγ).2.1 hWin {0}ᶜ _ (flatEdge_half isOpen_compl_singleton) h1] with h hh
  exact S15A51.readings (H := hh)

theorem bank_atTag {h : HField} (H : LengthReadings γ h) (v : ℝ) {t : ℝ} (ht : 0 < t) (s : Side) :
    bankTotal γ (atTag γ v (h, t)) s = bankTotal γ h s :=
  S15A4.bankTotal_dil H (mul_pos ht (Real.exp_pos _)) s

theorem ae_mark (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ q ∂markBead γ c, 0 < q.2 ∧ ∀ s, bankTotal γ (atTag γ 1 q) s = bankTotal γ q.1 s := by
  have h1 := ae_reads hγ hc
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have hS : MeasurableSet ({q : HField × ℝ | q.1 ∈ N} ∪ {q | q.2 ≤ 0}) :=
    (measurable_fst hNm).union (measurableSet_le measurable_snd measurable_const)
  refine ae_iff.2 (measure_mono_null (t := {q : HField × ℝ | q.1 ∈ N} ∪ {q | q.2 ≤ 0}) ?_ ?_)
  · intro q hq
    by_contra h2
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at h2
    exact hq ⟨h2.2, fun s => bank_atTag (by by_contra h3; exact h2.1 (hN h3)) 1 h2.2 s⟩
  · rw [← lintegral_indicator_one hS, lint_mark γ c (measurable_one.indicator hS)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with h hh
    refine (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_).trans lintegral_zero
    refine indicator_of_notMem ?_ _
    rintro (h3 | h3)
    · exact hh h3
    · exact absurd (mem_Ioi.1 ht) (not_lt.2 h3)

end MoT.S24N12
