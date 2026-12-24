import IGBlueprint.Lib.N79_1FedNbr
import IGBlueprint.Lib.N28_1FinRadGood

/-!
# `follows_edge` of node 79.1: the chart reads the path

`chart_path`: where the path of the cap stays in a chart, the image is the path of the reference line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {p : PairParameters} {I : AnnularCut} {o : Opening} {x x' δ' T t₁ t₂ : ℝ} {r : Radial} {s D τ : ℝ≥0} {A : Curve} {Pt : ℝ≥0 → ℂ}
  {Υ : ℂ → ℂ}

/-- What is used of the path of the cap up to the time `D`. -/
def NearAll (o : Opening) (r : Radial) (s D : ℝ≥0) : Prop := ∀ v ≤ D,
  ‖zP o r s v‖ < o.R ∧ 0 ≤ (zP o r s v).im ∧ ((radialCoverTip (r.rest s).W v).im = 0 → (zP o r s v).im = 0) ∧
      o.f (zP o r s v) = (r.rest s).tip v ∧ capT o (zP o r s v) = radialCoverTip (r.rest s).W v ∧
      0 ≤ (radialCoverTip (r.rest s).W v).im

/-- The tips after the time `s`. -/
theorem tip_after (hA : AllGen r.W) (v : ℝ≥0) : r.inv s ((r.rest s).tip v) = radialTip r.W (s + v) ∧
    (0 < (radialCoverTip (r.rest s).W v).im → 0 < (radialCoverTip r.W (s + v)).im) := by
  have h0 : 0 ≤ (radialCoverTip (r.rest s).W v).im := N23_1Fin.radialCoverTip_im_nonneg' hA s v
  have hS : AllGen (r.rest s).W := N28_1Fin.allGen_shift hA s
  obtain ⟨-, -, -, h1, -, h2, -⟩ := N23_1.radialCoverInv_spec hA.cont (hA.gen0 s)
  have e := tip_step hA (s := s) v
  refine ⟨?_, fun h => by rw [e]; exact h1 h⟩
  have h3 := h2 _ h0
  rw [← e, N23_1.radialCoverTip_exp hA.cont (hA.gen0 _), N23_1.radialCoverTip_exp hS.cont (hS.gen0 _)] at h3
  exact h3.symm

/-- **The chart reads the path.** -/
theorem chart_path (hI : I.marked) (ht : TipRead I) (hA : AllGen r.W) (hz : 0 < o.z.im) (hP : Rp I x r A τ Pt) (hn : NearAll o r s D)
    (hc : IsCht p I r s o Υ x' δ') (hT : 0 < T) (h0 : 0 ≤ t₁) (h12 : t₁ < t₂) (hD : T * t₂ ≤ D) (hτ : s + T * t₂ ≤ τ)
    (hin : ∀ u ∈ Icc t₁ t₂, zP o r s (T * u).toNNReal ∈ ball (x' : ℂ) δ') (hcont : ContinuousOn (fun u : ℝ => zP o r s (T * u).toNNReal) (Icc t₁ t₂)) :
    EqOn (fun u : ℝ => -Complex.I * Υ (zP o r s (T * u).toNNReal)) (fun u : ℝ => Pt (s + (T * u).toNNReal)) (Icc t₁ t₂) := by
  have hS : AllGen (r.rest s).W := N28_1Fin.allGen_shift hA s
  have htimes : ∀ u ∈ Icc t₁ t₂, 0 ≤ T * u ∧ (T * u).toNNReal ≤ D ∧ s + (T * u).toNNReal ≤ τ := fun u hu => by
    have a : 0 ≤ T * u := mul_nonneg hT.le (h0.trans hu.1)
    have b : T * u ≤ T * t₂ := mul_le_mul_of_nonneg_left hu.2 hT.le
    refine ⟨a, Real.toNNReal_le_iff_le_coe.2 (b.trans hD), ?_⟩
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ a]; linarith
  set E : Set ℝ := {u | u ∈ Icc t₁ t₂ ∧ ‖radialTip (r.rest s).W (T * u).toNNReal‖ < 1} with hE
  have h1 : EqOn (fun u : ℝ => -Complex.I * Υ (zP o r s (T * u).toNNReal)) (fun u : ℝ => Pt (s + (T * u).toNNReal)) E := by
    rintro u ⟨hu, hu1⟩
    obtain ⟨a1, a2, a3⟩ := htimes u hu
    set v := (T * u).toNNReal
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hn v a2
    have him : 0 < (radialCoverTip (r.rest s).W v).im := by
      rw [tip_norm (fun t => N23_1.radialCoverTip_exp hS.cont (hS.gen0 t))] at hu1
      by_contra h
      have := Real.one_le_exp (show 0 ≤ -(radialCoverTip (r.rest s).W v).im by linarith)
      linarith
    obtain ⟨c1, c2⟩ := tip_after hA (s := s) v
    have hzim : 0 < (zP o r s v).im := by
      refine (norm_f_iff hz (fun h => ?_)).1 (by rw [b4]; exact hu1)
      have h3 : zP o r s v = star o.z := sub_eq_zero.1 h
      have h4 : (zP o r s v).im = -o.z.im := by rw [h3]; exact Complex.conj_im _
      linarith
    obtain ⟨d1, d2, d3⟩ := hc.read _ (hin u hu) hzim
    have hn1 : ‖radialTip r.W (s + v)‖ < 1 := by
      rw [tip_norm (fun t => N23_1.radialCoverTip_exp hA.cont (hA.gen0 t))]
      exact Real.exp_lt_one_iff.2 (by linarith [c2 him])
    obtain ⟨e1, e2, e3⟩ := hP.ins _ a3 (hP.bd _ a3 hn1)
    refine strip_point hI ht d1 e1 ?_ ?_
    · rw [d2, b4, c1, e2]
    · rw [d3, b5, ← tip_step hA, e3]
  refine h1.of_subset_closure ?_ ?_ (fun u hu => hu.1) ?_
  · exact continuousOn_const.mul (hc.cht.diff.continuousOn.comp hcont hin)
  · refine hP.cont.comp (f := fun u : ℝ => s + (T * u).toNNReal) (by fun_prop) fun u hu => ⟨zero_le, (htimes u hu).2.2⟩
  · have hD0 : 0 < D := by
      have : 0 < T * t₂ := mul_pos hT (h0.trans_lt h12)
      exact_mod_cast this.trans_le hD
    rw [← closure_Ioo h12.ne]
    refine closure_minimal (fun u hu => ?_) isClosed_closure
    obtain ⟨a1, a2, a3⟩ := htimes u (Ioo_subset_Icc_self hu)
    set k : ℝ≥0 → ℝ := fun v => (v : ℝ) / T with hk
    have hkc : Continuous k := NNReal.continuous_coe.div_const _
    have hku : k (T * u).toNNReal = u := by
      show ((T * u).toNNReal : ℝ) / T = u
      rw [Real.coe_toNNReal _ a1]; field_simp
    have hd := dense_in hS hD0 (⟨zero_le, a2⟩ : (T * u).toNNReal ∈ Icc 0 D)
    have hO : IsOpen (k ⁻¹' Ioo t₁ t₂) := isOpen_Ioo.preimage hkc
    have h2 := hO.inter_closure ⟨show k _ ∈ Ioo t₁ t₂ by rw [hku]; exact hu, hd⟩
    rw [← hku]
    refine map_mem_closure hkc h2 ?_
    rintro v ⟨hv1, -, hv2⟩
    refine ⟨Ioo_subset_Icc_self hv1, ?_⟩
    have : (T * k v).toNNReal = v := by
      show (T * ((v : ℝ) / T)).toNNReal = v
      rw [mul_div_cancel₀ _ hT.ne', Real.toNNReal_coe]
    rw [this]; exact hv2

end IGBlueprint.Lib.N79_1Fed
