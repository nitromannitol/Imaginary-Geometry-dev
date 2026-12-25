import MoT.S33P1C

/-!
# 24.N9a, part C: the lengths under `z ↦ -1/z`, and measurability of the integral over the marked point
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N9A

open MoT.Anc MoT.For MoT.S03F1

variable {γ : ℝ}

/-- `h ∘ (-1/z) + Q log|(-1/z)'|`. -/
def inv (γ : ℝ) (h : HField) : HField := chg γ hWin (fun z => -1 / z) h

theorem measurable_inv : Measurable (inv γ) := measurable_chg γ S03F3.conf_inv

theorem edge_inv : EdgeChart (fun z => -1 / z) hWin hWin {0}ᶜ {0}ᶜ fun x => -x⁻¹ := by
  refine ⟨S03F3.conf_inv, S33P1.flat_half S33P1.open_zero, fun x hx => ⟨neg_ne_zero.2 (inv_ne_zero hx), ?_⟩⟩
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  have h1 : ContinuousAt (fun z : ℂ => -1 / z) x := continuousAt_const.div continuousAt_id hx'
  have h2 : -1 / (x : ℂ) = ((-x⁻¹ : ℝ) : ℂ) := by push_cast; rw [neg_div, one_div]
  rw [← h2]
  exact h1.tendsto.mono_left nhdsWithin_le_nhds

/-- The length of the reversed disk. -/
theorem len_inv (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Sk03.EdgeGood γ {0}ᶜ h) : qLen γ (inv γ h) = (qLen γ h).map fun x => -x⁻¹ := by
  have hm : Measurable fun x : ℝ => -x⁻¹ := measurable_id.inv.neg
  obtain ⟨-, -, H1, H2⟩ := S03A4.edge_chart hγ (S33P1.flat_half S33P1.open_zero) H edge_inv
  have z1 : qLen γ h {0} = 0 := by have := H.lim.1; rwa [S33P1.edgeLen_zero, compl_compl] at this
  have z2 : qLen γ (inv γ h) {0} = 0 := by have := H1.lim.1; rwa [S33P1.edgeLen_zero, compl_compl] at this
  have n1 : ∀ B, qLen γ h (B ∩ {0}ᶜ) = qLen γ h B := fun B => measure_inter_conull (by rw [compl_compl]; exact z1)
  have n2 : ∀ B, qLen γ (inv γ h) (B ∩ {0}ᶜ) = qLen γ (inv γ h) B := fun B => measure_inter_conull (by rw [compl_compl]; exact z2)
  ext B hB
  rw [Measure.map_apply hm hB, ← n1, ← n2]
  have h3 := H2 (B ∩ {0}ᶜ) inter_subset_right (hB.inter (measurableSet_singleton 0).compl)
  rw [S33P1.edgeLen_zero, S33P1.edgeLen_zero] at h3
  refine h3.trans (congrArg _ ?_)
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    refine ⟨?_, neg_ne_zero.2 (inv_ne_zero hx0)⟩
    show -(-x⁻¹)⁻¹ ∈ B
    rwa [inv_neg, inv_inv, neg_neg]
  · rintro ⟨hy, hy0⟩
    exact ⟨-y⁻¹, ⟨hy, neg_ne_zero.2 (inv_ne_zero hy0)⟩, by simp only [inv_neg, inv_inv, neg_neg]⟩

/-- Almost every disk has a good finite length. -/
theorem ae_good (hγ : γ ∈ Ioo 0 2) : ∀ᵐ h ∂diskField γ 2, Sk03.EdgeGood γ {0}ᶜ h ∧ qLen γ h {0} = 0 ∧ qLen γ h univ < ⊤ := by
  filter_upwards [S33P1.ae_disk hγ, ((S04C1.tails hγ).2.1 _ (S33P1.drift_pos hγ)).1] with h h1 h2
  have z1 : qLen γ h {0} = 0 := by have := h1.1.lim.1; rwa [S33P1.edgeLen_zero, compl_compl] at this
  refine ⟨h1.1, z1, ?_⟩
  have h3 := h2.2.2
  simp only [bankTotal_eq] at h3
  rw [← measure_add_measure_compl (measurableSet_singleton (0 : ℝ)), z1, zero_add, ← S33P1.ray_union]
  exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨(h3 .left).2, (h3 .right).2⟩)

/-- The integral over the marked point is measurable. -/
theorem aem_len (hγ : γ ∈ Ioo 0 2) {F : HField × ℝ → ℝ≥0∞} (hF : Measurable F) {T : Set ℝ} (hT : MeasurableSet T) :
    AEMeasurable (fun h => ∫⁻ x in T, F (h, x) ∂qLen γ h) (diskField γ 2) := by
  obtain ⟨κ, h1, h2⟩ := S03A12.exists_kernel (μ := diskField γ 2) (S33P1.measurable_qLen γ) (T := univ) (D := fun n : ℕ => if n = 0 then univ else ∅)
    (fun n => by split_ifs <;> simp) (fun a b hab => by
      show Disjoint _ _
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun hb => hab (ha.trans hb.symm)
        simp [hb]
      · simp [ha]) (eq_univ_of_forall fun x => mem_iUnion.2 ⟨0, by simp⟩) (ae_of_all _ fun h => by simp)
    fun n => (ae_good hγ).mono fun h hh => (measure_mono (subset_univ _)).trans_lt hh.2.2
  refine ⟨fun h => ∫⁻ x, T.indicator (fun x => F (h, x)) x ∂κ h, ?_, h2.mono fun h hh => ?_⟩
  · have : Measurable fun q : HField × ℝ => T.indicator (fun x => F (q.1, x)) q.2 := by
      have := hF.indicator (hT.preimage (measurable_snd (α := HField)))
      exact this
    exact this.lintegral_kernel_prod_right'
  · simp only [hh]; rw [lintegral_indicator hT]

theorem measurable_mvd : Measurable fun q : HField × ℝ => chg γ hWin (affChart 1 q.2) q.1 := by
  refine S05M6.measurable_chg_family γ (F := fun c : ℝ => affChart 1 c) (fun c => (S35S4B.confOnto_aff c one_pos).conf) fun z _ => ?_
  unfold affChart
  fun_prop

end MoT.S24N9A
