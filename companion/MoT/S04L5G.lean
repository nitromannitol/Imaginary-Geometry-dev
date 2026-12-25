import MoT.S04L5C
import MoT.S03A6B

/-!
# 4.L5, part G: the length of a bank is a size, `λ = γ/2`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04L5

open Anc S04L4 S03S2

variable {γ : ℝ}

theorem flat0 : FlatEdge hWin {0}ᶜ := ⟨isOpen_compl_singleton, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩

theorem qLen_eq (γ : ℝ) (h : HField) : qLen γ h = edgeLen γ {0}ᶜ h := (edgeLen_half γ _ h).symm

theorem sign_cases (s : Side) : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]

theorem ray_sub (s : Side) : s.ray ⊆ ({0}ᶜ : Set ℝ) := by
  rintro x hx (h : x = 0)
  have hx' : 0 < s.sign * x := hx
  rw [h, mul_zero] at hx'; exact lt_irrefl _ hx'

theorem measurableSet_ray (s : Side) : MeasurableSet s.ray := measurableSet_lt measurable_const (measurable_const_mul _)

theorem bankLen_apply (γ : ℝ) (h : HField) (s : Side) {B : Set ℝ} (hB : MeasurableSet B) (hB0 : B ⊆ Ioi 0) :
    bankLen γ h s B = qLen γ h ((fun x => s.sign * x) ⁻¹' B) := by
  unfold bankLen
  rw [Measure.restrict_apply hB, inter_eq_left.2 hB0, Measure.map_apply (measurable_const_mul _) hB]

theorem measurable_bankLen (γ : ℝ) (s : Side) : Measurable fun h : HField => bankLen γ h s := by
  have h1 : Measurable (edgeLen γ {0}ᶜ : HField → Measure ℝ) := ((MoT.S03A2M.choice_borel γ).2 hWin {0}ᶜ flat0).1
  have h2 : Measurable (qLen γ) := by rwa [show qLen γ = edgeLen γ {0}ᶜ from funext (qLen_eq γ)]
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have e : (fun h : HField => bankLen γ h s B) = fun h => qLen γ h ((fun x => s.sign * x) ⁻¹' (B ∩ Ioi 0)) := by
    funext h
    unfold bankLen
    rw [Measure.restrict_apply hB, Measure.map_apply (measurable_const_mul _) (hB.inter measurableSet_Ioi)]
  rw [e]
  exact (Measure.measurable_coe (measurable_const_mul _ (hB.inter measurableSet_Ioi))).comp h2

theorem rad_eq (γ : ℝ) {f : C(ℝ, ℝ)} (hf : Tme f) (Y : HField) :
    radField γ f Y = latField γ Y + regular hWin fun z => f (Real.log ‖z‖) := by
  have hl : LocallyIntegrable fun z : ℂ => (0 : ℝ) - Q γ * Real.log ‖z‖ := (locallyIntegrable_const (0 : ℝ)).sub (loc_log.smul (Q γ))
  show Y + regular hWin (fun z => f (Real.log ‖z‖) - Q γ * Real.log ‖z‖) = Y + regular hWin (fun z => 0 - Q γ * Real.log ‖z‖) + _
  rw [add_assoc, ← reg_add (hl.locallyIntegrableOn _) (hf.locallyIntegrableOn _)]
  congr 2; funext z; ring

/-- Additions, for one good field. -/
theorem len_weyl (hγ : γ ∈ Ioo 0 2) (s : Side) {Y : HField} (hY : Sk03.EdgeGood γ {0}ᶜ (latField γ Y)) {f : C(ℝ, ℝ)} (hf : Tme f) :
    Sk03.EdgeGood γ {0}ᶜ (radField γ f Y : HField) ∧
    bankLen γ (radField γ f Y) s = (bankLen γ (latField γ Y) s).withDensity fun r => ENNReal.ofReal (Real.exp (γ / 2 * f (Real.log r))) := by
  have hu : ContinuousOn (fun z : ℂ => f (Real.log ‖z‖)) (points hWin ∪ onLine {0}ᶜ) := (log_cont f).mono half_edge
  obtain ⟨H1, H2⟩ := MoT.Sk03.A2d_of hγ flat0 hY hu
  rw [← rad_eq γ hf] at H1 H2
  refine ⟨H1, ?_⟩
  have hg : Measurable fun r : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * f (Real.log r))) :=
    ((f.continuous.measurable.comp Real.measurable_log).const_mul _).exp.ennreal_ofReal
  have hs : Measurable fun x : ℝ => s.sign * x := measurable_const_mul _
  have e : (fun x : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * f (Real.log ‖(x : ℂ)‖)))) =
      fun x => ENNReal.ofReal (Real.exp (γ / 2 * f (Real.log (s.sign * x)))) := by
    funext x
    rw [Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
    rcases sign_cases s with h | h <;> rw [h]
    · rw [one_mul]
    · rw [neg_one_mul, Real.log_neg_eq_log]
  unfold bankLen
  rw [qLen_eq, H2, e, ← qLen_eq, ← restrict_withDensity measurableSet_Ioi]
  congr 1
  ext B hB
  rw [Measure.map_apply hs hB, withDensity_apply _ (hs hB), withDensity_apply _ hB, setLIntegral_map hB hg hs]

theorem dil_ray (s : Side) (T : ℝ) : (fun x : ℝ => Real.exp T * x) '' s.ray = s.ray := by
  have h : ∀ T : ℝ, ∀ x ∈ s.ray, Real.exp T * x ∈ s.ray := fun T x (hx : 0 < s.sign * x) => by
    show 0 < s.sign * (Real.exp T * x)
    rw [mul_left_comm]; exact mul_pos (Real.exp_pos T) hx
  refine Subset.antisymm (image_subset_iff.2 (h T)) fun x hx => ⟨Real.exp (-T) * x, h (-T) x hx, ?_⟩
  show Real.exp T * (Real.exp (-T) * x) = x
  rw [← mul_assoc, ← Real.exp_add]; simp

theorem edge_dil (T : ℝ) : EdgeChart (mulChart (Real.exp T)) hWin hWin {0}ᶜ {0}ᶜ fun x => Real.exp T * x := by
  refine ⟨conf_mul_half (Real.exp_pos T), flat0, fun x hx => ⟨mul_ne_zero (Real.exp_pos T).ne' hx, ?_⟩⟩
  have h : Continuous (mulChart ((Real.exp T : ℝ) : ℂ)) := continuous_const.mul continuous_id
  have := (h.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := points hWin))
  rwa [show mulChart ((Real.exp T : ℝ) : ℂ) (x : ℂ) = ((Real.exp T * x : ℝ) : ℂ) from (Complex.ofReal_mul _ _).symm] at this

/-- Change of chart, for one good field. -/
theorem len_chart (hγ : γ ∈ Ioo 0 2) (s : Side) {h : HField} (H : Sk03.EdgeGood γ {0}ᶜ h) (T a : ℝ) :
    bankLen γ (chg γ hWin (mulChart (Real.exp T)) (shift h (-a))) s univ =
      ENNReal.ofReal (Real.exp (-(γ / 2 * a))) * bankLen γ h s univ := by
  have key := MoT.Sk03.A2d_of hγ flat0 H (u := fun _ => -a) continuousOn_const
  obtain ⟨H1, h1⟩ : Sk03.EdgeGood γ {0}ᶜ (shift h (-a)) ∧ edgeLen γ {0}ᶜ (shift h (-a)) = _ := key
  obtain ⟨-, -, -, h2⟩ := MoT.S03A4.edge_chart hγ flat0 H1 (edge_dil T)
  have e : ∀ k : HField, bankLen γ k s univ = edgeLen γ {0}ᶜ k s.ray := fun k => by rw [← qLen_eq]; exact bankTotal_eq γ k s
  rw [e, e, h2 _ (ray_sub s) (measurableSet_ray s), dil_ray, h1, withDensity_apply _ (measurableSet_ray s), setLIntegral_const, mul_neg]

theorem edge_lat (γ : ℝ) : LocGFF hWin ((gaussField hWin latH).map (latField γ)) ∧ LocGFFEdge hWin {0}ᶜ ((gaussField hWin latH).map (latField γ)) :=
  half_rad γ (P := gaussField hWin latH) (h := id) measurable_id.aemeasurable (by rw [Measure.map_id])
    (X := fun _ _ => (0 : ℝ)) (fun _ => measurable_const) (ae_of_all _ fun _ => continuous_const)

/-- **The length of a bank is a size.** -/
theorem size_len (hγ : γ ∈ Ioo 0 2) (s : Side) : Size γ (γ / 2) hWin latH fun h => bankLen γ h s := by
  have hgood : ∀ᵐ Y ∂gaussField hWin latH, Sk03.EdgeGood γ {0}ᶜ (latField γ Y) :=
    ae_of_ae_map (measurable_latField γ).aemeasurable (MoT.Sk03.A2b_of hγ flat0 (edge_lat γ).2)
  refine ⟨half_pos hγ.1, measurable_bankLen γ s, hgood.mono fun Y hY f hf => (len_weyl hγ s hY hf).2,
    hgood.mono fun Y hY f hf T a => len_chart hγ s (len_weyl hγ s hY hf).1 T a, 1, one_pos, le_rfl, ?_⟩
  obtain ⟨C, hC, h⟩ := (MoT.S03A6B.band_moments hγ).2.2
  refine ⟨C, hC, fun x => ?_⟩
  simp only [ENNReal.rpow_one]
  exact h s x

/-- What the class gives for the length of a bank. -/
theorem ae_rad_len (hγ : γ ∈ Ioo 0 2) {μ : Measure HField} (hμ : LocGFFEdge hWin {0}ᶜ μ) : ∀ᵐ h ∂μ, ∀ s : Side,
    bankLen γ h s (Iic 0) = 0 ∧ (∀ x, bankLen γ h s {x} = 0) ∧ ∀ a b : ℝ, 0 < a → a < b → 0 < bankLen γ h s (Ioo a b) := by
  filter_upwards [(S03A5.diffuse_support hγ).2 hWin {0}ᶜ μ flat0 hμ] with h h3 s
  rw [← qLen_eq] at h3
  have hs2 : s.sign * s.sign = 1 := by rcases sign_cases s with e | e <;> rw [e] <;> norm_num
  have h0 : bankLen γ h s (Iic 0) = 0 := by
    unfold bankLen
    rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Ioc_self, measure_empty]
  refine ⟨h0, fun x => ?_, fun a b ha hab => ?_⟩
  · rcases le_or_gt x 0 with hx | hx
    · exact measure_mono_null (singleton_subset_iff.2 hx) h0
    · rw [bankLen_apply γ h s (measurableSet_singleton x) (singleton_subset_iff.2 hx)]
      refine measure_mono_null (fun y (hy : s.sign * y = x) => ?_) (h3.1 (s.sign * x))
      show y = s.sign * x
      rw [← hy, ← mul_assoc, hs2, one_mul]
  · rw [bankLen_apply γ h s measurableSet_Ioo fun x hx => ha.trans hx.1]
    refine h3.2 _ (fun y (hy : s.sign * y ∈ Ioo a b) => ray_sub s (show 0 < s.sign * y from ha.trans hy.1))
      (isOpen_Ioo.preimage (continuous_const.mul continuous_id)) ⟨s.sign * ((a + b) / 2), ?_⟩
    show s.sign * (s.sign * ((a + b) / 2)) ∈ Ioo a b
    rw [← mul_assoc, hs2, one_mul]
    constructor <;> linarith

end MoT.S04L5
