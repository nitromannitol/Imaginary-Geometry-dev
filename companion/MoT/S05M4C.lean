import MoT.S03A4
import MoT.SrfGroup
import MoT.S03S2A
import MoT.Anc11Def

/-!
# 5.M4, part C: sizes and charts `z ↦ s z` for one good field (text 07-charts 112 to 136)

No probability: one field which is good for the area (`Sk03.AreaGood`) or for the length on the two rays (`Sk03.EdgeGood`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M4

open Anc

variable {γ : ℝ}

/-! ## The sizes in the words of Section 4 -/

theorem win_half : win (univ ∩ H) = hWin := by
  rw [univ_inter]
  exact TopologicalSpace.Opens.ext hWin.isOpen.interior_eq

theorem size_area (γ : ℝ) (h : HField) (a : ℝ) : Gauge.area.size γ univ h a = qArea γ h (Metric.ball 0 a) := by
  show qArea γ (restrictField (win (univ ∩ H)) h) (Metric.ball 0 a) = _
  rw [win_half, ← S03S2.chg_incl γ le_rfl, chg_id]

theorem size_len (γ : ℝ) (s : Side) (h : HField) (a : ℝ) : (Gauge.len s).size γ univ h a = bankLen γ h s (Ioc 0 a) := by
  have e : {x : ℝ | x ≠ 0 ∧ (x : ℂ) ∈ (univ : Set ℂ)} = {0}ᶜ := by ext x; simp
  show qLenOn γ {x : ℝ | x ≠ 0 ∧ (x : ℂ) ∈ (univ : Set ℂ)} h _ = _
  unfold bankLen qLen
  rw [e, Measure.restrict_apply measurableSet_Ioc, Measure.map_apply (measurable_const_mul _) (measurableSet_Ioc.inter measurableSet_Ioi)]
  congr 1
  ext x
  exact ⟨fun h => ⟨h, h.1⟩, fun h => h.1⟩

theorem size_disc (γ : ℝ) (h : PlaneField) (a : ℝ) : discSize γ univ h a = planeArea γ h (Metric.ball 0 a) := by
  unfold discSize planeArea deletedPlane
  rw [← compl_eq_univ_sdiff]

/-! ## The sizes in the chart `z ↦ s z` -/

theorem image_ball {s : ℂ} (hs : s ≠ 0) (a : ℝ) : mulChart s '' Metric.ball 0 a = Metric.ball 0 (‖s‖ * a) := by
  have h0 := norm_pos_iff.2 hs
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff] at hw ⊢
    show ‖s * w‖ < _
    rw [norm_mul]; gcongr
  · intro hz
    refine ⟨s⁻¹ * z, ?_, mul_inv_cancel_left₀ hs z⟩
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_inv, inv_mul_lt_iff₀ h0]; exact hz

theorem image_dom {s : ℂ} (hs : s ≠ 0) {U : Window} (hf : Conf (mulChart s) U U) (hf' : Conf (mulChart s⁻¹) U U) :
    mulChart s '' points U = points U :=
  Subset.antisymm (image_subset_iff.2 hf.maps) fun z hz => ⟨s⁻¹ * z, hf'.maps hz, mul_inv_cancel_left₀ hs z⟩

theorem qArea_dom {U : Window} {h : Fld U} (H : Sk03.AreaGood γ h) (B : Set ℂ) : qArea γ h B = qArea γ h (B ∩ points U) :=
  (measure_inter_conull H.lim.1).symm

/-- The area of a disk about the root, and the whole area, in the chart `z ↦ s z`. -/
theorem area_dil (hγ : γ ∈ Ioo 0 2) {U : Window} {h : Fld U} (H : Sk03.AreaGood γ h) {s : ℂ} (hs : s ≠ 0)
    (hf : Conf (mulChart s) U U) (hf' : Conf (mulChart s⁻¹) U U) :
    (∀ a, qArea γ (chg γ U (mulChart s) h) (Metric.ball 0 a) = qArea γ h (Metric.ball 0 (‖s‖ * a))) ∧
      qArea γ (chg γ U (mulChart s) h) univ = qArea γ h univ := by
  obtain ⟨H1, h1⟩ := S03A4.area_chart hγ H hf
  have hU : MeasurableSet (points U) := U.isOpen.measurableSet
  constructor
  · intro a
    rw [qArea_dom H1, h1 _ inter_subset_right (measurableSet_ball.inter hU),
      image_inter (show Function.Injective (mulChart s) from mul_right_injective₀ hs), image_ball hs, image_dom hs hf hf', ← qArea_dom H]
  · rw [qArea_dom H1, h1 _ inter_subset_right (MeasurableSet.univ.inter hU), univ_inter, image_dom hs hf hf', qArea_dom H univ, univ_inter]

theorem half_dil (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Sk03.AreaGood γ h) {s : ℝ} (hs : 0 < s) :
    (∀ a, qArea γ (chg γ hWin (mulChart s) h) (Metric.ball 0 a) = qArea γ h (Metric.ball 0 (s * a))) ∧
      qArea γ (chg γ hWin (mulChart s) h) univ = qArea γ h univ := by
  have h1 := area_dil hγ H (Complex.ofReal_ne_zero.2 hs.ne') (conf_mul_half hs) (by
    rw [← Complex.ofReal_inv]; exact conf_mul_half (inv_pos.2 hs))
  rwa [Complex.norm_real, Real.norm_of_nonneg hs.le] at h1

theorem flat0 : FlatEdge hWin {0}ᶜ :=
  ⟨isOpen_compl_singleton, fun _ _ => ⟨1, one_pos, inter_comm _ _⟩⟩

theorem chart_half {s : ℝ} (hs : 0 < s) : EdgeChart (mulChart s) hWin hWin {0}ᶜ {0}ᶜ fun t => s * t := by
  refine ⟨conf_mul_half hs, flat0, fun t ht => ⟨mul_ne_zero hs.ne' ht, ?_⟩⟩
  have h : Tendsto (mulChart s) (𝓝 (t : ℂ)) (𝓝 (mulChart s t)) := (continuous_const.mul continuous_id).tendsto _
  have e : mulChart s t = ((s * t : ℝ) : ℂ) := by unfold mulChart; push_cast; rfl
  rw [e] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem bank_edge (γ : ℝ) (k : HField) (t : Side) (b : ℝ) : bankLen γ k t (Ioc 0 b) = edgeLen γ {0}ᶜ k {x | t.sign * x ∈ Ioc 0 b} := by
  unfold bankLen qLen
  rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 (fun x hx => hx.1), Measure.map_apply (measurable_const_mul _) measurableSet_Ioc,
    edgeLen_half]
  rfl

/-- The length of a bank up to the distance `a` in the chart `z ↦ s z`. -/
theorem len_dil (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Sk03.EdgeGood γ {0}ᶜ h) {s : ℝ} (hs : 0 < s) (t : Side) (a : ℝ) :
    bankLen γ (chg γ hWin (mulChart s) h) t (Ioc 0 a) = bankLen γ h t (Ioc 0 (s * a)) := by
  obtain ⟨-, -, -, h1⟩ := S03A4.edge_chart hγ flat0 H (chart_half hs)
  rw [bank_edge, bank_edge, h1 {x | t.sign * x ∈ Ioc 0 a} (fun x hx h0 => ?_) (measurable_const_mul t.sign measurableSet_Ioc)]
  · congr 1
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨y, ⟨h2, h3⟩, rfl⟩
      rw [mul_left_comm]
      exact ⟨mul_pos hs h2, by gcongr⟩
    · rintro ⟨h2, h3⟩
      refine ⟨s⁻¹ * x, ⟨?_, ?_⟩, mul_inv_cancel_left₀ hs.ne' x⟩
      · rw [mul_left_comm]; exact mul_pos (inv_pos.2 hs) h2
      · rw [mul_left_comm, inv_mul_le_iff₀ hs]; exact h3
  · rw [mem_singleton_iff.1 h0] at hx
    simp at hx

/-! ## Two dilations -/

theorem rescale_eq (γ ε : ℝ) {U : Window} (h : Fld U) : rescale γ ε 0 h = chg γ U (mulChart ε) h := by
  unfold rescale shift
  refine DFunLike.ext _ _ fun φ => ?_
  show chg γ U (mulChart ε) h φ + regular U (fun _ => (0 : ℝ)) φ = _
  rw [S03S2.reg_apply (by exact locallyIntegrableOn_const 0)]
  simp

theorem mul_comp (a b : ℂ) : mulChart a ∘ mulChart b = mulChart (a * b) := funext fun z => (mul_assoc a b z).symm

theorem chg_mul_mul (γ : ℝ) {U : Window} {a b : ℂ} (ha : Conf (mulChart a) U U) (hb : Conf (mulChart b) U U) (h : Fld U) :
    chg γ U (mulChart b) (chg γ U (mulChart a) h) = chg γ U (mulChart (a * b)) h := by
  rw [chg_comp γ ha hb, mul_comp]

end MoT.S05M4
