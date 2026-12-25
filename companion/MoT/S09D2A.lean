import IGBlueprint.Lib.N29_7FinSlit
import MoT.S05M6
import MoT.SrfGroup
import MoT.S03S2A
import MoT.Anc11Def
import MoT.SrfOpen

/-!
# Pieces 9d2 and 9e, part A: dilations of a bead and its area
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09D2

open Anc

variable {γ : ℝ}

/-! ## Dilations -/

/-- The dilation `z ↦ s z` as a change of chart. -/
def dl (γ s : ℝ) (h : HField) : HField := chg γ hWin (mulChart (s : ℂ)) h

theorem dl_dl {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : HField) : dl γ s (dl γ t h) = dl γ (t * s) h := by
  unfold dl
  rw [chg_comp γ (conf_mul_half ht) (conf_mul_half hs)]
  congr 1; funext z; simp [mulChart, mul_assoc]

theorem dl_one (h : HField) : dl γ 1 h = h := by
  unfold dl
  conv_rhs => rw [← chg_id γ h]
  congr 1; funext z; simp [mulChart]

theorem of_eq_iff (h h' : HField) : Bead.of γ h = Bead.of γ h' ↔ ∃ s : ℝ, 0 < s ∧ h' = dl γ s h := by
  refine (DBead.mk_eq_iff γ _ _).trans ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, congrArg Prod.fst e⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, Prod.ext e (funext fun i => i.elim0)⟩⟩

theorem measurable_dl (γ : ℝ) : Measurable fun q : HField × ℝ => dl γ (Real.exp q.2) q.1 :=
  S05M6.measurable_chg_family γ (F := fun (u : ℝ) => mulChart ((Real.exp u : ℝ) : ℂ)) (fun u => conf_mul_half (Real.exp_pos u))
    fun z _ => (Complex.measurable_ofReal.comp Real.measurable_exp).mul_const z

/-! ## The area outside the window, and in a dilated chart -/

theorem qArea_compl {U : Window} (h : Fld U) : qArea γ h (points U)ᶜ = 0 := by
  unfold qArea
  split_ifs with H
  · exact H.choose_spec.1
  · simp

theorem qArea_inter {U : Window} (h : Fld U) (B : Set ℂ) : qArea γ h B = qArea γ h (B ∩ points U) := by
  refine le_antisymm ?_ (measure_mono inter_subset_left)
  calc qArea γ h B ≤ qArea γ h (B ∩ points U ∪ (points U)ᶜ) := measure_mono fun z hz => by
        by_cases h : z ∈ points U
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr h
    _ ≤ _ := (measure_union_le _ _).trans (by rw [qArea_compl, add_zero])

theorem mem_half {z : ℂ} : z ∈ points hWin ↔ 0 < z.im := Iff.rfl

/-- The area of `h` follows the dilations. This is all that the gauge needs of 3.1; it holds for `AreaReadings` and for `Sk03.AreaGood`. -/
def Rule (γ : ℝ) (h : HField) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ B ⊆ points hWin, MeasurableSet B → qArea γ (dl γ s h) B = qArea γ h (mulChart (s : ℂ) '' B)

theorem rule_of_readings {h : HField} (H : AreaReadings γ h) : Rule γ h := fun _ hs B hB hm => H.chart hWin _ (conf_mul_half hs) B hB hm

theorem area_dl {h : HField} (H : Rule γ h) {s : ℝ} (hs : 0 < s) :
    qArea γ (dl γ s h) univ = qArea γ h univ ∧ ∀ r : ℝ, qArea γ (dl γ s h) (Metric.ball 0 r) = qArea γ h (Metric.ball 0 (s * r)) := by
  have hc := conf_mul_half hs
  have key : ∀ B : Set ℂ, MeasurableSet B → qArea γ (dl γ s h) B = qArea γ h (mulChart s '' (B ∩ points hWin)) := fun B hB => by
    rw [qArea_inter]
    exact H s hs _ inter_subset_right (hB.inter hWin.isOpen.measurableSet)
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have him : ∀ B : Set ℂ, mulChart s '' (B ∩ points hWin) = {z | (s : ℂ)⁻¹ * z ∈ B} ∩ points hWin := by
    intro B; ext z
    constructor
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      refine ⟨?_, hc.maps hw'⟩
      show (s : ℂ)⁻¹ * (s * w) ∈ B
      rwa [inv_mul_cancel_left₀ hs0]
    · rintro ⟨h1, h2⟩
      refine ⟨(s : ℂ)⁻¹ * z, ⟨h1, ?_⟩, mul_inv_cancel_left₀ hs0 z⟩
      have h2' : 0 < z.im := h2
      show 0 < ((s : ℂ)⁻¹ * z).im
      rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]; positivity
  refine ⟨?_, fun r => ?_⟩
  · rw [key _ MeasurableSet.univ, him, qArea_inter h univ]; simp
  · rw [key _ measurableSet_ball, him, qArea_inter h (Metric.ball 0 (s * r))]
    congr 2; ext z
    simp only [mem_ofPred_eq, mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    rw [inv_mul_lt_iff₀ hs]

theorem size_eq (h : HField) (r : ℝ) : Gauge.area.size γ univ h r = qArea γ h (Metric.ball 0 r) := by
  have e : ∀ V : Window, V = hWin → qArea γ (restrictField V h) = qArea γ h := by
    rintro V rfl
    rw [← S03S2.chg_incl γ le_rfl h, chg_id]
  have hw : win (univ ∩ H) = hWin := by
    refine TopologicalSpace.Opens.ext ?_
    show interior (univ ∩ H) = _
    rw [univ_inter]
    exact hWin.isOpen.interior_eq
  show qArea γ (restrictField (win (univ ∩ H)) h) (Metric.ball 0 r) = _
  rw [e _ hw]

end MoT.S09D2
