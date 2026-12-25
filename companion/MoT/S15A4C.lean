import MoT.S15A4B
import MoT.S13P1

/-!
# 15.A41, part C: the proof
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A4

open MoT.Anc MoT.Sk15

variable {γ : ℝ}

/-- The length of a bank is the same in all dilated charts. -/
theorem bankTotal_dil {h : HField} (H : LengthReadings γ h) {a : ℝ} (ha : 0 < a) (s : Side) :
    bankTotal γ (chg γ hWin (mulChart a) h) s = bankTotal γ h s := by
  have hs : s.ray ⊆ ({0}ᶜ : Set ℝ) := fun x hx h0 => by
    have : 0 < s.sign * x := hx
    rw [show x = 0 from h0, mul_zero] at this; exact lt_irrefl _ this
  have hm : MeasurableSet s.ray := (measurable_const_mul _ measurableSet_Ioi : MeasurableSet ((fun x : ℝ => s.sign * x) ⁻¹' Ioi 0))
  rw [bankTotal_eq, bankTotal_eq]
  refine (H.chart (mulChart a) (conf_mul_half ha) {0}ᶜ isOpen_compl_singleton (fun x => a * x) (fun x hx => ⟨mul_ne_zero ha.ne' hx, ?_⟩)
    s.ray hs hm).trans (congrArg _ ?_)
  · have h1 : Continuous (mulChart (a : ℂ)) := continuous_const.mul continuous_id
    have h2 := (h1.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := points hWin))
    rwa [show mulChart (a : ℂ) (x : ℂ) = ((a * x : ℝ) : ℂ) by simp [mulChart]] at h2
  · refine Subset.antisymm ?_ fun x hx => ⟨a⁻¹ * x, ?_, mul_inv_cancel_left₀ ha.ne' x⟩
    · rintro _ ⟨x, hx, rfl⟩
      show 0 < s.sign * (a * x)
      rw [mul_left_comm]; exact mul_pos ha hx
    · show 0 < s.sign * (a⁻¹ * x)
      rw [mul_left_comm]; exact mul_pos (inv_pos.2 ha) hx

theorem some_field {r : RawChain HField} {i : ℕ} (h : (r i).isSome) : ∃ l, r i = some (l, fieldAt r i) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
  exact ⟨p.1, by simp [fieldAt, hp]⟩

/-- **15.A41.** -/
theorem records_aux (hγ : γ ∈ Ioo 0 2) :
    (∀ L, Measurable (record γ L)) ∧
    (∃ Φ : (ℕ → Chain (Bead γ)) → Chain (Bead γ), Measurable Φ ∧
      ∀ r, LeftGood γ r → Φ (fun n => record γ n (plainBeads γ r)) = plainBeads γ r) ∧
    ∀ w, 0 < w → w < γ ^ 2 / 2 → ∀ μ, μ = auxLaw γ w ∨ μ = wedge γ w →
      ∃ ρ : Measure (RawChain HField), IsProbabilityMeasure ρ ∧ HasLawOn ρ (plainBeads γ) μ ∧ ∀ᵐ r ∂ρ, LeftGood γ r := by
  refine ⟨meas_record γ, ⟨join (beadLen γ .left), meas_join (meas_beadLen γ .left), fun r hr => join_records (fine_of_good hr)⟩, ?_⟩
  rintro w hw hw' μ (rfl | rfl)
  · obtain ⟨ρ, h1, h2, h3, h4⟩ := MoT.S13P1.middle_regular hγ hw hw'.le
    refine ⟨ρ, h1, h2, ?_⟩
    filter_upwards [h3, h4 hw'] with r hr ht
    refine ⟨ht.labels, fun i hi => ht.length i .left hi, fun i hi a ha => ?_, fun i hi => ht.prefix_length i .left hi⟩
    obtain ⟨l, hl⟩ := some_field hi
    exact bankTotal_dil (hr.1.length i l _ hl).1 ha .left
  · have e : rawWedge γ w = thinRaw γ w := ite_eq_right (not_le.2 hw')
    have h1 := MoT.GEN.ae_wedge_area_length hγ hw
    rw [e] at h1
    refine ⟨thinRaw γ w, by rw [← e]; infer_instance, ⟨(measurable_plainBeads γ).aemeasurable, by rw [← e]; rfl⟩, ?_⟩
    filter_upwards [h1, MoT.GEN.ae_thin hγ hw hw'] with r hr hthin
    obtain ⟨h2, h3, -, h4⟩ := hthin
    refine ⟨h3, fun i hi => (h2 i hi).2.2 .left, fun i hi a ha => ?_, fun i _ => lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) ((h4 .left).1 (lab r i))⟩
    · obtain ⟨l, hl⟩ := some_field hi
      exact bankTotal_dil (hr i l _ hl).2.1 ha .left
    · by_cases hj : (r j).isSome ∧ lab r j < lab r i
      · rw [ite_eq_left hj, ite_eq_left ⟨hj.1, hj.2.le⟩]
      · rw [ite_eq_right hj]; exact zero_le

end MoT.S15A4
