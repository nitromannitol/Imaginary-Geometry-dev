import MoT.S03A2M
import MoT.S05M6
import MoT.SrfGroup
import MoT.SrfOpen

/-!
# 13.R1, part A: total area and area of half-disks, read from all dilations at once

`Tot γ h`, `Mass γ h r` are essential suprema over the dilations of the field. So they are Borel and follow the dilations for EVERY field; for a field
with the rules of 3.1 they are the area and the area of the half-disk of radius `r`. (The idea of `S09D2`, written here again because that prefix was
being changed when this was proved.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R1

variable {γ : ℝ}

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

theorem measurable_dl (γ : ℝ) : Measurable fun q : HField × Ioi (0 : ℝ) => dl γ q.2 q.1 :=
  S05M6.measurable_chg_family γ (F := fun (s : Ioi (0 : ℝ)) => mulChart ((s : ℝ) : ℂ)) (fun s => conf_mul_half s.2)
    fun z _ => (Complex.measurable_ofReal.comp measurable_subtype_coe).mul_const z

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

theorem dl_half {s : ℝ} (hs : 0 < s) (B : Set ℂ) :
    mulChart (s : ℂ) '' (B ∩ points hWin) = mulChart (s : ℂ)⁻¹ ⁻¹' B ∩ points hWin := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
    refine ⟨?_, (conf_mul_half hs).maps hw'⟩
    show (s : ℂ)⁻¹ * (s * w) ∈ B
    rwa [inv_mul_cancel_left₀ hs0]
  · rintro ⟨h1, h2⟩
    refine ⟨(s : ℂ)⁻¹ * z, ⟨h1, ?_⟩, mul_inv_cancel_left₀ hs0 z⟩
    have := (conf_mul_half (inv_pos.2 hs)).maps h2
    rw [Complex.ofReal_inv] at this
    exact this

/-- The area in the dilated chart is the image of the area. -/
theorem area_map {h : HField} (H : AreaReadings γ h) {s : ℝ} (hs : 0 < s) :
    qArea γ (dl γ s h) = (qArea γ h).map (mulChart (s : ℂ)⁻¹) := by
  ext B hB
  have hm : Measurable (mulChart (s : ℂ)⁻¹) := measurable_const_mul _
  rw [Measure.map_apply hm hB, qArea_inter _ B, qArea_inter _ (_ ⁻¹' _), ← dl_half hs]
  exact H.chart hWin _ (conf_mul_half hs) _ inter_subset_right (hB.inter hWin.isOpen.measurableSet)

theorem area_dl {h : HField} (H : AreaReadings γ h) {s : ℝ} (hs : 0 < s) :
    qArea γ (dl γ s h) univ = qArea γ h univ ∧ ∀ r : ℝ, qArea γ (dl γ s h) (Metric.ball 0 r) = qArea γ h (Metric.ball 0 (s * r)) := by
  have hm : Measurable (mulChart (s : ℂ)⁻¹) := measurable_const_mul _
  rw [area_map H hs]
  refine ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; rfl, fun r => ?_⟩
  rw [Measure.map_apply hm measurableSet_ball]
  congr 1; ext z
  show (s : ℂ)⁻¹ * z ∈ Metric.ball (0 : ℂ) r ↔ _
  rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, inv_mul_lt_iff₀ hs]

/-! ## Essential suprema over the dilations -/

/-- A null set of logarithms of dilations stays null after multiplication by `t`. -/
theorem null_mul {p : ℝ → Prop} {t : ℝ} (ht : 0 < t) (h : ∀ᵐ u : ℝ, p (Real.exp u)) : ∀ᵐ u : ℝ, p (t * Real.exp u) := by
  filter_upwards [(measurePreserving_add_left (volume : Measure ℝ) (Real.log t)).quasiMeasurePreserving.ae h] with u hu
  rwa [Real.exp_add, Real.exp_log ht] at hu

/-- The essential supremum over the dilations. -/
def sup (f : ℝ → ℝ≥0∞) : ℝ≥0∞ := essSup (fun u : ℝ => f (Real.exp u)) volume

theorem sup_le_iff {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞} : sup f ≤ c ↔ ∀ᵐ u : ℝ, f (Real.exp u) ≤ c :=
  ⟨fun h => (ENNReal.ae_le_essSup _).mono fun _ hs => hs.trans h, fun h => essSup_le_of_ae_le _ h⟩

theorem sup_mono {f g : ℝ → ℝ≥0∞} (h : ∀ s, 0 < s → f s ≤ g s) : sup f ≤ sup g :=
  sup_le_iff.2 ((sup_le_iff.1 le_rfl).mono fun u hs => (h _ (Real.exp_pos u)).trans hs)

theorem sup_const {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ s, 0 < s → f s = c) : sup f = c := by
  unfold sup
  rw [show (fun u : ℝ => f (Real.exp u)) = fun _ => c from funext fun u => h _ (Real.exp_pos u)]
  exact essSup_const' c

theorem sup_dil {f g : ℝ → ℝ≥0∞} {t : ℝ} (ht : 0 < t) (h : ∀ s, 0 < s → g s = f (t * s)) : sup g = sup f := by
  refine le_antisymm (sup_le_iff.2 ?_) (sup_le_iff.2 ?_)
  · filter_upwards [null_mul ht (p := fun s => f s ≤ sup f) (sup_le_iff.1 le_rfl)] with u hs
    rw [h _ (Real.exp_pos u)]; exact hs
  · filter_upwards [null_mul (inv_pos.2 ht) (p := fun s => g s ≤ sup g) (sup_le_iff.1 le_rfl)] with u hs
    rwa [h _ (mul_pos (inv_pos.2 ht) (Real.exp_pos u)), mul_inv_cancel_left₀ ht.ne'] at hs

theorem measurable_sup {X : Type} [MeasurableSpace X] {f : X → ℝ → ℝ≥0∞} (hf : Measurable fun q : X × ℝ => f q.1 (Real.exp q.2)) :
    Measurable fun x => sup (f x) := by
  refine measurable_of_Iic fun c => ?_
  have h1 : MeasurableSet {q : X × ℝ | c < f q.1 (Real.exp q.2)} := measurableSet_lt measurable_const hf
  have h2 := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) h1
  have : (fun x => sup (f x)) ⁻¹' Iic c = {x | volume (Prod.mk x ⁻¹' {q : X × ℝ | c < f q.1 (Real.exp q.2)}) = 0} := by
    ext x
    show sup (f x) ≤ c ↔ _
    rw [sup_le_iff, ae_iff]
    simp only [not_le]; rfl
  rw [this]
  exact h2 (measurableSet_singleton 0)

/-! ## Total area and area of the half-disks -/

def Tot (γ : ℝ) (h : HField) : ℝ≥0∞ := sup fun s => qArea γ (dl γ s h) univ
def Mass (γ : ℝ) (h : HField) (r : ℝ) : ℝ≥0∞ := sup fun s => qArea γ (dl γ s h) (Metric.ball 0 (r / s))

theorem tot_dl (h : HField) {t : ℝ} (ht : 0 < t) : Tot γ (dl γ t h) = Tot γ h :=
  sup_dil ht fun s hs => by rw [dl_dl hs ht]

theorem mass_dl (h : HField) {t : ℝ} (ht : 0 < t) (r : ℝ) : Mass γ (dl γ t h) r = Mass γ h (t * r) :=
  sup_dil ht fun _ hs => by rw [dl_dl hs ht, mul_div_mul_left _ _ ht.ne']

theorem mass_mono (h : HField) : Monotone (Mass γ h) := fun _ _ hr =>
  sup_mono fun s hs => measure_mono (Metric.ball_subset_ball (div_le_div_of_nonneg_right hr hs.le))

theorem tot_eq {h : HField} (H : AreaReadings γ h) : Tot γ h = qArea γ h univ := sup_const fun _ hs => (area_dl H hs).1

theorem mass_eq {h : HField} (H : AreaReadings γ h) (r : ℝ) : Mass γ h r = qArea γ h (Metric.ball 0 r) :=
  sup_const fun _ hs => by rw [(area_dl H hs).2, mul_div_cancel₀ _ hs.ne']

theorem measurable_area_dl (γ : ℝ) : Measurable fun q : HField × ℝ => qArea γ (dl γ (Real.exp q.2) q.1) := by
  have h1 : Measurable fun q : HField × ℝ => (q.1, (⟨Real.exp q.2, Real.exp_pos _⟩ : Ioi (0 : ℝ))) :=
    measurable_fst.prodMk ((Real.measurable_exp.comp measurable_snd).subtype_mk)
  exact ((S03A2M.choice_borel γ).1 hWin).1.comp ((measurable_dl γ).comp h1)

theorem measurable_tot (γ : ℝ) : Measurable (Tot γ) :=
  measurable_sup ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_area_dl γ))

/-- The mass of a ball is measurable in measure and radius. -/
theorem measurable_ball : Measurable fun q : Measure ℂ × ℝ => q.1 (Metric.ball 0 q.2) := by
  have e : (fun q : Measure ℂ × ℝ => q.1 (Metric.ball 0 q.2)) = fun q => ⨆ r : ℚ, if (r : ℝ) < q.2 then q.1 (Metric.ball 0 r) else 0 := by
    funext q
    refine le_antisymm ?_ (iSup_le fun r => ?_)
    · have h1 : Metric.ball (0 : ℂ) q.2 = ⋃ r : {r : ℚ // (r : ℝ) < q.2}, Metric.ball 0 ((r.1 : ℚ) : ℝ) := by
        ext z
        simp only [mem_iUnion, mem_ball_zero_iff]
        refine ⟨fun hz => ?_, fun ⟨r, hr⟩ => hr.trans r.2⟩
        obtain ⟨r, h1, h2⟩ := exists_rat_btwn hz
        exact ⟨⟨r, h2⟩, h1⟩
      rw [h1, Directed.measure_iUnion]
      · refine iSup_le fun r => le_iSup_of_le r.1 ?_
        rw [ite_eq_left r.2]
      · refine Monotone.directed_le fun r r' h => Metric.ball_subset_ball ?_
        exact_mod_cast h
    · split_ifs with h
      · exact measure_mono (Metric.ball_subset_ball h.le)
      · exact zero_le
  rw [e]
  refine Measurable.iSup fun r => Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  exact (Measure.measurable_coe measurableSet_ball).comp measurable_fst

theorem measurable_mass (γ : ℝ) : Measurable fun q : HField × ℝ => Mass γ q.1 q.2 := by
  refine measurable_sup (f := fun (q : HField × ℝ) s => qArea γ (dl γ s q.1) (Metric.ball 0 (q.2 / s))) ?_
  have h1 : Measurable fun q : (HField × ℝ) × ℝ => qArea γ (dl γ (Real.exp q.2) q.1.1) :=
    Measurable.comp (g := fun q : HField × ℝ => qArea γ (dl γ (Real.exp q.2) q.1)) (f := fun q : (HField × ℝ) × ℝ => (q.1.1, q.2))
      (measurable_area_dl γ) ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun q : (HField × ℝ) × ℝ => q.1.2 / Real.exp q.2 :=
    (measurable_snd.comp measurable_fst).div (Real.measurable_exp.comp measurable_snd)
  exact Measurable.comp (g := fun q : Measure ℂ × ℝ => q.1 (Metric.ball 0 q.2))
    (f := fun q : (HField × ℝ) × ℝ => (qArea γ (dl γ (Real.exp q.2) q.1.1), q.1.2 / Real.exp q.2)) measurable_ball (h1.prodMk h2)

end MoT.S13R1
