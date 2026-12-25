import MoT.S03A2M
import MoT.S05M6
import MoT.SrfGroup
import MoT.SrfOpen

/-!
# 13.V1, part D: total area and area of half-disks, read from all dilations of a field at once

`Tot`, `Mass`: essential suprema over the dilations. They are Borel and follow the dilations for EVERY field, and are the area for a field with the rules
of 3.1 (`AreaReadings`). (The method is that of an earlier version of `S09D2A.lean`; copied, because that file is still changing.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13T2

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

theorem measurable_dl (γ : ℝ) : Measurable fun q : HField × ℝ => dl γ (Real.exp q.2) q.1 :=
  S05M6.measurable_chg_family γ (F := fun t : ℝ => mulChart ((Real.exp t : ℝ) : ℂ)) (fun t => conf_mul_half (Real.exp_pos t))
    fun z _ => (Complex.measurable_ofReal.comp Real.measurable_exp).mul_const z

/-! ## The area in a dilated chart -/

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

theorem area_dl {h : HField} (H : AreaReadings γ h) {s : ℝ} (hs : 0 < s) :
    qArea γ (dl γ s h) univ = qArea γ h univ ∧ ∀ r : ℝ, qArea γ (dl γ s h) (Metric.ball 0 r) = qArea γ h (Metric.ball 0 (s * r)) := by
  have hc := conf_mul_half hs
  have key : ∀ B : Set ℂ, MeasurableSet B → qArea γ (dl γ s h) B = qArea γ h (mulChart s '' (B ∩ points hWin)) := fun B hB => by
    rw [qArea_inter]
    exact H.chart hWin _ hc _ inter_subset_right (hB.inter hWin.isOpen.measurableSet)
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

/-! ## Essential suprema over the dilations -/

/-- The essential supremum over the dilations `e^t`. -/
def sup (f : ℝ → ℝ≥0∞) : ℝ≥0∞ := essSup (fun t : ℝ => f (Real.exp t)) volume

theorem sup_le_iff {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞} : sup f ≤ c ↔ ∀ᵐ t : ℝ, f (Real.exp t) ≤ c :=
  ⟨fun h => (ENNReal.ae_le_essSup _).mono fun _ hs => hs.trans h, fun h => essSup_le_of_ae_le _ h⟩

theorem sup_mono {f g : ℝ → ℝ≥0∞} (h : ∀ s, 0 < s → f s ≤ g s) : sup f ≤ sup g :=
  sup_le_iff.2 ((sup_le_iff.1 le_rfl).mono fun t ht => (h _ (Real.exp_pos t)).trans ht)

theorem sup_const {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ s, 0 < s → f s = c) : sup f = c := by
  unfold sup
  rw [show (fun t : ℝ => f (Real.exp t)) = fun _ => c from funext fun t => h _ (Real.exp_pos t)]
  exact essSup_const' c

theorem sup_dil_le {f g : ℝ → ℝ≥0∞} {t : ℝ} (ht : 0 < t) (h : ∀ s, 0 < s → g s = f (t * s)) : sup g ≤ sup f := by
  refine sup_le_iff.2 ?_
  have h1 : ∀ᵐ u : ℝ, f (Real.exp (Real.log t + u)) ≤ sup f :=
    (measurePreserving_add_left volume (Real.log t)).quasiMeasurePreserving.ae (sup_le_iff.1 (le_refl (sup f)))
  filter_upwards [h1] with u hu
  rwa [h _ (Real.exp_pos u), ← Real.exp_log ht, ← Real.exp_add]

theorem sup_dil {f g : ℝ → ℝ≥0∞} {t : ℝ} (ht : 0 < t) (h : ∀ s, 0 < s → g s = f (t * s)) : sup g = sup f :=
  le_antisymm (sup_dil_le ht h) (sup_dil_le (inv_pos.2 ht) fun s hs => by rw [h _ (mul_pos (inv_pos.2 ht) hs), mul_inv_cancel_left₀ ht.ne'])

theorem measurable_sup {X : Type} [MeasurableSpace X] {f : X → ℝ → ℝ≥0∞} (hf : Measurable fun q : X × ℝ => f q.1 (Real.exp q.2)) :
    Measurable fun x => sup (f x) := by
  refine measurable_of_Iic fun c => ?_
  have h1 : MeasurableSet {q : X × ℝ | c < f q.1 (Real.exp q.2)} := measurableSet_lt measurable_const hf
  have h2 := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) h1
  have : (fun x => sup (f x)) ⁻¹' Iic c = {x | (volume : Measure ℝ) (Prod.mk x ⁻¹' {q : X × ℝ | c < f q.1 (Real.exp q.2)}) = 0} := by
    ext x
    show sup (f x) ≤ c ↔ _
    rw [sup_le_iff, ae_iff]
    simp only [not_le]; rfl
  rw [this]
  exact h2 (measurableSet_singleton 0)

/-! ## Total area and area of the half-disk of radius `r` -/

def Tot (γ : ℝ) (h : HField) : ℝ≥0∞ := sup fun s => qArea γ (dl γ s h) univ
def Mass (γ : ℝ) (h : HField) (r : ℝ) : ℝ≥0∞ := sup fun s => qArea γ (dl γ s h) (Metric.ball 0 (r / s))

theorem tot_dl (h : HField) {t : ℝ} (ht : 0 < t) : Tot γ (dl γ t h) = Tot γ h :=
  sup_dil ht fun s hs => by rw [dl_dl hs ht]

theorem mass_dl (h : HField) {t : ℝ} (ht : 0 < t) (r : ℝ) : Mass γ (dl γ t h) r = Mass γ h (t * r) :=
  sup_dil ht fun s hs => by rw [dl_dl hs ht, mul_div_mul_left _ _ ht.ne']

theorem mass_mono (h : HField) : Monotone (Mass γ h) := fun _ _ hr =>
  sup_mono fun _ hs => measure_mono (Metric.ball_subset_ball (div_le_div_of_nonneg_right hr hs.le))

theorem tot_eq {h : HField} (H : AreaReadings γ h) : Tot γ h = qArea γ h univ := sup_const fun _ hs => (area_dl H hs).1

theorem mass_eq {h : HField} (H : AreaReadings γ h) (r : ℝ) : Mass γ h r = qArea γ h (Metric.ball 0 r) :=
  sup_const fun s hs => by rw [(area_dl H hs).2, mul_div_cancel₀ _ hs.ne']

theorem measurable_area_dl (γ : ℝ) : Measurable fun q : HField × ℝ => qArea γ (dl γ (Real.exp q.2) q.1) :=
  ((S03A2M.choice_borel γ).1 hWin).1.comp (measurable_dl γ)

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
  have hb : Measurable fun m : Measure ℂ => m (Metric.ball 0 (r : ℝ)) := Measure.measurable_coe measurableSet_ball
  exact hb.comp measurable_fst

theorem measurable_ball_scaled {Y : Type} [MeasurableSpace Y] {m : Y × ℝ → Measure ℂ} (hm : Measurable m) :
    Measurable fun q : (Y × ℝ) × ℝ => m (q.1.1, q.2) (Metric.ball 0 (q.1.2 / Real.exp q.2)) := by
  have h0 : Measurable fun q : (Y × ℝ) × ℝ => (q.1.1, q.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable fun q : (Y × ℝ) × ℝ => q.1.2 / Real.exp q.2 :=
    (measurable_snd.comp measurable_fst).div (Real.measurable_exp.comp measurable_snd)
  exact measurable_ball.comp ((hm.comp h0).prodMk h2)

theorem measurable_mass (γ : ℝ) : Measurable fun q : HField × ℝ => Mass γ q.1 q.2 :=
  measurable_sup (X := HField × ℝ) (f := fun q s => qArea γ (dl γ s q.1) (Metric.ball 0 (q.2 / s)))
    (measurable_ball_scaled (measurable_area_dl γ))

end MoT.S13T2
