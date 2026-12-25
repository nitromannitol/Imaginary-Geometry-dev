import MoT.S09D2A
import MoT.S03A2M

/-!
# Pieces 9d2 and 9e, part B: total area and area of half-disks as invariant Borel functions of EVERY field

`qArea` follows the dilations only for good fields. `Tot` and `Mass` are made from the essential supremum over all dilations of the field. So they
are Borel and follow the dilations for every field; for a field whose area follows the dilations (`Rule`) they are the areas.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09D2

open Anc

variable {γ : ℝ}

/-! ## Total area and area of the half-disks, from all dilations at once -/

/-- The essential supremum over the dilations `s = e^u`. -/
def sup (f : ℝ → ℝ≥0∞) : ℝ≥0∞ := essSup (fun u : ℝ => f (Real.exp u)) volume

theorem sup_le_iff {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞} : sup f ≤ c ↔ ∀ᵐ u : ℝ, f (Real.exp u) ≤ c :=
  ⟨fun h => (ENNReal.ae_le_essSup _).mono fun _ hs => hs.trans h, fun h => essSup_le_of_ae_le _ h⟩

theorem sup_mono {f g : ℝ → ℝ≥0∞} (h : ∀ s, 0 < s → f s ≤ g s) : sup f ≤ sup g :=
  sup_le_iff.2 ((sup_le_iff.1 le_rfl).mono fun u hu => (h _ (Real.exp_pos u)).trans hu)

theorem sup_const {f : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ s, 0 < s → f s = c) : sup f = c := by
  unfold sup
  rw [show (fun u : ℝ => f (Real.exp u)) = fun _ => c from funext fun u => h _ (Real.exp_pos u)]
  exact essSup_const' c

/-- The supremum over the dilations does not see a dilation. -/
theorem sup_dil {f g : ℝ → ℝ≥0∞} {t : ℝ} (ht : 0 < t) (h : ∀ s, 0 < s → g s = f (t * s)) : sup g = sup f := by
  have e : (fun u : ℝ => g (Real.exp u)) = (fun u : ℝ => f (Real.exp u)) ∘ fun u => Real.log t + u := by
    funext u
    show _ = f (Real.exp (Real.log t + u))
    rw [h _ (Real.exp_pos u), Real.exp_add, Real.exp_log ht]
  unfold sup
  rw [e]
  have hp := measurePreserving_add_left (volume : Measure ℝ) (Real.log t)
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (essSup_le_of_ae_le _ ?_)
  · exact hp.quasiMeasurePreserving.ae (ENNReal.ae_le_essSup fun u : ℝ => f (Real.exp u))
  · have hq := measurePreserving_add_left (volume : Measure ℝ) (-Real.log t)
    filter_upwards [hq.quasiMeasurePreserving.ae (ENNReal.ae_le_essSup ((fun u : ℝ => f (Real.exp u)) ∘ fun u => Real.log t + u))] with u hu
    simpa using hu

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

/-- Total area and area of the half-disk of radius `r`. -/
def Tot (γ : ℝ) (h : HField) : ℝ≥0∞ := sup fun s => qArea γ (dl γ s h) univ
def Mass (γ : ℝ) (h : HField) (r : ℝ) : ℝ≥0∞ := sup fun s => qArea γ (dl γ s h) (Metric.ball 0 (r / s))

theorem tot_dl (h : HField) {t : ℝ} (ht : 0 < t) : Tot γ (dl γ t h) = Tot γ h :=
  sup_dil ht fun _ hs => by rw [dl_dl hs ht]

theorem mass_dl (h : HField) {t : ℝ} (ht : 0 < t) (r : ℝ) : Mass γ (dl γ t h) r = Mass γ h (t * r) :=
  sup_dil ht fun s hs => by rw [dl_dl hs ht, mul_div_mul_left _ _ ht.ne']

theorem mass_mono (h : HField) : Monotone (Mass γ h) := fun _ _ hr =>
  sup_mono fun _ hs => measure_mono (Metric.ball_subset_ball (div_le_div_of_nonneg_right hr hs.le))

theorem tot_eq {h : HField} (H : Rule γ h) : Tot γ h = qArea γ h univ := sup_const fun _ hs => (area_dl H hs).1

theorem mass_eq {h : HField} (H : Rule γ h) (r : ℝ) : Mass γ h r = qArea γ h (Metric.ball 0 r) :=
  sup_const fun s hs => by rw [(area_dl H hs).2, mul_div_cancel₀ _ hs.ne']

/-- The area of the dilated field, as one function of field and dilation. -/
def dlArea (γ : ℝ) (q : HField × ℝ) : Measure ℂ := qArea γ (dl γ (Real.exp q.2) q.1)

theorem measurable_area_dl (γ : ℝ) : Measurable (dlArea γ) :=
  ((S03A2M.choice_borel γ).1 hWin).1.comp (measurable_dl γ)

theorem measurable_tot (γ : ℝ) : Measurable (Tot γ) :=
  measurable_sup (f := fun h s => qArea γ (dl γ s h) univ)
    (show Measurable fun q => dlArea γ q univ from (Measure.measurable_coe MeasurableSet.univ).comp (measurable_area_dl γ))

/-- The mass of the disk of radius `r`. -/
def ballMass (q : Measure ℂ × ℝ) : ℝ≥0∞ := q.1 (Metric.ball 0 q.2)

/-- The mass of a ball is measurable in measure and radius. -/
theorem measurable_ball : Measurable ballMass := by
  have e : ballMass = fun q => ⨆ r : ℚ, if (r : ℝ) < q.2 then q.1 (Metric.ball 0 r) else 0 := by
    funext q
    unfold ballMass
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
  have h0 : Measurable fun q : (HField × ℝ) × ℝ => (q.1.1, q.2) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h1 : Measurable fun q : (HField × ℝ) × ℝ => dlArea γ (q.1.1, q.2) := (measurable_area_dl γ).comp h0
  have h2 : Measurable fun q : (HField × ℝ) × ℝ => q.1.2 / Real.exp q.2 :=
    (measurable_snd.comp measurable_fst).div (Real.measurable_exp.comp measurable_snd)
  have h3 : Measurable fun q : (HField × ℝ) × ℝ => ballMass (dlArea γ (q.1.1, q.2), q.1.2 / Real.exp q.2) :=
    measurable_ball.comp (h1.prodMk h2)
  exact measurable_sup (f := fun (q : HField × ℝ) s => qArea γ (dl γ s q.1) (Metric.ball 0 (q.2 / s))) h3

end MoT.S09D2
