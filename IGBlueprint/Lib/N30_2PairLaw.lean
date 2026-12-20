import IGBlueprint.Lib.N30_2RecoverMean
import Mathlib.Probability.Kernel.Composition.Prod

/-! The actual conditional independent-pair law of histories given a
record, retaining both original marginals. It turns almost-sure
agreement of the two mean coordinates into Borel record recovery. -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open IGBlueprint LQGMetric

namespace IGBlueprint.Lib.N30_2PairLaw

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]

/-- Draw two conditionally independent copies of the history given the
record, using the genuine conditional distribution kernel. -/
def pairedLaw (P : Measure Ω) [IsFiniteMeasure P] (R : Ω → X) (H : Ω → Y) : Measure (X × (Y × Y)) :=
  (P.map R) ⊗ₘ ((condDistrib H R P) ×ₖ (condDistrib H R P))

instance pairedLaw_isFiniteMeasure (P : Measure Ω) [IsFiniteMeasure P] (R : Ω → X) (H : Ω → Y) :
    IsFiniteMeasure (pairedLaw P R H) := by unfold pairedLaw; infer_instance

/-- The first record-history marginal is the original law. -/
theorem pairedLaw_fst {R : Ω → X} {H : Ω → Y} (hR : AEMeasurable R P) (hH : AEMeasurable H P) :
    (pairedLaw P R H).map (fun p => (p.1,p.2.1)) = P.map (fun ω => (R ω,H ω)) := by
  let κ := condDistrib H R P
  rw [← compProd_map_condDistrib hR hH]
  refine Measure.ext_prod fun {s t} hs ht => ?_
  have hm : Measurable (fun p : X × (Y × Y) => (p.1,p.2.1)) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [Measure.map_apply hm (hs.prod ht)]
  have he : (fun p : X × (Y × Y) => (p.1,p.2.1)) ⁻¹' (s ×ˢ t) = s ×ˢ (t ×ˢ univ) := by ext p; simp
  rw [he]
  change ((P.map R) ⊗ₘ (κ ×ₖ κ)) (s ×ˢ (t ×ˢ univ)) = ((P.map R) ⊗ₘ κ) (s ×ˢ t)
  rw [Measure.compProd_apply_prod hs (ht.prod MeasurableSet.univ),Measure.compProd_apply_prod hs ht]
  simp only [Kernel.prod_apply_prod,measure_univ,mul_one]

/-- The second record-history marginal is the same original law. -/
theorem pairedLaw_snd {R : Ω → X} {H : Ω → Y} (hR : AEMeasurable R P) (hH : AEMeasurable H P) :
    (pairedLaw P R H).map (fun p => (p.1,p.2.2)) = P.map (fun ω => (R ω,H ω)) := by
  let κ := condDistrib H R P
  rw [← compProd_map_condDistrib hR hH]
  refine Measure.ext_prod fun {s t} hs ht => ?_
  have hm : Measurable (fun p : X × (Y × Y) => (p.1,p.2.2)) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [Measure.map_apply hm (hs.prod ht)]
  have he : (fun p : X × (Y × Y) => (p.1,p.2.2)) ⁻¹' (s ×ˢ t) = s ×ˢ (univ ×ˢ t) := by ext p; simp
  rw [he]
  change ((P.map R) ⊗ₘ (κ ×ₖ κ)) (s ×ˢ (univ ×ˢ t)) = ((P.map R) ⊗ₘ κ) (s ×ˢ t)
  rw [Measure.compProd_apply_prod hs (MeasurableSet.univ.prod ht),Measure.compProd_apply_prod hs ht]
  simp only [Kernel.prod_apply_prod,measure_univ,one_mul]

/-- If a measurable field coordinate agrees on the paired history
law, then the original record recovers that entire distribution. -/
theorem recovers_field_of_pairedLaw_eq {U : Window} {R : Ω → X} {H : Ω → Y}
    (hR : AEMeasurable R P) (hH : AEMeasurable H P) {M : Y → Fld U} (hM : Measurable M)
    (he : ∀ᵐ p ∂pairedLaw P R H, M p.2.1 = M p.2.2) : Recovers P R (M ∘ H) := by
  let κ := condDistrib H R P
  have he' : ∀ᵐ r ∂P.map R, ∀ᵐ p ∂(κ ×ₖ κ) r, M p.1 = M p.2 := Measure.ae_ae_of_ae_compProd he
  have hκ := condDistrib_comp (μ := P) (Y := H) hR hH hM
  apply N30_2RecoverMean.recovers_field_of_ae_pair_eq hR (hM.comp_aemeasurable hH)
  filter_upwards [he',hκ] with r hr hk
  have hμ : Kernel.map κ M r = condDistrib (M ∘ H) R P r := by simpa only [κ] using hk.symm
  rw [← hμ,Kernel.map_apply _ hM]
  have hmap : ((κ r).prod (κ r)).map (fun p : Y × Y => (M p.1,M p.2)) = ((κ r).map M).prod ((κ r).map M) :=
    (Measure.map_prod_map _ _ hM hM).symm
  have hmeas : Measurable (fun p : Y × Y => (M p.1,M p.2)) := (hM.comp measurable_fst).prodMk (hM.comp measurable_snd)
  have hdiag : MeasurableSet {p : Fld U × Fld U | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  rw [← hmap,ae_map_iff hmeas.aemeasurable hdiag]
  simpa only [Kernel.prod_apply] using hr

end IGBlueprint.Lib.N30_2PairLaw
