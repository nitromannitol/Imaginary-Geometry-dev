import Mathlib

/-!
# 15.A52, part M: integrals over products (no geometry)

* `map_fst_ae`: the image of the first factor of a product under a map which is measurable up to a null set.
* `int_change`: change of the first variable. `int_reord`: the first variable `x` is integrated last; `z` is read in a chart `φ (z, x)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace MoT.S15A52

variable {S X Y Z W : Type} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]

/-- An image of the first factor of a product, for a map which is measurable up to a null set. -/
theorem map_fst_ae {μ : Measure S} [SFinite μ] {ν : Measure Z} [SFinite ν] {A : S → Y} (hA : AEMeasurable A μ) :
    AEMeasurable (Prod.map A (id : Z → Z)) (μ.prod ν) ∧ (μ.map A).prod ν = (μ.prod ν).map (Prod.map A id) := by
  have h1 : Prod.map A (id : Z → Z) =ᵐ[μ.prod ν] Prod.map (hA.mk A) id := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA.ae_eq_mk] with q hq
    show (_, _) = (_, _)
    rw [hq]
  refine ⟨⟨_, hA.measurable_mk.prodMap measurable_id, h1⟩, ?_⟩
  have h2 := Measure.map_prod_map μ ν hA.measurable_mk measurable_id
  rw [Measure.map_id] at h2
  rw [Measure.map_congr hA.ae_eq_mk, Measure.map_congr h1, h2]

/-- **Change of the first variable.** -/
theorem int_change {μ : Measure S} [SFinite μ] {ν : Measure Y} {M : Measure Z} [SFinite M] {H : Measure W} [SFinite H] {A : S → Y}
    (hA : AEMeasurable A μ) (hl : μ.map A = ν) {P : (Y × Z) × W → ℝ} (hP : AEStronglyMeasurable P ((ν.prod M).prod H)) {g : (S × Z) × W → ℝ}
    (hg : ∀ᵐ s ∂μ, ∀ z w, g ((s, z), w) = P ((A s, z), w)) : ∫ q, g q ∂(μ.prod M).prod H = ∫ q, P q ∂(ν.prod M).prod H := by
  subst hl
  obtain ⟨m1, l1⟩ := map_fst_ae (ν := M) hA
  obtain ⟨m2, l2⟩ := map_fst_ae (ν := H) m1
  rw [l1, l2] at hP ⊢
  rw [integral_map m2 hP]
  refine integral_congr_ae ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst).ae hg] with q hq using hq q.1.2 q.2

/-- `x` first, then `z` and `y`, then `w`. -/
def reord (q : ((X × Y) × Z) × W) : X × ((Z × Y) × W) := (q.1.1.1, ((q.1.2, q.1.1.2), q.2))

theorem reord_mp (D : Measure X) (lm : Measure Y) (M : Measure Z) (H : Measure W) [SFinite D] [SFinite lm] [SFinite M] [SFinite H] :
    MeasurePreserving reord (((D.prod lm).prod M).prod H) (D.prod ((M.prod lm).prod H)) := by
  have a1 := measurePreserving_prodAssoc D lm M
  have a2 : MeasurePreserving (Prod.map id Prod.swap) (D.prod (lm.prod M)) (D.prod (M.prod lm)) :=
    (MeasurePreserving.id D).prod Measure.measurePreserving_swap
  have a3 : MeasurePreserving (Prod.map (Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc) id) (((D.prod lm).prod M).prod H)
      ((D.prod (M.prod lm)).prod H) := (a2.comp a1).prod (MeasurePreserving.id H)
  exact (measurePreserving_prodAssoc D (M.prod lm) H).comp a3

/-- **The variable `x` is integrated last.** -/
theorem int_reord {D : Measure X} {lm : Measure Y} {M : Measure Z} {H : Measure W} [IsFiniteMeasure D] [IsFiniteMeasure lm] [IsFiniteMeasure M]
    [IsFiniteMeasure H] {t : (Z × Y) × W → ℝ} {C : ℝ} (ht : ∀ q, |t q| ≤ C) {φ : Z × X → Z} (hφ : Measurable φ)
    (hP : AEStronglyMeasurable (fun q : ((X × Y) × Z) × W => t ((φ (q.1.2, q.1.1.1), q.1.1.2), q.2)) (((D.prod lm).prod M).prod H))
    (hx : ∀ x, AEStronglyMeasurable t (((M.map fun z => φ (z, x)).prod lm).prod H)) :
    Integrable (fun x => ∫ q, t q ∂((M.map fun z => φ (z, x)).prod lm).prod H) D ∧
    ∫ q : ((X × Y) × Z) × W, t ((φ (q.1.2, q.1.1.1), q.1.1.2), q.2) ∂((D.prod lm).prod M).prod H =
      ∫ x, ∫ q, t q ∂((M.map fun z => φ (z, x)).prod lm).prod H ∂D := by
  let G : X × ((Z × Y) × W) → ℝ := fun p => t ((φ (p.2.1.1, p.1), p.2.1.2), p.2.2)
  let E : X × ((Z × Y) × W) → ((X × Y) × Z) × W := fun p => (((p.1, p.2.1.2), p.2.1.1), p.2.2)
  have hE : Measurable E := by fun_prop
  have hR := reord_mp D lm M H
  have hEm : (D.prod ((M.prod lm).prod H)).map E = ((D.prod lm).prod M).prod H := by
    rw [← hR.map_eq, Measure.map_map hE hR.measurable]
    exact Measure.map_id
  have hG : AEStronglyMeasurable G (D.prod ((M.prod lm).prod H)) := by
    rw [← hEm] at hP
    exact hP.comp_measurable hE
  have hi : Integrable G (D.prod ((M.prod lm).prod H)) := Integrable.of_bound hG C (ae_of_all _ fun q => ht _)
  have e1 : ∀ x, ∫ y, G (x, y) ∂(M.prod lm).prod H = ∫ q, t q ∂((M.map fun z => φ (z, x)).prod lm).prod H := fun x => by
    have hm : Measurable fun z => φ (z, x) := hφ.comp (measurable_id.prodMk measurable_const)
    have h3 := hx x
    obtain ⟨m1, l1⟩ := map_fst_ae (μ := M) (ν := lm) hm.aemeasurable
    obtain ⟨m2, l2⟩ := map_fst_ae (ν := H) m1
    rw [l1, l2] at h3 ⊢
    exact (integral_map m2 h3).symm
  have h1 := hi.integral_prod_left
  have e2 : (fun x => ∫ y, G (x, y) ∂(M.prod lm).prod H) = fun x => ∫ q, t q ∂((M.map fun z => φ (z, x)).prod lm).prod H := funext e1
  refine ⟨e2 ▸ h1, ?_⟩
  rw [← e2, ← integral_prod _ hi, ← hR.map_eq]
  rw [← hR.map_eq] at hG
  exact (integral_map hR.measurable.aemeasurable hG).symm

end MoT.S15A52
