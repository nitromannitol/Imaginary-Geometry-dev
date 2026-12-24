import IGBlueprint.Lib.N78_XoneFinAsm

/-!
# Later visits of the tip of the first curve: `step` from four parts

`later_of : CutStep → DetStep → MeasStep → GeomStep → …`: for almost every capacity, a later pass of the lift a nonzero number of turns away is on both walls.
The conclusion has the words of `N78_Xone.step`, with `Pinched` written out.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_XoneFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin

/-- Almost sure statements at almost every time, in the other order. -/
theorem swap_ae {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {S : Set (X × ℝ)} (hS : NullMeasurableSet S (μ.prod volume))
    (h : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ x ∂μ, (x, s) ∈ S) : ∀ᵐ x ∂μ, ∀ᵐ s ∂(volume : Measure ℝ), (x, s) ∈ S := by
  have hT := measurableSet_toMeasurable (μ.prod volume) S
  have e := hS.toMeasurable_ae_eq.mem_iff
  have h3 := Measure.measurePreserving_swap.quasiMeasurePreserving.ae (μa := (volume : Measure ℝ).prod μ) e
  have h1 : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ x ∂μ, (x, s) ∈ toMeasurable (μ.prod volume) S := by
    filter_upwards [h, Measure.ae_ae_of_ae_prod h3] with s hs hs'
    filter_upwards [hs, hs'] with x hx hx' using hx'.2 hx
  have h2 := (Measure.ae_ae_comm (p := fun x s => (x, s) ∈ toMeasurable (μ.prod volume) S) hT).2 h1
  filter_upwards [h2, Measure.ae_ae_of_ae_prod e] with x hx hx'
  filter_upwards [hx, hx'] with s hs hs' using hs'.1 hs

/-- A jointly measurable map is measurable at almost every time. -/
theorem slice_ae {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [SFinite μ] {f : X × ℝ → Y} (hf : AEMeasurable f (μ.prod volume)) :
    ∀ᵐ s ∂(volume : Measure ℝ), AEMeasurable (fun x => f (x, s)) μ := by
  have h3 := Measure.measurePreserving_swap.quasiMeasurePreserving.ae (μa := (volume : Measure ℝ).prod μ) hf.ae_eq_mk
  filter_upwards [Measure.ae_ae_of_ae_prod h3] with s hs
  exact ⟨fun x => hf.mk f (x, s), hf.measurable_mk.comp measurable_prodMk_right, hs⟩

/-- **`step` from its four parts.** -/
theorem later_of (hCut : CutStep) (hDet : DetStep) (hMeas : MeasStep) (hGeom : GeomStep) (p : PairParameters) (hp : p.good) (B : Curve)
    (M : Measure Curve) [IsProbabilityMeasure M] (h : pairComponents' p B M) : ∀ᵐ A ∂M, ∀ c : ℝ ≃o ℝ,
      (∀ t, (coordinateRay' A).η t = Complex.exp ((relativeLift (heldLift' B) A).pos (c t))) →
      ∀ᵐ s ∂(volume : Measure ℝ), ∀ u, s < u → ∀ k : ℤ, k ≠ 0 →
        (relativeLift (heldLift' B) A).pos (c u) = (relativeLift (heldLift' B) A).pos (c s) + k * (2 * π * Complex.I) →
        (relativeLift (heldLift' B) A).pos (c u) ∈ range (heldLift' B).pos ∧
          (relativeLift (heldLift' B) A).pos (c u) - 2 * π * Complex.I ∈ range (heldLift' B).pos := by
  have hgood := ae_good h
  obtain ⟨A₀, hA₀⟩ := hgood.exists
  obtain ⟨C, hC, hcC⟩ := exists_cover h (gap_isOpen hA₀)
  have : Countable C := hcC.to_subtype
  have h1 : ∀ᵐ A ∂M, ∀ (l : C) (d : ℚ × ℚ × ℚ) (k : ℤ), ∀ᵐ s ∂(volume : Measure ℝ),
      ¬ Hit (bal d) ((rd B l.1 d A s).1, co l.1 k (rd B l.1 d A s).2) (trv B l.1 A) := by
    refine ae_all_iff.2 fun l => ae_all_iff.2 fun d => ae_all_iff.2 fun k => ?_
    have hl := hC.1 l.2
    have hr := hMeas p hp B M inferInstance h l.1 hl d
    have hY : AEMeasurable (fun z : Curve × ℝ => trv B l.1 z.1) (M.prod volume) :=
      (aem_trv h hl).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hbad : NullMeasurableSet {z : Curve × ℝ | Hit (bal d) ((rd B l.1 d z.1 z.2).1, co l.1 k (rd B l.1 d z.1 z.2).2) (trv B l.1 z.1)} (M.prod volume) :=
      ((hr.fst.prodMk ((meas_co hl.1.1 k).comp_aemeasurable hr.snd)).prodMk hY).nullMeasurableSet_preimage (meas_hit d)
    refine swap_ae (S := {z : Curve × ℝ | ¬ Hit (bal d) ((rd B l.1 d z.1 z.2).1, co l.1 k (rd B l.1 d z.1 z.2).2) (trv B l.1 z.1)}) hbad.compl ?_
    filter_upwards [slice_ae hr] with s hs
    exact fixed hCut hDet hp h hC hcC l.2 d k hs
  filter_upwards [hgood, h1] with A hA h2 c hc
  have hcc : c = clk B A := clk_unique hA hc
  subst hcc
  filter_upwards [ae_all_iff.2 fun l => ae_all_iff.2 fun d => ae_all_iff.2 fun k => h2 l d k] with s hs u hsu k hk he
  by_contra hn
  obtain ⟨l, hl, d, z, b1, b2, b3, b4⟩ := hGeom B C hC A hA s u hsu k hk he hn
  have hv : l.valid := (hC.1 hl).1.1
  have hz : co l k (tip B A s) = z := by
    have h3 : InverseOn l.chart (closure half) (l.chart (realPt z)) = realPt z :=
      N6_4Fin.inverseOn_eq hv.2.2.2.1.injOn (N9_8.realPt_mem_closure_half z)
    have he' : tip B A u = tip B A s + k * (2 * π * Complex.I) := he
    unfold co
    rw [← he', ← b2, h3]; rfl
  have hr : rd B l d A s = (1, tip B A s) := ite_eq_left b1
  refine hs ⟨l, hl⟩ d k ⟨by rw [hr], ?_, ?_⟩
  · rw [hr]; show realPt (co l k (tip B A s)) ∈ _; rw [hz]; exact b3
  · rw [hr]; show realPt (co l k (tip B A s)) ∉ _; rw [hz]; exact b4

end IGBlueprint.Lib.N78_XoneFin
