import IGBlueprint.Lib.N24_4Characteristic

/-! Move the random harmonic representative through the inverse map
and the field through the dilation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
namespace IGBlueprint.Lib.N24_4
open N24_5

theorem green_change {p : Seed} (hp : p.good) {P Q : Measure (PlanePair p)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {H K : Type} [MeasurableSpace H] [MeasurableSpace K]
    {F : PlanePair p → H} {G : PlanePair p → K} {S T : PlanePair p → PlanePair p}
    (hT : MeasurePreserving T P Q) (hS : MeasurePreserving S Q P)
    (hTm : Measurable[(readSigma P F),(readSigma Q G)] T) (hSn : Measurable[(readSigma Q G),(readSigma P F)] S) (he : ∀ᵐ x ∂P, S (T x) = x)
    {d : ℝ} (hfield : ∀ᵐ y ∂Q, y.2 = (S y).2.inChart ⊤
      (fun z => (Real.exp d : ℂ)*z) (fun _ => -p.b*d))
    (hray : ∀ᵐ y ∂Q, y.1 = (S y).1.viewedAt d)
    (τ : PlaneRay → ℝ) {M : PlanePair p → PlaneField}
    (hG : ModGreenGiven P (readSigma P F) Prod.snd M
      (fun x => x.1.outside (τ (x.1.viewedAt d)+d))) :
    ModGreenGiven Q (readSigma Q G) Prod.snd
      (fun y => pullAdd ⊤ (fun z => (Real.exp d : ℂ)*z) (fun _ => -p.b*d) (M (S y)))
      (fun y => y.1.outside (τ y.1)) := by
  have hd : (Real.exp d : ℂ) ≠ 0 := by simp
  have hmap := measurable_pullAdd_scale hd (-p.b*d)
  refine ⟨hmap.comp_aemeasurable (hG.1.comp_quasiMeasurePreserving
    hS.quasiMeasurePreserving),fun B hB => known_comp hS hSn (hG.2.1 _ (hmap hB)),?_⟩
  intro φ hφ
  have hp' : resonant p.r (push hd φ) := by simpa only [resonant,mass_push] using hφ
  have hq := hG.2.2 _ hp'
  refine (cond_phase hp hT hS hTm hSn he hfield hd hφ).trans ?_
  filter_upwards [hray,hS.quasiMeasurePreserving.ae hq] with y hy h
  rw [h,hy,green_view _ _ _ hd,phase_gaussian,pullAdd_scale_apply hd]

end IGBlueprint.Lib.N24_4
