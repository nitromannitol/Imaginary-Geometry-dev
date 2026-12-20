import IGBlueprint.Lib.N24_4Clocks
import IGBlueprint.Lib.N24_4Conditional
import IGBlueprint.Lib.N24_4Represent

/-! Transport of the stopped whole-plane prescription. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace IGBlueprint.Lib.N24_4
open N21_3

theorem admissible_viewed {e : PlaneRay} (he : e.admissible) (d : ℝ) :
    (e.viewedAt d).admissible := by
  have hg : e.generated := fun T=>(he.2 T).1
  refine ⟨normalized_viewed e d,fun T=>⟨N24_5Scale.viewedAt_generated d hg T,?_⟩⟩
  intro s t hst ht x y hy
  exact (he.2 (T+d)).2 _ _ (by linarith : s+d<t+d) (by linarith : t+d≤T+d) x y
    ((old_viewed e d s t x y).mp hy)

theorem prescription_view_admissible {p : Seed} (hp : p.good) (d : ℝ) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) :
    PlanePrescription p (J.map (rescale p d)) := by
  have := hJ.1
  let Q := J.map (rescale p d)
  have hT := rescale_preserving hp d J
  have hnorm : ∀ᵐ x ∂J, x.1.normalized := hJ.2.2.1.mono fun _ h => h.1
  have hS := rescale_back hp d hnorm
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).2 hJ.1
  have hinv := rescale_undo hp d J
  have hc : ∀ᵐ y ∂Q,y.1.admissible := by
    filter_upwards [hinv,hS.quasiMeasurePreserving.ae hJ.2.2.1] with y hy hx
    exact hy ▸ (show (rescale p d (rescale p (-d) y)).1.admissible from admissible_viewed hx d)
  refine ⟨hQ,?_,hc,?_⟩
  · rw [Measure.map_map measurable_snd hT.measurable]
    have hd : (Real.exp d : ℂ) ≠ 0 := by simp
    have hr := N21_2.seed_r_pos hp
    have h := isWPField_scale hd (-p.b*d) hr hJ.2.1
    rw [Measure.map_map (N24_5.measurable_inChart_scale hr hd _) measurable_snd] at h
    exact h
  intro τ hτ G
  have hstop := stop_view (fst_view hp d J) hτ
  obtain ⟨M,hM,hg⟩ := hJ.2.2.2 _ hstop
  have hray : ∀ᵐ y ∂Q, y.1 = ((rescale p (-d) y).1.viewedAt d) :=
    hinv.mono fun y hy => congrArg Prod.fst hy.symm
  obtain ⟨ht,hs⟩ := records_change hp d J hnorm τ
  refine ⟨fun y => pullAdd ⊤ (fun z => (Real.exp d : ℂ)*z) (fun _ => -p.b*d)
    (M (rescale p (-d) y)),?_,?_⟩
  · filter_upwards [hS.quasiMeasurePreserving.ae hM, hS.quasiMeasurePreserving.ae hJ.2.2.1,
      hray] with y hy hc' hey
    obtain ⟨hb,k,hk⟩ := hy
    have he : (rescale p (-d) y).1.generated := fun t => (hc'.2 t).1
    rw [hey]
    exact represents_view (s := τ ((rescale p (-d) y).1.viewedAt d)) (d := d) he hb hk
  · exact green_change hp hT hS ht hs
      (hnorm.mono fun x hx => rescale_inverse hp d x hx)
      (hinv.mono fun y hy => congrArg Prod.snd hy.symm) hray τ hg

theorem prescription_view {p : Seed} (hp : p.good) (d : ℝ) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hC : ∀ᵐ x ∂J, x.1.canonical) :
    PlanePrescription p (J.map (rescale p d)) :=
  prescription_view_admissible hp d hJ

end IGBlueprint.Lib.N24_4
