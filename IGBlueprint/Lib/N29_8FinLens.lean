import IGBlueprint.LensFields
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N37_3Opening

/-!
# Node 29.8: the observations of the lenses

`cone_field`: the field of the word of a cone has the heights of the cone. `lensGraphs_of`: if the fields read in the
based lenses are independent cone fields and the crossings are the path maps of the fields, then the pairs have the
laws and the independence of `LensGraphs`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib

theorem cone_xL (p : Seed) (d : ℝ) (i) : (coneWord p d).xL i = 0 := by
  have : ∀ i : Fin 1, (coneWord p d).xL i = 0 := fun i => by fin_cases i; rfl
  exact this i

theorem cone_xR (p : Seed) (d : ℝ) (i) : (coneWord p d).xR i = 0 := by
  have : ∀ i : Fin 1, (coneWord p d).xR i = 0 := fun i => by fin_cases i; rfl
  exact this i

theorem cone_ordered (p : Seed) (d : ℝ) : (coneWord p d).ordered := by
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
  · rw [cone_xL, cone_xL]
  · rw [cone_xL]
  · rw [cone_xR, cone_xR]
  · rw [cone_xR]

theorem cone_heights {p : Seed} (hp : p.good) (d : ℝ) : (coneWord p d).heights p.q = (coneHeights p d).value := by
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1)
  funext x
  show InteractingSLE.forceBoundaryData p.q (coneWord p d).ρL (coneWord p d).ρR (coneWord p d).xL (coneWord p d).xR x =
    if x < 0 then lam p.q - p.r + d else -lam p.q + d
  unfold InteractingSLE.forceBoundaryData
  by_cases hx : x < 0
  · rw [ite_eq_left hx, ite_eq_left hx, Finset.filter_true_of_mem fun i _ => by rw [cone_xL]; exact hx]
    have h1 : ∑ i, (coneWord p d).ρL i = (p.r - d) / lam p.q - 2 := Fin.sum_univ_one _
    rw [h1]
    show -(lam p.q) * (1 + ((p.r - d) / lam p.q - 2)) = _
    field_simp; ring
  · rw [ite_eq_right hx, ite_eq_right hx, Finset.filter_true_of_mem fun i _ => by rw [cone_xR]; exact not_lt.1 hx]
    have h1 : ∑ i, (coneWord p d).ρR i = d / lam p.q - 2 := Fin.sum_univ_one _
    rw [h1]
    show lam p.q * (1 + (d / lam p.q - 2)) = _
    field_simp; ring

/-- **The field of the word of the cone.** -/
theorem cone_field {p : Seed} (hp : p.good) (d : ℝ) : (coneWord p d).field p.q = (coneHeights p d).law := by
  have h1 : (coneWord p d).marks = ((coneHeights p d).changes : Set ℝ) := by
    show insert (0 : ℝ) (range (coneWord p d).xL ∪ range (coneWord p d).xR) = ((({0} : Finset ℝ)) : Set ℝ)
    rw [Finset.coe_singleton]
    refine subset_antisymm ?_ (singleton_subset_iff.2 (mem_insert _ _))
    rintro x (h | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact h
    · fin_cases i; rfl
    · fin_cases i; rfl
  unfold Word.field Word.mean Steps.law Steps.mean
  rw [cone_heights hp, h1]

/-- **The path map and the field have the paired law.** -/
theorem paired_eq {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    paired k w = (w.field k).map fun f => (graphPath k w f, f) := by
  obtain ⟨hGm, hG⟩ := N15_6.fieldGraph_graphPath hk hw
  have h1 : (w.field k).map (fun f => (graphPath k w f, f)) = (paired k w).map fun p => (graphPath k w p.2, p.2) := by
    rw [← N37_3.paired_snd hk hw]
    exact Measure.map_map (hGm.prodMk measurable_id) measurable_snd
  rw [h1]
  conv_lhs => rw [← Measure.map_id (μ := paired k w)]
  exact Measure.map_congr (hG.mono fun p hp => Prod.ext hp.symm rfl)

/-- **From the fields to the pairs.** -/
theorem lensGraphs_of {p : Seed} (hp : p.good) {θ φ : ℝ} {a : Ray} {J : Measure (Ray × PlaneField)}
    [IsProbabilityMeasure J] (hF : LensFields p θ φ a (J.map Prod.snd))
    (hG : ∀ᵐ x ∂J, ∀ l : Lens, l.based p θ a → l.scaled →
      l.transit p φ x.1 = graphPath p.q (coneWord p ((φ - θ) * p.σ)) (l.field p φ x.2)) : LensGraphs p θ φ a J := by
  set w := coneWord p ((φ - θ) * p.σ) with hw
  have hGm : Measurable (graphPath p.q w) := (N15_6.fieldGraph_graphPath hp.1 (cone_ordered p _)).1
  have hfm : ∀ l : Lens, l.based p θ a → AEMeasurable (fun x : Ray × PlaneField => l.field p φ x.2) J := fun l hl =>
    (hF.1 l hl).1.comp_measurable measurable_snd
  have hobs : ∀ l : Lens, l.based p θ a → l.scaled →
      (fun x : Ray × PlaneField => (graphPath p.q w (l.field p φ x.2), l.field p φ x.2)) =ᵐ[J]
        fun x => (l.transit p φ x.1, l.field p φ x.2) := fun l h1 h2 =>
    hG.mono fun x hx => Prod.ext (hx l h1 h2).symm rfl
  have hpm : Measurable fun f : HField => (graphPath p.q w f, f) := hGm.prodMk measurable_id
  refine ⟨fun l hl => ⟨(hpm.comp_aemeasurable (hfm l hl.1)).congr (hobs l hl.1 hl.2), ?_⟩,
    hG.mono fun x hx l hl => hx l hl.1 hl.2, fun n l hl hinj => ?_⟩
  · rw [← Measure.map_congr (hobs l hl.1 hl.2), paired_eq hp.1 (cone_ordered p _), cone_field hp, ← (hF.1 l hl.1).2]
    have e1 := AEMeasurable.map_map_of_aemeasurable (f := fun x : Ray × PlaneField => l.field p φ x.2)
      hpm.aemeasurable (hfm l hl.1)
    have e2 := AEMeasurable.map_map_of_aemeasurable (f := fun x : Ray × PlaneField => x.2) (hF.1 l hl.1).1
      measurable_snd.aemeasurable
    exact e1.symm.trans (congrArg (fun μ => Measure.map _ μ) e2.symm)
  · have h1 := hF.2 n l (fun i => (hl i).1) hinj
    have hfm' : ∀ i, AEMeasurable (fun g : PlaneField => (l i).field p φ g) (J.map Prod.snd) := fun i =>
      (hF.1 (l i) (hl i).1).1
    have hJ : IsProbabilityMeasure (J.map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    have h2 : iIndepFun (fun (i : Fin n) (x : Ray × PlaneField) => (l i).field p φ x.2) J := by
      rw [iIndepFun_iff_map_fun_eq_pi_map hfm'] at h1
      refine (iIndepFun_iff_map_fun_eq_pi_map fun i => hfm (l i) (hl i).1).2 ?_
      have e1 := AEMeasurable.map_map_of_aemeasurable (f := fun x : Ray × PlaneField => x.2)
        (g := fun (g : PlaneField) (i : Fin n) => (l i).field p φ g) (AEMeasurable.of_eval hfm')
        measurable_snd.aemeasurable
      refine e1.symm.trans (h1.trans (congrArg Measure.pi (funext fun i => ?_)))
      exact AEMeasurable.map_map_of_aemeasurable (f := fun x : Ray × PlaneField => x.2) (hfm' i)
        measurable_snd.aemeasurable
    exact (h2.comp (fun _ f => (graphPath p.q w f, f)) fun _ => hpm).congr fun i => hobs (l i) (hl i).1 (hl i).2

end IGBlueprint.Lib.N29_8Fin
