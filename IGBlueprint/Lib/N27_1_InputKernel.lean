import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1_LabelRegular
import IGBlueprint.Lib.N27_1History
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N21_2CutCoupling
import LQGMetric.Field.StandardBorelRange

/-! Node 27.1, piece 13d: a Markov kernel for the field and receiver ray given the stopped record,
concentrated on rays with that record. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items
namespace Versions
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {k : ℝ}

theorem addIndex_mem_planeCont {e : PlaneRay} (he : e ∈ N20_0.planeCont) (i : ℤ) :
    e.addIndex i ∈ N20_0.planeCont :=
  ⟨⟨he.1.1.add continuous_const, he.1.2⟩, he.2⟩

theorem history_mem_planeCont (U : Window) {r : Ray} (hr : ∀ i, r i ∈ N20_0.planeCont) (t : ℝ)
    (m : ℕ) : Ray.history U r t m ∈ N20_0.planeCont :=
  addIndex_mem_planeCont (absolute_mem_planeCont (hr m) t) _

theorem eq_of_sameRc {r s : Rc} (h : sameRc r s) : r = s := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : r.1.2 = s.1.2 := by
    funext m
    obtain ⟨hr, hs, he⟩ := h3 m
    rw [← N21_2.decodePlane_encode hr, ← N21_2.decodePlane_encode hs, he]
  exact Prod.ext (Prod.ext h1 h4) h2

theorem measurableSet_sameRc : MeasurableSet {z : Rc × Rc | sameRc z.1 z.2} := by
  have h1 : MeasurableSet {z : Rc × Rc | z.1.1.1 = z.2.1.1} :=
    measurableSet_eq_fun (measurable_fst.comp (measurable_fst.comp measurable_fst))
      (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have h2 : MeasurableSet {z : Rc × Rc | z.1.2 = z.2.2} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd)
  have hf : ∀ m, Measurable fun z : Rc × Rc => z.1.1.2 m := fun m =>
    (measurable_pi_apply m).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have hg : ∀ m, Measurable fun z : Rc × Rc => z.2.1.2 m := fun m =>
    (measurable_pi_apply m).comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have h3 : ∀ m, MeasurableSet {z : Rc × Rc | z.1.1.2 m ∈ N20_0.planeCont ∧
      z.2.1.2 m ∈ N20_0.planeCont ∧
      N21_2.encodePlane (z.1.1.2 m) = N21_2.encodePlane (z.2.1.2 m)} := fun m =>
    (hf m N20_0.measurableSet_planeCont).inter
      ((hg m N20_0.measurableSet_planeCont).inter
        (measurableSet_eq_fun (N21_2.measurable_encodePlane.comp (hf m))
          (N21_2.measurable_encodePlane.comp (hg m))))
  have e : {z : Rc × Rc | sameRc z.1 z.2} = {z | z.1.1.1 = z.2.1.1} ∩ ({z | z.1.2 = z.2.2} ∩
      ⋂ m, {z | z.1.1.2 m ∈ N20_0.planeCont ∧ z.2.1.2 m ∈ N20_0.planeCont ∧
        N21_2.encodePlane (z.1.1.2 m) = N21_2.encodePlane (z.2.1.2 m)}) := by
    ext z
    simp only [sameRc, mem_setOf_eq, mem_inter_iff, mem_iInter]
  rw [e]
  exact h1.inter (h2.inter (MeasurableSet.iInter h3))

-- 13d
theorem inputKernel (hv : d.valid k) {ρ : Ray → Rc} (hm : Measurable ρ)
    (hr : ∀ᵐ x ∂d.P, ρ (d.γ x 0) = d.rc x) :
    ∃ R : Kernel Rc (Input d.b), IsMarkovKernel R ∧ Given d.P d.rc d.raw R ∧
      ∀ᵐ r ∂d.P.map d.rc, ∀ᵐ x ∂R r, ρ x.2 = r := by
  have : IsProbabilityMeasure d.P := hv.1.2.2.1
  have hh : AEMeasurable d.h d.P := hv.1.2.2.2.1.1
  have hγ : AEMeasurable (fun x => d.γ x 0) d.P := (hv.1.2.2.2.2.1 0).2.1
  have hc : ∀ᵐ x ∂d.P, ∀ m, d.γ x 0 m ∈ N20_0.planeCont := by
    filter_upwards [(LabelRegular hv.1 0).1] with x hx m
    exact (hx m).1
  have hrc : AEMeasurable d.rc d.P := (hm.comp_aemeasurable hγ).congr hr
  set code : Ray → ℕ → N21_2.PlaneCode := fun v m => N21_2.encodePlane (v m) with hcode
  set dec : (ℕ → N21_2.PlaneCode) → Ray := fun c m => N21_2.decodePlane (c m) with hdec
  have hcm : Measurable code :=
    Measurable.of_eval fun m => N21_2.measurable_encodePlane.comp (measurable_pi_apply m)
  have hdm : Measurable dec :=
    Measurable.of_eval fun m => N21_2.measurable_decodePlane.comp (measurable_pi_apply m)
  letI : MeasurableSpace (Fld d.b.U × (ℕ → N21_2.PlaneCode)) :=
    @Prod.instMeasurableSpace _ _ inferInstance MeasurableSpace.pi
  haveI : StandardBorelSpace (Fld d.b.U × (ℕ → N21_2.PlaneCode)) := StandardBorelSpace.prod
  set Y : Ω → Fld d.b.U × (ℕ → N21_2.PlaneCode) := fun x => (d.h x, code (d.γ x 0)) with hY
  have hYm : AEMeasurable Y d.P := hh.prodMk (hcm.comp_aemeasurable hγ)
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure d.P
  have : Nonempty (Fld d.b.U × (ℕ → N21_2.PlaneCode)) := ⟨Y (Classical.arbitrary Ω)⟩
  set κ := condDistrib Y d.rc d.P with hκ
  set g : Fld d.b.U × (ℕ → N21_2.PlaneCode) → Input d.b := fun z => (z.1, dec z.2) with hg
  have hgm : Measurable g := measurable_fst.prodMk (hdm.comp measurable_snd)
  set R : Kernel Rc (Input d.b) := κ.map g with hR
  have hRM : IsMarkovKernel R := Kernel.IsMarkovKernel.map κ hgm
  have hraw : (fun x => g (Y x)) =ᵐ[d.P] d.raw := by
    filter_upwards [hc] with x hx
    have e : dec (code (d.γ x 0)) = d.γ x 0 := by
      funext m
      exact N21_2.decodePlane_encode (hx m)
    show (d.h x, dec (code (d.γ x 0))) = (d.h x, d.γ x 0)
    rw [e]
  have hrawm : AEMeasurable d.raw d.P := (hgm.comp_aemeasurable hYm).congr hraw
  have hjoint : d.P.map (fun x => (d.rc x, d.raw x)) = d.P.map d.rc ⊗ₘ R := by
    have h1 : (fun x => (d.rc x, d.raw x)) =ᵐ[d.P] fun x => Prod.map id g (d.rc x, Y x) := by
      filter_upwards [hraw] with x hx
      show (d.rc x, d.raw x) = (d.rc x, g (Y x))
      rw [hx]
    have h2 : AEMeasurable (fun x => (d.rc x, Y x)) d.P := hrc.prodMk hYm
    have h3 : Measurable (Prod.map (id : Rc → Rc) g) := measurable_id.prodMap hgm
    rw [Measure.map_congr h1]
    have h4 : d.P.map (fun x => Prod.map id g (d.rc x, Y x)) =
        (d.P.map (fun x => (d.rc x, Y x))).map (Prod.map id g) :=
      (AEMeasurable.map_map_of_aemeasurable h3.aemeasurable h2).symm
    rw [h4, ← compProd_map_condDistrib hrc hYm, hR, Measure.compProd_map hgm]
  refine ⟨R, hRM, N21_2.given_of_compProd_ae hrc hrawm R hjoint, ?_⟩
  set S : Set (Rc × Input d.b) := {z | sameRc z.1 (ρ z.2.2)} with hS
  have hSm : MeasurableSet S := by
    have h : Measurable fun z : Rc × Input d.b => (z.1, ρ z.2.2) :=
      measurable_fst.prodMk (hm.comp (measurable_snd.comp measurable_snd))
    exact h measurableSet_sameRc
  have hx : ∀ᵐ x ∂d.P, (d.rc x, d.raw x) ∈ S := by
    filter_upwards [hr, hc] with x hx hxc
    show sameRc (d.rc x) (ρ (d.γ x 0))
    rw [hx]
    refine ⟨rfl, rfl, fun m => ?_⟩
    have h := history_mem_planeCont (around d.b.U (d.z 0)) hxc (d.T x) m
    exact ⟨h, h, rfl⟩
  have hx' : ∀ᵐ z ∂d.P.map (fun x => (d.rc x, d.raw x)), z ∈ S :=
    (ae_map_iff (hrc.prodMk hrawm) hSm).2 hx
  rw [hjoint] at hx'
  filter_upwards [Measure.ae_ae_of_ae_compProd hx'] with r hr'
  filter_upwards [hr'] with y hy
  exact (eq_of_sameRc hy).symm

end Versions
end Items
end IGBlueprint.Lib.N27_1.Q025
