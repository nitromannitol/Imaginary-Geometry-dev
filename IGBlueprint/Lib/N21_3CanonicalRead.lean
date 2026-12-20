import IGBlueprint.Lib.N21_3CanonicalUnique
import IGBlueprint.Lib.N21_3AngleLaw
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N21_2Canonical

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2

def restoredGap (e : PlaneRay) (t : ℝ) : ℝ :=
  (markMap t (e.unmarked t) t).2.1

theorem measurable_restoredGap : Measurable restoredGap :=
  Measurable.of_eval fun t=>
    (((measurable_pi_apply t).comp ((measurable_markMap t).comp (measurable_unmarked t))).snd.fst)

def restoreCanonicalMark (e : PlaneRay) : PlaneRay :=
  decodePlane (encodeRealPath e.U,encodeRealPath (restoredGap e),
    encodeRealPath (fun t=>(e.η t).re),encodeRealPath (fun t=>(e.η t).im))

theorem measurable_restoreCanonicalMark : Measurable restoreCanonicalMark :=
  measurable_decodePlane.comp ((measurable_encodeRealPath.comp N20_0.measurable_planeU).prodMk
    ((measurable_encodeRealPath.comp measurable_restoredGap).prodMk
      ((measurable_encodeRealPath.comp (Measurable.of_eval fun t=>Complex.measurable_re.comp
        ((measurable_pi_apply t).comp N20_0.measurable_planeη))).prodMk
        (measurable_encodeRealPath.comp (Measurable.of_eval fun t=>Complex.measurable_im.comp
        ((measurable_pi_apply t).comp N20_0.measurable_planeη))))))

theorem restoredGap_forget (e : PlaneRay) : restoredGap e.forget=restoredGap e := rfl

theorem restoreCanonicalMark_forget (e : PlaneRay) : restoreCanonicalMark e.forget=restoreCanonicalMark e := rfl

theorem restoreCanonicalMark_eq {e : PlaneRay} (he : e∈N20_0.planeCont)
    (hX : ∀ c,PassiveFrom e.U e.X c) : restoreCanonicalMark e=e := by
  have hgap : restoredGap e=e.X := by
    funext t
    unfold restoredGap
    rw [markMap_unmarked he.1.1 hX t]
    simp [PlaneRay.past]
  unfold restoreCanonicalMark
  rw [hgap]
  exact decodePlane_encode he

theorem restoreCanonicalMark_driver {e : PlaneRay} (hU : Continuous e.U) :
    (restoreCanonicalMark e).U=e.U := decodeRealPath_encode hU

theorem restoreCanonicalMark_tip {e : PlaneRay} (hη : Continuous e.η) :
    (restoreCanonicalMark e).η=e.η := by
  unfold restoreCanonicalMark decodePlane
  have hre : Continuous (fun t=>(e.η t).re) := Complex.continuous_re.comp hη
  have him : Continuous (fun t=>(e.η t).im) := Complex.continuous_im.comp hη
  simp only [decodeRealPath_encode hre,decodeRealPath_encode him,Complex.re_add_im]

/-- Canonical marks are restored from the unmarked whole-plane ray law,
using the canonical reference read and deterministic passive uniqueness. -/
theorem ae_restoreCanonicalMark {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K)
    (hKray : K.map Prod.fst=p.rayLaw) (hC : ∀ᵐ x∂J,x.1.canonical) :
    (fun x : PlanePair p=>restoreCanonicalMark x.1.forget)=ᵐ[J] Prod.fst := by
  have hreference : (fun e=>restoreCanonicalMark e.forget)=ᵐ[p.rayLaw] id := by
    filter_upwards [ae_passive p hp,(rayLaw_planeLaw p hp).2.1] with e he hg
    rw [restoreCanonicalMark_forget]
    exact restoreCanonicalMark_eq ⟨N20_0.continuous_of_generated hg.1,hg.2.1⟩ he.2
  have hforget := (actual_ray_law_eq hp hJ hK).2
  have hmap : J.map (fun x=>restoreCanonicalMark x.1.forget)=p.rayLaw := by
    have h := congrArg (Measure.map restoreCanonicalMark) hforget
    change Measure.map restoreCanonicalMark (J.map (PlaneRay.forget ∘ Prod.fst))=Measure.map restoreCanonicalMark (K.map (PlaneRay.forget ∘ Prod.fst)) at h
    rw [Measure.map_map measurable_restoreCanonicalMark (measurable_forget.comp measurable_fst),
      Measure.map_map measurable_restoreCanonicalMark (measurable_forget.comp measurable_fst)] at h
    change J.map (fun x=>restoreCanonicalMark x.1.forget)=K.map ((fun e=>restoreCanonicalMark e.forget) ∘ Prod.fst) at h
    change J.map (fun x=>restoreCanonicalMark x.1.forget)=K.map ((restoreCanonicalMark ∘ PlaneRay.forget) ∘ Prod.fst) at h
    rw [← Measure.map_map (measurable_restoreCanonicalMark.comp measurable_forget) measurable_fst,hKray,
      show restoreCanonicalMark ∘ PlaneRay.forget=(fun e=>restoreCanonicalMark e.forget) from rfl,Measure.map_congr hreference,Measure.map_id] at h
    exact h
  have hCr : ∀ᵐ x∂J,(restoreCanonicalMark x.1.forget).canonical :=
    ae_of_ae_map ((measurable_restoreCanonicalMark.comp measurable_forget).comp measurable_fst).aemeasurable
      (hmap.symm ▸ rayLaw_canonical p hp)
  filter_upwards [hJ.2.2.1,hC,hCr] with x hx hc hcr
  rw [restoreCanonicalMark_forget] at hcr ⊢
  have hcont := admissible_cont hx
  have hU := restoreCanonicalMark_driver hcont.1.1
  have hη := restoreCanonicalMark_tip hcont.1.2
  have hX := canonical_separator_unique hcr hc hU
  generalize hE : restoreCanonicalMark x.1=e at *
  generalize hF : x.1=f at *
  cases e;cases f
  simp only [PlaneRay.mk.injEq] at *
  exact ⟨hU,hX,hη⟩

end IGBlueprint.Lib.N21_3
