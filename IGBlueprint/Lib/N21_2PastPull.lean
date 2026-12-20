import IGBlueprint.Lib.N21_2PlaneRecordRead
import IGBlueprint.Lib.AeFactor

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem trace_eq_of_past {e f : PlaneRay} {s : ℝ} (h : e.past s=f.past s) :
    e.trace s=f.trace s := by
  have he (u : ℝ) (hu : u ≤ s) : e.η u=f.η u := by
    have hh := congrArg (fun x : ℂ × ℝ × ℂ =>x.2.2) (congrFun h u)
    simpa [PlaneRay.past,min_eq_left hu] using hh
  ext z
  simp only [PlaneRay.trace,mem_insert_iff,mem_image,mem_Iic]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,hu,(he u hu).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,hu,he u hu⟩

theorem physical_pull_eq_of_past {e f : PlaneRay} {s : ℝ} (h : e.past s=f.past s)
    (p : Seed) (V : Window) (g : DiskField) :
    pullAdd V (e.jCoord s) (e.chartTerm p s) g=pullAdd V (f.jCoord s) (f.chartTerm p s) g := by
  have htrace := trace_eq_of_past h
  have hj : e.jCoord s=f.jCoord s := by
    unfold PlaneRay.jCoord PlaneRay.j PlaneRay.inv
    rw [htrace]
  have hex : e.exterior s=f.exterior s := by unfold PlaneRay.exterior PlaneRay.domain;rw [htrace]
  have hlog (g : ℂ→ℂ) : e.extLog s g=f.extLog s g := by unfold PlaneRay.extLog;rw [hex]
  have ht : e.chartTerm p s=f.chartTerm p s := by
    funext z
    unfold PlaneRay.chartTerm
    rw [hj,hlog,hlog]
  rw [hj,ht]

/-- The physical field in a common exterior window is read from the
past code at its cut and the absolute disk field alone, uniformly
for all later extensions of that past. -/
theorem exists_cut_past_pull (p : Seed) (hp : p.good) (s : ℝ) (V : Window)
    (hV : ∀ e : PlaneRay,e.generated→points V⊆e.exterior s) :
    ∃ f : PlanePastCode × DiskField→Fld V,Measurable f ∧
      ∀ᵐ e∂p.rayLaw,∀ g : DiskField,f (encodePlanePast (e.past s),g)=pullAdd V (e.jCoord s) (e.chartTerm p s) g := by
  obtain ⟨E,hE,hGood,hfull⟩ := exists_good_plane_codes p hp
  have hPL := N21_3.rayLaw_planeLaw p hp
  letI := hPL.1
  have hne : E.Nonempty := by
    obtain ⟨e,he⟩ := hfull.exists
    exact ⟨encodePlane e,he⟩
  letI : Nonempty E := hne.to_subtype
  letI : StandardBorelSpace E := hE.standardBorel
  let e (c : E) := decodePlane c.1
  have hem : Measurable e := measurable_decodePlane.comp measurable_subtype_coe
  have heg (c : E) : (e c).generated := (hGood c.1 c.2).1
  have hec (c : E) : N20_0.planeCont (e c) := decodePlane_cont c.1
  let F (x : E × DiskField) := (encodePlanePast ((e x.1).past s),x.2)
  let H (x : E × DiskField) := pullAdd V ((e x.1).jCoord s) ((e x.1).chartTerm p s) x.2
  have hP : Measurable (fun c : E=>(e c).past s) :=
    measurable_snd.fst.comp (N20_0.measurable_record_of_cont hem hec measurable_const p.ρ)
  have hFm : Measurable F := ((measurable_encodePlanePast.comp hP).comp measurable_fst).prodMk measurable_snd
  have hHm : Measurable H := measurable_exterior_pull (e:=e) hem heg p s V (fun c=>hV _ (heg c))
  let g (y : PlanePastCode × DiskField) := H (Function.invFun F y)
  have hfac (x : E × DiskField) : H x=g (F x) := by
    have he : F (Function.invFun F (F x))=F x := Function.invFun_eq ⟨x,rfl⟩
    have hp' := encodePlanePast_injectiveOn (continuous_planePast (hec (Function.invFun F (F x)).1) s)
      (continuous_planePast (hec x.1) s) (congrArg Prod.fst he)
    have hg := congrArg Prod.snd he
    change (Function.invFun F (F x)).2=x.2 at hg
    unfold g H
    rw [hg]
    exact (physical_pull_eq_of_past hp' p V x.2).symm
  letI : StandardBorelSpace (ℕ→ℝ) := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace InteractingSLE.Sec2.Assembly.PCode := StandardBorelSpace.pi_countable
  letI : StandardBorelSpace RealPathCode := StandardBorelSpace.prod
  letI : StandardBorelSpace PlanePastCode := StandardBorelSpace.prod
  letI : StandardBorelSpace (E × DiskField) := StandardBorelSpace.prod
  letI : StandardBorelSpace (PlanePastCode × DiskField) := StandardBorelSpace.prod
  obtain ⟨f,hf,hEq⟩ := AeFactor.exists_factor hFm hHm (E:=univ) MeasurableSet.univ (ψ:=g) (fun x _=>hfac x)
  refine ⟨f,hf,?_⟩
  filter_upwards [hfull,hPL.2.1] with a ha hg h
  let c : E := ⟨encodePlane a,ha⟩
  have hdec : e c=a := decodePlane_encode ⟨N20_0.continuous_of_generated hg.1,hg.2.1⟩
  have heq := hEq (c,h) (mem_univ _)
  change pullAdd V ((e c).jCoord s) ((e c).chartTerm p s) h=f (encodePlanePast ((e c).past s),h) at heq
  rw [hdec] at heq
  exact heq.symm

end IGBlueprint.Lib.N21_2
