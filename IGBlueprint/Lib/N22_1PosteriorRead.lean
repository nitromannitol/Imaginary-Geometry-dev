import IGBlueprint.Lib.N20_0RecordMeas
import IGBlueprint.Lib.N24_4Lift
import IGBlueprint.CompactExits

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0

def turnIndex (u : ℝ) : ℤ := ⌊(u-fracTurn u)/fullTurn+1/2⌋

theorem measurable_turnIndex : Measurable turnIndex := by
  have hm : Measurable fracTurn := Complex.measurable_arg.comp N21_2.continuous_cis.measurable
  exact (((measurable_id.sub hm).div_const _).add_const _).floor

theorem turnIndex_eq (e : PlaneRay) (t : ℝ) : e.index t=turnIndex (e.U t) := by
  obtain ⟨n,hn⟩ := N24_4.integer_angle (e.U t)
  have he : e.U t=fracTurn (e.U t)+(-n:ℤ)*fullTurn := by
    rw [hn,Int.cast_neg,fullTurn]
    ring
  have hi : e.U t=fracTurn (e.U t)+(e.index t:ℝ)*fullTurn := by
    unfold PlaneRay.index
    exact Classical.epsilon_spec (p := fun i : ℤ => e.U t=fracTurn (e.U t)+(i:ℝ)*fullTurn) ⟨-n,he⟩
  have hpi : fullTurn≠0 := by unfold fullTurn;positivity
  have hEq : (e.U t-fracTurn (e.U t))/fullTurn=(e.index t:ℝ) := by
    apply (div_eq_iff hpi).2
    linarith
  unfold turnIndex
  rw [hEq,add_comm,Int.floor_add_intCast]
  norm_num

theorem measurable_noLift_cont {Ω : Type} [MeasurableSpace Ω] {R : Ω→PlaneRay}
    (hR : Measurable R) (hc : ∀ x,R x∈planeCont) {s : Ω→ℝ} (hs : Measurable s) :
    Measurable (fun x=>(R x).noLift (s x)) := by
  have hU := (measurable_planeEval hR hc hs).1
  have hfrac : Measurable (fun x=>fracTurn ((R x).U (s x))) :=
    (Complex.measurable_arg.comp N21_2.continuous_cis.measurable).comp hU
  have hV (u : ℝ) := measurable_planeEval hR hc (hs.min (measurable_const : Measurable (fun _ : Ω=>u)))
  let f (x : Ω) := (R x).noLift (s x)
  have h1 (x : Ω) : Continuous (f x).U := by
    exact continuous_const.add (((hc x).1.1.comp (continuous_id.min continuous_const)).sub continuous_const)
  have h2 (x : Ω) : Continuous (f x).X := (hc x).2.comp (continuous_const.min continuous_id)
  have h3 (x : Ω) : Continuous (f x).η := (hc x).1.2.comp (continuous_const.min continuous_id)
  apply measurable_comap_iff.2
  change Measurable (fun x=>((f x).U,(f x).X,(f x).η,
    decide (Continuous (f x).U∧Continuous (f x).η),decide (Continuous (f x).X)))
  simp only [h1,h2,h3,true_and,decide_true]
  have hU' : Measurable (fun x => (f x).U) := by
    apply Measurable.of_eval
    intro u
    change Measurable (fun x => fracTurn ((R x).U (s x)) + ((R x).U (min u (s x)) - (R x).U (s x)))
    simp only [min_comm u]
    exact hfrac.add ((hV u).1.sub hU)
  exact hU'.prodMk ((Measurable.of_eval fun u=>(hV u).2.1).prodMk
    ((Measurable.of_eval fun u=>(hV u).2.2).prodMk (measurable_const.prodMk measurable_const)))

theorem aemeasurable_noLift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω→PlaneRay} (hR : Measurable R) (hc : ∀ᵐ x∂P,R x∈planeCont)
    {s : Ω→ℝ} (hs : AEMeasurable s P) :
    AEMeasurable (fun x=>(R x).noLift (s x)) P := by
  let R' := planeContinuous ∘ R
  have hR' : Measurable R' := measurable_planeContinuous.comp hR
  have hc' (x : Ω) : R' x∈planeCont := planeContinuous_cont _
  refine (measurable_noLift_cont hR' hc' hs.measurable_mk).aemeasurable.congr ?_
  filter_upwards [hc,hs.ae_eq_mk] with x hx hy
  simp [R',planeContinuous,hx,←hy]

theorem aemeasurable_index {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω→PlaneRay} (hR : Measurable R) (hc : ∀ᵐ x∂P,R x∈planeCont)
    {s : Ω→ℝ} (hs : AEMeasurable s P) :
    AEMeasurable (fun x=>(R x).index (s x)) P := by
  let R' := planeContinuous ∘ R
  have hR' : Measurable R' := measurable_planeContinuous.comp hR
  have hc' (x : Ω) : R' x∈planeCont := planeContinuous_cont _
  refine (measurable_turnIndex.comp (measurable_planeEval hR' hc' hs.measurable_mk).1).aemeasurable.congr ?_
  filter_upwards [hc,hs.ae_eq_mk] with x hx hy
  simp [R',planeContinuous,hx,←hy,turnIndex_eq]

end IGBlueprint.Lib.N22_1
