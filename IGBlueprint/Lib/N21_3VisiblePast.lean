import IGBlueprint.Lib.N21_3VisibleRecord
import IGBlueprint.Lib.N21_3CenterLift

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N20_0

theorem measurable_read_congr {Ω H Y : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace Y] {P : Measure Ω} {F : Ω→H} {f g : Ω→Y}
    (hf : Measurable f) (hg : Measurable[readSigma P F] g) (he : f=ᵐ[P] g) :
    Measurable[readSigma P F] f := by
  intro A hA
  obtain ⟨B,hB,hAB⟩ := known_of_readSigma P F (hg hA)
  refine MeasurableSpace.measurableSet_generateFrom ⟨hf hA,B,hB,?_⟩
  filter_upwards [he,hAB] with x hx hy
  simpa only [mem_preimage,hx] using hy

def actualPhasePast (p : Seed) (s : ℝ) (x : PlanePair p) :=
  (pastNoiseRead (actualNoise p) s x,phaseCircle p s x)

theorem measurable_actualPhasePast (p : Seed) (s : ℝ) : Measurable (actualPhasePast p s) :=
  (measurable_pastNoiseRead (measurable_actualNoise p) s).prodMk (measurable_phaseCircle p s)

theorem visibleRay_generated {p : Seed} {e : PlaneRay} (he : e.generated) :
    (visibleRay p e).generated := by
  unfold visibleRay
  split_ifs
  · exact forget_generated he
  · exact he

theorem visibleRay_cont {p : Seed} {e : PlaneRay} (he : e.admissible) :
    visibleRay p e ∈ planeCont := by
  have hc := admissible_cont he
  by_cases hr : p.ρ=0
  · simp only [visibleRay,if_pos hr,PlaneRay.forget]
    exact ⟨hc.1,continuous_const⟩
  · simpa [visibleRay,hr] using hc

theorem visible_phaseReal (p : Seed) (e : PlaneRay) (s : ℝ) :
    phaseReal p (visibleRay p e) s=phaseReal p e s := by
  by_cases hr : p.ρ=0 <;> simp [visibleRay,hr,phaseReal,PlaneRay.forget]

abbrev VisibleRec := ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord

def readPhasePast (p : Seed) (s : ℝ) (z : VisibleRec) : (ℝ→ℝ)×AddCircle fullTurn :=
  ((fun v=> -(cc p+uu p)*liftInc (fun w=>(z.2.1 w).1) (min s v) (s-min s v)+
        uu p*((z.2.1 (min s v)).2.1-(z.2.1 s).2.1)+p.b*(min s v-s)),
    (((z.2.1 s).1.arg+p.ρ/(p.ρ+2)*(z.2.1 s).2.1):ℝ))

theorem measurable_readPhasePast (p : Seed) (s : ℝ) : Measurable (readPhasePast p s) := by
  have hEval (u : ℝ) : Measurable (fun z : VisibleRec=>z.2.1 u) :=
    (measurable_pi_apply u).comp measurable_snd.fst
  unfold readPhasePast
  refine (Measurable.of_eval fun v=>?_).prodMk ?_
  · let u := min s v
    have hG : Measurable (fun z : VisibleRec=>fun w : ℝ=>((z.2.1 w).1,(z.2.1 w).2.2)) :=
      Measurable.of_eval fun w=>(hEval w).fst.prodMk (hEval w).snd.snd
    have hL := (measurable_liftInc u (s-u)).comp hG
    change Measurable (fun z : VisibleRec=>liftInc (fun w=>(z.2.1 w).1) u (s-u)) at hL
    exact ((measurable_const.mul hL).add (measurable_const.mul ((hEval u).snd.fst.sub (hEval s).snd.fst))).add measurable_const
  · exact AddCircle.measurable_mk'.comp ((Complex.measurable_arg.comp (hEval s).fst).add
      (measurable_const.mul (hEval s).snd.fst))

theorem phasePast_ae_visible {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (s : ℝ) :
    actualPhasePast p s=ᵐ[J] readPhasePast p s ∘ VisibleRecord p s := by
  filter_upwards [hJ.2.2.1] with x hx
  let e := visibleRay p x.1
  have hc := visibleRay_cont (p:=p) hx
  apply Prod.ext
  · funext v
    let u := min s v
    have hCl : Continuous (fun w=>e.U (min w s)) := hc.1.1.comp (continuous_id.min continuous_const)
    have hu_le : u ≤ s := min_le_left _ _
    have hu : min u s=u := min_eq_left hu_le
    have hlift : liftInc (fun w=>cis (e.U (min w s))) u (s-u)=e.U s-e.U u := by
      rw [liftInc_eq hCl u (sub_nonneg.2 hu_le)]
      rw [show u+(s-u)=s by ring,min_self,hu]
    change actualNoise p u x-actualNoise p s x =
      -(cc p+uu p)*liftInc (fun w=>cis (e.U (min w s))) u (s-u)+
        uu p*(e.X (min u s)-e.X (min s s))+p.b*(u-s)
    rw [hlift,hu,min_self]
    simp only [actualNoise,planeContinuous_eq_of_admissible hx,← visible_centerValue p x.1 u,
      ← visible_centerValue p x.1 s,← visible_centerValue p x.1 0]
    change centerValue e p u-centerValue e p 0-(centerValue e p s-centerValue e p 0)=_
    simp only [centerValue_explicit,PlaneRay.V]
    ring
  · apply coe_eq_of_cis_eq
    simp only [VisibleRecord,PlaneRay.record,PlaneRay.past,min_self]
    change cis (phaseReal p x.1 s)=cis ((cis (e.U s)).arg+p.ρ/(p.ρ+2)*e.X s)
    rw [← visible_phaseReal p x.1 s]
    change cis (e.U s+p.ρ/(p.ρ+2)*e.X s)=cis (fracTurn (e.U s)+p.ρ/(p.ρ+2)*e.X s)
    rw [N21_2.cis_add,N21_2.cis_add,N24_5Scale.cis_fracTurn]

theorem phasePast_read_visible {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (s : ℝ) :
    Measurable[readSigma J (VisibleRecord p s)] (actualPhasePast p s) :=
  measurable_read_congr (measurable_actualPhasePast p s)
    (measurable_readSigma J (measurable_readPhasePast p s)
      ((measurable_readPhasePast p s).comp (measurable_visibleRecord p s)) (fun _=>rfl))
    (phasePast_ae_visible hp hJ s)

end IGBlueprint.Lib.N21_3
