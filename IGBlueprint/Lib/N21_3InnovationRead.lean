import IGBlueprint.Lib.N21_3CircleInnovation
import IGBlueprint.Lib.N21_3PastVisible
import IGBlueprint.Lib.N21_3FiniteInnovation

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N20_0

local instance : Fact (0<fullTurn) := ⟨by unfold fullTurn;positivity⟩

def reconstructPhasePast (p : Seed) (hp : p.good) {s t : ℝ} (hst : s ≤ t)
    (z : VisibleRec × (Icc s t→AddCircle p.r)) : (ℝ→ℝ)×AddCircle fullTurn :=
  letI : Fact (0<p.r) := ⟨N21_2.seed_r_pos hp⟩
  let A := readPhasePast p s z.1
  (fun u=>A.1 u+futureNoiseRead hst z.2 u-futureNoiseRead hst z.2 t,
    A.2+((futureNoiseRead hst z.2 t-p.b*(t-s))/(cc p+uu p):ℝ))

theorem measurable_reconstructPhasePast (p : Seed) (hp : p.good) {s t : ℝ} (hst : s ≤ t) :
    Measurable (reconstructPhasePast p hp hst) := by
  letI : Fact (0<p.r) := ⟨N21_2.seed_r_pos hp⟩
  have hA : Measurable (fun z : VisibleRec × (Icc s t→AddCircle p.r)=>readPhasePast p s z.1) :=
    (measurable_readPhasePast p s).comp measurable_fst
  have hF (u : ℝ) : Measurable (fun z : VisibleRec × (Icc s t→AddCircle p.r)=>futureNoiseRead hst z.2 u) :=
    (measurable_futureNoiseRead hst u).comp measurable_snd
  exact (Measurable.of_eval fun u=>(((measurable_pi_apply u).comp hA.fst).add (hF u)).sub (hF t)).prodMk
    (hA.snd.add (AddCircle.measurable_mk'.comp ((hF t).sub_const _ |>.div_const _)))

theorem phasePast_ae_innovation {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) {s t : ℝ} (hst : s ≤ t) :
    actualPhasePast p t=ᵐ[J] reconstructPhasePast p hp hst ∘ innovationRecord p s t := by
  letI : Fact (0<p.r) := ⟨N21_2.seed_r_pos hp⟩
  filter_upwards [phasePast_ae_visible hp hJ s,ae_phaseCircle_increment hp hJ s t] with x hx hφ
  have hF (u : ℝ) := futureNoiseRead_actual hp hst x u
  have hFt : futureNoiseRead hst (fun v : Icc s t=>circleDelta p s v x) t=actualNoise p t x-actualNoise p s x := by
    simpa [min_self,max_eq_right hst] using hF t
  change actualPhasePast p t x=
    ((fun u=>(readPhasePast p s (VisibleRecord p s x)).1 u+
      futureNoiseRead hst (fun v : Icc s t=>circleDelta p s v x) u-
      futureNoiseRead hst (fun v : Icc s t=>circleDelta p s v x) t),
      (readPhasePast p s (VisibleRecord p s x)).2+
        ((futureNoiseRead hst (fun v : Icc s t=>circleDelta p s v x) t-p.b*(t-s))/(cc p+uu p):ℝ))
  rw [← show actualPhasePast p s x=readPhasePast p s (VisibleRecord p s x) from hx]
  apply Prod.ext
  · funext u
    simp only [actualPhasePast,pastNoiseRead,hFt,hF,min_self,max_eq_right hst]
    by_cases hu : u ≤ s
    · rw [min_eq_right (hu.trans hst),min_eq_right hu,max_eq_left hu]
      ring
    · have hsu := le_of_not_ge hu
      rw [min_eq_left hsu,max_eq_right (le_min hst hsu)]
      ring
  · simpa [actualPhasePast,hFt] using hφ

theorem readSigma_of_read {Ω H K : Type} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace K]
    {P : Measure Ω} {F : Ω→H} {G : Ω→K} (hG : Measurable[readSigma P F] G) :
    readSigma P G≤readSigma P F := by
  apply MeasurableSpace.generateFrom_le
  intro A hA
  obtain ⟨B,⟨C,hC,rfl⟩,hAB⟩ := hA.2
  obtain ⟨D,hD,hBD⟩ := known_of_readSigma P F (hG hC)
  exact MeasurableSpace.measurableSet_generateFrom ⟨hA.1,D,hD,(hAB.and hBD).mono fun _ h=>h.1.trans h.2⟩

theorem visibleRecord_read_innovation {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) {s t : ℝ} (hst : s ≤ t) :
    Measurable[readSigma J (innovationRecord p s t)] (VisibleRecord p t) := by
  have hG : Measurable[readSigma J (innovationRecord p s t)] (actualPhasePast p t) :=
    measurable_read_congr (measurable_actualPhasePast p t)
      (measurable_readSigma J (measurable_reconstructPhasePast p hp hst)
        ((measurable_reconstructPhasePast p hp hst).comp (measurable_innovationRecord p s t)) (fun _=>rfl))
      (phasePast_ae_innovation hp hJ hst)
  exact (visible_record_read_phasePast hp hJ t).mono (readSigma_of_read hG) le_rfl

theorem observed_innovation_le {p : Seed} (hp : p.good) (J : Measure (PlanePair p)) (s t : ℝ) :
    letI : Fact (0<p.r) := ⟨N21_2.seed_r_pos hp⟩
    observed (innovationRecord p s t)≤allInnovation (visibleFilt p J) (noiseCircle p) s t := by
  letI : Fact (0<p.r) := ⟨N21_2.seed_r_pos hp⟩
  have h1 : Measurable[allInnovation (visibleFilt p J) (noiseCircle p) s t] (VisibleRecord p s) := (measurable_readSigma J measurable_id
    (measurable_visibleRecord p s) (fun _=>rfl)).mono le_sup_left le_rfl
  have h2 : Measurable[allInnovation (visibleFilt p J) (noiseCircle p) s t] (fun x : PlanePair p=>fun u : Icc s t=>circleDelta p s u x) := by
    letI : MeasurableSpace (PlanePair p) := allInnovation (visibleFilt p J) (noiseCircle p) s t
    apply Measurable.of_eval
    intro u
    have he : circleDelta p s u=circleIncrement (noiseCircle p) s u := by funext x;exact AddCircle.coe_sub p.r _ _
    rw [he]
    exact Measurable.of_comap_le ((le_iSup (fun v : Icc s t=>observed (circleIncrement (noiseCircle p) s v)) u).trans le_sup_right)
  exact (h1.prodMk h2).comap_le

end IGBlueprint.Lib.N21_3
