import IGBlueprint.Lib.N22_1EntranceSampler
import IGBlueprint.Lib.N22_1ReindexLaw
import IGBlueprint.Lib.N22_1MarkedRecord

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 LQGMetric

/-- One entrance intensity component, with the integer lift fixed at an
arbitrary deterministic anchor instead of time zero. -/
def anchoredSampler (p : Seed) (a : ℝ) (i : ℤ) (F : EntranceSample→PlaneField) (x : EntranceSample) : PlaneRay×PlaneField :=
    absoluteSampler p F (x,i-(entranceJoin p x).1.index a)

theorem measurable_entrance_index (p : Seed) (a : ℝ) : Measurable (fun x : EntranceSample=>(entranceJoin p x).1.index a) := by
  have he : Measurable (fun x : EntranceSample=>(entranceJoin p x).1) := measurable_fst.comp (measurable_entranceJoin p)
  have hc (x : EntranceSample) : (entranceJoin p x).1∈N20_0.planeCont := decodePlane_cont (x.1 0).1
  simp_rw [turnIndex_eq]
  exact measurable_turnIndex.comp (N20_0.measurable_planeEval he hc measurable_const).1

theorem measurable_anchoredSampler (p : Seed) (a : ℝ) (i : ℤ) {F : EntranceSample→PlaneField} (hF : Measurable F) :
    Measurable (anchoredSampler p a i F) :=
  (measurable_absoluteSampler p hF).comp (measurable_id.prodMk (measurable_const.sub (measurable_entrance_index p a)))

theorem anchoredSampler_index (p : Seed) (a : ℝ) (i : ℤ) (F : EntranceSample→PlaneField) (x : EntranceSample) :
    (anchoredSampler p a i F x).1.index a=i := by
  change (liftRay (entranceJoin p x).1 (i-(entranceJoin p x).1.index a)).index a=i
  rw [liftRay_index]
  omega

theorem absolute_eq_anchor_sum (p : Seed) (a : ℝ) {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    {F : EntranceSample→PlaneField} (hF : Measurable F) :
    (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)=
      Measure.sum (fun i : ℤ=>Q.map (anchoredSampler p a i F)) := by
  let j (x : EntranceSample) := -(entranceJoin p x).1.index a
  have hj : Measurable j := (measurable_entrance_index p a).neg
  let G (z : EntranceSample×ℤ) := absoluteSampler p F (z.1,z.2+j z.1)
  have hG : Measurable G := (measurable_absoluteSampler p hF).comp (measurable_fst.prodMk (measurable_snd.add (hj.comp measurable_fst)))
  rw [←map_count_reindex hj (measurable_absoluteSampler p hF)]
  change (Q.prod (Measure.count : Measure ℤ)).map G=_
  rw [show (Measure.count : Measure ℤ)=Measure.sum Measure.dirac from rfl,Measure.prod_sum_right,Measure.map_sum hG.aemeasurable]
  simp_rw [Measure.prod_dirac,Measure.map_map hG measurable_prodMk_right]
  rfl

theorem anchored_sampler_rayLaw (p : Seed) (a : ℝ) (i : ℤ) {Q : Measure EntranceSample}
    {F : EntranceSample→PlaneField} (hF : Measurable F)
    (hQ : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw) :
    (Q.map (anchoredSampler p a i F)).map Prod.fst=p.rayLaw.map (anchoredRay a i) := by
  have he : Measurable (fun x : EntranceSample=>(entranceJoin p x).1) := measurable_fst.comp (measurable_entranceJoin p)
  have hc (x : EntranceSample) : (entranceJoin p x).1∈N20_0.planeCont := decodePlane_cont (x.1 0).1
  have hR : AEMeasurable (anchoredRay a i) p.rayLaw := aemeasurable_anchoredRay
    (hQ ▸ (ae_map_iff he.aemeasurable N20_0.measurableSet_planeCont).2 (ae_of_all Q hc)) a i
  rw [←hQ] at hR
  rw [Measure.map_map measurable_fst (measurable_anchoredSampler p a i hF),←hQ,
    AEMeasurable.map_map_of_aemeasurable hR he.aemeasurable]
  rfl

/-- Every absolute marked stopping rule induces the quotient stopping
rule on every fixed-index component, at every deterministic anchor. -/
theorem sampler_anchoredStop (p : Seed) (hp : p.good) (a : ℝ) (i : ℤ)
    {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    {F : EntranceSample→PlaneField} (hF : Measurable F)
    (hQ : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw) {τ : PlaneRay→ℝ}
    (hτ : RecordStop ((ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)).map Prod.fst) PlaneRay.absolute τ) :
    RecordStop p.rayLaw PlaneRay.past (fun e=>max a (τ (anchoredRay a i e))) := by
  let J := (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
  let Jᵢ := Q.map (anchoredSampler p a i F)
  have hle : Jᵢ≤J := by
    simp only [J,absolute_eq_anchor_sum p a hF,Jᵢ]
    exact Measure.le_sum (fun j : ℤ=>Q.map (anchoredSampler p a j F)) i
  have hr : ENNReal.ofReal p.r≠0 := ENNReal.ofReal_ne_zero_iff.2 (seed_r_pos hp)
  have hac : Jᵢ≪ENNReal.ofReal p.r • J := (Measure.absolutelyContinuous_of_le hle).trans
    (Measure.absolutelyContinuous_smul hr)
  have hτ' := recordStop_mono_ac (hac.map measurable_fst) hτ
  rw [anchored_sampler_rayLaw p a i hF hQ] at hτ'
  have hc : ∀ᵐ e∂p.rayLaw,e∈N20_0.planeCont := (rayLaw_planeLaw p hp).2.1.mono fun e h=>⟨N20_0.continuous_of_generated h.1,h.2.1⟩
  exact anchored_recordStop hc a i hτ'

end IGBlueprint.Lib.N22_1
