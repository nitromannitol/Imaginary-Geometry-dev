import IGBlueprint.Lib.N22_1PathExit
import IGBlueprint.Lib.N21_2Anchor
import IGBlueprint.Lib.N22_1EntranceSampler
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.S22Data

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- The entrance graph supplies the first-exit curve for every absolute
lift of the actual entrance sample through a single Borel quotient reader. -/
theorem absolute_graph_reader {p : Seed} (hp : p.good) {U V : Window} (hV : exitWindow V U)
    (hGraph : PlaneGraph p) {Q : Measure N21_2.EntranceSample} [IsProbabilityMeasure Q]
    {F : N21_2.EntranceSample→PlaneField} (hJoin : Q.map (entranceJoin p)=entrance p)
    (hRed : ∀ᵐ x∂Q,reduceField p.r (F x)=reduceField p.r x.2) :
    ∃ f : ModField ⊤ p.r→Curve, Measurable f ∧
      ∀ᵐ x∂Q.prod (Measure.count : Measure ℤ),
        f (reduceField p.r ((absoluteSampler p F x).2))=
          ((absoluteSampler p F x).1.exitRay V).exitPath V := by
  obtain ⟨_,g,hg,hRec⟩ := hGraph
  let cut (c : Curve) := c.through (pt '' points V)ᶜ
  have hcut : Measurable cut := N37_3.measurable_through
    (OnePoint.isOpenMap_coe _ V.isOpen).isClosed_compl
  let f := cut∘g
  have hP : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  have hJ := measurable_entranceJoin p
  have hRecQ := ae_of_ae_map hJ.aemeasurable (hJoin.symm ▸ hRec)
  have hGenJ : ∀ᵐ x∂entrance p,x.1.generated :=
    ae_of_ae_map measurable_fst.aemeasurable
      (hP.1.1.symm ▸ (rayLaw_planeLaw p hp).2.1.mono fun e he=>he.1)
  have hGen : ∀ᵐ x∂Q,(entranceJoin p x).1.generated :=
    ae_of_ae_map hJ.aemeasurable (hJoin.symm ▸ hGenJ)
  have hTransRay : ∀ᵐ e∂p.rayLaw,Tendsto e.η atTop (Bornology.cobounded ℂ) :=
    (n20_1 p.q p.ρ p.μ hp.1 hp.2).2.mono fun e he=>N24_5.tendsto_cobounded_of_pt he
  have hTransJ : ∀ᵐ x∂entrance p,Tendsto x.1.η atTop (Bornology.cobounded ℂ) :=
    ae_of_ae_map measurable_fst.aemeasurable (hP.1.1.symm ▸ hTransRay)
  have hTrans : ∀ᵐ x∂Q,Tendsto (entranceJoin p x).1.η atTop (Bornology.cobounded ℂ) :=
    ae_of_ae_map hJ.aemeasurable (hJoin.symm ▸ hTransJ)
  have hCurve : ∀ᵐ x∂Q,f (reduceField p.r (F x))=(entranceJoin p x).1.exitPath V := by
    filter_upwards [hRecQ,hGen,hTrans,hRed] with x hrec hgen ht hr
    let e := (entranceJoin p x).1
    change e.generated at hgen
    change Tendsto e.η atTop (Bornology.cobounded ℂ) at ht
    have hhit := generated_has_exit hgen hV.1 (hV.2.2.1.isBounded.subset subset_closure)
    obtain ⟨hT,hStop⟩ := exitRay_stopped_of_hit hV.1 (N20_0.continuous_of_generated hgen).2 (hgen 0).1 hhit
    have hhit' : e.η (e.exitTime V)∉points V := by
      have hh := hStop.1
      change (e.exitRay V).η ((e.exitRay V).exitTime V)∉points V at hh
      rw [hT] at hh
      simpa [PlaneRay.exitRay,PlaneRay.absolute] using hh
    have hprev (s : ℝ) (hs : s<e.exitTime V) : e.η s∈points V := by
      have hh := hStop.2.1 s (by rwa [hT])
      simpa [PlaneRay.exitRay,PlaneRay.absolute,min_eq_right hs.le] using hh
    change g (reduceField p.r x.2)=e.path at hrec
    change cut (g (reduceField p.r (F x)))=e.exitPath V
    rw [hr,hrec,exitPath_eq_through hV.1 hgen ht hhit' hprev]
  refine ⟨f,hcut.comp hg,?_⟩
  have hLift {A : N21_2.EntranceSample→Prop} (ha : ∀ᵐ x∂Q,A x) :
      ∀ᵐ x∂Q.prod (Measure.count : Measure ℤ),A x.1 :=
    Measure.quasiMeasurePreserving_fst.ae ha
  filter_upwards [hLift hCurve,hLift hGen] with x hx hg'
  let e := (entranceJoin p x.1).1
  change e.generated at hg'
  have hhit := generated_has_exit hg' hV.1 (hV.2.2.1.isBounded.subset subset_closure)
  obtain ⟨hT,_⟩ := exitRay_stopped_of_hit hV.1 (N20_0.continuous_of_generated hg').2 (hg' 0).1 hhit
  have hShift : reduceField p.r (shift (F x.1) ((x.2:ℝ)*p.r))=reduceField p.r (F x.1) :=
    (reduce_eq_iff_window.2 ⟨x.2,rfl⟩).symm
  change f (reduceField p.r (shift (F x.1) ((x.2:ℝ)*p.r)))=((liftRay e x.2).exitRay V).exitPath V
  rw [hShift,hx]
  change e.exitPath V=(e.exitRay V).exitPath V
  unfold PlaneRay.exitPath
  rw [hT]
  apply N1_2.ofFun_congr
  intro t ht
  by_cases hz : t≤0
  · simp [PlaneRay.prefixTo,hz]
  · simp only [PlaneRay.prefixTo,hz,if_false,PlaneRay.exitRay,PlaneRay.absolute,Function.comp_apply]
    rw [min_eq_right (by linarith [Real.log_nonpos ht.1 ht.2])]

end IGBlueprint.Lib.N22_1
