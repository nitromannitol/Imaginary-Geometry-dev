import IGBlueprint.Lib.N25_6MaxCutSupport
import IGBlueprint.Lib.N25_6ProperReadMeas
import IGBlueprint.Lib.N29_1B

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N22_1 LQGMetric

/-- Descend an arbitrary level event through the explicit standard
Borel codes of the continuously recorded maximal experiment. -/
theorem ae_level_of_maxPair {U : Window} {P : Measure (MaxPair U)} [IsProbabilityMeasure P]
    (hc : ∀ᵐ x∂P,∀ n,x.1 n∈planeCont) {Q : ExitPair U→Prop} {j : ℕ}
    (hQ : ∀ᵐ x∂P,Q (maxLevelRead j x)) : ∀ᵐ y∂P.map (maxLevelRead j),Q y := by
  let C := (ℕ→N21_2.PlaneCode)×Fld U
  letI : StandardBorelSpace (ℕ→N21_2.PlaneCode) := @StandardBorelSpace.pi_countable ℕ inferInstance
    (fun _=>N21_2.PlaneCode) (fun _=>inferInstance) (fun _=>inferInstance)
  letI : StandardBorelSpace C := StandardBorelSpace.prod
  let J (x:C) : N21_2.PlaneCode×Fld U := (x.1 j,x.2)
  have hJ : Measurable J := ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  let P' := P.map (maxPairCode (U:=U))
  haveI : IsProbabilityMeasure P' :=
    (Measure.isProbabilityMeasure_map_iff measurable_maxPairCode.aemeasurable).2 inferInstance
  have hP' : P'.map maxPairDecode=P := by
    rw [Measure.map_map measurable_maxPairDecode measurable_maxPairCode]
    exact (Measure.map_congr (g:=id) (hc.mono fun _ h=>maxPairDecode_code h)).trans Measure.map_id
  have hQ' : ∀ᵐ x∂P',Q (planeFieldDecode (J x)) :=
    ae_of_ae_map measurable_maxPairDecode.aemeasurable (hP'.symm ▸ hQ)
  have hQJ := ae_map_pred_source_sigmaFinite hJ (p:=Q∘planeFieldDecode) hQ'
  have hEq : (P'.map J).map planeFieldDecode=P.map (maxLevelRead j) := by
    rw [Measure.map_map measurable_planeFieldDecode hJ]
    change P'.map (maxLevelRead j ∘ maxPairDecode)=_
    rw [←Measure.map_map (measurable_maxLevelRead j) measurable_maxPairDecode,hP']
  -- Descend through the canonical continuous-path decoder.
  have hDecode : ∀ᵐ z∂P'.map J,(planeFieldDecode z).1∈planeCont :=
    ae_of_all _ fun z=>N21_2.decodePlane_cont z.1
  haveI : IsProbabilityMeasure (P'.map J) :=
    (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure ((P'.map J).map planeFieldDecode) :=
    (Measure.isProbabilityMeasure_map_iff measurable_planeFieldDecode.aemeasurable).2 inferInstance
  have hQ'' := ae_map_continuous_pair_sigmaFinite measurable_planeFieldDecode.aemeasurable hDecode hQJ
  rwa [hEq] at hQ''

/-- The tested level read at a fixed surviving history has the needed
almost-everywhere measurability for every compact usable opening. -/
theorem aemeasurable_maxLevel_fromExit {U V : Window} (hVU : V≤U)
    {p : Seed} {e : PlaneRay} {s : ℝ} (he : reciprocalDisk (e.trace s) s (e.inv s))
    {o : Opening} {N : Nest} (hu : o.usable N) (ho : o.a=e.lifted p.ρ s)
    (hFit : MapsTo (localCoord (e.inv s)∘o.f)
      (closure (points N.outer.inside)) (points V))
    {P : Measure (MaxPair U)} [IsProbabilityMeasure P] {j : ℕ}
    (hc : ∀ᵐ x∂P,∀ n,x.1 n∈planeCont)
    (hSupp : ∀ᵐ x∂P,(x.1 j).stoppedAt V∧s≤(x.1 j).exitTime V∧
      (x.1 j).admissibleTo ((x.1 j).exitTime V)∧(x.1 j).absolute s=e) :
    AEMeasurable (o.fromExit N p s) (P.map (maxLevelRead j)) := by
  apply aemeasurable_fromExit_fixed hVU he hu p hFit
  apply ae_level_of_maxPair hc
  filter_upwards [hc,hSupp] with x hx h
  have hz : 0<o.z.im:=by linarith [hu.1.2.1,hu.1.2.2.1]
  have hF0 : o.f 0=cis o.a.w := by
    unfold Opening.f Opening.poleImage
    have hz0 : o.z≠0:=fun he=>by rw [he] at hz;simp at hz
    have hs : star o.z≠0:=star_ne_zero.2 hz0
    field_simp [hz0,hs]
    ring
  have hU : (x.1 j).U s=e.U s := by
    have hh:=congrArg (fun a : PlaneRay=>a.U s) h.2.2.2
    simpa [PlaneRay.absolute] using hh
  refine ⟨hx j,h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  rw [hF0,ho]
  change cis (-fracTurn ((x.1 j).U s))=cis (-e.U s)
  rw [N29_1.cis_neg_fracTurn,hU]

end IGBlueprint.Lib.N25_6
