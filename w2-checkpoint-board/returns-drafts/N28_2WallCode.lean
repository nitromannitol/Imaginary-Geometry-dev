import IGBlueprint.Lib.N28_2ConfinedCodeCover
import IGBlueprint.Lib.N28_2PositiveCode
import IGBlueprint.Lib.N28_2HelperCode
import IGBlueprint.Lib.N28_2MaximalGeometry
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Arrivals

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N20_0 N21_2

/-- The countable absolute compact-exit code in a smaller window,
using the measurable continuous version even off the good carrier. -/
def localTrialCode (U C : Window) (a : Ray) : ℕ→PlaneCode := fun n=>
  let i := sInf {j | insideCompactly (exhauster C n) (exhauster U j)}
  encodePlane ((planeContinuous (a i)).exitRay (exhauster C n))

theorem measurable_localTrialCode (U C : Window) : Measurable (localTrialCode U C) := by
  apply measurable_pi_iff.2
  intro n
  exact measurable_encodePlane.comp ((N22_1.measurable_exitRay_version _).comp (measurable_pi_apply _))

theorem localTrialCode_eq {U C : Window} {a : Ray} (ha : ∀ n,a n∈planeCont) :
    localTrialCode U C a=fun n=>encodePlane (Ray.stop U (exhauster C n) a) := by
  funext n
  simp [localTrialCode,Ray.stop,planeContinuous,ha]

/-- Equality of normalized local codes transfers every absolute prefix
of a confined reference ray to the actual larger-domain helper. -/
theorem confined_trial_code_prefixes {U W C : Window} {a b : Ray}
    (hU : Exhausts U (exhauster U)) (hW : Exhausts W (exhauster W))
    (hC : Exhausts C (exhauster C)) (hCU : C≤U) (hCW : C≤W)
    (ha : Ray.consistent (exhauster U) a) (hb : Ray.consistent (exhauster W) b)
    (hga : ∀ n,(a n).geometricTo (Ray.endTime U a n))
    (hgb : ∀ n,(b n).geometricTo (Ray.endTime W b n))
    (hca : ∀ n,a n∈planeCont) (hcb : ∀ n,b n∈planeCont)
    (hCover : ∀ i,∃ j,(a i).trace (Ray.endTime U a i)⊆points (exhauster C j))
    (hEq : localTrialCode U C a=localTrialCode W C b) :
    ∀ i,∃ m,Ray.endTime U a i≤Ray.endTime W b m ∧
      a i=(b m).absolute (Ray.endTime U a i) := by
  have hcont {V : Window} (r : Ray) (hr : ∀ n,r n∈planeCont) (n : ℕ) :
      Ray.stop V (exhauster C n) r∈planeCont := by
    let j := sInf {i | insideCompactly (exhauster C n) (exhauster V i)}
    let T := (r j).exitTime (exhauster C n)
    change (r j).absolute T∈planeCont
    exact ⟨⟨(hr j).1.1.comp (continuous_const.min continuous_id),
      (hr j).1.2.comp (continuous_const.min continuous_id)⟩,
      (hr j).2.comp (continuous_const.min continuous_id)⟩
  have hStops (n : ℕ) : Ray.stop U (exhauster C n) a=Ray.stop W (exhauster C n) b := by
    have he := congrFun hEq n
    rw [localTrialCode_eq hca,localTrialCode_eq hcb] at he
    exact (decodePlane_encode (hcont a hca n)).symm.trans
      ((congrArg decodePlane he).trans (decodePlane_encode (hcont b hcb n)))
  exact confined_local_prefixes hU hW hC hCU hCW ha hb hga hgb
    (fun n=>(hca n).1.2) (fun n=>(hcb n).1.2) hCover hStops

/-- The reference positive wall trial contains a measurable positive
set of actual local exit codes. On the reference geometry carrier
these codes determine the full confined ray and all terminal tests. -/
theorem wall_trial_local_code {k : ℝ} {e : Side} {J : Set ℝ}
    (hk : flowing k) (hTrial : WallTrial k e J)
    {C : Window} (hC : Exhausts C (exhauster C)) (hCU : C≤around hWin Complex.I)
    (hCpoints : points C={w | w+Complex.I∈Metric.ball 0 3}∩points (around hWin Complex.I))
    (hProper : properData (around hWin Complex.I) (fun _=>e.sign*lam k)) :
    let U := around hWin Complex.I
    let p := Seed.flow k 0 0
    let μ := maximal p U (fun _=>e.sign*lam k)
    let A : Set Ray := {a | Ray.rangeAt hWin Complex.I a⊆Metric.ball 0 2 ∧
      (∃ s,Ray.fresh hWin Complex.I a s) ∧
      ∃ x∈J,|x|<2 ∧ Ray.lands hWin Complex.I a (realPt x) ∧
        (Passage.ray hWin Complex.I a k 0).wallGap k x (e.sign*lam k) e 0}
    ∃ D : Set (ℕ→PlaneCode),MeasurableSet D ∧ 0<μ ((fun y=>localTrialCode U C y.1) ⁻¹' D) ∧
      (∀ c∈D,∃ b : Ray,Ray.consistent (exhauster U) b ∧
        (∀ n,(b n).geometricTo (Ray.endTime U b n)) ∧ (∀ n,b n∈planeCont) ∧
        b∈A ∧ localTrialCode U C b=c) ∧
      ∀ a : Ray,Ray.consistent (exhauster U) a →
        (∀ n,(a n).geometricTo (Ray.endTime U a n)) → (∀ n,a n∈planeCont) →
        localTrialCode U C a∈D → a∈A := by
  intro U p μ A
  have hp : p.good := by
    constructor
    · exact hk.1
    · change -2<2-k+fullTurn*0/lam k
      simp;linarith [hk.2]
  have hE : Exhausts U (exhauster U) := Classical.epsilon_spec (n22_1 p U _ hp hProper).2.1
  have hMax := maximal_reference_law hp hProper
  letI : IsProbabilityMeasure μ := hMax.1.1
  let ν := μ.map (encodeMaxPair (U:=U))
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (measurable_encodeMaxPair U).aemeasurable).2 inferInstance
  let F : MaxPairCode U→(ℕ→PlaneCode) := fun x=>localTrialCode U C (decodeMaxPair x).1
  have hF : Measurable F := (measurable_localTrialCode U C).comp (measurable_fst.comp (measurable_decodeMaxPair U))
  have hDec : ∀ᵐ y∂μ,decodeMaxPair (encodeMaxPair y)=y := hMax.2.2.mono fun y hy=>decode_encodeMaxPair hy
  have hν : ν.map (decodeMaxPair (U:=U))=μ := by
    rw [Measure.map_map (measurable_decodeMaxPair U) (measurable_encodeMaxPair U),
      Measure.map_congr hDec,Measure.map_id]
  let Good : Set (MaxPairCode U) := {x | let a := (decodeMaxPair x).1
    Ray.consistent (exhauster U) a ∧ (∀ n,(a n).geometricTo (Ray.endTime U a n)) ∧ (∀ n,a n∈planeCont)}
  have hGood : ∀ᵐ x∂ν,x∈Good := by
    have h := (ae_maximal_geometry hp hk.2 hProper).and hMax.2.2
    have h' : ∀ᵐ x∂ν,Ray.consistent (exhauster U) (decodeMaxPair x).1 := by
      exact ae_of_ae_map (measurable_decodeMaxPair U).aemeasurable (hν.symm ▸ (h.mono fun x hx=>hx.1.1))
    have h'' : ∀ᵐ x∂ν,∀ n,((decodeMaxPair x).1 n).geometricTo (Ray.endTime U (decodeMaxPair x).1 n) :=
      ae_of_ae_map (measurable_decodeMaxPair U).aemeasurable (hν.symm ▸ (h.mono fun x hx n=>(hx.1.2 n).1))
    exact h'.and (h''.and (ae_of_all _ fun x n=>decodePlane_cont (x.1 n)))
  obtain ⟨N,hNs,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hGood)
  let G := Nᶜ
  have hGm : MeasurableSet G := hNm.compl
  have hGa : ∀ᵐ x∂ν,x∈G := by rw [ae_iff];simpa [G] using hN0
  have hGG : G⊆Good := fun x hx=>by by_contra hn;exact hx (hNs hn)
  have hPos : Positive ν {x | (decodeMaxPair x).1∈A} := by
    obtain ⟨B,hBm,hBA,hBp⟩ := hTrial
    refine ⟨decodeMaxPair ⁻¹' B,(measurable_decodeMaxPair U) hBm,fun x hx=>hBA hx,?_⟩
    rw [←Measure.map_apply (measurable_decodeMaxPair U) hBm,hν]
    exact hBp
  obtain ⟨D,hDm,hDp,hWitness⟩ := positive_local_code hF hGm hGa hPos
  refine ⟨D,hDm,?_,?_,?_⟩
  · rw [Measure.map_apply hF hDm,Measure.map_apply (measurable_encodeMaxPair U) (hF hDm)] at hDp
    have he : (fun y : MaxPair U=>F (encodeMaxPair y))=ᵐ[μ] fun y=>localTrialCode U C y.1 :=
      hDec.mono fun y hy=>congrArg (fun x=>localTrialCode U C x.1) hy
    have hsets : (encodeMaxPair (U:=U) ⁻¹' (F ⁻¹' D)) =ᵐ[μ] ((fun y=>localTrialCode U C y.1) ⁻¹' D) := by
      filter_upwards [he] with y hy
      change (F (encodeMaxPair y)∈D)=(localTrialCode U C y.1∈D)
      rw [hy]
    rwa [measure_congr hsets] at hDp
  · intro c hc
    obtain ⟨x,hx,hEq⟩ := hWitness c hc
    have hg := hGG hx.2
    exact ⟨(decodeMaxPair x).1,hg.1,hg.2.1,hg.2.2,hx.1,hEq⟩
  · intro a ha hga hca hD
    obtain ⟨x,hx,hEq⟩ := hWitness _ hD
    let b := (decodeMaxPair x).1
    have hgood := hGG hx.2
    have hCover := confined_range_code_cover hE hC hCpoints hgood.1 hgood.2.1
      (fun n=>(hgood.2.2 n).1.2) (fun w hw=>Metric.ball_subset_ball (by norm_num : (2:ℝ)≤3) (hx.1.1 hw))
    have hStops : ∀ n,Ray.stop U (exhauster C n) b=Ray.stop U (exhauster C n) a := by
      intro n
      have he := congrFun hEq n
      change localTrialCode U C b n=localTrialCode U C a n at he
      rw [localTrialCode_eq hgood.2.2,localTrialCode_eq hca] at he
      have hcont (r : Ray) (hr : ∀ n,r n∈planeCont) : Ray.stop U (exhauster C n) r∈planeCont := by
        let i := sInf {j | insideCompactly (exhauster C n) (exhauster U j)}
        let T := (r i).exitTime (exhauster C n)
        change (r i).absolute T∈planeCont
        exact ⟨⟨(hr i).1.1.comp (continuous_const.min continuous_id),
          (hr i).1.2.comp (continuous_const.min continuous_id)⟩,(hr i).2.comp (continuous_const.min continuous_id)⟩
      exact (decodePlane_encode (hcont b hgood.2.2)).symm.trans
        ((congrArg decodePlane he).trans (decodePlane_encode (hcont a hca)))
    have he := confined_local_stops_determine hE hC hCU hgood.1 ha hgood.2.1 hga
      (fun n=>(hgood.2.2 n).1.2) (fun n=>(hca n).1.2) hCover hStops
    exact he ▸ hx.1

end IGBlueprint.Lib.N28_2
