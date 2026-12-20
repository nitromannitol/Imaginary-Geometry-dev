import IGBlueprint.Lib.N22_1BoundedModeStops
import IGBlueprint.Lib.N22_1AbsoluteGapIto
import IGBlueprint.Lib.N22_1RelativeNoCollisionStop
import IGBlueprint.Lib.N22_1RelativeForceFromGap
import IGBlueprint.Lib.N22_1ForceExhaustion
import IGBlueprint.Lib.N22_1InitialChartRead
import IGBlueprint.Lib.N22_1AbsoluteDensityBounds
import IGBlueprint.Lib.N22_1StoppedAnglesRead
import IGBlueprint.Lib.N22_1StoppedCenterRead

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 Semimart

/-- The actual mixed-mode martingales yield the marked force equation
through every actual compact exit. All local Itô uses are bounded,
with a countable exhaustion of the stopping clocks. -/
theorem modes_force_localization {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω→PlaneRay} (hR : Measurable R)
    {p : Seed} (hp : p.good) (hu : uu p≠0) {V : Window} (hV : 0∈points V)
    (s : ℝ) {B C : ℝ} (hB : 0<B) (hVB : points V⊆Metric.closedBall 0 B) (hC : C≠0)
    (hGood : ∀ᵐ x∂P,R x∈planeCont ∧ (R x).stoppedAt V ∧
      (R x).admissibleTo ((R x).exitTime V) ∧ s≤(R x).exitTime V) :
    let F₀ := absoluteExitFiltration P R (hGood.mono fun _ hx=>hx.1)
    let F : Filtration ℝ≥0 mΩ :=
      ⟨fun t=>F₀ (s+t),fun u v huv=>F₀.mono (add_le_add_right (NNReal.coe_le_coe.2 huv) s),fun t=>F₀.le _⟩
    let T (x : Ω) := ((planeContinuous (R x)).exitTime V-s).toNNReal
    ∀ (E : Set Ω),MeasurableSet[F 0] E→(∀ᵐ x∂P,x∈E)→
      (∀ x∈E,R x∈planeCont ∧ (R x).stoppedAt V ∧ (R x).admissibleTo ((R x).exitTime V) ∧ s≤(R x).exitTime V)→
      ∀ M : Fin 3→ℝ≥0→Ω→ℝ,
        (∀ i x,Continuous (M i · x))→
        (∀ x∈E,∀ t i,M i t x=stoppedPhysicalMode p C (R x) (s+min t (T x)) i)→
        let d (u : ℝ) (x : Ω) : Fin 3→ℝ :=
          ![1,Real.exp (s+u)*Real.cos ((planeContinuous (R x)).U (s+u))*C,
            -Real.exp (s+u)*Real.sin ((planeContinuous (R x)).U (s+u))*C]
        let density (i j : Fin 3) (u : ℝ) (x : Ω) :=
          if x∈E ∧ u∈Icc 0 (T x:ℝ) then d u x i*d u x j else 0
        (∀ i,Martingale (M i) F P)→
        (∀ i j,Martingale (fun t x=>M i t x*M j t x-Semimart.Ab density i j t x) F P)→
        ∀ᵐ x∂P,noCollisionTime (fun t=>(R x).X (s+t)) (T x) ∧
          ∀ t : ℝ≥0,t≤T x→(R x).V (s+t)-(R x).V s=cotInt (fun u=>(R x).X (s+u)) t := by
  intro F₀ F T E hE hEae hEgood M hMc hMeq d density hM hA
  have hTm : Measurable T := ((measurable_exitTime_version V).comp hR).sub_const s |>.real_toNNReal
  have hT : IsStoppingTime F (fun x=>(T x:WithTop ℝ≥0)) := by
    intro t
    change MeasurableSet[readSigma P (fun x=>(R x).absolute (s+t))]
      {x | (T x:WithTop ℝ≥0)≤t}
    let D := (fun x=>(R x).absolute (s+t)) ⁻¹' hitPast V
    have hDm : MeasurableSet[observed (fun x=>(R x).absolute (s+t))] D :=
      MeasurableSpace.measurableSet_comap.2 ⟨_,measurableSet_hitPast V,rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨?_,D,hDm,?_⟩
    · exact measurableSet_le (WithTop.measurable_coe.comp hTm) measurable_const
    · filter_upwards [hGood] with x hx
      change (T x:WithTop ℝ≥0)≤t ↔ (R x).absolute (s+t)∈hitPast V
      rw [WithTop.coe_le_coe,hitPast_absolute_iff hx.1 hx.2.1.1 hx.2.1.2.1]
      change ((planeContinuous (R x)).exitTime V-s).toNNReal≤t ↔ _
      rw [planeContinuous,if_pos hx.1,Real.toNNReal_le_iff_le_coe]
      constructor <;> intro hh <;> linarith
  obtain ⟨K₀,hK₀,hK₀eq⟩ := initial_chart_read hR s
    (hGood.mono fun x hx=>⟨hx.1,
      N30_1PastGeometry.geometricTo_mono hx.2.2.1.1 hx.2.2.2,
      fun a b hab hb=>hx.2.2.1.2 a b hab (hb.trans hx.2.2.2)⟩)
  have hK₀m : Measurable[F 0] K₀ := by
    change Measurable[readSigma P (fun x=>(R x).absolute (s+((0:ℝ≥0):ℝ)))] K₀
    rw [show s+((0:ℝ≥0):ℝ)=s from add_zero s]
    exact hK₀
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hK₀eq)
  let E₀ := E∩Nᶜ
  have hEa : ∀ᵐ x∂P,x∈E₀ := hEae.and (measure_eq_zero_iff_ae_notMem.1 hN0)
  have hEm : MeasurableSet[F 0] E₀ := hE.inter
    (measurableSet_readSigma_of_ae P _ hNm.compl (measure_eq_zero_iff_ae_notMem.1 hN0))
  have hKread (x : Ω) (hx : x∈E₀) : K₀ x=kCoef (R x) s := by
    by_contra hh
    exact hx.2 (hN hh)
  have hTval (x : Ω) (hx : x∈E) : (T x:ℝ)=(R x).exitTime V-s := by
    change (((planeContinuous (R x)).exitTime V-s).toNNReal:ℝ)=_
    rw [planeContinuous,if_pos (hEgood x hx).1,Real.coe_toNNReal _ (sub_nonneg.2 (hEgood x hx).2.2.2)]
  let U (t : ℝ≥0) (x : Ω) := (planeContinuous (R x)).U (s+t)
  obtain ⟨hU,_,hUc,_,_⟩ := stopped_angles_read hR s (hGood.mono fun _ hx=>hx.1)
  obtain ⟨ha,han,ham⟩ := absolute_density_bounds hV hB hVB s C hEgood
  apply force_of_rational_horizons (hGood.mono fun x hx=>⟨hx.1.2,hx.1.1.1.add hx.1.2⟩)
  intro r
  let H := (r:ℝ).toNNReal
  obtain ⟨S,τ,hS,hEx⟩ := bounded_mode_stops hT H (fun i=>(hM i).stronglyAdapted) hMc hK₀m hEm
  have hLocal (n : ℕ) : ∀ᵐ x∂P,x∈S n→
      noCollisionTime (fun t=>(R x).X (s+t)) (τ n x) ∧
      (τ n x=H→∀ t : ℝ≥0,t≤H→(R x).V (s+t)-(R x).V s=
        cotInt (fun u=>(R x).X (s+u)) t) := by
    obtain ⟨hSE,hSm,hτ,hτTH,hKBound,hMb⟩ := hS n
    obtain ⟨hτm,hℓ⟩ := stopped_clock_of_stopping_time hτ
    have hSg (x : Ω) (hx : x∈S n) := hEgood x (hSE hx).1
    have hcap (x : Ω) (hx : x∈S n) : s+(τ n x:ℝ)≤(R x).exitTime V := by
      have hh := NNReal.coe_le_coe.2 (hτTH x).1
      rw [hTval x (hSE hx).1] at hh
      linarith
    let L := max (max (max |s| 1) (2*Real.exp (s+H))) (max ((max 1 (B*|C|))^2) (2*(n+1:ℝ)))
    have hLs : |s|≤L := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hL1 : 1≤L := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hLH : 2*Real.exp (s+H)≤L := (le_max_right _ _).trans (le_max_left _ _)
    have hLD : (max 1 (B*|C|))^2≤L := (le_max_left _ _).trans (le_max_right _ _)
    have hLM : 2*(n+1:ℝ)≤L := (le_max_right _ _).trans (le_max_right _ _)
    have hL : 0≤L := zero_le_one.trans hL1
    have hGeo (x : Ω) (hx : x∈S n) : (R x).geometricTo (s+τ n x) :=
      N30_1PastGeometry.geometricTo_mono (hSg x hx).2.2.1.1 (hcap x hx)
    have hUeq (x : Ω) (hx : x∈S n) (t : ℝ≥0) (_ : t≤τ n x) : U t x=(R x).U (s+t) := by
      simp [U,planeContinuous,(hSg x hx).1]
    have hMread (x : Ω) (hx : x∈S n) (t : ℝ≥0) (i : Fin 3) (ht : t≤τ n x) :
        M i t x=stoppedPhysicalMode p C (R x) (s+t) i := by
      rw [hMeq x (hSE hx).1 t i,min_eq_left (ht.trans (hτTH x).1)]
    have hNoise (i j : ModeIndex) (u : ℝ) (x : Ω) (hx : relativeActive (S n) (τ n) u x) :
        density (modeFin i) (modeFin j) u x=relativeChartNoise C (R x) (s+u) (.inl i)*
          relativeChartNoise C (R x) (s+u) (.inl j) := by
      have hact : x∈E ∧ u∈Icc 0 (T x:ℝ) := ⟨(hSE hx.1).1,hx.2.1,
        hx.2.2.trans (NNReal.coe_le_coe.2 (hτTH x).1)⟩
      rw [show density (modeFin i) (modeFin j) u x=d u x (modeFin i)*d u x (modeFin j) from if_pos hact]
      have hd (i : ModeIndex) : d u x (modeFin i)=relativeChartNoise C (R x) (s+u) (.inl i) := by
        cases i with
        | none=>rfl
        | some i=>fin_cases i <;> simp [d,modeFin,relativeChartNoise,planeContinuous,(hSg x hx.1).1]
      rw [hd,hd]
    obtain ⟨Z,M',K',hfreeze,hval,hData⟩ := absolute_gap_Ito p hp hu R s hC
      (fun x hx=>(hSE hx).1) hSm (fun x=>(hτTH x).1) (fun x=>(hτTH x).2)
      hτ hGeo (fun x hx=>(hSg x hx).1.1.1) hU hUc hUeq hℓ hK₀m.stronglyMeasurable
      (fun x hx=>hKread x (hSE hx)) hL hLs hL1 hLH
      (fun x hx=>(hKBound x hx).trans (by linarith [hLM])) M hM hMc hMread
      density hA (fun i j u x=>(ha i j u x).trans hLD) han ham (fun i j u x hu=>by exact if_neg (fun hx=>not_le.2 hu hx.2.1)) hNoise
      (fun i t x hx=>(hMb i t x hx).trans hLM)
    have hStop (x : Ω) (hx : x∈S n) : (R x).stoppedAt V ∧
        (R x).admissibleTo ((R x).exitTime V) ∧ s+(τ n x:ℝ)≤(R x).exitTime V := ⟨(hSg x hx).2.1,(hSg x hx).2.2.1,hcap x hx⟩
    have hNC := relative_gap_no_collision_until_stop hp hu R s (F.le 0 _ hSm) hτm
      (fun x=>(hτTH x).2) (fun x hx=>(hSg x hx).1) hStop hfreeze hval hData
    have hForce := relative_force_from_gapData hp hu R s (F.le 0 _ hSm) hτm
      (fun x=>(hτTH x).2) (fun x hx=>(hSg x hx).1) hStop hfreeze hval hData
    filter_upwards [hNC,hForce] with x hn hf hx
    refine ⟨hn hx,fun ht t htt=>?_⟩
    have h := (hf hx ht).2 t ⟨t.2,NNReal.coe_le_coe.2 htt⟩
    convert h using 1
    unfold cotInt
    apply intervalIntegral.integral_congr
    intro u hu'
    have hu₀ : 0≤u := ((uIcc_of_le t.2) ▸ hu').1
    change Real.cot ((R x).X (s+(u.toNNReal:ℝ≥0))/2)=Real.cot ((R x).X (s+u)/2)
    rw [Real.coe_toNNReal _ hu₀]
  have hOut := ae_of_exhausting_stops hEa hEx
    (p:=fun x u=>noCollisionTime (fun t=>(R x).X (s+t)) u ∧
      (u=H→∀ t : ℝ≥0,t≤H→(R x).V (s+t)-(R x).V s=cotInt (fun v=>(R x).X (s+v)) t))
    hLocal
  filter_upwards [hOut] with x hx
  exact ⟨hx.1,fun h=>hx.2 (min_eq_left h)⟩

end IGBlueprint.Lib.N22_1
