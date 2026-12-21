import IGBlueprint.Lib.N4_6MatchedChart
import IGBlueprint.Lib.N4_6ObservedCapacity
import IGBlueprint.Lib.N4_6CommonBase
import IGBlueprint.Lib.N4_6IndexedCover
import IGBlueprint.Lib.N4_6ReceivingPiece
import IGBlueprint.Lib.N4_6PoleSelection
import IGBlueprint.Lib.N28_2UniversalRecordCarrier

/-! The deterministic common receiving geometry of the verified 4.6
landing comparison, before any choice of a reference graph or nest. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N28_2

open IGBlueprint InteractingSLE InteractingSLE.LocalExt SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6ReceiverCharts
open IGBlueprint.Lib.N4_6ReceiverSample IGBlueprint.Lib.N4_6MatchedAccess
open IGBlueprint.Lib.N4_6MatchedChart IGBlueprint.Lib.N4_6BankGeometry
open IGBlueprint.Lib.N4_6ObservedCapacity IGBlueprint.Lib.N4_6CommonBase
open IGBlueprint.Lib.N4_6IndexedCover IGBlueprint.Lib.N4_6ReceivingPiece
open IGBlueprint.Lib.N4_6RationalWindow IGBlueprint.Lib.N4_6Component
open IGBlueprint.Lib.N4_6PairedComponent IGBlueprint.Lib.N4_6ForwardStrip
open IGBlueprint.Lib.N4_6ForwardLimit IGBlueprint.Lib.N4_6ForwardValue
open IGBlueprint.Lib.N4_6HistoryRotation IGBlueprint.Lib.N4_6PoleSelection
open IGBlueprint.Lib.N4_6ReceiveCoord IGBlueprint.Lib.N4_6ReceiveInverse
open IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6PostForward
open IGBlueprint.Lib.N4_6RegularBase IGBlueprint.Lib.N4_6LaunchLift
open IGBlueprint.Lib.N4_6ForwardCoord IGBlueprint.Lib.N4_6BoundaryTurn
open IGBlueprint.Lib.N4_6BoundaryCalibration IGBlueprint.Lib.N4_6LaunchGeometry
open IGBlueprint.Lib.N4_6BankAccess IGBlueprint.Lib.N4_6PhysicalRun
open IGBlueprint.Lib.N4_6BoundaryFamily IGBlueprint.Lib.N4_6ClockAlive
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N2_8
open QuantumZipper (Hbar fwdHull)

/-- At matched earlier genuine landings the two retained observations have
one common physical half-plane coordinate, two regular reflected normalized
embeddings, and one common continued derivative turn. The choice uses only
the actual stopped path geometry. -/
theorem matched_receiving_data {C : Cap} (hC : C.valid) {A B : BankView} {k v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s)
    (hangle : ∀ x∈Ioo C.l C.r,∃ l,Tendsto A.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l) ∧
      Tendsto B.a (𝓝[points C.inside] (x:ℂ)) (𝓝 l))
    {a b a' b' : Stage} (ha : a.generated) (hb : b.generated) (ha' : a'.generated) (hb' : b'.generated)
    (haW : Continuous a.W) (hbW : Continuous b.W) (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    (ha'W : Continuous a'.W) (hb'W : Continuous b'.W) (ha'0 : a'.W 0=0) (hb'0 : b'.W 0=0)
    (hla : 0<a.life) (hlb : 0<b.life) (hSimpleA : SimpleStage a) (hSimpleB : SimpleStage b)
    {Ba Bb : ℝ≥0→ℝ}
    (hpa : IsIntegratedSLEPath k A.w.xL A.w.xR A.w.ρL A.w.ρR a.W
      (fun i=>a.toDrive.left A.w i) (fun j=>a.toDrive.right A.w j) Ba a.life)
    (hpb : IsIntegratedSLEPath k B.w.xL B.w.xR B.w.ρL B.w.ρR b.W
      (fun i=>b.toDrive.left B.w i) (fun j=>b.toDrive.right B.w j) Bb b.life)
    {x : ℝ} (hx : x∈Ioo C.l C.r)
    (j : WindowIndex C) (hxO : realPt x∈rationalNeighborhood j.1)
    (hVeq : points C.inside ∩ pt ⁻¹' rationalNeighborhood j.1=rationalWindow j.1)
    (hbase : ∀ y : ℝ,realPt y∈rationalNeighborhood j.1 → y∈Ioo C.l C.r)
    {t q : ℝ≥0} (ht : a.landingEnd A.w s v t) (hq : b.landingEnd B.w s v q)
    (hAt : pt (a.η t)=A.f (realPt x)) (hBq : pt (b.η q)=B.f (realPt x))
    (hla' : a'.life=a.life-t) (hlb' : b'.life=b.life-q)
    (hshiftA : ∀ u : ℝ≥0,(u:ℝ≥0∞)<a'.life → a'.W u=a.W (t+u)-a.W t)
    (hshiftB : ∀ u : ℝ≥0,(u:ℝ≥0∞)<b'.life → b'.W u=b.W (q+u)-b.W q)
    (hpast : ∀ z∈rationalNeighborhood j.1 ∩ closure (onSphere C.inside),
      A.f z∈(a.segment t).trace ↔ B.f z∈(b.segment q).trace)
    {d e : ℝ} (hd : cl a t<d) (hd1 : d<1) (he : cl b q<e) (he1 : e<1)
    (hobsA : ∀ τ∈Icc (cl a t) d,a.path.run τ∈A.neighborhood C ∧
      InverseOn A.f (closure (onSphere C.inside)) (a.path.run τ)∈rationalNeighborhood j.1)
    (hobsB : ∀ τ∈Icc (cl b q) e,b.path.run τ∈B.neighborhood C ∧
      InverseOn B.f (closure (onSphere C.inside)) (b.path.run τ)∈rationalNeighborhood j.1) :
    ∃ (P : ℂ→ℂ) (θ : ℂ→ℝ) (l r : ℝ) (n : ℤ) (T Q : ℝ≥0)
      (Z Z' : ℝ≥0→ℂ),
      let E := postForward A a t∘P
      let E' := postForward B b q∘P
      let α := fun z=>θ z+A.a (P z)+N37_3.logTerm a.toDrive.realDriver t (E z)
      let α' := fun z=>θ z+B.a (P z)+N37_3.logTerm b.toDrive.realDriver q (E' z)
      l<0 ∧ 0<r ∧ DifferentiableOn ℂ P QuantumZipper.H ∧ InjOn P QuantumZipper.H ∧
      MapsTo P QuantumZipper.H (points C.inside) ∧ Lift QuantumZipper.H P θ ∧
      MapsTo (localCoord A.f∘P) QuantumZipper.H (QuantumZipper.H \ fwdHull a.toDrive.realDriver t) ∧
      MapsTo (localCoord B.f∘P) QuantumZipper.H (QuantumZipper.H \ fwdHull b.toDrive.realDriver q) ∧
      (∀ x∈Ioo l r,RegularAt E x ∧ RegularAt E' x ∧ PhysicalAt P x ∧
        (realValue E x∈(a.reword A.w t).marks → realValue E x=0) ∧
        (realValue E' x∈(b.reword B.w q).marks → realValue E' x=0)) ∧
      Tendsto E (𝓝[QuantumZipper.H] 0) (𝓝 0) ∧ Tendsto E' (𝓝[QuantumZipper.H] 0) (𝓝 0) ∧
      (∀ x∈Ioo l r,Tendsto α (𝓝[QuantumZipper.H] (x:ℂ)) (𝓝 ((n:ℝ)*(2*Real.pi)))) ∧
      (∀ x∈Ioo l r,Tendsto α' (𝓝[QuantumZipper.H] (x:ℂ)) (𝓝 ((n:ℝ)*(2*Real.pi)))) ∧
      0<T ∧ (T:ℝ≥0∞)<a'.life ∧ cl a (t+T)=d ∧
      0<Q ∧ (Q:ℝ≥0∞)<b'.life ∧ cl b (q+Q)=e ∧
      Z 0=0 ∧ Z' 0=0 ∧ IsCompact (Z '' Icc 0 T ∪ Z' '' Icc 0 Q) ∧
      (Z '' Icc 0 T ∪ Z' '' Icc 0 Q)⊆Hbar ∧
      (∀ z∈Z '' Icc 0 T ∪ Z' '' Icc 0 Q,z.im=0 → z.re∈Ioo l r) ∧
      (∀ u∈Icc 0 T,closedValue E (Z u)=a'.η u) ∧
      (∀ u∈Icc 0 Q,closedValue E' (Z' u)=b'.η u) := by
  let D (i : DiskIndex C) := Classical.choice (exists_disk_charts hC hA i)
  let D' (i : DiskIndex C) := Classical.choice (exists_disk_charts hC hB i)
  obtain ⟨ht0,htL,-⟩ := exists_landing_stop_index ha ht
  obtain ⟨hq0,hqL,-⟩ := exists_landing_stop_index hb hq
  obtain ⟨p,hU,hUC,hψ,hΨ,hI,hψeq,hΨeq,hLiveA,hLiveB,hforward,A₀,B₀,hSame⟩ :=
    exists_matched_access hC hA hB hx j hxO hVeq hbase ha hb hWa hWb ha0 hb0 ht0 hq0 htL hqL
      ht.2.1 hq.2.1 hAt hBq hpast D D'
  let i₀ : DiskIndex C := (j,p)
  let probe := WangWu.ratPt p.1 p.2
  let U := connectedComponentIn (localOff (rationalWindow j.1) A (a.segment t)) probe
  let ψ := (D i₀).Φ (a.segment t)
  let Ψ := (D i₀).Ψ (a.segment t)
  let Y := forward C s x ∩ {y | realPt y ∈ rationalNeighborhood j.1}
  have hUH : U ⊆ QuantumZipper.H := hUC.trans (IGBlueprint.Lib.N4_1.inside_le_hWin hC)
  have hY : Y ⊆ forward C s x := inter_subset_left
  have hcol (y : ℝ) (hy : y ∈ Y) : ∃ ε > 0, ball (y : ℂ) ε ∩ QuantumZipper.H ⊆ U :=
    hforward y hy.1 hy.2
  have hUeqB : U = connectedComponentIn (localOff (rationalWindow j.1) B (b.segment q)) probe := by
    have h := (exists_shared_component hC hA hB hx (rationalNeighborhood_open j.1) hxO ha hb hWa hWb
      ha0 hb0 ht0 hq0 htL hqL ht.2.1 hq.2.1 hAt hBq hpast).1
    rw [hVeq] at h
    unfold U
    rw [h]
  have hg : ‖A₀.G 0‖ = 1 := A₀.Greal 0 (mem_ball_self A₀.rpos) (by simp)
  let β := -(A₀.G 0)⁻¹
  have hβ : ‖β‖ = 1 := by rw [norm_neg,norm_inv,hg,inv_one]
  have hβ0 : β*A₀.G 0 = -1 := by
    unfold β
    rw [neg_mul,inv_mul_cancel₀ (norm_ne_zero_iff.1 (by rw [hg]; norm_num))]
  have hβ0' : β*B₀.G 0 = -1 := by rwa [← hSame]
  obtain ⟨f,-,hfv⟩ := exists_forward_value hC hA hx ha hWa ha0 ht0 htL ht.2.1 hAt
  have hFy (y : ℝ) (hy : y ∈ Y) : ∃ p ∈ s.ray,
      Tendsto (postForward A a t) (𝓝[points C.inside] (y : ℂ)) (𝓝 (p : ℂ)) :=
    ⟨f y,(hfv y hy.1).1,(hfv y hy.1).2.2⟩
  obtain ⟨poleIdx,-,hγ,hγ0,hfinite⟩ := exists_pole_away_forward hA ha hWa ha0 ht0 htL hU hUH hUC hLiveA hψ
    A₀.rpos A₀.physicalContinuous A₀.physicalMaps A₀.zip A₀.Gd A₀.Ge A₀.Greal hβ hβ0 hcol hFy
  let P := receiveInverse β (poleRotation poleIdx) Ψ
  let Q := receiveCoord β (poleRotation poleIdx) ψ
  let E := postForward A a t ∘ P
  let E' := postForward B b q ∘ P
  have hP : IsConformalBijection P QuantumZipper.H U := receiveInverse_conformal hΨ hβ hγ
  obtain ⟨θ,hθ⟩ := exists_physical_lift hP.1 hP.2.injOn
  let α := fun z => θ z + A.a (P z) + N37_3.logTerm a.toDrive.realDriver t (postForward A a t (P z))
  let α' := fun z => θ z + B.a (P z) + N37_3.logTerm b.toDrive.realDriver q (postForward B b q (P z))
  have hQ := receiveCoord_conformal hψ hβ hγ
  have hQP (z : ℂ) (hz : z ∈ U) : P (Q z) = z := receiveInverse_receiveCoord hψ hI hβ hγ hz
  obtain ⟨FA⟩ := exists_bank_geometry hC hA hx ha hWa ha0 hpa ht0 htL ht.2.1 hAt hU hUH hUC hLiveA
    hψ hΨ hI A₀ hβ hγ hβ0 hγ0 hY hcol hfinite
  obtain ⟨FB⟩ := exists_bank_geometry hC hB hx hb hWb hb0 hpb hq0 hqL hq.2.1 hBq hU hUH hUC hLiveB
    hψ hΨ hI B₀ hβ hγ hβ0' hγ0 hY hcol hfinite
  obtain ⟨T,hT0,hTL,hTd,hγAc,hγAO,hζAc,hζAH,hζAreal,hζAval⟩ :=
    exists_observed_capacity hC hA hx hxO hVeq hbase ha ha' hWa ha'W ha0 ha'0 hSimpleA
      ht0 htL ht.2.1 hAt hla' hshiftA hd hd1 hobsA (p₀ := probe) rfl hU hUH hUC hLiveA
      hQ.1.continuousOn hQ.2.mapsTo hQP rfl hcol FA
  obtain ⟨T',hT'0,hT'L,hT'e,hγBc,hγBO,hζBc,hζBH,hζBreal,hζBval⟩ :=
    exists_observed_capacity hC hB hx hxO hVeq hbase hb hb' hWb hb'W hb0 hb'0 hSimpleB
      hq0 hqL hq.2.1 hBq hlb' hshiftB he he1 hobsB hUeqB hU hUH hUC hLiveB
      hQ.1.continuousOn hQ.2.mapsTo hQP rfl hcol FB
  let γA := fun u : ℝ≥0 => bankRun C A a.path (cl a (t+u))
  let γB := fun u : ℝ≥0 => bankRun C B b.path (cl b (q+u))
  let ζA := fun u : ℝ≥0 => if u = 0 then 0 else closedValue Q (γA u)
  let ζB := fun u : ℝ≥0 => if u = 0 then 0 else closedValue Q (γB u)
  let Kphys := γA '' Icc 0 T ∪ γB '' Icc 0 T'
  have hKphys : IsCompact Kphys := (isCompact_Icc.image_of_continuousOn hγAc).union
    (isCompact_Icc.image_of_continuousOn hγBc)
  let l₀ := (j.1.1 : ℝ)-(j.1.2 : ℝ)
  let r₀ := (j.1.1 : ℝ)+(j.1.2 : ℝ)
  have hx' : x ∈ Ioo l₀ r₀ := (realPt_mem_rationalNeighborhood j.1 x).1 hxO
  have hYeq : Y = Ioo l₀ r₀ ∩ {y | s.sign*x < s.sign*y} := by
    ext y
    constructor
    · intro hy
      exact ⟨(realPt_mem_rationalNeighborhood j.1 y).1 hy.2,hy.1.2⟩
    · intro hy
      have hyO := (realPt_mem_rationalNeighborhood j.1 y).2 hy.1
      exact ⟨⟨hbase y hyO,hy.2⟩,hyO⟩
  have hKbase (z : ℂ) (hz : z ∈ Kphys) (hzr : z.im = 0) : z.re ∈ Ioo l₀ r₀ := by
    have hze : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzr])
    have hzO : pt z ∈ rationalNeighborhood j.1 := by
      rcases hz with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
      · exact hγAO hu
      · exact hγBO hu
    apply (realPt_mem_rationalNeighborhood j.1 z.re).1
    rw [← show pt z = realPt z.re from congrArg pt hze]
    exact hzO
  obtain ⟨L₀,R₀,hYinterval⟩ := forward_interval (s := s) hxO hbase
  have hQregular (y : ℝ) (hy : y ∈ Ioo L₀ R₀) : RegularAt Q y := by
    have hy' : y ∈ Y := by change y ∈ forward C s x ∩ _; rwa [hYinterval]
    exact (FA.forward y hy').1
  obtain ⟨hQc,hQmono⟩ := forward_real_mono hQregular
  rw [← hYinterval] at hQc hQmono
  have hQlim := forward_opening_limit hC hA hx ha hWa ha0 ht0 htL ht.2.1 hAt hU hUH hψ
    A₀.rpos A₀.physicalContinuous A₀.physicalMaps A₀.Gd.continuousOn A₀.Ge hβ0 hγ0 hY hcol hfinite
  have hPA := postForward_conformal hA hWa ha0 hUC hLiveA
  have hPB := postForward_conformal hB hWb hb0 hUC hLiveB
  have hEm : MapsTo E QuantumZipper.H QuantumZipper.H := hPA.2.2.comp hP.2.mapsTo
  have hE'm : MapsTo E' QuantumZipper.H QuantumZipper.H := hPB.2.2.comp hP.2.mapsTo
  have hEi : InjOn E QuantumZipper.H := hPA.2.1.comp hP.2.injOn hP.2.mapsTo
  have hE'i : InjOn E' QuantumZipper.H := hPB.2.1.comp hP.2.injOn hP.2.mapsTo
  let Reg (z : ℝ) := RegularAt E z ∧ RegularAt E' z ∧ PhysicalAt P z ∧
    (realValue E z ∈ (a.reword A.w t).marks → realValue E z = 0) ∧
    (realValue E' z ∈ (b.reword B.w q).marks → realValue E' z = 0)
  obtain ⟨δ,hδ,hopen⟩ := exists_joint_opening FA.openingRadiusPos FB.openingRadiusPos
    FA.openingLaunchD FB.openingLaunchD FA.openingLaunchZero FB.openingLaunchZero FA.openingLaunchEq FB.openingLaunchEq
    FA.openingReal FB.openingReal hEm hE'm hEi hE'i FA.openingPhysicalC FA.openingPhysicalEq
      (a.reword A.w t) (b.reword B.w q)
  have hforward' (y : ℝ) (hy : y ∈ Y) : Reg (realValue Q y) := by
    have hA' := FA.forward y hy
    have hB' := FB.forward y hy
    exact ⟨hA'.2.2.1,hB'.2.2.1,hA'.2.2.2.1,fun h => (hA'.2.2.2.2.2.2 h).elim,fun h => (hB'.2.2.2.2.2.2 h).elim⟩
  obtain ⟨l,r,hl,hr,hreg,hcover,y,hy,hyreg⟩ := exists_common_base hKphys hx' s hKbase hYeq hQc hQmono hQlim hδ
    (show ∀ z ∈ Ioo (-δ) δ, Reg z from hopen) hforward'
  let Knorm := ζA '' Icc 0 T ∪ ζB '' Icc 0 T'
  have hKnorm : IsCompact Knorm := (isCompact_Icc.image_of_continuousOn hζAc).union
    (isCompact_Icc.image_of_continuousOn hζBc)
  have hKH : Knorm ⊆ Hbar := by
    rintro z (⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
    · exact hζAH hu
    · exact hζBH hu
  have hKnormbase (z : ℂ) (hz : z ∈ Knorm) (hzr : z.im = 0) : z.re ∈ Ioo l r := by
    rcases hz with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · rcases hζAreal u hu hzr with rfl | ⟨y',hy',heγ,heζ⟩
      · simpa [ζA] using And.intro hl hr
      · change ζA u = (realValue Q y' : ℂ) at heζ
        rw [heζ,ofReal_re]
        exact hcover y' hy' (Or.inl ⟨u,hu,heγ⟩)
    · rcases hζBreal u hu hzr with rfl | ⟨y',hy',heγ,heζ⟩
      · simpa [ζB] using And.intro hl hr
      · change ζB u = (realValue Q y' : ℂ) at heζ
        rw [heζ,ofReal_re]
        exact hcover y' hy' (Or.inr ⟨u,hu,heγ⟩)
  have hPm := hP.2.mapsTo.mono subset_rfl hUC
  have hLA := hLiveA.comp hP.2.mapsTo
  have hLB := hLiveB.comp hP.2.mapsTo
  have hα := continued_lift hA hWa ha0 QuantumZipper.isOpen_H hP.1 hθ hPm hLA
  have hα' := continued_lift hB hWb hb0 QuantumZipper.isOpen_H hP.1 hθ hPm hLB
  have hlr := hl.trans hr
  obtain ⟨n,hn⟩ := common_boundary_turn hα hlr (fun z hz => (hreg z hz).1)
  obtain ⟨m,hm⟩ := common_boundary_turn hα' hlr (fun z hz => (hreg z hz).2.1)
  obtain ⟨fA,-,hfA⟩ := exists_bank_access_live hC hA hx ha hWa ha0 ht0 htL ht.2.1 hAt
  obtain ⟨fB,-,hfB⟩ := exists_bank_access_live hC hB hx hb hWb hb0 hq0 hqL hq.2.1 hBq
  obtain ⟨a₀,ha₀,hb₀⟩ := hangle y hy.1.1
  have hnm := boundary_turn_eq hC hA hB hWa hWb ha0 hb0 hy.1.1
    (hfA y hy.1).2.2.2 (hfB y hy.1).2.2.2 ha₀ hb₀ (FA.forward y hy).2.2.2.2.1 hPm hLA hLB
      (fun _ _ => rfl) (fun _ _ => rfl) (hn _ hyreg) (hm _ hyreg)
  have hturnB : ∀ z ∈ Ioo l r, Tendsto α' (𝓝[QuantumZipper.H] (z : ℂ)) (𝓝 ((n : ℝ)*(2*Real.pi))) := by
    intro z hz
    rw [hnm]
    exact hm z hz
  have hE0 := (realValue_eq FA.openingLaunchD.continuousOn FA.openingLaunchEq (mem_ball_self FA.openingRadiusPos)).1
  simp only [Complex.ofReal_zero,FA.openingLaunchZero] at hE0
  have hE'0 := (realValue_eq FB.openingLaunchD.continuousOn FB.openingLaunchEq (mem_ball_self FB.openingRadiusPos)).1
  simp only [Complex.ofReal_zero,FB.openingLaunchZero] at hE'0
  exact ⟨P,θ,l,r,n,T,T',ζA,ζB,hl,hr,hP.1,hP.2.injOn,hPm,hθ,hLA,hLB,hreg,hE0,hE'0,hn,hturnB,
    hT0,hTL,hTd,hT'0,hT'L,hT'e,by simp [ζA],by simp [ζB],hKnorm,hKH,hKnormbase,hζAval,hζBval⟩

end IGBlueprint.Lib.N28_2
