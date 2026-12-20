import IGBlueprint.Lib.N4_6MatchedChart
import IGBlueprint.Lib.N4_6ObservedCapacity
import IGBlueprint.Lib.N4_6CommonBase
import IGBlueprint.Lib.N4_6IndexedCover
import IGBlueprint.Lib.N4_6ReceivingPiece
import IGBlueprint.Lib.N4_6PoleSelection

/-! The actual graph comparison after a matched pair of landing ends:
select the common disk and pole, cover both observed futures with one
rational receiving nest, and apply the same conditional reference graph
to the same physical field. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N4_6LandingCompare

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

theorem compare_landing_pieces {C : Cap} (hC : C.valid) {A B : BankView} {k v : ℝ} {s : Side}
    (hv : -2 < v) (hA : A.good C v s) (hB : B.good C v s)
    (hangle : ∀ x ∈ Ioo C.l C.r, ∃ l, Tendsto A.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l) ∧
      Tendsto B.a (𝓝[points C.inside] (x : ℂ)) (𝓝 l))
    (D : ∀ i : DiskIndex C, DiskCharts C A i) (D' : ∀ i : DiskIndex C, DiskCharts C B i)
    (R : ∀ i : ChartIndex C, ReceiverCharts C A A.w i (D i.1))
    (S : ∀ i : ChartIndex C, ReceiverCharts C B B.w i (D' i.1))
    (G : ReferenceGraphs)
    {a b : Stage} {h h' : HField}
    (hsa : BankSample R G k v s a h) (hsb : BankSample S G k v s b h')
    (hfield : A.read C k h = B.read C k h')
    {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    (j : WindowIndex C) (hxO : realPt x ∈ rationalNeighborhood j.1)
    (hVeq : points C.inside ∩ pt ⁻¹' rationalNeighborhood j.1 = rationalWindow j.1)
    (hbase : ∀ y : ℝ, realPt y ∈ rationalNeighborhood j.1 → y ∈ Ioo C.l C.r)
    {t q : ℝ≥0} (ht : a.landingEnd A.w s v t) (hq : b.landingEnd B.w s v q)
    (hAt : pt (a.η t) = A.f (realPt x)) (hBq : pt (b.η q) = B.f (realPt x))
    (hpast : ∀ z ∈ rationalNeighborhood j.1 ∩ closure (onSphere C.inside),
      A.f z ∈ (a.segment t).trace ↔ B.f z ∈ (b.segment q).trace)
    {d e : ℝ} (hd : cl a t < d) (hd1 : d < 1) (he : cl b q < e) (he1 : e < 1)
    (hobsA : ∀ τ ∈ Icc (cl a t) d, a.path.run τ ∈ A.neighborhood C ∧
      InverseOn A.f (closure (onSphere C.inside)) (a.path.run τ) ∈ rationalNeighborhood j.1)
    (hobsB : ∀ τ ∈ Icc (cl b q) e, b.path.run τ ∈ B.neighborhood C ∧
      InverseOn B.f (closure (onSphere C.inside)) (b.path.run τ) ∈ rationalNeighborhood j.1) :
    ∃ d' ∈ Icc d 1, ∃ e' ∈ Icc e 1,
      a.path.run '' Icc (cl a t) d' ⊆ A.neighborhood C ∧
      b.path.run '' Icc (cl b q) e' ⊆ B.neighborhood C ∧
      A.piece C a.path (cl a t) d' = B.piece C b.path (cl b q) e' := by
  obtain ⟨ha,hWa,ha0,hla,hSimpleA,⟨Ba,hpa⟩,hTestA⟩ := hsa
  obtain ⟨hb,hWb,hb0,hlb,hSimpleB,⟨Bb,hpb⟩,hTestB⟩ := hsb
  obtain ⟨ht0,htL,-⟩ := exists_landing_stop_index ha ht
  obtain ⟨hq0,hqL,-⟩ := exists_landing_stop_index hb hq
  obtain ⟨K,a',hKa⟩ := hTestA t ht
  obtain ⟨J,b',hJb⟩ := hTestB q hq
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
  let i₁ : ChartIndex C := (i₀,poleIdx)
  let P := receiveInverse β (poleRotation poleIdx) Ψ
  let Q := receiveCoord β (poleRotation poleIdx) ψ
  let E := postForward A a t ∘ P
  let E' := postForward B b q ∘ P
  let θ := (R i₁).θ K
  let α := fun z => θ z + A.a (P z) + N37_3.logTerm a.toDrive.realDriver t (postForward A a t (P z))
  let α' := fun z => θ z + B.a (P z) + N37_3.logTerm b.toDrive.realDriver q (postForward B b q (P z))
  have hKA : histOpening C A (D i₀).Φ K = A₀.G 0 := by
    apply histOpening_eq hA hKa.1 hKa.2.1 ha hWa ha0 ht0 htL A₀.rpos ?_ A₀.limit
    intro z hz
    have hh := A₀.zip z ⟨hz.1,le_of_lt (show 0 < z.im from hz.2)⟩
    exact ⟨_,hh.1,hh.2⟩
  have hKB : histOpening C B (D' i₀).Φ J = B₀.G 0 := by
    apply histOpening_eq hB hJb.1 hJb.2.1 hb hWb hb0 hq0 hqL B₀.rpos ?_ ?_
    · intro z hz
      have hh := B₀.zip z ⟨hz.1,le_of_lt (show 0 < z.im from hz.2)⟩
      exact ⟨_,hh.1,hh.2⟩
    · rw [← hψeq]
      exact B₀.limit
  have hβA : -(histOpening C A (D i₀).Φ K)⁻¹ = β := by rw [hKA]
  have hβB : -(histOpening C B (D' i₀).Φ J)⁻¹ = β := by rw [hKB,← hSame]
  obtain ⟨hP,hθ,hcodeA,hcodeB,hargA,hargB⟩ :=
    matched_chart_codes hA hB (R i₁) (S i₁) hWa hWb ha0 hb0 hKa.1 hJb.1 hKa.2.1 hJb.2.1
      hβ hβA hβB hUC hΨ hΨeq hLiveA hLiveB
  have hQ := receiveCoord_conformal hψ hβ hγ
  have hQP (z : ℂ) (hz : z ∈ U) : P (Q z) = z := receiveInverse_receiveCoord hψ hI hβ hγ hz
  obtain ⟨FA⟩ := exists_bank_geometry hC hA hx ha hWa ha0 hpa ht0 htL ht.2.1 hAt hU hUH hUC hLiveA
    hψ hΨ hI A₀ hβ hγ hβ0 hγ0 hY hcol hfinite
  obtain ⟨FB⟩ := exists_bank_geometry hC hB hx hb hWb hb0 hpb hq0 hqL hq.2.1 hBq hU hUH hUC hLiveB
    hψ hΨ hI B₀ hβ hγ hβ0' hγ0 hY hcol hfinite
  obtain ⟨T,hT0,hTL,hTd,hγAc,hγAO,hζAc,hζAH,hζAreal,hζAval⟩ :=
    exists_observed_capacity hC hA hx hxO hVeq hbase ha hKa.2.2.1 hWa hKa.2.2.2.1 ha0 hKa.2.2.2.2.1 hSimpleA
      ht0 htL ht.2.1 hAt hKa.2.2.2.2.2.1 hKa.2.2.2.2.2.2.1 hd hd1 hobsA (p₀ := probe) rfl hU hUH hUC hLiveA
      hQ.1.continuousOn hQ.2.mapsTo hQP rfl hcol FA
  obtain ⟨T',hT'0,hT'L,hT'e,hγBc,hγBO,hζBc,hζBH,hζBreal,hζBval⟩ :=
    exists_observed_capacity hC hB hx hxO hVeq hbase hb hJb.2.2.1 hWb hJb.2.2.2.1 hb0 hJb.2.2.2.2.1 hSimpleB
      hq0 hqL hq.2.1 hBq hJb.2.2.2.2.2.1 hJb.2.2.2.2.2.2.1 he he1 hobsB hUeqB hU hUH hUC hLiveB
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
  obtain ⟨jN,hNbase,hNcover⟩ := exists_indexed_cover hKnorm hKH hl hr hKnormbase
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
  let i : ReceiverIndex C := (i₁,(jN,n))
  have hturnB : ∀ z ∈ Ioo l r, Tendsto α' (𝓝[QuantumZipper.H] (z : ℂ)) (𝓝 ((n : ℝ)*(2*Real.pi))) := by
    intro z hz
    rw [hnm]
    exact hm z hz
  have hE0 := (realValue_eq FA.openingLaunchD.continuousOn FA.openingLaunchEq (mem_ball_self FA.openingRadiusPos)).1
  simp only [Complex.ofReal_zero,FA.openingLaunchZero] at hE0
  have hE'0 := (realValue_eq FB.openingLaunchD.continuousOn FB.openingLaunchEq (mem_ball_self FB.openingRadiusPos)).1
  simp only [Complex.ofReal_zero,FB.openingLaunchZero] at hE'0
  obtain ⟨d',hd',hinsideA,hpieceA⟩ := receiving_piece hC hv hA ha hWa ha0 hSimpleA hpa ht0 ht hKa i
    hP.1 hP.2.injOn hPm hθ hLA hNbase (fun z hz => (hreg z hz).2.2.1) (fun z hz => (hreg z hz).1)
    hE0 (fun z hz => (hreg z hz).2.2.2.1) hcodeA hargA hn hT0 hTL
    (fun u hu => hNcover _ (Or.inl ⟨u,hu,rfl⟩)) hζAval
  obtain ⟨e',he',hinsideB,hpieceB⟩ := receiving_piece hC hv hB hb hWb hb0 hSimpleB hpb hq0 hq hJb i
    hP.1 hP.2.injOn hPm hθ hLB hNbase (fun z hz => (hreg z hz).2.2.1) (fun z hz => (hreg z hz).2.1)
    hE'0 (fun z hz => (hreg z hz).2.2.2.2) hcodeB hargB hturnB hT'0 hT'L
    (fun u hu => hNcover _ (Or.inr ⟨u,hu,rfl⟩)) hζBval
  rw [hTd] at hd'
  rw [hT'e] at he'
  rw [hfield] at hpieceA
  exact ⟨d',hd',e',he',hinsideA,hinsideB,hpieceA.symm.trans hpieceB⟩

end IGBlueprint.Lib.N4_6LandingCompare
