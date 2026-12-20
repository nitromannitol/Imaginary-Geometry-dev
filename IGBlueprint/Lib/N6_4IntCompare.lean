import IGBlueprint.Lib.N6_4IntAccess
import IGBlueprint.Lib.N6_4IntArc
import IGBlueprint.Lib.N6_4IntSample
import IGBlueprint.Lib.N6_4InteriorPiece
import IGBlueprint.Lib.N4_6LandingCompare

/-! Node 6.4, interior tips. After a matched pair of interior stops, select the
common interior disk component and pole, and cover both observed futures with
one rational receiving nest. Both banks then apply the same conditional
reference graph to the same physical field. The turn index is shared because
the difference of the two continued arguments tends to zero at the tip. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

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
open IGBlueprint.Lib.N4_6ObservedValue IGBlueprint.Lib.N4_6HistoryRead
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N2_8
open QuantumZipper (Hbar fwdHull)

/-- **Interior piece comparison.** Two stopped curves whose stops are the same
interior physical point of a rational disk window, whose pasts agree on the
window, whose post-stop coordinates are related by a comparison map tending to
zero at the tip, and whose continued argument difference tends to zero along
the first collar, have equal observed pieces read from equal fields. -/
theorem compare_interior_pieces {C : Cap} (hC : C.valid) {A B : BankView} {k v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s)
    (D : ∀ i : IntDiskIndex C, IntDiskCharts C A i) (D' : ∀ i : IntDiskIndex C, IntDiskCharts C B i)
    (R : ∀ i : IntChartIndex C, IntReceiverCharts C A A.w i (D i.1))
    (S : ∀ i : IntChartIndex C, IntReceiverCharts C B B.w i (D' i.1))
    (G : ReferenceGraphs)
    {a b : Stage} {h h' : HField}
    (ha : a.generated) (hWa : Continuous a.W) (ha0 : a.W 0 = 0) (hSimpleA : SimpleStage a)
    {Ba : ℝ≥0 → ℝ} (hpa : IsIntegratedSLEPath k A.w.xL A.w.xR A.w.ρL A.w.ρR a.W
      (fun i => a.toDrive.left A.w i) (fun j => a.toDrive.right A.w j) Ba a.life)
    (hb : b.generated) (hWb : Continuous b.W) (hb0 : b.W 0 = 0) (hSimpleB : SimpleStage b)
    {Bb : ℝ≥0 → ℝ} (hpb : IsIntegratedSLEPath k B.w.xL B.w.xR B.w.ρL B.w.ρR b.W
      (fun i => b.toDrive.left B.w i) (fun j => b.toDrive.right B.w j) Bb b.life)
    (hfield : A.read C k h = B.read C k h')
    (j : IntWindowIndex C) {p₀ : ℂ} (hp₀ : p₀ ∈ ratDisk j.1)
    {t q : ℝ≥0} (ht0 : 0 < t) (hq0 : 0 < q) (htL : (t : ℝ≥0∞) < a.life) (hqL : (q : ℝ≥0∞) < b.life)
    (hHa : a.η t ∈ QuantumZipper.H) (hHb : b.η q ∈ QuantumZipper.H)
    (hAt : pt (a.η t) = A.f (pt p₀)) (hBq : pt (b.η q) = B.f (pt p₀))
    (hpast : ∀ z ∈ ratDisk j.1, A.f (pt z) ∈ (a.segment t).trace ↔ B.f (pt z) ∈ (b.segment q).trace)
    {χ : ℂ → ℂ} (hχ : Tendsto χ (𝓝[QuantumZipper.H] 0) (𝓝[QuantumZipper.H] 0))
    (hχe : ∀ᶠ z in 𝓝[QuantumZipper.H] 0, postPhys C A a t z = postPhys C B b q (χ z))
    (hμ : Tendsto (fun z => B.a (postPhys C A a t z) - A.a (postPhys C A a t z) +
      (N37_3.logTerm b.toDrive.realDriver q (postForward B b q (postPhys C A a t z)) -
        N37_3.logTerm a.toDrive.realDriver t (postForward A a t (postPhys C A a t z))))
      (𝓝[QuantumZipper.H] 0) (𝓝 0))
    {K : IGBlueprint.Lib.N4_6ReceiverCharts.History A.w} {a' : Stage} (hKa : IntCut R G k s a h t K a')
    {J : IGBlueprint.Lib.N4_6ReceiverCharts.History B.w} {b' : Stage} (hJb : IntCut S G k s b h' q J b')
    {d e : ℝ} (hd : cl a t < d) (hd1 : d < 1) (he : cl b q < e) (he1 : e < 1)
    (hobsA : ∀ τ ∈ Icc (cl a t) d, a.path.run τ ∈ A.neighborhood C ∧
      bankRun C A a.path τ ∈ ratDisk j.1)
    (hobsB : ∀ τ ∈ Icc (cl b q) e, b.path.run τ ∈ B.neighborhood C ∧
      bankRun C B b.path τ ∈ ratDisk j.1) :
    ∃ d' ∈ Icc d 1, ∃ e' ∈ Icc e 1,
      a.path.run '' Icc (cl a t) d' ⊆ A.neighborhood C ∧
      b.path.run '' Icc (cl b q) e' ⊆ B.neighborhood C ∧
      A.piece C a.path (cl a t) d' = B.piece C b.path (cl b q) e' := by
  obtain ⟨hKp,hKc,ha',hWa',ha'0,ha'l,ha'shift,-,hTestA⟩ := hKa
  obtain ⟨hJp,hJc,hb',hWb',hb'0,hb'l,hb'shift,-,hTestB⟩ := hJb
  obtain ⟨p,hU,hUC,hψ,hΨ,hI,hψeq,hΨeq,hLiveA,hLiveB,A₀,B₀,hSame⟩ :=
    int_matched_access hA hB j hp₀ ha hb hWa hWb ha0 hb0 ht0 hq0 htL hqL hAt hBq hpast hχ hχe D D'
  let i₀ : IntDiskIndex C := (j,p)
  let probe := WangWu.ratPt p.1 p.2
  let U := connectedComponentIn (localOff (ratDisk j.1) A (a.segment t)) probe
  let ψ := (D i₀).Φ (a.segment t)
  let Ψ := (D i₀).Ψ (a.segment t)
  have hUH : U ⊆ QuantumZipper.H := hUC.trans (IGBlueprint.Lib.N4_1.inside_le_hWin hC)
  have hUeqB : U = connectedComponentIn (localOff (ratDisk j.1) B (b.segment q)) probe :=
    component_eq probe hpast
  have hg : ‖A₀.G 0‖ = 1 := A₀.Greal 0 (mem_ball_self A₀.rpos) (by simp)
  let β := -(A₀.G 0)⁻¹
  have hβ : ‖β‖ = 1 := by rw [norm_neg,norm_inv,hg,inv_one]
  have hβ0 : β*A₀.G 0 = -1 := by
    unfold β
    rw [neg_mul,inv_mul_cancel₀ (norm_ne_zero_iff.1 (by rw [hg]; norm_num))]
  have hβ0' : β*B₀.G 0 = -1 := by rwa [← hSame]
  let poleIdx : ℚ := 1
  have hγ : ‖poleRotation poleIdx‖ = 1 := poleRotation_norm _
  have hγ0 : -poleRotation poleIdx ≠ 1 := poleRotation_finite one_ne_zero
  let i₁ : IntChartIndex C := (i₀,poleIdx)
  let P := receiveInverse β (poleRotation poleIdx) Ψ
  let Q := receiveCoord β (poleRotation poleIdx) ψ
  let E := postForward A a t ∘ P
  let E' := postForward B b q ∘ P
  let θ := (R i₁).θ K
  let α := fun z => θ z + A.a (P z) + N37_3.logTerm a.toDrive.realDriver t (postForward A a t (P z))
  let α' := fun z => θ z + B.a (P z) + N37_3.logTerm b.toDrive.realDriver q (postForward B b q (P z))
  have hKA : histOpening C A (D i₀).Φ K = A₀.G 0 := by
    apply histOpening_eq hA hKp hKc ha hWa ha0 ht0 htL A₀.rpos ?_ A₀.limit
    intro z hz
    have hh := A₀.zip z ⟨hz.1,le_of_lt (show 0 < z.im from hz.2)⟩
    exact ⟨_,hh.1,hh.2⟩
  have hKB : histOpening C B (D' i₀).Φ J = B₀.G 0 := by
    apply histOpening_eq hB hJp hJc hb hWb hb0 hq0 hqL B₀.rpos ?_ ?_
    · intro z hz
      have hh := B₀.zip z ⟨hz.1,le_of_lt (show 0 < z.im from hz.2)⟩
      exact ⟨_,hh.1,hh.2⟩
    · rw [← hψeq]
      exact B₀.limit
  have hβA : -(histOpening C A (D i₀).Φ K)⁻¹ = β := by rw [hKA]
  have hβB : -(histOpening C B (D' i₀).Φ J)⁻¹ = β := by rw [hKB,← hSame]
  obtain ⟨hP,hθ,hcodeA,hcodeB,hargA,hargB⟩ :=
    int_matched_chart_codes hA hB (R i₁) (S i₁) hWa hWb ha0 hb0 hKp hJp hKc hJc
      hβ hβA hβB hUC hΨ hΨeq hLiveA hLiveB
  have hQ := receiveCoord_conformal hψ hβ hγ
  have hQP (z : ℂ) (hz : z ∈ U) : P (Q z) = z := receiveInverse_receiveCoord hψ hI hβ hγ hz
  obtain ⟨FA⟩ := int_bank_geometry hA ha hWa ha0 ht0 htL hUC hLiveA hψ hΨ hI A₀ hβ hγ hβ0 hγ0
  obtain ⟨FB⟩ := int_bank_geometry hB hb hWb hb0 hq0 hqL hUC hLiveB hψ hΨ hI B₀ hβ hγ hβ0' hγ0
  obtain ⟨T,hT0,hTL,hTd,-,-,hζAc,hζAH,hζAreal,hζAval⟩ :=
    int_observed_capacity hC hA ha ha' hWa hWa' ha0 ha'0 hSimpleA ht0 htL ha'l ha'shift hd hd1 hobsA
      (p₀ := probe) rfl hU hUH hUC hLiveA hQ.1.continuousOn hQ.2.mapsTo hQP FA
  obtain ⟨T',hT'0,hT'L,hT'e,-,-,hζBc,hζBH,hζBreal,hζBval⟩ :=
    int_observed_capacity hC hB hb hb' hWb hWb' hb0 hb'0 hSimpleB hq0 hqL hb'l hb'shift he he1 hobsB
      (p₀ := probe) hUeqB hU hUH hUC hLiveB hQ.1.continuousOn hQ.2.mapsTo hQP FB
  let γA := fun u : ℝ≥0 => bankRun C A a.path (cl a (t+u))
  let γB := fun u : ℝ≥0 => bankRun C B b.path (cl b (q+u))
  let ζA := fun u : ℝ≥0 => if u = 0 then 0 else closedValue Q (γA u)
  let ζB := fun u : ℝ≥0 => if u = 0 then 0 else closedValue Q (γB u)
  have hPA := postForward_conformal hA hWa ha0 hUC hLiveA
  have hPB := postForward_conformal hB hWb hb0 hUC hLiveB
  have hEm : MapsTo E QuantumZipper.H QuantumZipper.H := hPA.2.2.comp hP.2.mapsTo
  have hE'm : MapsTo E' QuantumZipper.H QuantumZipper.H := hPB.2.2.comp hP.2.mapsTo
  have hEi : InjOn E QuantumZipper.H := hPA.2.1.comp hP.2.injOn hP.2.mapsTo
  have hE'i : InjOn E' QuantumZipper.H := hPB.2.1.comp hP.2.injOn hP.2.mapsTo
  obtain ⟨δ,hδ,hopen⟩ := exists_joint_opening FA.openingRadiusPos FB.openingRadiusPos
    FA.openingLaunchD FB.openingLaunchD FA.openingLaunchZero FB.openingLaunchZero
    FA.openingLaunchEq FB.openingLaunchEq FA.openingReal FB.openingReal hEm hE'm hEi hE'i
    FA.openingPhysicalC FA.openingPhysicalEq (a.reword A.w t) (b.reword B.w q)
  have hl : -δ < 0 := neg_lt_zero.2 hδ
  let Knorm := ζA '' Icc 0 T ∪ ζB '' Icc 0 T'
  have hKnorm : IsCompact Knorm := (isCompact_Icc.image_of_continuousOn hζAc).union
    (isCompact_Icc.image_of_continuousOn hζBc)
  have hKH : Knorm ⊆ Hbar := by
    rintro z (⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
    · exact hζAH hu
    · exact hζBH hu
  have hKnormbase (z : ℂ) (hz : z ∈ Knorm) (hzr : z.im = 0) : z.re ∈ Ioo (-δ) δ := by
    rcases hz with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · have hu0 : u = 0 := hζAreal u hu hzr
      subst hu0
      simpa [ζA] using And.intro hl hδ
    · have hu0 : u = 0 := hζBreal u hu hzr
      subst hu0
      simpa [ζB] using And.intro hl hδ
  obtain ⟨jN,hNbase,hNcover⟩ := exists_indexed_cover hKnorm hKH hl hδ hKnormbase
  have hPm := hP.2.mapsTo.mono subset_rfl hUC
  have hLA := hLiveA.comp hP.2.mapsTo
  have hLB := hLiveB.comp hP.2.mapsTo
  have hα := continued_lift hA hWa ha0 QuantumZipper.isOpen_H hP.1 hθ hPm hLA
  have hα' := continued_lift hB hWb hb0 QuantumZipper.isOpen_H hP.1 hθ hPm hLB
  have hlr : -δ < δ := by linarith
  obtain ⟨n,hn⟩ := common_boundary_turn hα hlr (fun z hz => (hopen z hz).1)
  obtain ⟨m,hm⟩ := common_boundary_turn hα' hlr (fun z hz => (hopen z hz).2.1)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨hl,hδ⟩
  have hE0 := (realValue_eq FA.openingLaunchD.continuousOn FA.openingLaunchEq
    (mem_ball_self FA.openingRadiusPos)).1
  simp only [Complex.ofReal_zero,FA.openingLaunchZero] at hE0
  have hE'0 := (realValue_eq FB.openingLaunchD.continuousOn FB.openingLaunchEq
    (mem_ball_self FB.openingRadiusPos)).1
  simp only [Complex.ofReal_zero,FB.openingLaunchZero] at hE'0
  -- the continued argument difference tends to zero at the tip
  have hE0H : Tendsto E (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝[QuantumZipper.H] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hE0,eventually_nhdsWithin_of_forall fun z hz => hEm hz⟩
  have hdiff : Tendsto (fun z => α' z - α z) (𝓝[QuantumZipper.H] (0 : ℂ)) (𝓝 0) := by
    refine (hμ.comp hE0H).congr' ?_
    have hcol : ∀ᶠ z in 𝓝[QuantumZipper.H] (0 : ℂ), E z ∈ ball (0 : ℂ) A₀.r ∩ QuantumZipper.H :=
      hE0H (Filter.inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ A₀.rpos)) self_mem_nhdsWithin)
    filter_upwards [hcol,self_mem_nhdsWithin] with z hz hzH
    have hzbar : E z ∈ Hbar := le_of_lt (show 0 < (E z).im from hz.2)
    have hPz : postPhys C A a t (E z) = P z := by
      apply hPA.2.1 (A₀.physicalMaps hz) (hP.2.mapsTo hzH)
      exact zip_live_interior hA ha hWa ha0 ht0 htL (hUC (A₀.physicalMaps hz))
        (hLiveA (A₀.physicalMaps hz)) hzbar (A₀.zip (E z) ⟨hz.1,hzbar⟩).2.symm
    simp only [Function.comp_apply,α,α']
    rw [hPz]
    ring
  have hnm : n = m := by
    have h1 : Tendsto (fun z => α' z - α z) (𝓝[QuantumZipper.H] (0 : ℂ))
        (𝓝 ((m : ℝ)*(2*Real.pi) - (n : ℝ)*(2*Real.pi))) := (hm 0 h0).sub (hn 0 h0)
    haveI : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot 0
    have h2 := tendsto_nhds_unique h1 hdiff
    have h3 : ((m - n : ℤ) : ℝ) * (2*Real.pi) = 0 := by push_cast; linear_combination h2
    have h4 : ((m - n : ℤ) : ℝ) = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · exact h
      · exfalso
        linarith [Real.pi_pos]
    have h5 : m - n = 0 := by exact_mod_cast h4
    omega
  let i : IntReceiverIndex C := (i₁,(jN,n))
  have hturnB : ∀ z ∈ Ioo (-δ) δ,
      Tendsto α' (𝓝[QuantumZipper.H] (z : ℂ)) (𝓝 ((n : ℝ)*(2*Real.pi))) := by
    intro z hz
    rw [hnm]
    exact hm z hz
  obtain ⟨d',hd',hinsideA,hpieceA⟩ := interior_receiving_piece hC hA ha hWa ha0 hSimpleA hpa ht0 htL hHa
    ha' hWa' ha'0 ha'l ha'shift (nest_valid jN) (hTestA i)
    hP.1 hP.2.injOn hPm hθ hLA hNbase (fun z hz => (hopen z hz).2.2.1) (fun z hz => (hopen z hz).1)
    hE0 (fun z hz => (hopen z hz).2.2.2.1) hcodeA hargA hn hT0 hTL
    (fun u hu => hNcover _ (Or.inl ⟨u,hu,rfl⟩)) hζAval
  obtain ⟨e',he',hinsideB,hpieceB⟩ := interior_receiving_piece hC hB hb hWb hb0 hSimpleB hpb hq0 hqL hHb
    hb' hWb' hb'0 hb'l hb'shift (nest_valid jN) (hTestB i)
    hP.1 hP.2.injOn hPm hθ hLB hNbase (fun z hz => (hopen z hz).2.2.1) (fun z hz => (hopen z hz).2.1)
    hE'0 (fun z hz => (hopen z hz).2.2.2.2) hcodeB hargB hturnB hT'0 hT'L
    (fun u hu => hNcover _ (Or.inr ⟨u,hu,rfl⟩)) hζBval
  rw [hTd] at hd'
  rw [hT'e] at he'
  rw [hfield] at hpieceA
  exact ⟨d',hd',e',he',hinsideA,hinsideB,hpieceA.symm.trans hpieceB⟩

end IGBlueprint.Lib.N6_4
