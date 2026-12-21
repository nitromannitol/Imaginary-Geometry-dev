import IGBlueprint.Lib.N27_5ReceiverRead

/-! A measurable compact receiver test gives exactly a fresh interval
of the original marked sample, with the old history clear and the
whole working part inside the designated region. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5ReceiverTest
open N27_5ReceiverRead N27_5LivePath N27_5LiveHistory N27_5SampleLiveLog
open N27_5MarkedLogLaw N27_5ActualPassage N27_5FirstCut N20_0 N22_1
open N30_1PrefixParts N27_5RecruitmentRead

/-- The measurable fixed-coordinate piece has the literal physical
trace of the compact time interval of the original record. -/
theorem trace_pieceRead {e : PlaneRay} (he : e∈planeCont) (z : ℂ) {r v : ℝ} (hrv : r≤v) :
    (pieceRead z r v e).trace=pt '' ((fun t=>e.η t+z) '' Icc r v) := by
  rw [pieceRead,N15_3G1Cut.trace_ofRaw]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨u,rfl⟩
    refine ⟨e.η (r+(v-r)*u)+z,⟨_,⟨by nlinarith [u.2.1],by nlinarith [u.2.2]⟩,rfl⟩,?_⟩
    simp [rawPieceRead,planeContinuous,he]
  · rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    rcases hrv.eq_or_lt with h|h
    · subst v
      have ht' : t=r := le_antisymm ht.2 ht.1
      subst t
      exact ⟨0,by simp [rawPieceRead,planeContinuous,he]⟩
    · let u : unitInterval := ⟨(t-r)/(v-r),div_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 h.le),
        (div_le_one (sub_pos.2 h)).2 (sub_le_sub_right ht.2 r)⟩
      refine ⟨u,?_⟩
      change pt ((planeContinuous e).η (r+(v-r)*((t-r)/(v-r)))+z)=pt (e.η t+z)
      rw [show r+(v-r)*((t-r)/(v-r))=t by field_simp [sub_ne_zero.2 h.ne'] <;> ring,
        planeContinuous,if_pos he]

/-- The Borel early-history read is the actual entire translated
prefix, including the initial endpoint. -/
theorem trace_oldRead {e : PlaneRay} (he : e∈planeCont) (h0 : Tendsto e.η atBot (𝓝 0))
    (z : ℂ) (r : ℝ) :
    (oldRead z r e).trace=pt '' ((fun w : ℂ=>w+z) '' e.trace r) := by
  rw [oldRead,translated_eq,prefixRead_eq (prefixRegular_of_cont he h0)]
  let P := prefixRaw e.η 0 r he.1.2.continuousOn h0
  have hP : e.prefixTo r=Curve.ofRaw P := N17_2Chart.ofFun_eq fun u=>rfl
  rw [hP,N17_2Chart.map_ofRaw isCompact_univ (fun _=>mem_univ _)
    (Homeomorph.addRight z).onePointCongr.continuous.continuousOn,N15_3G1Cut.trace_ofRaw]
  have h : range P=pt '' e.trace r := range_prefixRaw he.1.2.continuousOn h0
  change range (translate z∘P)=_
  simp only [Set.range_comp,h,Set.image_image] <;> rfl

/-- If a fixed record includes the entire compact clock interval, its
read is the piece of the actual live marked traversal. -/
theorem pieceRead_eq_live {U : Window} {z : ℂ} {γ : Ray}
    (hEx : Exhausts (around U z) (exhauster (around U z)))
    (hCons : Ray.consistent (exhauster (around U z)) γ)
    (hG : ∀ n,PrefixLogGood (γ n) (Ray.endTime (around U z) γ n))
    (hPlane : ∀ n,γ n∈planeCont) (p : Seed) (θ : ℝ) (j : ℤ)
    {n : ℕ} {s t : ℝ} (hst : s≤t) (ht : t≤Ray.endTime (around U z) γ n) :
    pieceRead z s t (γ n)=(Passage.fromRay U z γ p θ j).piece s t := by
  have hL := liveLogGood_of_prefixes hEx hCons hG
  have hc (i : ℕ) := (hG i).1
  have h0 (i : ℕ) := (hG i).2.1
  unfold pieceRead Passage.piece
  symm
  apply N17_2Chart.ofFun_eq
  intro u
  let r := s+(t-s)*(u:ℝ)
  have hr : r≤Ray.endTime (around U z) γ n := by
    apply le_trans _ ht
    dsimp [r]
    nlinarith [u.2.2,mul_le_mul_of_nonneg_left u.2.2 (sub_nonneg.2 hst)]
  change pt ((planeContinuous (γ n)).η r+z)=pt ((Passage.fromRay U z γ p θ j).pos r)
  rw [planeContinuous,if_pos (hPlane n),pos_eq_atPoint hL p θ j ⟨n,hr⟩]
  unfold Ray.atPoint
  rw [atClock_eq_prefix hEx hCons hc h0 hr]
  change pt ((γ n).η r+z)=pt ((γ n).η (min r r)+z)
  rw [min_self]

/-- The Borel extended-interval test implies the fresh working
interval used by ShortHelpers, together with compact room in D. -/
theorem readyTest_spec {U D : Window} {z : ℂ} {γ : Ray}
    (hEx : Exhausts (around U z) (exhauster (around U z)))
    (hCons : Ray.consistent (exhauster (around U z)) γ)
    (hG : ∀ n,PrefixLogGood (γ n) (Ray.endTime (around U z) γ n))
    (hPlane : ∀ n,γ n∈planeCont) (p : Seed) (θ : ℝ) (j : ℤ)
    {n : ℕ} {r₀ r v v₀ : ℝ} (h₀ : r₀<r) (hrv : r<v) (h₁ : v<v₀)
    (h : readyTest (around U z) D z n r₀ r v v₀ γ) :
    (Passage.fromRay U z γ p θ j).freshInterval r v ∧
      (Passage.fromRay U z γ p θ j).pos '' Icc r v⊆points D := by
  let W := around U z
  let A := Passage.fromRay U z γ p θ j
  have hL := liveLogGood_of_prefixes hEx hCons hG
  have hH := liveHistoryGood_of_prefixes hEx hCons hG
  have hc (i : ℕ) := (hG i).1
  have h0 (i : ℕ) := (hG i).2.1
  have hT := h.1
  rw [planeContinuous,if_pos (hPlane n)] at hT
  have hTI : v₀≤Ray.endTime W γ n := hT
  have hLive (u : ℝ) (hu : u≤v₀) : u∈A.I := ⟨n,hu.trans hTI⟩
  have hPos (u : ℝ) (hu : u≤v₀) : A.pos u=(γ n).η u+z := by
    change (Passage.fromRay U z γ p θ j).pos u=_
    rw [pos_eq_atPoint hL p θ j (hLive u hu)]
    unfold Ray.atPoint
    rw [atClock_eq_prefix hEx hCons hc h0 (hu.trans hTI)]
    change (γ n).η (min u u)+z=_
    rw [min_self]
  have hBig : Icc r₀ v₀⊆A.I := fun u hu=>hLive u hu.2
  have hBigC : ContinuousOn A.pos (Icc r₀ v₀) :=
    ((hc n).add continuous_const).continuousOn.congr (fun u hu=>hPos u hu.2)
  have hBigI : InjOn A.pos (Icc r₀ v₀) := by
    intro a ha b hb he
    rw [hPos a ha.2,hPos b hb.2] at he
    have hi := h.2.1
    rw [planeContinuous,if_pos (hPlane n)] at hi
    exact hi ha hb (add_right_cancel he)
  have hSmall : Icc r v⊆Icc r₀ v₀ := Icc_subset_Icc h₀.le h₁.le
  have hOld : (oldRead z r₀ (γ n)).trace=pt '' A.earlier r₀ := by
    have hE := earlier_eq_marked_trace hL hH p θ j (hLive r₀ (h₀.trans (hrv.trans h₁)).le)
    change A.earlier r₀=_ at hE
    rw [atClock_eq_prefix hEx hCons hc h0 ((h₀.trans (hrv.trans h₁)).le.trans hTI),
      trace_absolute,min_self] at hE
    rw [hE,trace_oldRead (hPlane n) (h0 n)]
  have hPiece : (pieceRead z r v (γ n)).trace=pt '' (A.pos '' Icc r v) := by
    rw [trace_pieceRead (hPlane n) z hrv.le]
    rw [image_congr (fun u hu=>(hPos u (hu.2.trans h₁.le)).symm)]
  have hDisjoint : Disjoint (A.pos '' Icc r v) (A.earlier r₀) := by
    have hd := h.2.2.1
    rw [hPiece,hOld] at hd
    exact Set.disjoint_left.2 fun w hw hw'=>Set.disjoint_left.1 hd ⟨w,hw,rfl⟩ ⟨w,hw',rfl⟩
  refine ⟨⟨hrv,hSmall.trans hBig,fun u hu=>?_⟩,?_⟩
  · have hLoc := localArc_of_liveLog hL p θ j (hBig (hSmall hu))
    have hi := isolatedIn_of_cut ⟨h₀.trans_le hu.1,hu.2.trans_lt h₁⟩ hBig hBigC hBigI hLoc
      (fun hOld=>Set.disjoint_left.1 hDisjoint (mem_image_of_mem _ hu) hOld)
    refine ⟨hi.1,⟨(hi.2.1).1,le_rfl⟩,fun N hN hHit=>hi.2.2 N hN ?_⟩
    exact closure_mono (image_mono fun w hw=>⟨⟨hw.1.1,(hw.1.2.trans hu.2).trans h₁.le⟩,hw.2⟩) hHit
  · have hRoom := h.2.2.2
    rw [hPiece] at hRoom
    intro w hw
    obtain ⟨z',hz',he⟩ := hRoom ⟨w,hw,rfl⟩
    exact OnePoint.coe_injective he ▸ hz'

end IGBlueprint.Lib.N27_5ReceiverTest

#print axioms IGBlueprint.Lib.N27_5ReceiverTest.trace_pieceRead
#print axioms IGBlueprint.Lib.N27_5ReceiverTest.trace_oldRead
#print axioms IGBlueprint.Lib.N27_5ReceiverTest.pieceRead_eq_live
#print axioms IGBlueprint.Lib.N27_5ReceiverTest.readyTest_spec
