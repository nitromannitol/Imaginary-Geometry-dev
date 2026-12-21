import IGBlueprint.Lib.N23_1RightFrontier

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- In a small radial window with no further circle contact, the periodic
frontier has a straight real spine and the lifted trace as its attached slits.
The inverse cover chart is injective between consecutive lifted tips. -/
theorem radialCoverInv_no_contact_frontier_route {W : Angle} {T : ℝ≥0}
    (hW : Continuous W) (hg : ∀ t ≤ T, diskGenerated W t) (hT : 0 < T)
    (hc : ContinuousOn (radialTip W) (Icc 0 T))
    (hL : ContinuousOn (radialCoverTip W) (Icc 0 T))
    (hi : InjOn (radialTip W) (Icc 0 T))
    (hcap : ∀ t ≤ T, |(radialCoverTip W t).re-W 0| < π/4)
    (hTail : ∀ t ∈ Ioc 0 T, 0 < (radialCoverTip W t).im)
    {ε : ℝ} (hε : ε ≤ 1/4) (hnear : ∀ z ∈ D, ‖radialInv W T z-z‖ ≤ ε)
    (j : ℤ) :
    let L := radialCoverTip W
    let η := InteractingSLE.Sec7.segArc L 0 T
    let F := fun r : ℝ => radialCoverInv W T r
    let x := W T+2*π*(j : ℝ)
    let z := W T+2*π*((j+1 : ℤ) : ℝ)
    let u := W 0+2*π*(j : ℝ)
    let v := W 0+2*π*((j+1 : ℤ) : ℝ)
    let A := deckArc η j '' Icc 0 1
    let C := deckArc η (j+1) '' Icc 0 1
    InjOn F (Icc x z) ∧ MapsTo F (Icc x z) (A ∪ Complex.ofReal '' Icc u v ∪ C) ∧
      ∀ f₀ ∈ Ioo u v, ∀ f₁ ∈ Ioo x z, F f₁ = (f₀ : ℂ) →
        MapsTo F (Ico x f₁) ((A ∩ {z : ℂ | 0 < z.im}) ∪ Complex.ofReal '' Ico u f₀) ∧
        MapsTo F (Ioc f₁ z) (C ∪ Complex.ofReal '' Ioc f₀ v) := by
  let L := radialCoverTip W
  let η := InteractingSLE.Sec7.segArc L 0 T
  let B : ℝ → ℂ := Complex.ofReal
  let a : ℤ → ℝ := fun k => W 0 + 2*π*k
  let E₀ := radialTip W '' Icc 0 T ∪ circle
  have hLi : InjOn L (Icc 0 T) := by
    intro r hr s hs he
    apply hi hr hs
    rw [← radialCoverTip_exp hW (hg r hr.2), ← radialCoverTip_exp hW (hg s hs.2)]
    exact congrArg (fun z => Complex.exp (Complex.I*z)) he
  have hη := InteractingSLE.Sec7.isArcFrom_segArc hT hL hLi
  change InteractingSLE.Foundations.ThetaCurve.IsArcFrom η (L 0) (L T) at hη
  have hηimg : η '' Icc 0 1 = L '' Icc 0 T := InteractingSLE.Sec7.arc_segArc hT.le
  have hηread (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      η v = L (InteractingSLE.Sec7.segParam 0 T v) := rfl
  have hηcap (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : |(η v).re-W 0| < π/4 := by
    rw [hηread v hv]
    exact hcap _ (InteractingSLE.Sec7.segParam_mem_Icc hT.le hv).2
  have hηH (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) 1) : 0 < (η v).im := by
    rw [hηread v ⟨hv.1.le,hv.2⟩]
    have hp := InteractingSLE.Sec7.segParam_mem_Icc hT.le ⟨hv.1.le,hv.2⟩
    apply hTail
    refine ⟨?_,hp.2⟩
    rw [← NNReal.coe_lt_coe,InteractingSLE.Sec7.coe_segParam hT.le ⟨hv.1.le,hv.2⟩]
    simp only [NNReal.coe_zero,zero_add,sub_zero]
    exact mul_pos (show (0 : ℝ) < T from hT) hv.1
  have hE₀c : IsClosed E₀ := (isCompact_Icc.image_of_continuousOn hc).isClosed.union isClosed_sphere
  have hE₀d : E₀ ⊆ closure D := by
    rintro _ (⟨r,hr,rfl⟩ | hz)
    · exact RadSew.tip_mem_closure hW (hg r hr.2)
    · rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff,mem_sphere_zero_iff_norm.1 hz]
  have hdom := (hg T le_rfl).2.2.2.2.2
  have hKc := (isCompact_Icc.image_of_continuousOn hc).isClosed
  have hE₀fr : frontier (radialDomain W T) ⊆ E₀ := by
    intro z hz
    have hcl : z ∈ closure D := closure_mono (fun _ h => RadSew.radialDomain_subset_D h) (frontier_subset_closure hz)
    have hfr : z ∈ (D \ (radialTip W '' Icc 0 T))ᶜ := by
      rw [hdom] at hz
      exact InteractingSLE.frontier_connectedComponentIn_subset_compl (isOpen_ball.sdiff hKc) 0 hz
    by_cases hzK : z ∈ radialTip W '' Icc 0 T
    · exact Or.inl hzK
    · apply Or.inr
      have hn : z ∉ D := fun hd => hfr ⟨hd,hzK⟩
      rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hcl
      exact mem_sphere_zero_iff_norm.2 (le_antisymm hcl (le_of_not_gt (fun h => hn (mem_ball_zero_iff.2 h))))
  have hE₀U : E₀ ⊆ (radialDomain W T)ᶜ := by
    rintro z (hz | hz) hu
    · rw [hdom] at hu
      exact (connectedComponentIn_subset _ _ hu).2 hz
    · exact (not_lt_of_ge (mem_sphere_zero_iff_norm.1 hz).symm.le) (mem_ball_zero_iff.1 (RadSew.radialDomain_subset_D hu))
  have hE : SpineSet B (deckArc η) = {z | Complex.exp (Complex.I*z) ∈ E₀} := by
    ext z
    constructor
    · rintro (⟨r,rfl⟩ | hz)
      · exact Or.inr (by rw [show Complex.exp (Complex.I*(B r)) = cis r by unfold cis B; rw [mul_comm]]; exact mem_sphere_zero_iff_norm.2 (norm_cis _))
      · obtain ⟨k,v,hv,rfl⟩ := mem_iUnion.1 hz
        change Complex.exp (Complex.I*(η v+(2*π*(k : ℝ) : ℝ))) ∈ E₀
        rw [cover_exp_add_deck]
        have hm : η v ∈ η '' Icc 0 1 := ⟨v,hv,rfl⟩
        rw [hηimg] at hm
        obtain ⟨r,hr,he⟩ := hm
        rw [← he,radialCoverTip_exp hW (hg r hr.2)]
        exact Or.inl ⟨r,hr,rfl⟩
    · intro hz
      change Complex.exp (Complex.I*z) ∈ E₀ at hz
      rcases hz with ⟨r,hr,he⟩ | hz
      · obtain ⟨k,hk⟩ := deck_eq_of_cover_exp_eq (he.symm.trans (radialCoverTip_exp hW (hg r hr.2)).symm)
        rw [hk]
        apply Or.inr
        have hm : L r ∈ η '' Icc 0 1 := by rw [hηimg]; exact ⟨r,hr,rfl⟩
        obtain ⟨v,hv,he⟩ := hm
        exact mem_iUnion.2 ⟨k,⟨v,hv,by change η v+_ = L r+_; rw [he]; push_cast; rfl⟩⟩
      · apply Or.inl
        have hnorm := mem_sphere_zero_iff_norm.1 hz
        rw [Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,Real.exp_eq_one_iff] at hnorm
        exact ⟨z.re,Complex.ext (by simp [B]) (by simp [B]; linarith)⟩
  have htip (k : ℤ) : radialCoverInv W T (W T+2*π*(k : ℝ) : ℝ) = deckArc η k 1 := by
    push_cast
    rw [(radialCoverInv_spec hW (hg T le_rfl)).2.2.2.2.2.2]
    change L T+_ = η 1+_
    rw [hη.2.2.2]
    push_cast
    rfl
  have hBuL (b : ℝ) : ¬ IsBounded (B '' Iio b) := by
    intro hb
    obtain ⟨R,hR⟩ := hb.subset_closedBall (0 : ℂ)
    let r := min (b-1) (-|R|-1)
    have hr : r < b := (min_le_left ..).trans_lt (by linarith)
    have hm := hR ⟨r,hr,rfl⟩
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs] at hm
    have hrr := min_le_right (b-1) (-|R|-1)
    dsimp [r] at hm
    have hh := neg_le_abs (min (b-1) (-|R|-1))
    linarith [le_abs_self R]
  have hBuR (b : ℝ) : ¬ IsBounded (B '' Ioi b) := by
    intro hb
    obtain ⟨R,hR⟩ := hb.subset_closedBall (0 : ℂ)
    let r := max (b+1) (|R|+1)
    have hr : b < r := (show b < b+1 by linarith).trans_le (le_max_left ..)
    have hm := hR ⟨r,hr,rfl⟩
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs] at hm
    have hrr := le_max_right (b+1) (|R|+1)
    dsimp [r] at hm
    linarith [le_abs_self (max (b+1) (|R|+1)),le_abs_self R]
  have hroot (k : ℤ) : deckArc η k 0 = B (a k) := by
    change η 0+_ = _
    rw [hη.2.2.1,show L 0 = (W 0 : ℂ) from radialCoverTip_zero hW (hg 0 zero_le)]
    dsimp [B,a]
    push_cast
    rfl
  have hai : Function.Injective a := by
    intro k l he
    exact_mod_cast (show (k : ℝ) = l by dsimp [a] at he; nlinarith [Real.pi_pos])
  have hγB (k : ℤ) : Disjoint (deckArc η k '' Ioc 0 1) (range B) := by
    rw [disjoint_left]
    rintro _ ⟨v,hv,rfl⟩ ⟨r,hr⟩
    have him := congrArg Complex.im hr
    change (B r).im = (deckArc η k v).im at him
    simp only [B,deckArc,Complex.ofReal_im,Complex.add_im,add_zero] at him
    linarith [hηH v hv]
  have hpair : Pairwise fun k l : ℤ => Disjoint (deckArc η k '' Icc 0 1) (deckArc η l '' Icc 0 1) := by
    intro k l hkl
    rw [disjoint_left]
    rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,he⟩
    have hre := congrArg Complex.re he
    change (deckArc η l w).re = (deckArc η k v).re at hre
    simp only [deckArc,Complex.add_re,Complex.ofReal_re] at hre
    rcases lt_or_gt_of_ne hkl with h | h
    · have h' : (k : ℝ)+1 ≤ l := by exact_mod_cast h
      have hsep : 2*π*(k : ℝ)+2*π ≤ 2*π*(l : ℝ) := by
        nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 h')]
      linarith [(abs_lt.1 (hηcap v hv)).2,(abs_lt.1 (hηcap w hw)).1,Real.pi_pos]
    · have h' : (l : ℝ)+1 ≤ k := by exact_mod_cast h
      have hsep : 2*π*(l : ℝ)+2*π ≤ 2*π*(k : ℝ) := by
        nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 h')]
      linarith [(abs_lt.1 (hηcap v hv)).1,(abs_lt.1 (hηcap w hw)).2,Real.pi_pos]
  have hInj := radialCoverInv_injOn_between_tips hW (hg T le_rfl) hε hnear Complex.continuous_ofReal
    Complex.ofReal_injective hBuL hBuR (fun k => hη.1.add continuousOn_const)
    (fun k r hr s hs he => hη.2.1 hr hs (add_right_cancel he)) hroot hai hγB hpair hE₀c hE₀d hE₀fr hE₀U hE htip j
  let F := fun r : ℝ => radialCoverInv W T r
  let x := W T+2*π*(j : ℝ)
  let z := W T+2*π*((j+1 : ℤ) : ℝ)
  let u := a j
  let v := a (j+1)
  let A := deckArc η j '' Icc 0 1
  let C := deckArc η (j+1) '' Icc 0 1
  have hBc : IsClosedMap B := by
    intro S hS
    have he : B '' S = {z : ℂ | z.im = 0 ∧ z.re ∈ S} := by
      ext q
      constructor
      · rintro ⟨r,hr,rfl⟩
        simpa [B] using hr
      · intro h
        exact ⟨q.re,h.2,Complex.ext (by simp [B]) (by simp [B,h.1])⟩
    rw [he]
    exact (isClosed_eq Complex.continuous_im continuous_const).inter (hS.preimage Complex.continuous_re)
  have hBcl := hBc _ isClosed_univ
  rw [image_univ] at hBcl
  have hF (r : ℝ) : F r ∈ SpineSet B (deckArc η) := by
    have he := (radialCoverInv_spec hW (hg T le_rfl)).2.2.2.2.2.1 (r : ℂ) (by simp)
    rw [show Complex.exp (Complex.I*(r : ℂ)) = cis r by unfold cis; rw [mul_comm]] at he
    rw [hE]
    change Complex.exp (Complex.I*F r) ∈ E₀
    rw [he]
    exact hE₀fr (radialInv_circle_mem_frontier hW (hg T le_rfl) (mem_sphere_zero_iff_norm.2 (norm_cis _)))
  have hFc : Continuous F := by
    apply (radialCoverInv_spec hW (hg T le_rfl)).1.comp_continuous Complex.continuous_ofReal
    intro r; simp
  have hFcover : MapsTo F (Icc x z) (SpineSet B (deckArc η)) := fun r _ => hF r
  have hInj' : InjOn F (Icc x z) := by dsimp [F,x,z]; push_cast; exact hInj
  have hstart : F x = deckArc η j 1 := htip j
  have hend : F z = deckArc η (j+1) 1 := htip (j+1)
  have hcap' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : |(η r).re-W 0| ≤ π/4 := (hηcap r hr).le
  have hroute := frontier_two_slits_only hFc.continuousOn hInj' hBcl hη.1 hroot hγB hpair hcap'
    (show j ≠ j+1 by omega) hFcover hstart hend
  have hv : u < v := by dsimp [u,v,a]; push_cast; linarith [Real.pi_pos]
  have hroute' : MapsTo F (Icc x z) (B '' Icc u v ∪ A ∪ C) :=
    frontier_between_roots hFc.continuousOn hInj' hBc Complex.ofReal_injective hη.1 hroot hγB hv.le hroute hstart hend
  have hcover : MapsTo F (Icc x z) (A ∪ B '' Icc u v ∪ C) := by
    rw [union_comm A]
    exact hroute'
  refine ⟨hInj',hcover,?_⟩
  intro f₀ hf₀ f₁ hf₁ hread
  let P := A ∪ B '' Icc u f₀
  let Q := C ∪ B '' Icc f₀ v
  have hAc : IsClosed A := (isCompact_Icc.image_of_continuousOn (hη.1.add continuousOn_const)).isClosed
  have hCc : IsClosed C := (isCompact_Icc.image_of_continuousOn (hη.1.add continuousOn_const)).isClosed
  have hP : IsClosed P := hAc.union (hBc _ isClosed_Icc)
  have hQ : IsClosed Q := hCc.union (hBc _ isClosed_Icc)
  have hAreal {r : ℝ} (hr : B r ∈ A) : r = u := by
    obtain ⟨q,hq,he⟩ := hr
    by_cases hq0 : q = 0
    · rw [hq0,hroot j] at he
      exact Complex.ofReal_injective he.symm
    · exact (Set.disjoint_left.1 (hγB j) ⟨q,⟨lt_of_le_of_ne hq.1 (Ne.symm hq0),hq.2⟩,he⟩ ⟨r,rfl⟩).elim
  have hCreal {r : ℝ} (hr : B r ∈ C) : r = v := by
    obtain ⟨q,hq,he⟩ := hr
    by_cases hq0 : q = 0
    · rw [hq0,hroot (j+1)] at he
      exact Complex.ofReal_injective he.symm
    · exact (Set.disjoint_left.1 (hγB (j+1)) ⟨q,⟨lt_of_le_of_ne hq.1 (Ne.symm hq0),hq.2⟩,he⟩ ⟨r,rfl⟩).elim
  have hmeet : P ∩ Q ⊆ {F f₁} := by
    rintro w ⟨hw,hq⟩
    rcases hw with hw | ⟨v',hv',rfl⟩ <;> rcases hq with hq | ⟨w',hw',he⟩
    · exact (Set.disjoint_left.1 (hpair (show j ≠ j+1 by omega)) hw hq).elim
    · rw [← he] at hw
      have h := hAreal hw
      linarith [hw'.1,hf₀.1]
    · have h := hCreal hq
      linarith [hv'.2,hf₀.2]
    · have he' := Complex.ofReal_injective he
      rw [he'] at hw'
      have h : v' = f₀ := le_antisymm hv'.2 hw'.1
      change F f₁ = B f₀ at hread
      rw [mem_singleton_iff,hread,h]
  have hPQ : MapsTo F (Icc x z) (P ∪ Q) := by
    intro r hr
    rcases hcover hr with (hA | ⟨q,hq,he⟩) | hC
    · exact Or.inl (Or.inl hA)
    · rcases le_or_gt q f₀ with h | h
      · exact Or.inl (Or.inr ⟨q,⟨hq.1,h⟩,he⟩)
      · exact Or.inr (Or.inr ⟨q,⟨h.le,hq.2⟩,he⟩)
    · exact Or.inr (Or.inl hC)
  have hx : F x ∈ P := Or.inl ⟨1,by norm_num,hstart.symm⟩
  have hz : F z ∈ Q := Or.inl ⟨1,by norm_num,hend.symm⟩
  have hbefore := frontier_before_separator hf₁.1 hf₁.2.le hFc.continuousOn hInj' hP hQ hPQ hmeet hx
  have hafter := frontier_after_separator hf₁.1.le hf₁.2 hFc.continuousOn hInj' hP hQ hPQ hmeet hz
  refine ⟨?_,?_⟩
  · intro r hr
    obtain ⟨h,hnot⟩ := hbefore hr
    rcases h with ⟨q,hq,he⟩ | ⟨p,hp,he⟩
    · rcases eq_or_lt_of_le hq.1 with hq0 | hq0
      · rw [←hq0,hroot j] at he
        exact Or.inr ⟨u,⟨le_rfl,hf₀.1⟩,he⟩
      · exact Or.inl ⟨⟨q,hq,he⟩,by change 0 < (F r).im; rw [←he]; simpa [deckArc] using hηH q ⟨hq0,hq.2⟩⟩
    · exact Or.inr ⟨p,⟨hp.1,lt_of_le_of_ne hp.2 (fun h => hnot (Or.inr ⟨p,⟨h.ge,h.trans_le hf₀.2.le⟩,he⟩))⟩,he⟩
  · intro r hr
    obtain ⟨h,hnot⟩ := hafter hr
    rcases h with h | ⟨p,hp,he⟩
    · exact Or.inl h
    · exact Or.inr ⟨p,⟨lt_of_le_of_ne hp.1 (fun h => hnot (Or.inr ⟨p,⟨hf₀.1.le.trans hp.1,h.ge⟩,he⟩)),hp.2⟩,he⟩


/-- The interval injectivity projection in a contact-free window. -/
theorem radialCoverInv_no_contact_frontier_injective {W : Angle} {T : ℝ≥0}
    (hW : Continuous W) (hg : ∀ t ≤ T, diskGenerated W t) (hT : 0 < T)
    (hc : ContinuousOn (radialTip W) (Icc 0 T))
    (hL : ContinuousOn (radialCoverTip W) (Icc 0 T))
    (hi : InjOn (radialTip W) (Icc 0 T))
    (hcap : ∀ t ≤ T, |(radialCoverTip W t).re-W 0| < π/4)
    (hTail : ∀ t ∈ Ioc 0 T, 0 < (radialCoverTip W t).im)
    {ε : ℝ} (hε : ε ≤ 1/4) (hnear : ∀ z ∈ D, ‖radialInv W T z-z‖ ≤ ε)
    (j : ℤ) :
    InjOn (fun r : ℝ => radialCoverInv W T r) (Icc (W T+2*π*j) (W T+2*π*(j+1))) := by
  have h := radialCoverInv_no_contact_frontier_route hW hg hT hc hL hi hcap hTail hε hnear j
  simpa only [Int.cast_add,Int.cast_one] using h.1

end IGBlueprint.Lib.N23_1
