import IGBlueprint.Lib.N23_1FrontierRoute
import IGBlueprint.Lib.N23_1FrontierInjective
import IGBlueprint.Lib.N23_1LastContact

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)

/-- A deck translation leaves the actual exponential projection fixed. -/
theorem cover_exp_add_deck (z : ℂ) (j : ℤ) :
    Complex.exp (Complex.I*(z+(2*π*(j : ℝ) : ℝ))) = Complex.exp (Complex.I*z) := by
  rw [show Complex.I*(z+(2*π*(j : ℝ) : ℝ)) = Complex.I*z+(j : ℂ)*(2*π*Complex.I) by push_cast; ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

/-- The spine segment between adjacent terminal roots traverses the
untouched real interval and then the next pre-contact strand. -/
theorem rightSpine_segment_eq {γ : ℝ → ℂ} {u a : ℝ} (hγ : IsArcFrom γ (u : ℂ) (a : ℂ))
    (ha : a < u+2*π) (j : ℤ) :
    rightSpine γ u a '' Icc ((j : ℝ)+1/2) (((j+1 : ℤ) : ℝ)+1/2) =
      Complex.ofReal '' Icc (a+2*π*j) (u+2*π*(j+1)) ∪ arc (deckArc γ (j+1)) := by
  let σ := InteractingSLE.Sec5.Prop51Tgt.realArc a (u+2*π)
  let f := InteractingSLE.Sec6.arcJoin γ σ
  have hσ := InteractingSLE.Sec5.Prop51Tgt.isArcFrom_realArc ha.ne
  change IsArcFrom σ (a : ℂ) (u+2*π : ℝ) at hσ
  have hmatch : γ 1 = σ 0 := hγ.2.2.2.trans hσ.2.2.1.symm
  have hf : f 1 = f 0+(2*π : ℝ) := by
    unfold f
    rw [InteractingSLE.Sec6.arcJoin_one,InteractingSLE.Sec6.arcJoin_zero,
      hσ.2.2.2,hγ.2.2.1,Complex.ofReal_add]
  have hread (k : ℤ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      rightSpine γ u a ((k : ℝ)+r) = f r+(2*π*(k : ℝ) : ℝ) := periodExtend_on hf k hr
  have hleft {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1/2)) : f r = γ (2*r) :=
    InteractingSLE.Sec6.arcJoin_eqOn_left hr
  have hright {r : ℝ} (hr : r ∈ Icc (1/2 : ℝ) 1) : f r = σ (2*r-1) :=
    InteractingSLE.Sec6.arcJoin_eqOn_right hmatch hr
  have hσimg : arc σ = Complex.ofReal '' Icc a (u+2*π) := arc_realArc_of_lt ha
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases hx' : x ≤ (j : ℝ)+1
    · let r := x-j
      have hr : r ∈ Icc (1/2 : ℝ) 1 := ⟨by dsimp [r]; linarith [hx.1],by dsimp [r]; linarith⟩
      have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1],hr.2⟩
      have hex : x = (j : ℝ)+r := by dsimp [r]; ring
      rw [hex,hread j r hr',hright hr]
      have hm : σ (2*r-1) ∈ arc σ := ⟨_,⟨by linarith [hr.1],by linarith [hr.2]⟩,rfl⟩
      rw [hσimg] at hm
      obtain ⟨b,hb,hbe⟩ := hm
      apply Or.inl
      refine ⟨b+2*π*j,⟨by linarith [hb.1],?_⟩,?_⟩
      · push_cast; linarith [hb.2]
      · rw [Complex.ofReal_add,hbe]
    · let r := x-((j+1 : ℤ) : ℝ)
      have hr : r ∈ Icc (0 : ℝ) (1/2) := by
        dsimp [r]
        push_cast at hx' ⊢
        exact ⟨by linarith [not_le.1 hx'],by push_cast at hx; linarith [hx.2]⟩
      have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1,by linarith [hr.2]⟩
      have hex : x = ((j+1 : ℤ) : ℝ)+r := by dsimp [r]; ring
      rw [hex,hread (j+1) r hr',hleft hr]
      exact Or.inr ⟨2*r,⟨by linarith [hr.1],by linarith [hr.2]⟩,rfl⟩
  · rintro (⟨b,hb,rfl⟩ | ⟨t,ht,rfl⟩)
    · let v := b-2*π*j
      have hv : v ∈ Icc a (u+2*π) := ⟨by dsimp [v]; linarith [hb.1],by dsimp [v]; push_cast at hb; linarith [hb.2]⟩
      have hm : (v : ℂ) ∈ arc σ := by rw [hσimg]; exact ⟨v,hv,rfl⟩
      obtain ⟨t,ht,hte⟩ := hm
      let r := (t+1)/2
      have hr : r ∈ Icc (1/2 : ℝ) 1 := ⟨by dsimp [r]; linarith [ht.1],by dsimp [r]; linarith [ht.2]⟩
      refine ⟨(j : ℝ)+r,⟨by linarith [hr.1],by push_cast; linarith [hr.2]⟩,?_⟩
      rw [hread j r ⟨by linarith [hr.1],hr.2⟩,hright hr,
        show 2*r-1=t by dsimp [r]; ring,hte]
      dsimp [v]
      push_cast
      ring
    · let r := t/2
      have hr : r ∈ Icc (0 : ℝ) (1/2) := ⟨by dsimp [r]; linarith [ht.1],by dsimp [r]; linarith [ht.2]⟩
      refine ⟨((j+1 : ℤ) : ℝ)+r,⟨by push_cast; linarith [hr.1],by linarith [hr.2]⟩,?_⟩
      rw [hread (j+1) r ⟨hr.1,by linarith [hr.2]⟩,hleft hr,
        show 2*r=t by dsimp [r]; ring]
      rfl

/-- For the actual rightward-contact small radial window, the local
inverse cover chart is injective on every interval between
consecutive lifted driving points at its end. -/
theorem radialCoverInv_right_frontier_route {W : Angle} {T τ : ℝ≥0} (hW : Continuous W)
    (hg : ∀ t ≤ T, diskGenerated W t) (hτ : 0 < τ) (hτT : τ < T)
    (hc : ContinuousOn (radialTip W) (Icc 0 T)) (hL : ContinuousOn (radialCoverTip W) (Icc 0 T))
    (hi : InjOn (radialTip W) (Icc 0 T))
    (hτreal : (radialCoverTip W τ).im = 0)
    (hτright : W 0 < (radialCoverTip W τ).re)
    (hcap : ∀ t ≤ T, |(radialCoverTip W t).re-W 0| < π/4)
    (hreal : ∀ t ≤ τ, (radialCoverTip W t).im = 0 → (radialCoverTip W t).re ∈ Icc (W 0) (radialCoverTip W τ).re)
    (hTail : ∀ t ∈ Ioc τ T, 0 < (radialCoverTip W t).im)
    (hphys : ∀ t ≤ τ, dist (radialTip W t) (cis (W 0)) < 1/2)
    {ε : ℝ} (hε : ε ≤ 1/4) (hnear : ∀ z ∈ D, ‖radialInv W T z-z‖ ≤ ε) (j : ℤ) :
    let L := radialCoverTip W
    let γ := InteractingSLE.Sec7.segArc L 0 τ
    let η := InteractingSLE.Sec7.segArc L τ T
    let B := rightSpine γ (W 0) (L τ).re
    let F := fun r : ℝ => radialCoverInv W T r
    let x := W T+2*π*(j : ℝ)
    let z := W T+2*π*((j+1 : ℤ) : ℝ)
    let A := deckArc η j '' Icc 0 1
    let C := deckArc η (j+1) '' Icc 0 1
    let S := B '' Icc ((j : ℝ)+1/2) (((j+1 : ℤ) : ℝ)+1/2)
    InjOn F (Icc x z) ∧ MapsTo F (Icc x z) (S ∪ A ∪ C) ∧
      ∀ v ∈ Ioo x z, F v = deckArc η j 0 →
        MapsTo F (Ico x v) (A \ (S ∪ C)) ∧ MapsTo F (Ioc v z) ((S ∪ C) \ A) := by
  let u := W 0
  let a := (radialCoverTip W τ).re
  let L := radialCoverTip W
  have hLinj : InjOn L (Icc 0 T) := by
    intro r hr s hs he
    apply hi hr hs
    change radialCoverTip W r = radialCoverTip W s at he
    rw [←radialCoverTip_exp hW (hg r hr.2),←radialCoverTip_exp hW (hg s hs.2),he]
  let γ := InteractingSLE.Sec7.segArc L 0 τ
  let η := InteractingSLE.Sec7.segArc L τ T
  have hsub₁ : Icc 0 τ ⊆ Icc (0 : ℝ≥0) T := Icc_subset_Icc_right hτT.le
  have hsub₂ : Icc τ T ⊆ Icc (0 : ℝ≥0) T := Icc_subset_Icc_left zero_le
  have hγ := InteractingSLE.Sec7.isArcFrom_segArc hτ (hL.mono hsub₁) (hLinj.mono hsub₁)
  have hη := InteractingSLE.Sec7.isArcFrom_segArc hτT (hL.mono hsub₂) (hLinj.mono hsub₂)
  have hzero : L 0 = (u : ℂ) := radialCoverTip_zero hW (hg 0 zero_le)
  have hτa : L τ = (a : ℂ) := Complex.ext (by simp [a,L]) (by simpa [L] using hτreal)
  change IsArcFrom γ (L 0) (L τ) at hγ
  change IsArcFrom η (L τ) (L T) at hη
  rw [hzero,hτa] at hγ
  rw [hτa] at hη
  have hγimg : arc γ = L '' Icc 0 τ := InteractingSLE.Sec7.arc_segArc hτ.le
  have hηimg : arc η = L '' Icc τ T := InteractingSLE.Sec7.arc_segArc hτT.le
  have hγread (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : γ v = L (InteractingSLE.Sec7.segParam 0 τ v) := rfl
  have hηread (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : η v = L (InteractingSLE.Sec7.segParam τ T v) := rfl
  have hγηcap (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      |(γ v).re-u| < π/4 ∧ |(η v).re-u| < π/4 := by
    rw [hγread v hv,hηread v hv]
    exact ⟨hcap _ ((InteractingSLE.Sec7.segParam_mem_Icc hτ.le hv).2.trans hτT.le),
      hcap _ (InteractingSLE.Sec7.segParam_mem_Icc hτT.le hv).2⟩
  have hγreal (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (hre : (γ v).im = 0) : (γ v).re ∈ Icc u a := by
    rw [hγread v hv] at hre ⊢
    exact hreal _ (InteractingSLE.Sec7.segParam_mem_Icc hτ.le hv).2 hre
  have hηinter (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) 1) : InteractingSLE.Sec7.segParam τ T v ∈ Ioc τ T := by
    have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le,hv.2⟩
    have hs := InteractingSLE.Sec7.segParam_mem_Icc hτT.le hv'
    refine ⟨lt_of_le_of_ne hs.1 ?_,hs.2⟩
    intro he
    have hj := InteractingSLE.Sec7.injOn_segParam hτT (left_mem_Icc.2 (by norm_num)) hv'
      (by rwa [InteractingSLE.Sec7.segParam_zero])
    exact hv.1.ne' hj.symm
  have hηH (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) 1) : 0 < (η v).im := by
    rw [hηread v ⟨hv.1.le,hv.2⟩]
    exact hTail _ (hηinter v hv)
  have hdisj : Disjoint (arc γ) (η '' Ioc 0 1) := by
    refine Set.disjoint_left.2 ?_
    rintro z hz ⟨v,hv,rfl⟩
    rw [hγimg] at hz
    obtain ⟨r,hr,he⟩ := hz
    have hs := hηinter v hv
    have he' : L r = L (InteractingSLE.Sec7.segParam τ T v) := he
    exact (not_le_of_gt hs.1) ((hLinj (hsub₁ hr) ⟨zero_le,hs.2⟩ he') ▸ hr.2)
  obtain ⟨hBc,hBi,hBL,hBR,hroot,hγB,hpair,hBimg⟩ := rightSpine_geometry hτright hγ hη
    (fun v hv => (hγηcap v hv).1) (fun v hv => (hγηcap v hv).2) hγreal hηH hdisj
  let B := rightSpine γ u a
  let E₀ := radialTip W '' Icc 0 T ∪ cis '' Icc a (u+2*π)
  have hcis : Continuous cis := by unfold cis; exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hE₀c : IsClosed E₀ := ((isCompact_Icc.image_of_continuousOn hc).union
    (isCompact_Icc.image_of_continuousOn hcis.continuousOn)).isClosed
  have hE₀d : E₀ ⊆ closure D := by
    rintro _ (⟨r,hr,rfl⟩ | ⟨v,hv,rfl⟩)
    · exact RadSew.tip_mem_closure hW (hg r hr.2)
    · exact RadSew.mem_closure_D_cis _
  have hθ : a < u+π := by
    have hh := (abs_lt.1 (hcap τ hτT.le)).2
    dsimp [a,u]
    linarith [Real.pi_pos]
  have horder (r : ℝ≥0) (hr : r ≤ τ) (hcircle : radialTip W r ∈ circle) : radialTip W r ∈ cis '' Icc u a := by
    have hg' := hg r (hr.trans hτT.le)
    have hrreal := cover_real_of_radial_circle hW hg' hcircle
    refine ⟨(L r).re,hreal r hr hrreal,?_⟩
    exact (radialTip_eq_cis_of_cover_real hW hg' hrreal).symm
  obtain ⟨-,hfront⟩ := radial_right_contact_frontier hW hτ (fun r hr => hg r (hr.trans hτT.le))
    (hc.mono hsub₁) (hi.mono hsub₁) (radialTip_at_zero (hg 0 zero_le))
    (radialTip_eq_cis_of_cover_real hW (hg τ hτT.le) hτreal) hτright hθ horder hphys
  obtain ⟨hfr,hED⟩ := radialFrontier_subset_last_contact hW (hg τ hτT.le) (hg T le_rfl) hτT.le hc
  have hE₀fr : frontier (radialDomain W T) ⊆ E₀ := fun z hz => by
    rcases hfr hz with hz | hz
    · rw [hfront] at hz
      rcases hz with ⟨r,hr,rfl⟩ | hz
      · exact Or.inl ⟨r,hsub₁ hr,rfl⟩
      · exact Or.inr hz
    · exact Or.inl hz
  have hE₀U : E₀ ⊆ (radialDomain W T)ᶜ := fun z hz => by
    rcases hz with hz | hz
    · exact hED (Or.inr hz)
    · apply hED
      exact Or.inl (by rw [hfront]; exact Or.inr hz)
  have hE : SpineSet B (deckArc η) = {z | Complex.exp (Complex.I*z) ∈ E₀} := by
    ext z
    constructor
    · rintro (hz | hz)
      · rw [hBimg] at hz
        obtain ⟨k,hk⟩ := mem_iUnion.1 hz
        rcases hk with ⟨v,hv,rfl⟩ | ⟨b,hb,rfl⟩
        · change Complex.exp (Complex.I*(γ v+(2*π*(k : ℝ) : ℝ))) ∈ E₀
          rw [cover_exp_add_deck]
          have hmem : γ v ∈ arc γ := ⟨v,hv,rfl⟩
          rw [hγimg] at hmem
          obtain ⟨r,hr,he⟩ := hmem
          rw [←he,radialCoverTip_exp hW (hg r (hr.2.trans hτT.le))]
          exact Or.inl ⟨r,hsub₁ hr,rfl⟩
        · let v := b-2*π*k
          have hv : v ∈ Icc a (u+2*π) := ⟨by dsimp [v]; linarith [hb.1],by dsimp [v]; linarith [hb.2]⟩
          have he : (b : ℂ) = (v : ℂ)+(2*π*(k : ℝ) : ℝ) := by dsimp [v]; push_cast; ring
          change Complex.exp (Complex.I*(b : ℂ)) ∈ E₀
          rw [he,cover_exp_add_deck,show Complex.exp (Complex.I*(v : ℂ)) = cis v by unfold cis; rw [mul_comm]]
          exact Or.inr ⟨v,hv,rfl⟩
      · obtain ⟨k,v,hv,rfl⟩ := mem_iUnion.1 hz
        change Complex.exp (Complex.I*(η v+(2*π*(k : ℝ) : ℝ))) ∈ E₀
        rw [cover_exp_add_deck]
        have hmem : η v ∈ arc η := ⟨v,hv,rfl⟩
        rw [hηimg] at hmem
        obtain ⟨r,hr,he⟩ := hmem
        rw [←he,radialCoverTip_exp hW (hg r hr.2)]
        exact Or.inl ⟨r,hsub₂ hr,rfl⟩
    · intro hz
      change Complex.exp (Complex.I*z) ∈ E₀ at hz
      rcases hz with ⟨r,hr,he⟩ | ⟨v,hv,he⟩
      · obtain ⟨k,hk⟩ := deck_eq_of_cover_exp_eq (he.symm.trans (radialCoverTip_exp hW (hg r hr.2)).symm)
        rw [hk]
        rcases le_or_gt r τ with h | h
        · apply Or.inl
          rw [hBimg]
          have hmem : L r ∈ arc γ := by rw [hγimg]; exact ⟨r,⟨hr.1,h⟩,rfl⟩
          obtain ⟨v,hv,he⟩ := hmem
          exact mem_iUnion.2 ⟨k,Or.inl ⟨v,hv,by change γ v+_ = L r+_; rw [he]; push_cast; rfl⟩⟩
        · apply Or.inr
          have hmem : L r ∈ arc η := by rw [hηimg]; exact ⟨r,⟨h.le,hr.2⟩,rfl⟩
          obtain ⟨v,hv,he⟩ := hmem
          exact mem_iUnion.2 ⟨k,⟨v,hv,by change η v+_ = L r+_; rw [he]; push_cast; rfl⟩⟩
      · have hproj : Complex.exp (Complex.I*(v : ℂ)) = cis v := by unfold cis; rw [mul_comm]
        obtain ⟨k,hk⟩ := deck_eq_of_cover_exp_eq (he.symm.trans hproj.symm)
        rw [hk]
        apply Or.inl
        rw [hBimg]
        refine mem_iUnion.2 ⟨k,Or.inr ⟨v+2*π*k,⟨by linarith [hv.1],by linarith [hv.2]⟩,?_⟩⟩
        push_cast
        rfl
  have htip (k : ℤ) : radialCoverInv W T (W T+2*π*(k : ℝ) : ℝ) = deckArc η k 1 := by
    push_cast
    rw [(radialCoverInv_spec hW (hg T le_rfl)).2.2.2.2.2.2]
    change L T+_ = η 1+_
    rw [hη.2.2.2]
    push_cast
    rfl
  have hInj := radialCoverInv_injOn_between_tips hW (hg T le_rfl) hε hnear hBc hBi hBL hBR
    (fun k => (hη.1.add continuousOn_const))
    (fun k r hr s hs he => hη.2.1 hr hs (add_right_cancel he)) hroot
    (by intro k l he; exact_mod_cast (show (k : ℝ) = l by linarith)) hγB hpair hE₀c hE₀d hE₀fr hE₀U hE htip j

  let F := fun r : ℝ => radialCoverInv W T r
  let x := W T+2*π*(j : ℝ)
  let z := W T+2*π*((j+1 : ℤ) : ℝ)
  let A := deckArc η j '' Icc 0 1
  let C := deckArc η (j+1) '' Icc 0 1
  let S := B '' Icc ((j : ℝ)+1/2) (((j+1 : ℤ) : ℝ)+1/2)
  have hroot' (k : ℤ) : deckArc η k 0 = B ((k : ℝ)+1/2) := hroot k
  let f := InteractingSLE.Sec6.arcJoin γ (InteractingSLE.Sec5.Prop51Tgt.realArc a (u+2*π))
  have hγσ : IsArcFrom f (u : ℂ) (u+2*π : ℝ) := by
    have hσ := InteractingSLE.Sec5.Prop51Tgt.isArcFrom_realArc (show a ≠ u+2*π by linarith [hθ,Real.pi_pos])
    apply InteractingSLE.Sec7.isArcFrom_arcJoin hγ hσ
    intro q hq
    rw [arc_realArc_of_lt (show a < u+2*π by linarith [hθ,Real.pi_pos])] at hq
    obtain ⟨b,hb,hbz⟩ := hq.2
    obtain ⟨t,ht,rfl⟩ := hq.1
    have hre := hγreal t ht (by rw [← hbz,Complex.ofReal_im])
    have he : (γ t).re = b := by rw [←hbz,Complex.ofReal_re]
    have hba : b = a := by linarith [hb.1,hre.2]
    rw [hba] at hbz
    exact hbz.symm
  have hper : f 1 = f 0+(2*π : ℝ) := by rw [hγσ.2.2.1,hγσ.2.2.2,Complex.ofReal_add]
  have hBclosed : IsClosedMap B := isClosedMap_periodExtend hγσ.1 hper
  have hBc' := hBclosed _ isClosed_univ
  rw [image_univ] at hBc'
  have hF (r : ℝ) : F r ∈ SpineSet B (deckArc η) := by
    have he := (radialCoverInv_spec hW (hg T le_rfl)).2.2.2.2.2.1 (r : ℂ) (by simp)
    rw [show Complex.exp (Complex.I*(r : ℂ)) = cis r by unfold cis; rw [mul_comm]] at he
    rw [hE]
    change Complex.exp (Complex.I*F r) ∈ E₀
    rw [he]
    exact hE₀fr (radialInv_circle_mem_frontier hW (hg T le_rfl) (mem_sphere_zero_iff_norm.2 (norm_cis _)))
  have hFc : Continuous F := by
    apply (radialCoverInv_spec hW (hg T le_rfl)).1.comp_continuous Complex.continuous_ofReal
    intro r
    simp
  have hFcover : MapsTo F (Icc x z) (SpineSet B (deckArc η)) := fun r _ => hF r
  have hstart : F x = deckArc η j 1 := htip j
  have hend : F z = deckArc η (j+1) 1 := htip (j+1)
  have hInj' : InjOn F (Icc x z) := by
    dsimp [F,x,z]
    push_cast
    exact hInj
  have hηcap (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : |(η v).re-u| ≤ π/4 := (hγηcap v hv).2.le
  have hroute := frontier_two_slits_only hFc.continuousOn hInj' hBc' hη.1 hroot' hγB hpair hηcap
    (show j ≠ j+1 by omega) hFcover hstart hend
  have hroute' : MapsTo F (Icc x z) (S ∪ A ∪ C) := by
    apply frontier_between_roots hFc.continuousOn hInj' hBclosed hBi hη.1 hroot' hγB
      (show (j : ℝ)+1/2 ≤ ((j+1 : ℤ) : ℝ)+1/2 by push_cast; linarith) hroute hstart hend
  refine ⟨hInj',hroute',?_⟩
  intro v hv hvroot
  obtain ⟨hleft,hright⟩ := frontier_slit_force_separator hv.1 hv.2 hFc.continuousOn hInj' hBc' hη.1 hroot' hγB hpair hηcap j hFcover hstart hvroot hend
  refine ⟨?_,?_⟩
  · intro r hr
    refine ⟨(hleft hr).1,?_⟩
    rintro (hS | hC)
    · exact (hleft hr).2 (Or.inl (image_subset_range _ _ hS))
    · exact (hleft hr).2 (Or.inr (mem_iUnion.2 ⟨⟨j+1,by omega⟩,hC⟩))
  intro r hr
  have hR := hright hr
  have hroute_r := hroute' ⟨hv.1.le.trans hr.1.le,hr.2⟩
  refine ⟨?_,hR.2⟩
  rcases hroute_r with (hS | hA) | hC
  · exact Or.inl hS
  · exact (hR.2 hA).elim
  · exact Or.inr hC

/-- The interval injectivity projection of the rightward frontier route. -/
theorem radialCoverInv_right_frontier_injective {W : Angle} {T τ : ℝ≥0} (hW : Continuous W)
    (hg : ∀ t ≤ T, diskGenerated W t) (hτ : 0 < τ) (hτT : τ < T)
    (hc : ContinuousOn (radialTip W) (Icc 0 T)) (hL : ContinuousOn (radialCoverTip W) (Icc 0 T))
    (hi : InjOn (radialTip W) (Icc 0 T))
    (hτreal : (radialCoverTip W τ).im = 0)
    (hτright : W 0 < (radialCoverTip W τ).re)
    (hcap : ∀ t ≤ T, |(radialCoverTip W t).re-W 0| < π/4)
    (hreal : ∀ t ≤ τ, (radialCoverTip W t).im = 0 → (radialCoverTip W t).re ∈ Icc (W 0) (radialCoverTip W τ).re)
    (hTail : ∀ t ∈ Ioc τ T, 0 < (radialCoverTip W t).im)
    (hphys : ∀ t ≤ τ, dist (radialTip W t) (cis (W 0)) < 1/2)
    {ε : ℝ} (hε : ε ≤ 1/4) (hnear : ∀ z ∈ D, ‖radialInv W T z-z‖ ≤ ε) (j : ℤ) :
    InjOn (fun r : ℝ => radialCoverInv W T r) (Icc (W T+2*π*j) (W T+2*π*(j+1))) := by
  have h := radialCoverInv_right_frontier_route hW hg hτ hτT hc hL hi hτreal hτright hcap hreal hTail hphys hε hnear j
  simpa only [Int.cast_add,Int.cast_one] using h.1

end IGBlueprint.Lib.N23_1
