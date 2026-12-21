import IGBlueprint.Lib.N23_1RightSpine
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

/-- For the actual rightward-contact small radial window, the local
inverse cover chart is injective on every interval between
consecutive lifted driving points at its end. -/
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
  exact radialCoverInv_injOn_between_tips hW (hg T le_rfl) hε hnear hBc hBi hBL hBR
    (fun k => (hη.1.add continuousOn_const))
    (fun k r hr s hs he => hη.2.1 hr hs (add_right_cancel he)) hroot
    (by intro k l he; exact_mod_cast (show (k : ℝ) = l by linarith)) hγB hpair hE₀c hE₀d hE₀fr hE₀U hE htip j

end IGBlueprint.Lib.N23_1
