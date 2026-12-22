import IGBlueprint.Lib.N28_1_BankTraversal
import IGBlueprint.Lib.N23_1NoContactFrontier

/-! The actual short lifted frontier route in the three-piece form
needed for the original-bank induction, including a collision at the
initial force when there is no positive-time circle contact. -/

set_option autoImplicit false
noncomputable section
open Set Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1BankCover
open N23_1 N28_1BankTraversal InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.Sec7

/-- A parametrized local strand with a deck translation is contained in
the corresponding translated image of the original lifted tip. -/
theorem deck_seg_subset {L : ℝ≥0→ℂ} {p q t : ℝ≥0} (hpq : p≤q) (hqt : q≤t) (j : ℤ) :
    deckArc (segArc L p q) j '' Icc 0 1 ⊆ (fun r=>L r+(2*π*(j:ℝ):ℝ)) '' Icc p t := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨segParam p q u,⟨(segParam_mem_Icc hpq hu).1,(segParam_mem_Icc hpq hu).2.trans hqt⟩,rfl⟩

/-- Convert the exact local route at index zero to the left tail, real
untouched segment, and full next translated strand. -/
theorem actual_bank_cover {U : Angle} {t τ : ℝ≥0} {a f : ℝ}
    (hU : Continuous U) (hg : ∀ r≤t,diskGenerated U r)
    (ht : 0<t) (hτt : τ<t)
    (hc : ContinuousOn (radialTip U) (Icc 0 t))
    (hL : ContinuousOn (radialCoverTip U) (Icc 0 t))
    (hi : InjOn (radialTip U) (Icc 0 t))
    (hcap : ∀ r≤t,|(radialCoverTip U r).re-U 0|<π/4)
    (hτreal : (radialCoverTip U τ).im=0)
    (hτright : 0<τ→U 0<(radialCoverTip U τ).re)
    (hreal : ∀ r≤τ,(radialCoverTip U r).im=0→
      (radialCoverTip U r).re∈Icc (U 0) (radialCoverTip U τ).re)
    (hTail : ∀ r∈Ioc τ t,0<(radialCoverTip U r).im)
    (hphys : ∀ r≤τ,dist (radialTip U r) (cis (U 0))<1/2)
    (hleft : U 0≤f) (hfa : f≤a) (ha : a<U 0+2*π)
    (hlast : a=if τ=0 then f else (radialCoverTip U τ).re)
    {ε : ℝ} (hε : ε≤1/4) (hnear : ∀ z∈D,‖radialInv U t z-z‖≤ε) :
    InjOn (fun θ : ℝ=>radialCoverInv U t θ) (Icc (U t) (U t+2*π)) ∧
    MapsTo (fun θ : ℝ=>radialCoverInv U t θ) (Icc (U t) (U t+2*π))
      (leftPiece U τ t f ∪ Complex.ofReal '' Icc a (U 0+2*π) ∪ rightPiece U t) := by
  let A := leftPiece U τ t f
  let B := Complex.ofReal '' Icc a (U 0+2*π)
  let C := rightPiece U t
  let G : ℝ→ℂ := fun θ=>radialCoverInv U t θ
  have hC (p q : ℝ≥0) (hpq : p≤q) (hqt : q≤t) :
      deckArc (segArc (radialCoverTip U) p q) 1 '' Icc 0 1⊆C := by
    have h := deck_seg_subset (L:=radialCoverTip U) hpq hqt 1
    exact h.trans (by
      rintro _ ⟨r,hr,rfl⟩
      exact ⟨r,⟨bot_le,hr.2⟩,by norm_num⟩)
  have hA : deckArc (segArc (radialCoverTip U) τ t) 0 '' Icc 0 1⊆A := by
    have h := deck_seg_subset (L:=radialCoverTip U) hτt.le le_rfl 0
    exact h.trans (by rintro _ ⟨r,hr,rfl⟩;exact Or.inl ⟨r,hr,by norm_num⟩)
  by_cases hz : τ=0
  · have hTail' : ∀ r∈Ioc 0 t,0<((radialCoverTip U) r).im := by simpa [hz] using hTail
    have he : a=f := by simp [hlast,hz]
    have h := radialCoverInv_no_contact_frontier_route hU hg ht hc hL hi hcap hTail' hε hnear 0
    dsimp only at h
    have h' : InjOn G (Icc (U t) (U t+2*π)) ∧ MapsTo G (Icc (U t) (U t+2*π))
      (deckArc (segArc (radialCoverTip U) 0 t) 0 '' Icc 0 1 ∪ Complex.ofReal '' Icc (U 0) (U 0+2*π) ∪
        deckArc (segArc (radialCoverTip U) 0 t) 1 '' Icc 0 1) := by
      simpa [G] using And.intro h.1 h.2.1
    refine ⟨h'.1,?_⟩
    intro θ hθ
    rcases h'.2 hθ with (hL'|⟨v,hv,hvEq⟩)|hR
    · exact Or.inl (Or.inl (hA (by simpa [hz] using hL')))
    · by_cases hf : v≤f
      · exact Or.inl (Or.inl (Or.inr ⟨v,⟨hv.1,hf⟩,hvEq⟩))
      · exact Or.inl (Or.inr ⟨v,⟨he.symm ▸ (le_of_lt (lt_of_not_ge hf)),hv.2⟩,hvEq⟩)
    · exact Or.inr (hC 0 t zero_le le_rfl hR)
  · have hτ : 0<τ := bot_lt_iff_ne_bot.2 hz
    have he : a=((radialCoverTip U) τ).re := by simp [hlast,hz]
    have hLi : InjOn (radialCoverTip U) (Icc 0 t) := by
      intro r hr v hv heq
      apply hi hr hv
      rw [←radialCoverTip_exp hU (hg r hr.2),←radialCoverTip_exp hU (hg v hv.2),heq]
    let γ := segArc (radialCoverTip U) 0 τ
    have hγ := isArcFrom_segArc hτ (hL.mono (Icc_subset_Icc_right hτt.le))
      (hLi.mono (Icc_subset_Icc_right hτt.le))
    change IsArcFrom γ ((radialCoverTip U) 0) ((radialCoverTip U) τ) at hγ
    have hτa : (radialCoverTip U) τ=(a:ℂ) := Complex.ext (by simp [he]) (by simpa using hτreal)
    rw [radialCoverTip_zero hU (hg 0 zero_le),hτa] at hγ
    have h := radialCoverInv_right_frontier_route hU hg hτ hτt hc hL hi hτreal
      (hτright hτ) hcap hreal hTail hphys hε hnear 0
    dsimp only at h
    have h' : InjOn G (Icc (U t) (U t+2*π)) ∧ MapsTo G (Icc (U t) (U t+2*π))
      ((rightSpine γ (U 0) a '' Icc (1/2:ℝ) (1+1/2)) ∪
        deckArc (segArc (radialCoverTip U) τ t) 0 '' Icc 0 1 ∪ deckArc (segArc (radialCoverTip U) τ t) 1 '' Icc 0 1) := by
      simpa [G,γ,he] using And.intro h.1 h.2.1
    have hSpine : rightSpine γ (U 0) a '' Icc (1/2:ℝ) (1+1/2)=
        B ∪ arc (deckArc γ 1) := by simpa [B] using rightSpine_segment_eq hγ ha 0
    refine ⟨h'.1,?_⟩
    intro θ hθ
    have hm := h'.2 hθ
    rw [hSpine] at hm
    rcases hm with ((hB|hγ')|hη')|hη'
    · exact Or.inl (Or.inr hB)
    · exact Or.inr (hC 0 τ zero_le hτt.le hγ')
    · exact Or.inl (Or.inl (hA hη'))
    · exact Or.inr (hC τ t hτt.le le_rfl hη')

end IGBlueprint.Lib.N28_1BankCover
