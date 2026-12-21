import IGBlueprint.Lib.N28_1BankState

/-! Q011 B. Sewing the old circle-access reader with the ordered
real portion of the next lifted inverse. All other route pieces
read the old or new trace. -/

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped Real

namespace IGBlueprint.Lib.N28_1BankAccessStep

open N28_1BankRestrict

/-- Actual lifted inverse route data propagate the access part of the
bank invariant. `Loc` consists of the new local strands and their
adjacent translates, whose projections are all in the new trace. -/
theorem access_step {F₀ F₁ : ℂ→ℂ} {G : ℝ→ℂ} {X : ℝ→ℝ}
    {K₀ K₁ Loc : Set ℂ} {w d f a b d' f' e q l : ℝ}
    (hdf : d≤f) (hfa : f≤a) (hab : a<b) (hbd : b≤d+2*π)
    (hd'f' : d'≤f') (hf'q : f'<q) (hqe : q≤e)
    (hOld : StrictMonoOn X (Ioo f b)) (hOldBij : BijOn X (Ioo f b) (Ioo l (2*π)))
    (hOldRead : ∀ θ∈Ioo f b,F₀ (cis θ)=cis (w+X θ))
    (hOldRest : ∀ θ∈Icc d (d+2*π),θ∉Ioo f b→F₀ (cis θ)∈K₀)
    (hKeep : K₀⊆K₁)
    (hSew : ∀ θ∈Icc d' e,F₁ (cis θ)=F₀ (Complex.exp (Complex.I*G θ)))
    (hLocal : ∀ z∈Loc,F₀ (Complex.exp (Complex.I*z))∈K₁)
    (hLast : F₀ (cis a)∈K₁)
    (hRoute : ∀ θ∈Icc d' e,G θ∈Loc ∪ Complex.ofReal '' Icc d f ∪
      Complex.ofReal '' Icc a (d+2*π))
    (hInj : InjOn G (Icc d' e))
    (hReal : MapsTo G (Icc f' q) (Complex.ofReal '' Icc a (d+2*π)))
    (hMono : StrictMonoOn (fun θ=>(G θ).re) (Icc f' q))
    (hImage : (fun θ=>(G θ).re) '' Icc f' q=Icc a (d+2*π))
    (hForce : G f'=(a:ℂ)) (hEnd : G q=((d+2*π:ℝ):ℂ)) :
    ∃ b'∈Ioc f' e,∃ X' : ℝ→ℝ,
      StrictMonoOn X' (Ioo f' b') ∧
      BijOn X' (Ioo f' b') (Ioo (if a=f then l else X a) (2*π)) ∧
      (∀ θ∈Ioo f' b',F₁ (cis θ)=cis (w+X' θ)) ∧
      ∀ θ∈Icc d' e,θ∉Ioo f' b'→F₁ (cis θ)∈K₁ := by
  let H (θ : ℝ) := (G θ).re
  obtain ⟨b',hb',hHb',hBij,hMon',hBij'⟩ := pullback_bank hfa hab hbd hf'q hOld hOldBij hMono hImage
    (by simp [H,hForce]) (by simp [H,hEnd])
  have hsub : Ioo f' b'⊆Icc f' q := fun _ hθ=>⟨hθ.1.le,hθ.2.le.trans hb'.2⟩
  have hsub' : Ioo f' b'⊆Icc d' e := fun _ hθ=>⟨hd'f'.trans hθ.1.le,hθ.2.le.trans (hb'.2.trans hqe)⟩
  have hreal (θ : ℝ) (hθ : θ∈Icc f' q) : G θ=(H θ:ℂ) := by
    obtain ⟨u,hu,he⟩ := hReal hθ
    have hre : u=(G θ).re := by simpa using congrArg Complex.re he
    rw [H,←hre,he]
  have hcis (u : ℝ) : Complex.exp (Complex.I*(u:ℂ))=cis u := by unfold cis;rw [mul_comm]
  refine ⟨b',⟨hb'.1,hb'.2.trans hqe⟩,X∘H,hMon',hBij',?_,?_⟩
  · intro θ hθ
    rw [hSew θ (hsub' hθ),hreal θ (hsub hθ),hcis]
    exact hOldRead _ ⟨hfa.trans_lt (hBij.mapsTo hθ).1,(hBij.mapsTo hθ).2⟩
  · intro θ hθ hn
    rw [hSew θ hθ]
    rcases hRoute θ hθ with (hL|⟨u,hu,he⟩)|⟨u,hu,he⟩
    · exact hLocal _ hL
    · rw [←he,hcis]
      apply hKeep
      exact hOldRest u ⟨hu.1,hu.2.trans (hfa.trans (hab.le.trans hbd))⟩
        (fun h=>h.1.not_ge hu.2)
    · rw [←he,hcis]
      rcases eq_or_lt_of_le hu.1 with h|h
      · rwa [←h]
      · by_cases hub : u<b
        · obtain ⟨v,hv,hvEq⟩ := hBij.surjOn ⟨h,hub⟩
          have hEq : G v=G θ := by rw [hreal v (hsub hv),show H v=u from hvEq,he]
          exact (hn (hInj (hsub' hv) hθ hEq ▸ hv)).elim
        · exact hKeep (hOldRest u ⟨hdf.trans (hfa.trans hu.1),hu.2⟩ (fun h=>hub h.2))

end IGBlueprint.Lib.N28_1BankAccessStep

#print axioms IGBlueprint.Lib.N28_1BankAccessStep.access_step
