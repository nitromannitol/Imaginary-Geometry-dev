import IGBlueprint.Lib.N25_6FreshTail

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- Once the projected tail is fresh, every later live cut is fresh.
This uses the entire old physical front and injectivity of the
original fresh tail. -/
theorem fresh_later {U : Window} {z : ℂ} {γ : Ray} {s t : ℝ}
    (hEx : Exhausts (around U z) (exhauster (around U z)))
    (hC : Ray.consistent (exhauster (around U z)) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around U z) γ n))
    (hs : Ray.live (around U z) γ s) (ht : Ray.live (around U z) γ t) (hst : s≤t)
    (hInj : InjOn (Ray.atPoint U z γ) {u | s≤u ∧ Ray.live (around U z) γ u})
    (hFresh : ∀ u∈{u | s≤u ∧ Ray.live (around U z) γ u},s<u→
      Ray.atPoint U z γ u∉(Ray.front U z γ s).finiteTrace) :
    InjOn (Ray.atPoint U z γ) {u | t≤u ∧ Ray.live (around U z) γ u} ∧
    ∀ u∈{u | t≤u ∧ Ray.live (around U z) γ u},t<u→
      Ray.atPoint U z γ u∉(Ray.front U z γ t).finiteTrace := by
  have hsub : {u | t≤u ∧ Ray.live (around U z) γ u}⊆
      {u | s≤u ∧ Ray.live (around U z) γ u} := fun u hu=>⟨hst.trans hu.1,hu.2⟩
  refine ⟨hInj.mono hsub,?_⟩
  intro u hu htu hbad
  have hsFresh:=hFresh u (hsub hu) (hst.trans_lt htu)
  rw [front_finiteTrace hEx hC hAd hs] at hsFresh
  rw [front_finiteTrace hEx hC hAd ht] at hbad
  rcases hbad with h|⟨v,hv,he⟩
  · exact hsFresh (Or.inl h)
  · rcases le_or_gt v s with hvs|hsv
    · exact hsFresh (Or.inr ⟨v,hvs,he⟩)
    · have hvLive : Ray.live (around U z) γ v := by
        obtain ⟨n,hn⟩:=ht
        exact ⟨n,hv.trans hn⟩
      have hvu := hInj ⟨hsv.le,hvLive⟩ (hsub hu) he
      exact (not_lt_of_ge (hvu ▸ hv)) htu

/-- Every live clock has a strictly later rational live cut; therefore
a countable family of sufficiently late separated rational cuts
suffices in the deterministic terminal argument. -/
theorem exists_later_rational_live {U : Window} {γ : Ray} {s : ℝ}
    (hEx : Exhausts U (exhauster U)) (hC : Ray.consistent (exhauster U) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime U γ n))
    (hs : Ray.live U γ s) :
    ∃ q : ℚ,s<(q:ℝ) ∧ Ray.live U γ q := by
  obtain ⟨n,hn⟩:=hs
  have hlt := hn.trans_lt (adjacent_strict_record hEx hC hAd n).1
  obtain ⟨q,hq,hq'⟩:=exists_rat_btwn hlt
  exact ⟨q,hq,n+1,hq'.le⟩

end IGBlueprint.Lib.N25_6
