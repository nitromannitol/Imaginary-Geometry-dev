import IGBlueprint.Lib.N27_1Lands

/-! Node 27.1 (board draft, igc-c2): **(e2) freshness from the decoded stages.**

`Ray.fresh U z γ s` asks for three things: the ray is live at `s`; `atPoint` is injective on the
live times after `s`; and those points avoid the front trace at `s`. `fresh_of_stages` is its
deterministic stage form. With monotone end times it suffices that, for each stage `i`, `atPoint`
is injective on `[s, endTime i]` and the points of `(s, endTime i]` avoid the front trace. Both are
conditions on the decoded prefix sequence. This is the companion of `lands_of_traces` (e3) for
`Assembly.mem_wallSet_of`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

namespace Fresh

/-- **Freshness from the stages.** -/
theorem fresh_of_stages {U : Window} {z : ℂ} {γ : Ray} {s : ℝ}
    (hmono : Monotone (Ray.endTime (around U z) γ)) (hs : Ray.live (around U z) γ s)
    (hinj : ∀ i, InjOn (Ray.atPoint U z γ) (Icc s (Ray.endTime (around U z) γ i)))
    (hav : ∀ i, ∀ t ∈ Ioc s (Ray.endTime (around U z) γ i),
      Ray.atPoint U z γ t ∉ (Ray.front U z γ s).finiteTrace) :
    Ray.fresh U z γ s := by
  refine ⟨hs, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨h₁s, n₁, hn₁⟩ := ht₁
    obtain ⟨h₂s, n₂, hn₂⟩ := ht₂
    exact hinj (max n₁ n₂) ⟨h₁s, hn₁.trans (hmono (le_max_left _ _))⟩
      ⟨h₂s, hn₂.trans (hmono (le_max_right _ _))⟩ heq
  · intro t ht hst
    obtain ⟨-, n, hn⟩ := ht
    exact hav n t ⟨hst, hn⟩

/-- **Freshness from the stages, read through the stopped rays.** Along a consistent family
(one-step agreement), `atPoint` on `(-∞, endTime i]` is the `i`-th stopped ray shifted by `z`, so
the stage conditions are conditions on `(γ i).η`. -/
theorem fresh_of_eta_stages {U : Window} {z : ℂ} {γ : Ray} {s : ℝ}
    (hmono : Monotone (Ray.endTime (around U z) γ))
    (hstep : ∀ n, ∀ r ≤ Ray.endTime (around U z) γ n, (γ (n + 1)).η r = (γ n).η r)
    (hs : Ray.live (around U z) γ s)
    (hinj : ∀ i, InjOn (γ i).η (Icc s (Ray.endTime (around U z) γ i)))
    (hav : ∀ i, ∀ t ∈ Ioc s (Ray.endTime (around U z) γ i),
      (γ i).η t + z ∉ (Ray.front U z γ s).finiteTrace) :
    Ray.fresh U z γ s := by
  refine fresh_of_stages hmono hs (fun i => ?_) (fun i t ht => ?_)
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [atPoint_agree hmono hstep ht₁.2, atPoint_agree hmono hstep ht₂.2] at heq
    exact hinj i ht₁ ht₂ (add_right_cancel heq)
  · rw [atPoint_agree hmono hstep ht.2]
    exact hav i t ht

end Fresh

end IGBlueprint.Lib.N27_1
