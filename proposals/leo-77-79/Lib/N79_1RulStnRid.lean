import IGBlueprint.Lib.N79_1RulMetDet

/-!
# Node 79.1: rides whose turns agree between near times only

`NearRide`: as `Ride` of `N79_1RulMetDet`, but the turns are compared only between times near each other. This is all that the rule at a contact reads:
`contact_of_near`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N79_1RulStn

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N34_4 IGBlueprint.Lib.N79_1RulOrd IGBlueprint.Lib.N79_1RulMet
open IGBlueprint.Lib.N28_4 (Tame)

variable {x y x' y' : Passage} {a b a' b' s t k : ℝ} {f g : ℝ → ℝ}

/-- `x` runs along `x'` over the times in `(a,b)`, with the clock `f` and with the same turns between near times. -/
structure NearRide (x x' : Passage) (a b : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Ioo a b)
  mono : StrictMonoOn f (Ioo a b)
  pos : ∀ u ∈ Ioo a b, x'.pos (f u) = x.pos u
  arg : ∀ t ∈ Ioo a b, ∀ᶠ e : ℝ × ℝ in 𝓝 (t, t), e.1 < e.2 → x.arg e.1 e.2 = x'.arg (f e.1) (f e.2)

theorem NearRide.germ (h : NearRide x x' a b f) (hs : s ∈ Ioo a b) : Germ x.pos x'.pos s (f s) := by
  obtain ⟨ε, hε, h1⟩ := near_Ioo hs
  exact ⟨ε, hε, f, rfl, h.cont.mono h1, h.mono.mono h1, fun r hr => h.pos r (h1 hr)⟩

/-- A near ride is a twin without a change of the lift. -/
theorem NearRide.twin (h : NearRide x x' a b f) (hs : s ∈ Ioo a b) : ∃ τ : ℝ ≃o ℝ, τ s = f s ∧ Twin x x' s 0 τ := by
  obtain ⟨ε, hε, h1⟩ := near_Ioo hs
  obtain ⟨τ, hτ⟩ := exists_iso_extension (by linarith : s - ε ≤ s + ε) (h.cont.mono h1) (h.mono.mono h1)
  have hN : Icc (s - ε) (s + ε) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  refine ⟨τ, hτ ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · filter_upwards [hN] with r hr
    rw [hτ hr, h.pos r (h1 hr)]
  · filter_upwards [prod_mem_nhds hN hN, h.arg s hs] with q hq hq' hlt
    rw [hτ hq.1, hτ hq.2, hq' hlt]
    simp

/-- **The rule at a contact passes to the lines which ride**, with turns between near times only. -/
theorem contact_of_near (hx : Tame x) (hy : Tame y) (hx' : Tame x') (hy' : Tame y') (r : NearRide x x' a b f) (r' : NearRide y y' a' b' g)
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a' b') (ho : y.offset - x.offset = y'.offset - x'.offset) (h : RuleClauses k x' y' (f s) (g t))
    (hr : ¬ Co x'.pos (neg y'.pos) (f s) (-(g t))) : Contact k x y s t := by
  obtain ⟨σ, hσ, S⟩ := r.twin hs
  obtain ⟨τ, hτ, T⟩ := r'.twin ht
  have h1 := meet_twin (k := k) hx hy hx' hy' S T (by rw [ho]; simp) (by rw [hσ, hτ]; exact h.1) (by rw [hσ, hτ]; exact h.2)
  refine ⟨fun e => (h1.1 e).1, h1.2, ?_⟩
  rintro ⟨u, v, hu, hv, e⟩
  have hI : ∀ {z : Passage}, Tame z → ∀ r, r ∈ z.I := fun hz r => by rw [hz.all]; trivial
  have h2 := (against_iff (tame_path hx) (tame_path hy) (hI hx s) (hI hy t)).1 ⟨u, hI hx u, v, hI hy v, hu, hv, e⟩
  exact hr (((r.germ hs).co.symm.trans h2).trans (r'.germ ht).co_neg)

end IGBlueprint.Lib.N79_1RulStn
