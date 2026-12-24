import IGBlueprint.Lib.N79_1RulOrdLoc
import IGBlueprint.Lib.N34_4AllContacts
import IGBlueprint.Lib.N34_4TwinGerm
import IGBlueprint.Lib.N28_4FinGerm

/-!
# Node 79.1, `MeetStep`: the rule passes from two reference rays to two lines

`Ride x x' a b f`: over the times in `(a,b)` the passage `x` runs along `x'` with the clock `f`, with the same turns.
`contact_of_rides`: if the reference passages obey the rule at a contact and run in no opposite directions, so do the two lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N79_1RulMet

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N34_4 IGBlueprint.Lib.N79_1RulOrd
open IGBlueprint.Lib.N28_4 (Tame)

variable {x y x' y' : Passage} {a b a' b' s t k : ℝ} {f g : ℝ → ℝ} {w : ℂ}

/-- `x` runs along `x'` over the times in `(a,b)`, with the clock `f` and the same turns. -/
structure Ride (x x' : Passage) (a b : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Ioo a b)
  mono : StrictMonoOn f (Ioo a b)
  pos : ∀ u ∈ Ioo a b, x'.pos (f u) = x.pos u
  arg : ∀ u v, a < u → u < v → v < b → x.arg u v = x'.arg (f u) (f v)

theorem near_Ioo (hs : s ∈ Ioo a b) : ∃ ε > 0, Icc (s - ε) (s + ε) ⊆ Ioo a b := by
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 (isOpen_Ioo (a := a) (b := b)) s hs
  refine ⟨ε / 2, by linarith, fun r hr => h1 ?_⟩
  rw [Real.ball_eq_Ioo]
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

theorem Ride.germ (h : Ride x x' a b f) (hs : s ∈ Ioo a b) : Germ x.pos x'.pos s (f s) := by
  obtain ⟨ε, hε, h1⟩ := near_Ioo hs
  exact ⟨ε, hε, f, rfl, h.cont.mono h1, h.mono.mono h1, fun r hr => h.pos r (h1 hr)⟩

/-- A ride is a twin without a change of the lift. -/
theorem Ride.twin (h : Ride x x' a b f) (hs : s ∈ Ioo a b) : ∃ τ : ℝ ≃o ℝ, τ s = f s ∧ Twin x x' s 0 τ := by
  obtain ⟨ε, hε, h1⟩ := near_Ioo hs
  obtain ⟨τ, hτ⟩ := exists_iso_extension (by linarith : s - ε ≤ s + ε) (h.cont.mono h1) (h.mono.mono h1)
  have hN : Icc (s - ε) (s + ε) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  refine ⟨τ, hτ ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · filter_upwards [hN] with r hr
    rw [hτ hr, h.pos r (h1 hr)]
  · filter_upwards [prod_mem_nhds hN hN] with q hq hlt
    rw [hτ hq.1, hτ hq.2, h.arg _ _ (h1 hq.1).1 hlt (h1 hq.2).2]
    simp

theorem line_tame (h : Line x w) : Tame x :=
  ⟨h.I, h.line.cont, h.localArc, tendsto_atTop_mono (fun t => (le_abs_self _).trans (Complex.abs_re_le_norm (x.pos t))) h.line.hi⟩

theorem tame_path (h : Tame x) : IsPath x := ⟨by rw [h.all]; exact ordConnected_univ, fun s _ => h.arcs s⟩

/-- **The rule at a contact passes to the lines which ride.** -/
theorem contact_of_rides (hx : Tame x) (hy : Tame y) (hx' : Tame x') (hy' : Tame y') (r : Ride x x' a b f) (r' : Ride y y' a' b' g)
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

end IGBlueprint.Lib.N79_1RulMet
