import IGBlueprint.Lib.N20_2Mirror

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal Real

/-! # Node 20.2: the screening read in a window chart (IG.tex 8693-8701)

After the landing at `p`, a window at the landing time carries the shifted radial chain to a
chordal chain started at its driver. Lemma `bandcontacts` (node 15.1) screens a relative
neighborhood of the start in the chordal chart; this file reads such a chordal screen back as the
radial screen `(S)` used by `lowSep_of_landing`.

* `chordDriver_start`: the chordal driver of a window starts at the chart of the radial tip.
* `screen_of_chord`: a chordal screen near the start gives a radial screen near `cis W₀`.
* `screen_of_window`: the same at a restart time `τ`, in the form of `(S)`.
* `lowSep_of_window`: `LowSep` from the landing and windowed chordal screens at the landing. -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.RadSew

section Chart

variable {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ}

/-- The chordal driver of a window starts at the chart of the radial tip. -/
theorem chordDriver_start (hw : IsWindow W T θ A C u) :
    ((chordDriver A C θ W u T 0 : ℝ) : ℂ) =
      mob (A 0) (C 0) (cis (θ 0)) (cis (W ((0 : ℝ).toNNReal))) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hw.nonneg⟩
  have h := hw.chordDriver_clock h0
  rw [hw.u_zero] at h
  rw [h, mob_eq, cay_cis (hw.sep 0 h0)]
  unfold wch zc
  push_cast
  ring

/-- **A chordal screen gives a radial screen.** If, in the chart of a window on `[0, T]`, every
point of the upper half-plane within `ε'` of the start of the chordal driver is swallowed by the
chordal time `u T`, then the closure of the radial domain at `T` misses a ball around the start
`cis W₀` of the radial driver. -/
theorem screen_of_chord (hw : IsWindow W T θ A C u) {t : ℝ≥0} (ht : (t : ℝ) = T) {ε' : ℝ}
    (hε' : 0 < ε')
    (hscr : ∀ ζ : ℂ, 0 < ζ.im → ‖ζ - chordDriver A C θ W u T 0‖ < ε' →
      ¬ ∃ U, QuantumZipper.IsForwardSol (chordDriver A C θ W u T) ζ (u T) U) :
    ∃ ε : ℝ, 0 < ε ∧
      Disjoint (closure (radialDomain W t)) (ball (cis (W ((0 : ℝ).toNNReal))) ε) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hw.nonneg⟩
  set p := cis (θ 0) with hp
  set ξ0 := cis (W ((0 : ℝ).toNNReal)) with hξ0
  have hne : p - ξ0 ≠ 0 := cis_sub_ne (hw.sep 0 h0)
  have hc : ContinuousAt (fun ξ => mob (A 0) (C 0) p ξ) ξ0 := by
    unfold mob
    exact (continuousAt_const.mul ((continuousAt_const.mul
      (continuousAt_const.add continuousAt_id)).div (continuousAt_const.sub continuousAt_id)
        hne)).add continuousAt_const
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hc ε' hε'
  refine ⟨ε, hε, Disjoint.closure_left ?_ isOpen_ball⟩
  rw [Set.disjoint_left]
  rintro z ⟨y, hy⟩ hz
  have hzD : z ∈ D := by
    have := hy.2.1 (show (0 : ℝ) ∈ Icc 0 (t : ℝ) from ⟨le_rfl, t.2⟩)
    rwa [hy.1] at this
  have hsol := (hw.diskSol_iff ht hzD).1 ⟨y, hy⟩
  refine hscr _ (im_mob_pos (hw.A_pos 0 h0) (norm_cis _)
    (by simpa [D, Metric.mem_ball, dist_zero_right] using hzD)) ?_ hsol
  rw [chordDriver_start hw]
  have := hball (show dist z ξ0 < ε from hz)
  rwa [dist_eq_norm] at this

/-- **The screen `(S)` from a window at the restart time.** -/
theorem screen_of_window {τ : ℝ≥0} (hw : IsWindow (shiftW W τ) T θ A C u) {ε' : ℝ} (hε' : 0 < ε')
    (hscr : ∀ ζ : ℂ, 0 < ζ.im → ‖ζ - chordDriver A C θ (shiftW W τ) u T 0‖ < ε' →
      ¬ ∃ U, QuantumZipper.IsForwardSol (chordDriver A C θ (shiftW W τ) u T) ζ (u T) U) :
    ∃ v : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
      Disjoint (closure (radialDomain (shiftW W τ) v)) (ball (cis (W τ)) ε) := by
  obtain ⟨ε, hε, h⟩ := screen_of_chord hw (t := T.toNNReal) (Real.coe_toNNReal _ hw.nonneg) hε'
    hscr
  refine ⟨T.toNNReal, ε, hε, ?_⟩
  have e : shiftW W τ ((0 : ℝ).toNNReal) = W τ := by
    simp only [shiftW, Real.toNNReal_zero, add_zero]
  rwa [e] at h

end Chart

/-- The windowed chordal screen at a time `τ`: a window of the shifted driver whose chordal driver
swallows a half-disc around its start by the end of the window. -/
def ChordScreen (W : Angle) (τ : ℝ≥0) : Prop :=
  ∃ (T : ℝ) (θ A C u : ℝ → ℝ) (ε' : ℝ), IsWindow (shiftW W τ) T θ A C u ∧ 0 < ε' ∧
    ∀ ζ : ℂ, 0 < ζ.im → ‖ζ - chordDriver A C θ (shiftW W τ) u T 0‖ < ε' →
      ¬ ∃ U, QuantumZipper.IsForwardSol (chordDriver A C θ (shiftW W τ) u T) ζ (u T) U

/-- **`LowSep` from the landing and the windowed chordal screen at the first landing.** -/
theorem lowSep_of_window {q ρ μ w : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hL : ∀ᵐ r ∂OneRadial q ρ μ w π, ∃ t, r.tip t = cis (w + π))
    (hC : ∀ᵐ r ∂OneRadial q ρ μ w π, ∀ τ : ℝ≥0, r.tip τ = cis (w + π) →
      (∀ t < τ, r.tip t ≠ cis (w + π)) → ChordScreen r.W τ) :
    LowSep q ρ μ w := by
  refine lowSep_of_landing hq hρ hL ?_
  filter_upwards [hC] with r hr τ h1 h2
  obtain ⟨T, θ, A, C, u, ε', hw, hε', hscr⟩ := hr τ h1 h2
  exact screen_of_window hw hε' hscr

end IGBlueprint.Lib.N20_2
