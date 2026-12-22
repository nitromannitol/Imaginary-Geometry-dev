import IGBlueprint.Arrivals

/-! Node 27.1 (board draft, igc-c2), interface e4 (b), deterministic tail: **the terminal index
read in a tube chart** (fixed IG.tex, F06: "At a finite real receiver to the right the directed
secant from the last arc to the hit has principal lower argument in the tube … To the left it
has that argument plus `2π`. If the lift of `arg F'` at the receiver is `2πl`, the physical
terminal index is therefore `l` or `l+1`, respectively").

Let the late positions of a passage `b` be read in a tube chart as `b.pos u = F (c u)`, with
`c u` in the upper half plane landing at a real `x'`, and let `Δ u` be a lift of the argument of
the divided difference `(x - b.pos u)/(x' - c u)` that tends to `2πl` at the receiver. If the
carried secants of `b` tend to the chordal secant plus `Δ u` plus `ε` full turns, then
`b.terminalIndex x (l + ε)` (`terminalIndex_of_tube`). Both secants to a real point from the
upper half plane have arguments in `(-π, 0)`, so the integer offset is eventually `-l`.

`wall_index`: with the wall choice `l = e.select (-1) 1` (F06: matching `s(λ-P)` to
`sλ - χ·2πl` gives `l = s`) and `ε = e.select 1 0` (reflection on the left), the index is
`e.select 0 1`, the one in `wallSet`.

The hypotheses on the carried secants are F06's calibration of the exterior log map, the
Loewner part. They are not proved here. -/

set_option autoImplicit false

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

namespace TubeIndex

/-- A secant from the upper half plane to a real point has argument in `(-π, 0)`. -/
theorem arg_mem_of_mem_H {z : ℂ} (hz : z ∈ IGBlueprint.H) (x : ℝ) :
    -π < ((x : ℂ) - z).arg ∧ ((x : ℂ) - z).arg < 0 := by
  refine ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 ?_⟩
  have h : 0 < z.im := hz
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub]
  linarith

/-- An integer `n` with `n·2π + l·2π ∈ (-2π, 2π)` is `-l`. -/
theorem int_eq_of_bound {n l : ℤ} (h1 : -(2 * π) < n * (2 * π) + l * (2 * π))
    (h2 : n * (2 * π) + l * (2 * π) < 2 * π) : n = -l := by
  have hπ : 0 < 2 * π := by positivity
  have a1 : (-1 : ℝ) < n + l := by
    by_contra h
    have h' : ((n : ℝ) + l) * (2 * π) ≤ -1 * (2 * π) :=
      mul_le_mul_of_nonneg_right (not_lt.1 h) hπ.le
    linarith
  have a2 : (n : ℝ) + l < 1 := by
    by_contra h
    have h' : 1 * (2 * π) ≤ ((n : ℝ) + l) * (2 * π) :=
      mul_le_mul_of_nonneg_right (not_lt.1 h) hπ.le
    linarith
  have b1 : (-1 : ℤ) < n + l := by exact_mod_cast a1
  have b2 : n + l < 1 := by exact_mod_cast a2
  omega

/-- **The terminal index in a tube chart** (F06, last step). -/
theorem terminalIndex_of_tube {b : Passage} {x x' : ℝ} {c : ℝ → ℂ} {Δ : ℝ → ℝ} {l ε : ℤ}
    (hpos : Tendsto b.pos (late b.I) (𝓝 (x : ℂ)))
    (hH : ∀ᶠ u in late b.I, b.pos u ∈ IGBlueprint.H ∧ c u ∈ IGBlueprint.H)
    (hΔ : Tendsto Δ (late b.I) (𝓝 (l * fullTurn)))
    (hlift : ∀ᶠ u in late b.I, ∃ n : ℤ,
      ((x : ℂ) - b.pos u).arg = ((x' : ℂ) - c u).arg + Δ u + n * fullTurn)
    (harg : ∀ᶠ u in late b.I, Tendsto (b.arg u) (late b.I)
      (𝓝 (((x' : ℂ) - c u).arg + Δ u + ε * fullTurn))) :
    b.terminalIndex x (l + ε) := by
  have hft : fullTurn = 2 * π := rfl
  have hnear : ∀ᶠ u in late b.I, Δ u ∈ Ioo (l * fullTurn - π) (l * fullTurn + π) :=
    hΔ (Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  refine ⟨hpos, ?_⟩
  filter_upwards [hH, hnear, hlift, harg] with u hu hΔu hn hu'
  refine ⟨hu.1, ?_⟩
  obtain ⟨n, hn⟩ := hn
  obtain ⟨a1, a2⟩ := arg_mem_of_mem_H hu.1 x
  obtain ⟨c1, c2⟩ := arg_mem_of_mem_H hu.2 x'
  rw [hft] at hΔu hn hu' ⊢
  obtain ⟨d1, d2⟩ := hΔu
  have hnl : n = -l := int_eq_of_bound (by linarith) (by linarith)
  have e : ((x : ℂ) - b.pos u).arg + ((l + ε : ℤ) : ℝ) * (2 * π) =
      ((x' : ℂ) - c u).arg + Δ u + ε * (2 * π) := by
    rw [hn, hnl]
    push_cast
    ring
  rw [e]
  exact hu'

/-- **The wall indices** (F06): `l = s` and reflection on the left give `e.select 0 1`. -/
theorem wall_index (e : Side) :
    e.select (-1 : ℤ) 1 + e.select (1 : ℤ) 0 = e.select (0 : ℤ) 1 := by
  cases e <;> simp [Side.select]

/-- **The wall-trial terminal index in a tube chart.** -/
theorem wall_terminalIndex_of_tube (e : Side) {b : Passage} {x x' : ℝ} {c : ℝ → ℂ}
    {Δ : ℝ → ℝ} (hpos : Tendsto b.pos (late b.I) (𝓝 (x : ℂ)))
    (hH : ∀ᶠ u in late b.I, b.pos u ∈ IGBlueprint.H ∧ c u ∈ IGBlueprint.H)
    (hΔ : Tendsto Δ (late b.I) (𝓝 ((e.select (-1 : ℤ) 1 : ℤ) * fullTurn)))
    (hlift : ∀ᶠ u in late b.I, ∃ n : ℤ,
      ((x : ℂ) - b.pos u).arg = ((x' : ℂ) - c u).arg + Δ u + n * fullTurn)
    (harg : ∀ᶠ u in late b.I, Tendsto (b.arg u) (late b.I)
      (𝓝 (((x' : ℂ) - c u).arg + Δ u + (e.select (1 : ℤ) 0 : ℤ) * fullTurn))) :
    b.terminalIndex x (e.select (0 : ℤ) 1) := by
  rw [← wall_index e]
  exact terminalIndex_of_tube hpos hH hΔ hlift harg

end TubeIndex

end IGBlueprint.Lib.N27_1
