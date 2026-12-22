import IGBlueprint.Lib.N27_1RouteFresh
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N4_5ZT

/-! Node 27.1 (board draft, igc-c2): **the chordal premise `hsimp₂` from path simplicity.**

`RouteFresh.positive_fresh_of_corridor_reader` needs the chordal states in `allSimple` almost
surely. When each chordal state curve is an initial part `path.part 0 t` (`0 < t ≤ 1`) of the
chordal path, for example `path.through A`, and the chordal path is simple a.s., this holds by
Lib `N4_5B.simple_part`. Simplicity of the chordal path is the 23.1-type input: it is clause 3 of
the original 23.1 for one-force-point words, and a named premise for general ordered words. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace RouteFresh

/-- **Chordal states that are initial parts of a simple chordal path are all simple.** -/
theorem ae_allSimple_of_parts {μ : Measure (Stage × HField)}
    {X₂ : Stage × HField → ℕ → Curve × ℤ} {t : Stage × HField → ℕ → ℝ}
    (hpath : ∀ᵐ x ∂μ, x.1.path.Simple)
    (hX : ∀ᵐ x ∂μ, ∀ n, 0 < t x n ∧ t x n ≤ 1 ∧ (X₂ x n).1 = x.1.path.part 0 (t x n)) :
    ∀ᵐ x ∂μ, X₂ x ∈ SimpleLink.allSimple := by
  filter_upwards [hpath, hX] with x hp hx n
  obtain ⟨h0, h1, he⟩ := hx n
  show (X₂ x n).1.Simple
  rw [he]
  exact N4_5B.simple_part hp le_rfl h0 h1

/-- **Chordal simplicity moves to the coupled law.** Its path marginal is the chordal law (Lib
`N4_5ZT.paired_fst`). -/
theorem ae_path_simple_of_chordal {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    (h : ∀ᵐ c ∂chordal k w, c.Simple) : ∀ᵐ x ∂coupled k w, x.1.path.Simple := by
  rw [← N4_5ZT.paired_fst hk hw] at h
  have h1 : ∀ᵐ y ∂paired k w, y.1.Simple := ae_of_ae_map measurable_fst.aemeasurable h
  unfold paired at h1
  exact ae_of_ae_map (N4_5K.aem_pair hk hw) h1

/-- **`hsimp₂` for one-force-point words from the original 23.1.** Clause 3 of 23.1 gives
`∀ᵐ c ∂chordal p.q (.one s x p.ρ), c.Simple ∧ …` (for `p.good`, `p.q < 4`,
`x ∈ insert 0 s.ray`). If the chordal states are initial parts of the path, they are all
simple. -/
theorem ae_allSimple_one {k ρ x : ℝ} (hk : 0 < k) (s : Side)
    (hw : (Word.one s x ρ).ordered)
    (h3 : ∀ᵐ c ∂chordal k (.one s x ρ), c.Simple ∧ (avoid k ≤ ρ → c.realTrace = {0}))
    {X₂ : Stage × HField → ℕ → Curve × ℤ} {t : Stage × HField → ℕ → ℝ}
    (hX : ∀ᵐ y ∂coupled k (.one s x ρ),
      ∀ n, 0 < t y n ∧ t y n ≤ 1 ∧ (X₂ y n).1 = y.1.path.part 0 (t y n)) :
    ∀ᵐ y ∂coupled k (.one s x ρ), X₂ y ∈ SimpleLink.allSimple :=
  ae_allSimple_of_parts (ae_path_simple_of_chordal hk hw (h3.mono fun _ hc => hc.1)) hX

end RouteFresh

end IGBlueprint.Lib.N27_1
