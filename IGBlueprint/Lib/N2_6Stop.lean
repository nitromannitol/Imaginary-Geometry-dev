import IGBlueprint.Lib.N2_6Coord
import InteractingSLE.Spec.Ito.Measurability

/-!
# Node 2.6: the coordinates frozen at an announcing time

On a good set `G` (the pathwise conditions, a continuous Brownian path, and announcing times
`T m < ζ`), the coordinates frozen at `T m` are continuous for every path, start at
`(0, xL, xR)`, satisfy the integral equation up to `T m`, and are adapted (stopped values of the
killed coordinates, `Ito.measurable_stopped_of_agree`). Off `G` they are constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_6

namespace Proc

variable {Ω : Type*} {nL nR : ℕ} (S : Proc Ω nL nR)

/-- A good path: the pathwise conditions, a continuous Brownian path, and announcing times
strictly before the lifetime. -/
def Good (T : ℕ → Ω → ℝ≥0) (ω : Ω) : Prop :=
  S.Path ω ∧ Continuous (S.B · ω) ∧ ∀ m, (T m ω : ℝ≥0∞) < S.ζ ω

/-- The coordinates frozen at `τ` on `G`, constant off `G`. -/
def Lam (G : Set Ω) (τ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : Co nL nR :=
  if ω ∈ G then S.cof (min t (τ ω)) ω else (0, S.xL, S.xR)

/-- The Brownian motion on `G`, `0` off `G`. -/
def Bg (G : Set Ω) (t : ℝ≥0) (ω : Ω) : ℝ := if ω ∈ G then S.B t ω else 0

/-- The density on `G`, `0` off `G`. -/
def lamG (G : Set Ω) (s : ℝ) (ω : Ω) : Co nL nR := if ω ∈ G then S.lamc s ω else 0

variable {S} {G : Set Ω} {T : ℕ → Ω → ℝ≥0}

theorem continuous_Lam (hG : ∀ ω ∈ G, S.Good T ω) (m : ℕ) (ω : Ω) :
    Continuous (S.Lam G (T m) · ω) := by
  by_cases hω : ω ∈ G
  · obtain ⟨hp, hB, hT⟩ := hG ω hω
    simp only [Lam, hω, ↓reduceIte]
    exact (continuousOn_cof hp hB).comp_continuous (continuous_id.min continuous_const)
      fun t => lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) (hT m)
  · simp only [Lam, hω, ↓reduceIte]
    exact continuous_const

theorem continuous_Bg (hG : ∀ ω ∈ G, S.Good T ω) (ω : Ω) : Continuous (S.Bg G · ω) := by
  by_cases hω : ω ∈ G
  · simp only [Bg, hω, ↓reduceIte]
    exact (hG ω hω).2.1
  · simp only [Bg, hω, ↓reduceIte]
    exact continuous_const

theorem Lam_zero (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω) (m : ℕ) (ω : Ω) :
    S.Lam G (T m) 0 ω = (0, S.xL, S.xR) := by
  by_cases hω : ω ∈ G
  · obtain ⟨hp, -, hT⟩ := hG ω hω
    simp only [Lam, hω, ↓reduceIte]
    rw [min_eq_left zero_le]
    exact cof_zero hq hp (lt_of_le_of_lt zero_le (hT m))
  · simp only [Lam, hω, ↓reduceIte]

theorem Bg_zero (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω) (ω : Ω) : S.Bg G 0 ω = 0 := by
  by_cases hω : ω ∈ G
  · obtain ⟨hp, -, hT⟩ := hG ω hω
    simp only [Bg, hω, ↓reduceIte]
    exact b_zero hq hp (lt_of_le_of_lt zero_le (hT 0))
  · simp only [Bg, hω, ↓reduceIte]

/-- **The frozen coordinate equation** up to the announcing time. -/
theorem Lam_eq (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω) (m : ℕ) (ω : Ω) (t : ℝ≥0)
    (ht : t ≤ T m ω) :
    S.Lam G (T m) t ω = S.Lam G (T m) 0 ω + ∫ s in (0 : ℝ)..t, S.lamG G s ω := by
  by_cases hω : ω ∈ G
  · obtain ⟨hp, -, hT⟩ := hG ω hω
    simp only [Lam, lamG, hω, ↓reduceIte]
    rw [min_eq_left ht, min_eq_left zero_le]
    exact cof_eq hq hp (lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) (hT m))
  · simp [Lam, lamG, hω]

theorem intervalIntegrable_lamG (hG : ∀ ω ∈ G, S.Good T ω) (m : ℕ) (ω : Ω) {t : ℝ≥0}
    (ht : t ≤ T m ω) : IntervalIntegrable (S.lamG G · ω) volume 0 t := by
  by_cases hω : ω ∈ G
  · obtain ⟨hp, -, hT⟩ := hG ω hω
    simp only [lamG, hω, ↓reduceIte]
    exact intervalIntegrable_lamc hp (lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) (hT m))
  · simp only [lamG, hω, ↓reduceIte]
    exact intervalIntegrable_const

/-- **The frozen coordinates are adapted.** -/
theorem measurable_Lam {mΩ : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ}
    (hW : InteractingSLE.AdaptedBefore 𝓖 S.ζ S.W)
    (hVL : ∀ j, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VL j))
    (hVR : ∀ i, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VR i))
    (hBm : ∀ t, Measurable[𝓖 t] (S.B t)) (hGm : MeasurableSet[𝓖 0] G)
    (hG : ∀ ω ∈ G, S.Good T ω) {m : ℕ}
    (hT : IsStoppingTime 𝓖 fun ω => (T m ω : WithTop ℝ≥0)) (t : ℝ≥0) :
    Measurable[𝓖 t] (S.Lam G (T m) t) := by
  set K : ℝ≥0 → Ω → Co nL nR := fun s ω =>
    (InteractingSLE.Girsanov.killed S.ζ S.W s ω - Real.sqrt S.q * S.B s ω,
      fun j => InteractingSLE.Girsanov.killed S.ζ (S.VL j) s ω,
      fun i => InteractingSLE.Girsanov.killed S.ζ (S.VR i) s ω) with hKdef
  have hK : ∀ s, Measurable[𝓖 s] (K s) := fun s =>
    ((InteractingSLE.Girsanov.measurable_killed hW s).sub (measurable_const.mul (hBm s))).prodMk
      ((@Measurable.of_eval Ω (Fin nL) (fun _ => ℝ) (𝓖 s) _ _ fun j =>
          InteractingSLE.Girsanov.measurable_killed (hVL j) s).prodMk
        (@Measurable.of_eval Ω (Fin nR) (fun _ => ℝ) (𝓖 s) _ _ fun i =>
          InteractingSLE.Girsanov.measurable_killed (hVR i) s))
  have hKX : ∀ ω ∈ G, ∀ s ≤ T m ω, K s ω = S.cof s ω := by
    intro ω hω s hs
    have hlt : (s : ℝ≥0∞) < S.ζ ω :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) ((hG ω hω).2.2 m)
    simp only [hKdef, cof, InteractingSLE.Girsanov.killed_of_lt hlt]
  have hXc : ∀ ω ∈ G, ContinuousOn (S.cof · ω) (Iic (T m ω)) := by
    intro ω hω
    obtain ⟨hp, hB, hT'⟩ := hG ω hω
    exact (continuousOn_cof hp hB).mono fun s hs =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) (hT' m)
  have h := InteractingSLE.Ito.measurable_stopped_of_agree (X := fun s ω => S.cof s ω) hT hK hGm
    ((0 : ℝ), S.xL, S.xR) hKX hXc t
  exact h

end Proc

end IGBlueprint.Lib.N2_6
