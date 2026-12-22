import IGBlueprint.Lib.N29_7WallsBase

/-!
# Node 29.7: the wall values in a boundary chart

The surviving condition identifies a harmonic function with the terminal mean at the
boundary. Hence the wall values follow once every wall point has a boundary chart at a later
rational time, in which the terminal mean plus the chart corrections has the cone value.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_7

open IGBlueprint IGBlueprint.Lib

/-- The terminal mean of the second angle, read in the lens chart. -/
def chartMean (p : Seed) (u v : ℝ) (a : Ray) (t : ℚ) (l : Lens) (z : ℂ) : ℝ :=
  (Ray.atClock ⊤ a (t : ℝ)).extMean p (t : ℝ) (l.project z) + (v - u) * p.σ
    - (p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z

/-- A boundary chart at one point of a lens wall: a later rational time, the lens seen from
the disk of that time, and the value of the corrected terminal mean. -/
def WallChart (p : Seed) (u v : ℝ) (a : Ray) (l : Lens) (x : ℝ) : Prop :=
  ∃ t : ℚ, ∃ G : ℂ → ℂ, ∃ ξ ∈ circle,
    Tendsto G (𝓝[H] (x : ℂ)) (𝓝[D] ξ) ∧
    (∀ᶠ z in 𝓝[H] (x : ℂ),
      localCoord ((Ray.atClock ⊤ a (t : ℝ)).inv (t : ℝ)) (G z) = l.project z) ∧
    (∀ᶠ w in 𝓝[D] ξ,
      localCoord ((Ray.atClock ⊤ a (t : ℝ)).inv (t : ℝ)) w ∈ Slit p u a) ∧
    Tendsto (chartMean p u v a t l) (𝓝[H] (x : ℂ))
      (𝓝 ((coneHeights p ((v - u) * p.σ)).value x))

/-- **The wall values follow from the boundary charts.** -/
theorem wallValues_of_charts {p : Seed} {u v : ℝ} {a : Ray}
    (hc : ∀ l : Lens, l.based p u a → ∀ x : ℝ, x ≠ 0 → WallChart p u v a l x) :
    WallValues p u v a := by
  intro l hl m _ hs x hx
  obtain ⟨t, G, ξ, hξ, hG, hGz, hslit, hval⟩ := hc l hl x hx
  have h0 := (hs t ξ hξ hslit).comp hG
  have h1 := h0.add hval
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hGz] with z hz
  simp only [Function.comp, hz, Pulled, chartMean]
  ring

/-- Node 29.7, walls, reduced to the boundary charts of the canonical ray. -/
theorem walls_of_charts {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ))
    (hc : ∀ᵐ e ∂p.rayLaw, ∀ l : Lens, l.based p (θ 0) (groundOf e) → ∀ x : ℝ, x ≠ 0 →
      WallChart p (θ 0) (θ 1) (groundOf e) l x) :
    ∀ᵐ a ∂P.map (fun x => (γ x 0).ground), RoomData p (θ 0) (θ 1) a :=
  walls_of_wallValues hp hk hg hd (hc.mono fun _ h => wallValues_of_charts h)

end IGBlueprint.Lib.N29_7
