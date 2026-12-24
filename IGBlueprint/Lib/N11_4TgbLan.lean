import IGBlueprint.Lib.N11_4AccessOrder
import IGBlueprint.Lib.N11_4FitChart

/-! # Lanes: two chords between two strands (plane topology for `TrimAltOrderStep`, node 11.4)

`Lane a b …`: two charts `a`, `b` of regions which are cut out of the half plane by the same set `K₀` near the end `e₀`, the same sets `K₁ t` near the
end `e₁`, one on each side, and two strands `m t`, `n t`, which go from `K₀` to `K₁ t`. The strands of `a` and those of `b` may differ, but in the window
`Z = e₀.near h₀ ∪ e₁.near h₁` they are the same points, passed in the same order. Each chord sees on its left only `K₀`, the left strand and the left `K₁`,
and likewise on its right.

It differs from `N11_4.AccessOrder`: there `K` hangs from an end and the strands are whole simple chords; here the slit may hang from the wall or from a strand.

* `LaneAgree`: the two regions are the same set in the window;
* `LaneOrder`: boundary points seen in the window keep their order under the change of the chart.

Both are open; they speak of plane topology and of boundary values of charts only. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2

/-- The strand of one side with the set at which it ends. -/
def laneSide (K₁ : Side → Set Sph) (m : Side → ℝ → Sph) (t : Side) : Set Sph := m t '' Icc 0 1 ∪ K₁ t

/-- Two strands from `K₀` to the sets `K₁ t`, which meet nothing between and not each other. -/
structure Strands (K₀ : Set Sph) (K₁ : Side → Set Sph) (g : Sph) (m : Side → ℝ → Sph) : Prop where
  cont : ∀ t, ContinuousOn (m t) (Icc 0 1)
  inj : ∀ t, InjOn (m t) (Icc 0 1)
  half : ∀ t, MapsTo (m t) (Icc 0 1) (closure half)
  base : ∀ t, m t 0 ∈ K₀
  top : ∀ t, m t 1 ∈ K₁ t
  root : ∀ t, laneSide K₁ m t ∩ K₀ ⊆ {m t 0}
  inner : ∀ t, ∀ u ∈ Ico (0 : ℝ) 1, m t u ∉ K₁ t
  apart : laneSide K₁ m .left ∩ laneSide K₁ m .right ⊆ {g}

/-- What one chord sees. -/
structure LaneChord (a : ChordData) (e₀ e₁ : End) (K₀ : Set Sph) (K₁ : Side → Set Sph) (m : Side → ℝ → Sph) : Prop where
  good : a.good
  launch : a.launch ∈ K₀
  goal : a.goal = e₁.turn (pt 0)
  tight : LocalAt a.region (e₁.turn (pt 0))
  region : IsComp (half \ (K₀ ∪ ⋃ t, laneSide K₁ m t)) a.region
  banks : ∀ s, bank a.f s ⊆ K₀ ∪ laneSide K₁ m (departSide e₀ s)

/-- Two chords in a common lane. -/
structure Lane (a b : ChordData) (e₀ e₁ : End) (h₀ h₁ : ℝ) (K₀ : Set Sph) (K₁ : Side → Set Sph) (m n : Side → ℝ → Sph) : Prop where
  ends : e₀ ≠ e₁
  compact₀ : IsCompact K₀
  compact₁ : ∀ t, IsCompact (K₁ t)
  hang₀ : IsPreconnected (K₀ ∪ halfᶜ)
  conn₁ : ∀ t, IsPreconnected (K₁ t)
  goal₁ : ∀ t, e₁.turn (pt 0) ∈ K₁ t
  strands : Strands K₀ K₁ (e₁.turn (pt 0)) m
  strands' : Strands K₀ K₁ (e₁.turn (pt 0)) n
  left : LaneChord a e₀ e₁ K₀ K₁ m
  right : LaneChord b e₀ e₁ K₀ K₁ n
  launch : a.launch = b.launch
  meet : (a.region ∩ b.region).Nonempty
  base : ∀ t, m t 0 = n t 0
  top : ∀ t, m t 1 = n t 1
  same : ∀ t, m t '' Icc 0 1 ∩ (e₀.near h₀ ∪ e₁.near h₁) = n t '' Icc 0 1 ∩ (e₀.near h₀ ∪ e₁.near h₁)
  order : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1,
    m t u ∈ e₀.near h₀ ∪ e₁.near h₁ → m t v ∈ e₀.near h₀ ∪ e₁.near h₁ → m t u = n t u' → m t v = n t v' → u < v → u' < v'

/-- **The regions agree in the window.** -/
def LaneAgree : Prop :=
  ∀ (a b : ChordData) (e₀ e₁ : End) (h₀ h₁ : ℝ) (K₀ : Set Sph) (K₁ : Side → Set Sph) (m n : Side → ℝ → Sph),
    Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n → a.region ∩ (e₀.near h₀ ∪ e₁.near h₁) = b.region ∩ (e₀.near h₀ ∪ e₁.near h₁)

/-- **The accesses keep their order**, given that the regions agree. -/
def LaneOrder : Prop :=
  ∀ (a b : ChordData) (e₀ e₁ : End) (h₀ h₁ : ℝ) (K₀ : Set Sph) (K₁ : Side → Set Sph) (m n : Side → ℝ → Sph),
    Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n → a.region ∩ (e₀.near h₀ ∪ e₁.near h₁) = b.region ∩ (e₀.near h₀ ∪ e₁.near h₁) →
      InOrder a b (e₀.near h₀ ∪ e₁.near h₁)

end IGBlueprint.Lib.N11_4Tgb
