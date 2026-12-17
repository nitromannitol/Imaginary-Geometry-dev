import IGBlueprint.Lib.N27_2Sector
import IGBlueprint.Meetings
import IGBlueprint.S25Bank

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- A conformal incident sector chart. At a right hit the old
outgoing arm uses negative inputs and the arriving bank positive
inputs. At a left hit both signs are reversed. -/
structure Sector where
  r : ℝ
  f : ℂ → ℂ
  turn : ℂ → ℂ → ℝ

def Sector.realizes (V : Sector) (e : Side) (a b : Passage) (s t : ℝ)
    (x y : ℝ → ℝ) :=
  let K := closure (halfDisk V.r)
  0 < V.r ∧ ContinuousOn V.f K ∧ InjOn V.f K ∧
  DifferentiableOn ℂ V.f (halfDisk V.r) ∧ PairLift K V.f V.turn ∧
  V.f 0 = a.pos s ∧ V.f 0 = b.pos t ∧
  Tendsto x (𝓝[>] s) (𝓝 0) ∧ Tendsto y (𝓝[<] t) (𝓝 0) ∧
  (∀ᶠ u in 𝓝[>] s, x u ∈ e.opp.ray ∧ V.f (x u) = a.pos u) ∧
  (∀ᶠ v in 𝓝[<] t, y v ∈ e.ray ∧ V.f (y v) = b.pos v)

def straightValue (k : ℝ) (e : Side) (C α : ℝ) :=
  e.select (-lam k) (lam k - π*chi k) + chi k*α + C

def Sector.difference (V : Sector) (e : Side) (a b : Passage) (k s t : ℝ)
    (x y : ℝ → ℝ) (u v : ℝ) :=
  straightValue k e b.offset (b.arg v t - V.turn (y v) 0) -
    straightValue k e a.offset (a.arg s u - V.turn 0 (x u))

/-- 27.2. The bank difference is evaluated in a separate conformal
incident sector. The integers are measured after any topological
straightening with its transported secant lift. -/
theorem n27_2 (k : ℝ) (hk : flowing k) (e : Side) (a b : Passage) (s t : ℝ)
    (hp : a.pairedAt b s t) (F : Flattening) (hf : F.straight a s)
    (hb : ∀ᶠ u in 𝓝[<] t, 0 < F.height e b u) (m n : ℤ)
    (hl : F.branches e a b s t m n) :
    (∃ V : Sector, ∃ x y, V.realizes e a b s t x y) ∧
    ∀ (V : Sector) x y, V.realizes e a b s t x y →
      ∀ᶠ u in 𝓝[>] s, ∀ᶠ v in 𝓝[<] t,
        V.difference e a b k s t x y u v = b.offset-a.offset + ((n-m : ℤ) : ℝ)*period k := by
  constructor
  · obtain ⟨r,f,L,x,y,h⟩ := Lib.N27_2.sector hp hf hb
    exact ⟨⟨r,f,L⟩,x,y,h⟩
  intro V x y hV
  obtain ⟨hr,hc,hi,-,hL,ha0,hb0,tx,ty,hx,hy⟩ := hV
  have hd := Lib.N27_2.difference hp hf hb hl hr hc hi hL ha0 hb0 tx ty hx hy
  filter_upwards [hd] with u hu
  filter_upwards [hu] with v hv
  unfold Sector.difference straightValue period
  unfold fullTurn at hv
  linear_combination chi k * hv

end IGBlueprint
