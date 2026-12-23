import IGBlueprint.Lib.N78_MkvTxt

/-! Node 78.1, the values on the sides of the lines: the words of the other group (`QScratch/E4Cross.lean` on `team/w1`, commit ac1d06ac, sections 1 and
1b), text and names unchanged (`SideValues` to `SeedTie`), and the changed form of the last three (`Ties'`, `CutValued'`, `LinesValued'`): `Cn` starts
at the landing point `y` of `L`, so that the integer of `Cn` at a wall point between `0` and `y` is not the one of `LandTie`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters)

/-- The values of `g` on the two sides of the line `c` of angle `θ`, seen from the components of the complement of
`T`. -/
def SideValues (q : ℝ) (T : Set ℂ) (g : ℂ → ℝ) (c : Curve) (θ : ℝ) : Prop :=
  ∀ z₀ ∈ H \ T, ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ H → InjOn φ H → φ '' H = connectedComponentIn (H \ T) z₀ →
    ∀ a : ℂ → ℝ, Lift H φ a → ∀ s t : ℝ, s < t → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) →
    ∀ τ : ℝ → ℝ, (∀ x ∈ Ioo s t, φ x ∈ H ∧ τ x ∈ Icc (0 : ℝ) 1 ∧ pt (φ x) = c.run (τ x)) →
    ContinuousOn τ (Ioo s t) →
    (StrictMonoOn τ (Ioo s t) → ∃ k : ℤ, ∀ x ∈ Ioo s t,
      Tendsto (fun u => g (φ u) - chi q * a u) (𝓝[H] (x : ℂ))
        (𝓝 (-lam q - θ * chi q + 2 * π * chi q * (k : ℝ)))) ∧
    (StrictAntiOn τ (Ioo s t) → ∃ k : ℤ, ∀ x ∈ Ioo s t,
      Tendsto (fun u => g (φ u) - chi q * a u) (𝓝[H] (x : ℂ))
        (𝓝 (lam q - θ * chi q + 2 * π * chi q * (k : ℝ))))

/-! ### 1b. The integers: ties at the corners (CHECK-CrossValues-s1.md (b)) -/

/-- `φ`, `a`: a conformal chart of a component of the complement of `T` with an argument of `φ'`. -/
def IsChart (T : Set ℂ) (φ : ℂ → ℂ) (a : ℂ → ℝ) : Prop :=
  ∃ z₀ ∈ H \ T, DifferentiableOn ℂ φ H ∧ InjOn φ H ∧ φ '' H = connectedComponentIn (H \ T) z₀ ∧ Lift H φ a

/-- The value of `g ∘ φ - chi * a` on the interval `(s, t)`. -/
def HasVal (q : ℝ) (g : ℂ → ℝ) (φ : ℂ → ℂ) (a : ℂ → ℝ) (s t v : ℝ) : Prop :=
  ∀ x ∈ Ioo s t, Tendsto (fun u => g (φ u) - chi q * a u) (𝓝[H] (x : ℂ)) (𝓝 v)

/-- `φ` sends `(s, t)` along the line `c` at the times `τ`. -/
def OnLine (φ : ℂ → ℂ) (c : Curve) (τ : ℝ → ℝ) (s t : ℝ) : Prop :=
  ContinuousOn τ (Ioo s t) ∧ ∀ x ∈ Ioo s t, φ x ∈ H ∧ τ x ∈ Icc (0 : ℝ) 1 ∧ pt (φ x) = c.run (τ x)

def RunsFwd (φ : ℂ → ℂ) (c : Curve) (s t : ℝ) : Prop := ∃ τ, OnLine φ c τ s t ∧ StrictMonoOn τ (Ioo s t)
def RunsBwd (φ : ℂ → ℂ) (c : Curve) (s t : ℝ) : Prop := ∃ τ, OnLine φ c τ s t ∧ StrictAntiOn τ (Ioo s t)

/-- `φ` sends `(s, t)` into the walls, and the argument there is `2 π m`. -/
def OnWall (φ : ℂ → ℂ) (a : ℂ → ℝ) (s t : ℝ) (m : ℤ) : Prop :=
  ∀ x ∈ Ioo s t, (φ x).im = 0 ∧ Tendsto a (𝓝[H] (x : ℂ)) (𝓝 (2 * π * (m : ℝ)))

/-- A line which starts on a wall (`X` at 0, `Cn` at the hit of the seed line): its integer is that of the wall next to
it. -/
def StartTie (q : ℝ) (T : Set ℂ) (g : ℂ → ℝ) (c : Curve) (θ : ℝ) : Prop :=
  ∀ φ a, IsChart T φ a → ∀ s x0 t : ℝ, s < x0 → x0 < t → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) →
    pt (φ x0) = c.run 0 → ∀ m : ℤ,
      (OnWall φ a s x0 m → RunsFwd φ c x0 t →
        HasVal q g φ a x0 t (-lam q - θ * chi q - 2 * π * chi q * (m : ℝ))) ∧
      (RunsBwd φ c s x0 → OnWall φ a x0 t m →
        HasVal q g φ a s x0 (lam q - θ * chi q - 2 * π * chi q * (m : ℝ)))

/-- The ray `γ` from `z` lands on the wall at `y` with gap zero (the index of `GapZero`). -/
def GapLands (z : ℂ) (γ : Ray) (y : ℝ) : Prop :=
  y ≠ 0 ∧ Ray.lands hWin z γ (realPt y) ∧ (Passage.ray hWin z γ 1 0).terminalIndex y (if 0 < y then 0 else 1)

/-- A line which lands on the wall at `y` with gap zero: the integers of both its sides there. The shift by one turn on
one side is the turn of the argument along the slit; on the side where the line goes on into the wall there is none. -/
def LandTie (q : ℝ) (T : Set ℂ) (g : ℂ → ℝ) (c : Curve) (θ y : ℝ) : Prop :=
  ∀ φ a, IsChart T φ a → ∀ s x0 t : ℝ, s < x0 → x0 < t → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) →
    φ x0 = (y : ℂ) → ∀ m : ℤ,
      (OnWall φ a s x0 m → RunsBwd φ c x0 t →
        HasVal q g φ a x0 t (lam q - θ * chi q - 2 * π * chi q * ((m : ℝ) + if 0 < y then 1 else 0))) ∧
      (RunsFwd φ c s x0 → OnWall φ a x0 t m →
        HasVal q g φ a s x0 (-lam q - θ * chi q - 2 * π * chi q * ((m : ℝ) - if 0 < y then 0 else 1)))

/-- The cusp between two lines of angle 0 which merge at `z`: the first run forward, the second backward. -/
def CuspTie (q : ℝ) (T : Set ℂ) (g : ℂ → ℝ) (c₁ c₂ : Curve) (z : Sph) : Prop :=
  ∀ φ a, IsChart T φ a → ∀ s x0 t : ℝ, s < x0 → x0 < t → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) →
    pt (φ x0) = z → RunsFwd φ c₁ s x0 → RunsBwd φ c₂ x0 t → ∃ k : ℤ,
      HasVal q g φ a s x0 (-lam q - 2 * π * chi q * (k : ℝ)) ∧
      HasVal q g φ a x0 t (lam q - 2 * π * chi q * ((k : ℝ) + 1))

/-- `c₂` goes on from `z` as the same line of angle 0 as `c₁`: no jump on a side which passes `z`. -/
def JoinTie (q : ℝ) (T : Set ℂ) (g : ℂ → ℝ) (c₁ c₂ : Curve) (z : Sph) : Prop :=
  ∀ φ a, IsChart T φ a → ∀ s x0 t : ℝ, s < x0 → x0 < t → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) →
    pt (φ x0) = z →
      (RunsFwd φ c₁ s x0 → RunsFwd φ c₂ x0 t → ∃ k : ℤ,
        HasVal q g φ a s x0 (-lam q - 2 * π * chi q * (k : ℝ)) ∧
        HasVal q g φ a x0 t (-lam q - 2 * π * chi q * (k : ℝ))) ∧
      (RunsBwd φ c₂ s x0 → RunsBwd φ c₁ x0 t → ∃ k : ℤ,
        HasVal q g φ a s x0 (lam q - 2 * π * chi q * (k : ℝ)) ∧
        HasVal q g φ a x0 t (lam q - 2 * π * chi q * (k : ℝ)))

/-- `z` is where the seed of `c` is entered from outside: the point of the last genuine self-contact of `c`, and its start
if there is none. -/
def AccessPt (c : Curve) (z : Sph) : Prop :=
  (∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ c.run u = z ∧ c.run v = z ∧ (∃ w ∈ Ioo u v, c.run w ≠ z) ∧
      ∀ u' v' : ℝ, 0 ≤ u' → u' < v' → v' ≤ 1 → c.run u' = c.run v' → (∃ w ∈ Ioo u' v', c.run w ≠ c.run v') →
        v' ≤ v) ∨
    (z = c.run 0 ∧ ∀ u' v' : ℝ, 0 ≤ u' → u' < v' → v' ≤ 1 → c.run u' = c.run v' → ∀ w ∈ Ioo u' v', c.run w = c.run v')

/-- The tie round the seed: the two sides of the seed line `c` where it is entered, the side run backward first. Without
it the side of the seed away from the landing wall has a free integer. -/
def SeedTie (q : ℝ) (T : Set ℂ) (g : ℂ → ℝ) (c : Curve) (θ : ℝ) : Prop :=
  ∀ φ a, IsChart T φ a → ∀ s x0 t : ℝ, s < x0 → x0 < t → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) →
    AccessPt c (pt (φ x0)) → RunsBwd φ c s x0 → RunsFwd φ c x0 t → ∃ k : ℤ,
      HasVal q g φ a s x0 (lam q - θ * chi q - 2 * π * chi q * ((k : ℝ) + 1)) ∧
      HasVal q g φ a x0 t (-lam q - θ * chi q - 2 * π * chi q * (k : ℝ))

/-- Changed: `LandTie` of `Cn` only at `y'` which is not between `0` and `y`. The ties for the lines of one field: `X` the boundary line, `X'` the same stopped, `L` the seed line with its ray
`γm` from `zm`, `Cn` its continuation, `Lh` with its ray `γh` from `zh` the line of the held copy. -/
def Ties' (q θ : ℝ) (T : Set ℂ) (g : ℂ → ℝ) (X X' L Cn Lh : Curve) (zm : ℂ) (γm : Ray) (zh : ℂ) (γh : Ray) : Prop :=
  StartTie q T g X' 0 ∧
  SeedTie q T g L 0 ∧ SeedTie q T g Lh θ ∧
  -- a line of angle 0 which meets a wall away from the origin splits the sides there
  (∀ y : ℝ, y ≠ 0 → LandTie q T g X' 0 y ∧ JoinTie q T g X' X' (pt (y : ℂ))) ∧
  (∀ y, GapLands zm γm y → LandTie q T g L 0 y ∧ StartTie q T g Cn 0 ∧
    ∀ y' : ℝ, y' ≠ 0 → (y' ∉ uIcc 0 y → LandTie q T g Cn 0 y') ∧ JoinTie q T g Cn Cn (pt (y' : ℂ))) ∧
  (∀ y, GapLands zh γh y → LandTie q T g Lh θ y) ∧
  JoinTie q T g L Cn L.finish ∧
  (∀ t ∈ Ico (0 : ℝ) 1, L.run t = X'.finish → L.run t ≠ L.finish → L.run '' Icc t 1 ⊆ X.trace →
    CuspTie q T g X' L X'.finish ∧ CuspTie q T g L X' X'.finish ∧ JoinTie q T g X' L X'.finish)

/-- `CutValued` with `Ties'`: `CutLocal` with the values on the sides of the four lines and the ties. -/
def CutValued' (j σ : Bool) (zm zh : ℂ) (Cn : HField → Curve) (C : Set Sph) : Prop :=
  let w := movingWord p j
  let K := fun h : HField =>
    let L := seedCurve p.q w zm 0 h
    let Lh := seedCurve p.q w zh (turn p j σ) h
    let X := graphPath p.q w h
    ((seedLine p.q w zm 0 h, Cn h, seedLine p.q w zh (turn p j σ) h),
      X.through (C ∪ L.trace ∪ (Cn h).trace ∪ Lh.trace))
  let T := fun k : (Ray × Curve × Ray) × Curve => lineSet zm zh k.1 ∪ k.2.finiteTrace
  ∃ g : (Ray × Curve × Ray) × Curve → ℂ → ℝ, LocalLines (w.field p.q) id K T g ∧
    ∀ᵐ h ∂w.field p.q, WallValues p.q w (T (K h)) (g (K h)) ∧
      SideValues p.q (T (K h)) (g (K h)) (Ray.limitPath hWin zm (K h).1.1) 0 ∧
      SideValues p.q (T (K h)) (g (K h)) (K h).1.2.1 0 ∧
      SideValues p.q (T (K h)) (g (K h)) (Ray.limitPath hWin zh (K h).1.2.2) (turn p j σ) ∧
      SideValues p.q (T (K h)) (g (K h)) (K h).2 0 ∧
      Ties' p.q (turn p j σ) (T (K h)) (g (K h)) (graphPath p.q w h) (K h).2 (Ray.limitPath hWin zm (K h).1.1)
        (K h).1.2.1 (Ray.limitPath hWin zh (K h).1.2.2) zm (K h).1.1 zh (K h).1.2.2

/-- **`LinesValued` with `Ties'`**, true text. -/
def LinesValued' : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H →
    ∃ Cn : HField → Curve, Continued p j σ zm zh Cn ∧ ∀ C : Set Sph, IsClosed C → CutValued' p j σ zm zh Cn C

theorem linesLocal_of_valued' (h : LinesValued') : LinesLocal := by
  intro p hp j σ zm zh hzm hzh
  obtain ⟨Cn, hC, hcut⟩ := h p hp j σ zm zh hzm hzh
  refine ⟨Cn, hC, fun C hCc => ?_⟩
  obtain ⟨g, hg, hv⟩ := hcut C hCc
  exact ⟨g, hg, hv.mono fun _ h => h.1⟩

end IGBlueprint.E3
