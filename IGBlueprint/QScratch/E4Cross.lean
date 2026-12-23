import IGBlueprint.QScratch.E4C4
import IGBlueprint.QScratch.E4Arrive

/-!
# What `cross_law` takes besides `one_field` and `LinesLocal'` (CHECK-MkvTxt-s1.md, section 2)

1. `LinesValued`: `LinesLocal'` with the values of the harmonic part on the two sides of the lines. A piece; it is the
   thing to prove in place of `LinesLocal'` (`linesLocal_of_valued`).
2. `success_merged`: on a gap zero landing of the moving auxiliary the seed line of the field merges with the moving
   path. A piece.
3. `aux_off_held`, `line_off_held`, `line_off_aux`: the two conditions which restrict `rho0` hold on `Base`. Proved.

Values. A conformal chart `φ` of a component of the complement of the lines, `a` a continuous argument of `φ'`. The
pulled back harmonic part `g ∘ φ - chi * a` has, on an interval of the real line which `φ` sends along a line of angle
`θ`, the value `-lam - θ chi` if the line is run forward there (the component is on its left) and `lam - θ chi` if
backward, up to `2 π chi k`. For `φ = id` and the two walls (`q` run forward, `q + 1` run backward) this is the
convention of `side_values`. `τ`, the time on the line, is asked continuous: the whole piece of the line between two
of its times bounds the component.

The integers (`Ties`). `X` starts on a wall and takes the integer of the wall there (`StartTie`). `L` and `Lh` take
theirs where they land on the wall with gap zero, both sides (`LandTie`); `Cn` leaves the wall there (`StartTie`); so
these are asked only on a gap zero landing, as on success. At the merge point `X` and `L` are tied across the cusp
(`CuspTie`) and along the other bank of `X` (`JoinTie`), and `L` with `Cn` likewise. No two walls are tied, nothing
across the pole of the chart, and no `k` of an inner line is asked to be that of the walls.

Self-touches (`8/3 < κ`): no clause. A component which reaches the tied end of a line sees the line as two arms from
that end to one access point (lem:exteriorword), `τ` continuous on each; the only jump of `2 π chi` is at the access,
and the sides are tied at the end and round the seed (`SeedTie`, at the access). Contacts of the seed arm of `L` with
`Lh` (another angle, no corner tie) split arms in the same way: `cross_law` must not read those pieces, or needs a tie
there. `Cn` is that of `Continued'` (E4C4, group L's words): on a merge it is the rest of `X` at least up to a contact with the
seed line in `H`. Success has no such contact (`Base`: the paths meet an auxiliary only where it lands), so there it is the
whole rest, and `cross_law` drops the other outcomes from `rho0`, as an event of the local data. Group L proves this
piece as `LinesValued'`, and theirs is the only version once it is in the tree. As there, `Cn` has no landing tie between
`0` and the point where `L` lands: it starts at that point, and on success it has been there before.

Pockets cut off by a line are in no chamber of `FlowPart`. `cross_law` has to prove
both of the chambers it takes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-! ### 1. The values on the sides of the lines -/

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

/-- The ties for the lines of one field: `X` the boundary line, `X'` the same stopped, `L` the seed line with its ray
`γm` from `zm`, `Cn` its continuation, `Lh` with its ray `γh` from `zh` the line of the held copy. -/
def Ties (q θ : ℝ) (T : Set ℂ) (g : ℂ → ℝ) (X X' L Cn Lh : Curve) (zm : ℂ) (γm : Ray) (zh : ℂ) (γh : Ray) : Prop :=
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

/-- `CutLocal` with the values on the sides of the four lines and the ties. -/
def CutValued (j σ : Bool) (zm zh : ℂ) (Cn : HField → Curve) (C : Set Sph) : Prop :=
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
      Ties p.q (turn p j σ) (T (K h)) (g (K h)) (graphPath p.q w h) (K h).2 (Ray.limitPath hWin zm (K h).1.1)
        (K h).1.2.1 (Ray.limitPath hWin zh (K h).1.2.2) zm (K h).1.1 zh (K h).1.2.2

/-- Piece: `LinesLocal'` with the values. -/
def LinesValued : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H →
    ∃ Cn : HField → Curve, Continued' p j σ zm zh Cn ∧ ∀ C : Set Sph, IsClosed C → CutValued p j σ zm zh Cn C

theorem linesLocal_of_valued (h : LinesValued) : LinesLocal' := by
  intro p hp j σ zm zh hzm hzh
  obtain ⟨Cn, hC, hcut⟩ := h p hp j σ zm zh hzm hzh
  refine ⟨Cn, hC, fun C hCc => ?_⟩
  obtain ⟨g, hg, hv⟩ := hcut C hCc
  exact ⟨g, hg, hv.mono fun _ h => h.1⟩

/-! ### 2. Success gives a merge -/

/-- The ray from `u` lands on the positive (`pos`) or negative half line with gap zero (`Base`, `GapZero`). -/
def LandsGapZero (u : ℂ) (pos : Bool) (γ : Ray) : Prop :=
  ∃ y : ℝ, (if pos then 0 < y else y < 0) ∧ Ray.lands hWin u γ (realPt y) ∧
    (Passage.ray hWin u γ 1 0).terminalIndex y (if 0 < y then 0 else 1)

/-- `expLines` on the event that the auxiliary of the moving colour lands on the moving path with gap zero. -/
def expMerged (j n : Bool) (sm sh : ℂ) (B : Set (Curve × Curve × Curve × Curve)) (x : DirectedPair) : ℝ≥0∞ :=
  let a := heldLift (pr x j)
  let b := relativeLift a (pr x (!j))
  let Lm := sidePair a b n
  let Lh := sidePair a b (!n)
  let um := sideSeed Lm.1 Lm.2 sm
  let uh := sideSeed Lh.1 Lh.2 sh
  if (∃ l, sideLensProp Lm.1 Lm.2 sm l) ∧ (∃ l, sideLensProp Lh.1 Lh.2 sh l) then
    ((sideRayLaw p (flag j n) (!j) um).prod (sideRayLaw p (flag j (!n)) j uh))
      {γ | LandsGapZero um (!n) γ.1 ∧ ((gapLens a sm).traversal b.packedLine,
        (Ray.limitPath hWin um γ.1).map (atInfinity (sideLens Lm.1 Lm.2 sm).project),
        (Ray.limitPath hWin uh γ.2).map (atInfinity (sideLens Lh.1 Lh.2 sh).project),
        (gapLens a sh).traversal b.packedLine) ∈ B}
  else 0

/-- `fieldLines` on the event that the seed line of the field merges with the moving path. -/
def fieldMerged (j n : Bool) (sm sh : ℂ) (B : Set (Curve × Curve × Curve × Curve)) (q : Curve) : ℝ≥0∞ :=
  let a := heldLift q
  let w := movingWord p j
  let lm := gapLens a sm
  let lh := gapLens a sh
  let um := gapSeed a sm
  let uh := gapSeed a sh
  let μ : Measure (HField × HField) :=
    if lm.dom = lh.dom then (w.field p.q).map (fun h => (h, h)) else (w.field p.q).prod (w.field p.q)
  μ {h | let Xm := graphPath p.q w h.1
         let Xh := graphPath p.q w h.2
         Merged Xm (seedCurve p.q w um 0 h.1) ∧ (onRight Xm um ↔ n = true) ∧ (onRight Xh uh ↔ n = false) ∧
         (Xm, ((seedCurve p.q w um 0 h.1).through Xm.trace).map (atInfinity lm.project),
           ((seedCurve p.q w uh (turn p j (flag j (!n))) h.2).through Xh.trace).map (atInfinity lh.project), Xh) ∈ B}

/-- Piece: the gap zero experiments are among the merged fields. It does not follow from the statement of `one_field`,
which identifies curves only: `LandsGapZero` reads the index of the ray. It is proved with the coupling of the ray and
the field which proves `one_field`. -/
theorem success_merged (hp : p.good) (hP : OrderedResampling p P) (j n : Bool) (sm sh : ℂ) (A : Set Curve)
    (hA : MeasurableSet A) (B : Set (Curve × Curve × Curve × Curve)) (hB : MeasurableSet B) :
    let S := {x : DirectedPair | pr x j ∈ A ∧ (∃ l, gapLensProp (heldLift (pr x j)) sm l) ∧
      (∃ l, gapLensProp (heldLift (pr x j)) sh l)}
    ∫⁻ x in S, expMerged p j n sm sh B x ∂P ≤ ∫⁻ x in S, fieldMerged p j n sm sh B (pr x j) ∂P := by
  sorry

/-! ### 3. The conditions which restrict `rho0` -/

/-- The point where an auxiliary arrives is off the other path. -/
lemma finish_off_held (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) (i : Bool) :
    (aux e x γ i).finish ∉ (pr x (!i)).trace := by
  obtain ⟨-, -, -, -, -, -, hj, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, hfin, -, -, -, -, harcf, -, -, hdarc, -⟩ := hj i
  obtain ⟨-, -, -, -, -, -, -, hfin', -, -, -, hU', -⟩ := hj (!i)
  obtain ⟨t1, ht1, ht1z⟩ := harcf
  have hon : (aux e x γ i).finish ∈ (line e x γ i).trace := by
    obtain ⟨φJ, φP, -, hJmaps, -, -, -, -, -, -, hL1, -⟩ := line_clock e x γ i hfin
    refine ⟨φJ (1 / 2), hJmaps ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [hL1 _ ⟨by norm_num, le_rfl⟩, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    rfl
  have hoff : (aux e x γ i).finish ∉ (line e x γ (!i)).trace := by
    rw [← ht1z]
    exact Set.disjoint_left.1 hdarc ⟨t1, ht1, rfl⟩
  rintro ⟨t, ht, hte⟩
  by_cases hlt : t < arrive e x γ (!i)
  · have hm := connectedComponentIn_subset _ _ (hU' ⟨t, ⟨ht.1, hlt⟩, hte⟩)
    refine hm ?_
    cases i
    · exact Or.inl hon
    · exact Or.inr hon
  · obtain ⟨φJ, φP, -, hJmaps, -, -, -, -, -, hPmaps, -, hPr⟩ := line_clock e x γ (!i) hfin'
    have ha := (arrive_mem e x γ (!i) hfin').1
    set a := arrive e x γ (!i) with haa
    have hat : a ≤ t := not_lt.1 hlt
    have key : ∃ r ∈ unitInterval, a + (1 - a) * r = t := by
      rcases eq_or_lt_of_le ha.2 with h1 | h1
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        have : t = 1 := le_antisymm ht.2 (h1 ▸ hat)
        rw [this, h1]; simp
      · refine ⟨(t - a) / (1 - a), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
        · rw [div_le_one (by linarith)]; linarith [ht.2]
        · rw [mul_div_cancel₀ _ (by linarith : (1 : ℝ) - a ≠ 0)]; ring
    obtain ⟨r, hr, hrt⟩ := key
    have h2 := hPr r hr
    rw [hrt, hte] at h2
    have hp := hPmaps hr
    exact hoff ⟨_, hJmaps ⟨by linarith [hp.1], by linarith [hp.2]⟩, h2⟩

/-- The auxiliary of one colour misses the path of the other. -/
theorem aux_off_held (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) (i : Bool) :
    Disjoint (aux e x γ i).trace (pr x (!i)).trace := by
  have hf := finish_off_held e x γ h i
  obtain ⟨-, -, -, -, -, -, hj, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, hdis, -⟩ := hj i
  refine Set.disjoint_left.2 fun z hz hx => ?_
  by_cases hzf : z = (aux e x γ i).finish
  · exact hf (hzf ▸ hx)
  · refine Set.disjoint_left.1 hdis ⟨hz, hzf⟩ ?_
    cases i
    · exact Or.inr hx
    · exact Or.inl hx

/-- The line of one colour, up to the end of its receiver arc, misses the path of the other. -/
theorem line_off_held (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) (i : Bool) :
    Disjoint ((line e x γ i).run '' Ico 0 ((e.2.2.2.2 i).2 : ℝ)) (pr x (!i)).trace := by
  have haux := aux_off_held e x γ h i
  obtain ⟨-, -, -, -, -, -, hj, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, hfin, -, -, -, -, harcf, -, harcI, hdarc, htimes, -⟩ := hj i
  obtain ⟨-, -, -, -, -, -, -, hfin', -, -, -, hU', -⟩ := hj (!i)
  obtain ⟨t1, ht1, ht1z⟩ := harcf
  obtain ⟨φJ, φP, hJm, hJmaps, hJ0, hJs, hPm, hPs, hP0, hPmaps, hL1, hL2⟩ := line_clock e x γ i hfin
  have hhalfI : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have hhalf : φJ (1 / 2) = t1 := by
    have hrun : (line e x γ i).run (φJ (1 / 2)) = (line e x γ i).run t1 := by
      rw [hL1 _ ⟨by norm_num, le_rfl⟩, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ht1z]
      rfl
    have hm : φJ (1 / 2) ∈ (line e x γ i).times ((line e x γ i).run t1) := ⟨hJmaps hhalfI, hrun⟩
    rw [htimes t1 ht1] at hm
    exact hm
  refine Set.disjoint_left.2 ?_
  rintro z ⟨t, ht, rfl⟩ hx
  have ht1' : t ∈ unitInterval := ⟨ht.1, le_trans ht.2.le (le_trans (harcI ⟨by
    exact_mod_cast (ht1.1.trans ht1.2).le, le_rfl⟩).2.le le_rfl)⟩
  obtain ⟨s, hs, rfl⟩ := hJs t ht1'
  by_cases hsh : s ≤ 1 / 2
  · rw [hL1 s ⟨hs.1, hsh⟩] at hx
    exact Set.disjoint_left.1 haux ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, rfl⟩ hx
  · have hge : t1 ≤ φJ s := hhalf ▸ hJm hhalfI hs (not_le.1 hsh).le
    have harc : φJ s ∈ e.arc i := ⟨ht1.1.trans_le hge, ht.2⟩
    have hon : (line e x γ i).run (φJ s) ∈ (line e x γ i).trace := ⟨_, ht1', rfl⟩
    have hoff := Set.disjoint_left.1 hdarc ⟨_, harc, rfl⟩
    obtain ⟨u, hu, hue⟩ := hx
    by_cases hlt : u < arrive e x γ (!i)
    · have hm := connectedComponentIn_subset _ _ (hU' ⟨u, ⟨hu.1, hlt⟩, hue⟩)
      refine hm ?_
      cases i
      · exact Or.inl hon
      · exact Or.inr hon
    · obtain ⟨φJ', φP', -, hJmaps', -, -, -, -, -, hPmaps', -, hPr'⟩ := line_clock e x γ (!i) hfin'
      have ha := (arrive_mem e x γ (!i) hfin').1
      set a := arrive e x γ (!i) with haa
      have hat : a ≤ u := not_lt.1 hlt
      have key : ∃ r ∈ unitInterval, a + (1 - a) * r = u := by
        rcases eq_or_lt_of_le ha.2 with h1 | h1
        · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
          have : u = 1 := le_antisymm hu.2 (h1 ▸ hat)
          rw [this, h1]; simp
        · refine ⟨(u - a) / (1 - a), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
          · rw [div_le_one (by linarith)]; linarith [hu.2]
          · rw [mul_div_cancel₀ _ (by linarith : (1 : ℝ) - a ≠ 0)]; ring
      obtain ⟨r, hr, hru⟩ := key
      have h2 := hPr' r hr
      rw [hru, hue] at h2
      have hp := hPmaps' hr
      exact hoff ⟨_, hJmaps' ⟨by linarith [hp.1], by linarith [hp.2]⟩, h2⟩

/-- The line of one colour misses the auxiliary of the other. -/
theorem line_off_aux (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) (i : Bool) :
    Disjoint (line e x γ i).trace (aux e x γ (!i)).trace := by
  obtain ⟨-, -, -, -, hdaux, -, hj, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, hfin, -⟩ := hj i
  obtain ⟨-, -, -, -, -, -, -, -, hdis, -, -, -, harcf, -, -, hdarc, -⟩ := hj (!i)
  rw [Bool.not_not] at hdarc
  obtain ⟨t1, ht1, ht1z⟩ := harcf
  have hoff : (aux e x γ (!i)).finish ∉ (line e x γ i).trace := by
    rw [← ht1z]
    exact Set.disjoint_left.1 hdarc ⟨t1, ht1, rfl⟩
  obtain ⟨φJ, φP, hJm, hJmaps, hJ0, hJs, hPm, hPs, hP0, hPmaps, hL1, hL2⟩ := line_clock e x γ i hfin
  refine Set.disjoint_left.2 fun z hz ha => ?_
  have hzf : z ≠ (aux e x γ (!i)).finish := fun h => hoff (h ▸ hz)
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨s, hs, rfl⟩ := hJs t ht
  by_cases hsh : s ≤ 1 / 2
  · rw [hL1 s ⟨hs.1, hsh⟩] at ha
    have hm : (aux e x γ i).run (2 * s) ∈ (aux e x γ i).trace :=
      ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, rfl⟩
    cases i
    · exact Set.disjoint_left.1 hdaux hm ha
    · exact Set.disjoint_left.1 hdaux ha hm
  · obtain ⟨r, hr, hre⟩ := hPs (2 * s - 1) ⟨by linarith [not_le.1 hsh], by linarith [hs.2]⟩
    have h2 := hL2 r hr
    rw [show (1 + φP r) / 2 = s by rw [hre]; ring] at h2
    refine Set.disjoint_left.1 hdis ⟨ha, hzf⟩ ?_
    have haI := (arrive_mem e x γ i hfin).1
    have hm : (line e x γ i).run (φJ s) ∈ (pr x i).trace := by
      rw [h2]
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · nlinarith [hr.1, haI.1, haI.2]
      · nlinarith [hr.2, haI.1, haI.2]
    cases i
    · exact Or.inl hm
    · exact Or.inr hm

#print axioms linesLocal_of_valued
#print axioms aux_off_held
#print axioms line_off_held
#print axioms line_off_aux

end IGBlueprint.E3
