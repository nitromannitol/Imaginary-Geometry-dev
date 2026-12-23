import IGBlueprint.S34ProjectionData
import IGBlueprint.Lib.N32_3FinBase

/-!
# Node 34.5: definitions and steps

The sample space of the steps is the space of plane fields with the law `plaw (sd k)`. `q` is a list of distinct points which contains
the dyadic points and the target `u`, and `L i`, `R i` are the two rays from `q i`. `ctr k h` is the contour of the field `h`.

* `Open34_2`: the statement of 34.2 in the wording of the other group.
* `Geo`: what holds for the contour and the walls almost surely (32.1, 32.2, 34.3, 34.4).
* `Fine`: the radial chain of the contour before it reaches the target, with the identification of its marks with the disks.
* `TurnOf`: the integer of the period, read from the argument of the disk chart.

The steps, each a `def … : Prop`.
* `ChainStep` (deterministic): the contour before the target has a radial chain.
* `SameStep` (deterministic): the past at a mark determines the chain, the earlier marks and their walls.
* `ClockStep` (deterministic): the contour parametrized by the logarithm of the spherical area of the past.
* `TipStep` (deterministic): the tip of the ray is the contour at each time of increase.
* `MeasStep`: the chain and the integers are measurable.
* `DiskStep`: the law of the disk field, from the law of the unsigned lens field.
* `ProjStep`: the projection test, from the walls of 32.3.
* `PinStep`: the indices of the walls and the integers of the disks change together.
* `ReadStep`: what is read from the past at a mark. `EdgeStep`: the period is read from the field off the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr)

/-! ### Node 34.2 in the wording of the other group -/

section Open

variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- `InwardSurvey.tests` in the wording of the other group: the projection test holds for a measurable version of the field. -/
def tests' (d : InwardSurvey p Ω Y) (P : Measure Ω) :=
  ∀ j, let Q := d.law P j
    (∃ X : Ω → PlaneField, Measurable X ∧ X =ᵐ[Q] d.field j ∧
      ProjectionTest Q (readSigma Q (d.Z j)) X 0
        (fun x => (d.e x).survivor (d.time j x))) ∧
    Given Q (d.Z j) (d.chart j) (fun z => gffLaw dWin (z.2.2.harmonic p.q (p.C+p.P)))

/-- **34.2** in the wording of the other group. -/
def Open34_2 : Prop := ∀ {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] (P : Measure Ω),
  p.good → 4 < p.q → p.P/2 ≤ p.r → ∀ d : InwardSurvey p Ω Y, d.valid P → tests' d P →
    d.restarts P ∧ ∃ X : Ω → PlaneRay,
      HasLawOn P (fun x => (X x, invertedField p (d.h x))) (entrance p) ∧
      ∀ᵐ x ∂P, (d.e x).inverts (X x)

end Open

/-! ### Deterministic steps -/

section Det

/-- The two walls at a point, with the numbering of the first one. -/
abbrev wls (L R : Ray) : Walls := (L.ground, L.companion R)

/-- **The contour and the rays from the points of the list.** -/
structure Geo (k : ℝ) (q : ℕ → ℂ) (L R : ℕ → Ray) (c : Contour) : Prop where
  world : ∃ e e' : ℂ → PlaneRay, World k e e' (range q) ∧ Full e e' (range q) c c.through ∧
    (∀ i, ∃ j : ℤ, L i = ((e (q i)).addIndex j).sequence) ∧ ∀ i, ∃ j : ℤ, R i = ((e' (q i)).addIndex j).sequence
  one : k ≤ 2 → ∀ i, c.singleDisk k (wls (L i) (R i)) (q i)
  many : 2 < k → ∀ i s, c.onDisks k (wls (L i) (R i)) (q i) s

/-- The disk of the future at the point `z` which contains the target `u`. -/
abbrev lns (k : ℝ) (L R : Ray) (z u : ℂ) : Lens := diskAt k (wls L R) .right (u - z)

/-- The list of points. -/
structure Sites (q : ℕ → ℂ) (u : ℂ) : Prop where
  dense : distinctDense q
  dy : dyadicSeeds ⊤ ⊆ range q
  mem : u ∈ range q

/-- **The radial chain of the contour before the target**, with the identification of the marks. -/
structure Fine (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → Ray) (c : Contour) (e : Inward) : Prop where
  contour : e.fromContour u c
  base : e.w 0 ∈ Ico 0 fullTurn
  strict : 8 ≤ dual k → StrictMonoOn e.A e.I
  ident : ∀ i, c.through (q i) < c.through u → (lns k (L i) (R i) (q i) u).atWalls k (wls (L i) (R i)) .right ∧
    u ∈ points ((lns k (L i) (R i) (q i) u).window (q i)) ∧
    e.identifies (e.A (c.through (q i))) (q i) u (lns k (L i) (R i) (q i) u)

/-- **Step 1: the contour before the target has a radial chain.** -/
def ChainStep : Prop := ∀ k u q L R c, flowing k → Sites q u → Geo k q L R c → ∃ e, Fine k u q L R c e

/-- **Step 2: the past at a mark determines the chain up to the mark, the earlier marks and their walls.** The time of one contour
is a translate of the time of the other one, and the two lifts of the driver differ by a multiple of the full turn. -/
def SameStep : Prop := ∀ k u q L R c e L₁ R₁ c₁ e₁, flowing k → Sites q u → Geo k q L R c → Geo k q L₁ R₁ c₁ →
  Fine k u q L R c e → Fine k u q L₁ R₁ c₁ e₁ → ∀ j, c.through (q j) < c.through u → c₁.through (q j) < c₁.through u →
  c.side (q j) .left = c₁.side (q j) .left →
    ∃ (a : ℝ) (m : ℤ), (∀ t ≤ c.through (q j), c₁.η (t + a) = c.η t ∧ e₁.A (t + a) = e.A t) ∧
      c₁.through (q j) = c.through (q j) + a ∧
      (∀ s ≤ e.A (c.through (q j)), e₁.U s = e.U s ∧ e₁.w s = e.w s + m*fullTurn ∧ e₁.v s = e.v s + m*fullTurn) ∧
      ∀ i, c.through (q i) ≤ c.through (q j) → c₁.through (q i) = c.through (q i) + a ∧
        wls (L₁ i) (R₁ i) = wls (L i) (R i) ∧ c₁.side (q i) .left = c.side (q i) .left

/-- The logarithm of the spherical area of the past. -/
def clk (c : Contour) (t : ℝ) : ℝ := Real.log (∫ z in c.η '' Iic t, ((1+‖z‖^2)^2)⁻¹)

def unclk (c : Contour) (r : ℝ) : ℝ := sInf {t | r ≤ clk c t}

/-- The chain with this clock. The clock depends on the past only. -/
def sph (c : Contour) (e : Inward) : Inward := ⟨clk c '' e.I, e.η ∘ unclk c, e.A ∘ unclk c, e.U, e.w, e.v⟩

/-- **Step 3: the change of the clock.** -/
def ClockStep : Prop := ∀ c : Contour, c.atArea → StrictMono (clk c) ∧ (∀ t, unclk c (clk c t) = t) ∧
  ∀ u e, e.fromContour u c → (sph c e).chain

/-- **Step 4: the tips.** -/
def TipStep : Prop := ∀ (e : Inward) (X : PlaneRay), e.chain → X.generated → Continuous X.X → e.inverts X → e.projects X

/-- The integer of the period: `v + 2π i` is the direction of the chart at the target, plus a quarter turn. -/
def TurnOf (l : Lens) (z u : ℂ) (v : ℝ) (i : ℤ) : Prop :=
  ∃ ζ ∈ H, l.chartAt z (pt ζ) = pt u ∧ v + i*fullTurn = (l.liftMap ζ).im + l.argument ζ + π/2

end Det

/-! ### Steps on the space of fields -/

section Prob

variable (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray)

/-- The time of the mark `j`. -/
def tm (j : ℕ) (h : PlaneField) : ℝ := (ctr k h).through (q j)

/-- The mark `j` is visited before the target. -/
def act (j : ℕ) : Set PlaneField := {h | tm k q j h < (ctr k h).through u}

/-- The law on the event that the mark `j` is visited before the target. -/
def lawAt (j : ℕ) : Measure PlaneField := (plaw (sd k)).restrict (act k u q j)

/-- The past at the mark `j`. -/
def pst (j : ℕ) (h : PlaneField) : Curve := (ctr k h).side (q j) .left

def wal (j : ℕ) (h : PlaneField) : Walls := wallData (L j) (R j) h

/-- The disk of the future at the mark `j` which contains the target. -/
def len (j : ℕ) (h : PlaneField) : Lens := diskAt k (wal L R j h) .right (u - q j)

/-- The section of the field at the mark `j`. -/
def sec (j : ℕ) (h : PlaneField) : PlaneField := wallSection k (L j) id h

/-- The field off the disk. -/
def off (j : ℕ) (h : PlaneField) : Patch := offDisk (len k u q L R j h) (q j) (sec k L j h)

/-- The section of the field at the mark `j`, with the target at the origin. -/
def fld (j : ℕ) (h : PlaneField) : PlaneField := moveField ⊤ u 0 (sec k L j h)

/-- The level of the mark `j`. -/
def lev (e : PlaneField → Inward) (j : ℕ) (h : PlaneField) : ℝ := (e h).A (tm k q j h)

/-- **The rays and the contour**: the results of nodes 32.3, 34.3, 34.4 at the points of the list. -/
structure Base : Prop where
  flow : flowing k
  sites : Sites q u
  left : ∀ i, Measurable (L i) ∧ ordinarySample (plaw (sd k)) (.plane (period k)) k (q i) (π/2) id (L i)
  right : ∀ i, Measurable (R i) ∧ ordinarySample (plaw (sd k)) (.plane (period k)) k (q i) (-π/2) id (R i)
  geo : ∀ᵐ h ∂plaw (sd k), Geo k q (L · h) (R · h) (ctr k h)
  cells : ∀ i, cellLaw (plaw (sd k)) k (q i) (wal L R i) (sec k L i) (ctr k)
  bdry : ∀ i, ∀ᵐ h ∂plaw (sd k), (ctr k h).commonBoundary (q i) (planeBranch (q i) (L i h)) (planeBranch (q i) (R i h))
  past : ∀ i, Recovers (plaw (sd k)) (pst k q i) (fun h => (planeBranch (q i) (L i h), planeBranch (q i) (R i h)))
  walls : ∀ i, wallSplit (plaw (sd k)) (wal L R i) (sec k L i) (ctr k) (q i)

/-- The components of the chain are measurable in the field and the time together. -/
structure Mble (e : PlaneField → Inward) : Prop where
  I : MeasurableSet {p : PlaneField × ℝ | p.2 ∈ (e p.1).I}
  η : Measurable fun p : PlaneField × ℝ => (e p.1).η p.2
  A : Measurable fun p : PlaneField × ℝ => (e p.1).A p.2
  U : Measurable fun p : PlaneField × ℝ => (e p.1).U p.2
  w : Measurable fun p : PlaneField × ℝ => (e p.1).w p.2
  v : Measurable fun p : PlaneField × ℝ => (e p.1).v p.2

/-- **The chain of each field**, with the integers of its marks. -/
structure Setup (e : PlaneField → Inward) (g : ℕ → PlaneField → ℤ) : Prop extends Base k u q L R where
  mble : Mble e
  turns : ∀ j, Measurable (g j)
  fine : ∀ᵐ h ∂plaw (sd k), Fine k u q (L · h) (R · h) (ctr k h) (e h)
  turn : ∀ᵐ h ∂plaw (sd k), ∀ j, h ∈ act k u q j → TurnOf (len k u q L R j h) (q j) u ((e h).v (lev k q e j h)) (g j h)

end Prob

/-- **Step 5: the chain and the integers are measurable.** -/
def MeasStep : Prop := ∀ k u q L R, Base k u q L R →
  (∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) → ∃ e g, Setup k u q L R e g

/-- **Step 6: the law of the disk field.** The constant `m` compensates the choice of the branch in `TurnOf`. -/
def DiskStep : Prop := ∀ k u q L R e g, Setup k u q L R e g → ∃ m : ℤ, ∀ j,
  Given (lawAt k u q j)
    (fun h => (pst k q j h, off k u q L R j h, (e h).word (ordinaryInversion k) (lev k q e j h) (g j h + m)))
    (fun h => (e h).diskField (ordinaryInversion k) (lev k q e j h) (fld k u L j h))
    (fun y => gffLaw dWin (y.2.2.harmonic (ordinaryInversion k).q ((ordinaryInversion k).C + (ordinaryInversion k).P)))

/-- **Step 7: the projection test.** -/
def ProjStep : Prop := ∀ k u q L R e g, Setup k u q L R e g → ∀ j,
  ∃ X : PlaneField → PlaneField, Measurable X ∧ X =ᵐ[lawAt k u q j] fld k u L j ∧
    ProjectionTest (lawAt k u q j) (readSigma (lawAt k u q j) fun h => (pst k q j h, off k u q L R j h)) X 0
      (fun h => (e h).survivor (tm k q j h))

/-- **Step 8: the indices of the walls and the integers of the disks change together.** -/
def PinStep : Prop := ∀ k u q L R e g, Setup k u q L R e g → ∀ i j, ∀ᵐ h ∂plaw (sd k),
  h ∈ act k u q i → h ∈ act k u q j → (L i h).groundIndex - (L j h).groundIndex = g i h - g j h

/-- **Step 9: what is read from the past at a mark.** The hypotheses are the conclusions of steps 2 and 8. -/
def ReadStep : Prop := SameStep → ∀ k u q L R e g, Setup k u q L R e g →
  (∀ i j, ∀ᵐ h ∂plaw (sd k), h ∈ act k u q i → h ∈ act k u q j →
    (L i h).groundIndex - (L j h).groundIndex = g i h - g j h) → ∀ j,
  (∀ m : ℤ, Recovers (lawAt k u q j) (pst k q j) (fun h => (wal L R j h, (len k u q L R j h).chartCode,
    (e h).levels (ordinaryInversion k) (lev k q e j h) (g j h + m)))) ∧
  Recovers (lawAt k u q j) (pst k q j) (fun h => (clk (ctr k h) (tm k q j h),
    (sph (ctr k h) (e h)).record (clk (ctr k h) (tm k q j h)))) ∧
  ∀ i, Recovers (lawAt k u q j) (fun h => (pst k q j h, off k u q L R j h))
    (fun h => if tm k q i h ≤ tm k q j h then some ((pst k q i h, off k u q L R i h), g i h - g j h) else none)

/-- **Step 10: the period is read from the field off the disk.** -/
def EdgeStep : Prop := ∀ k u q L R e g, Setup k u q L R e g → ∀ j (V : Window),
  let B := win (closure (points V))ᶜ
  Recovers ((lawAt k u q j).restrict {h | insideCompactly V ((e h).U (lev k q e j h))})
    (fun h => (off k u q L R j h, (reduceField (ordinaryInversion k).r (moveField ⊤ u 0 h)).part B))
    (fun h => restrictField B (fld k u L j h))

end IGBlueprint.Lib.N34_5Fin
