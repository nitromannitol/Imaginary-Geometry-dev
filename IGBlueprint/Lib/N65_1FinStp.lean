import IGBlueprint.Lib.N65_1FinWld
import IGBlueprint.Lib.N65_1FinDefs
import IGBlueprint.Lib.N64_4FinDefs

/-!
# Node 65.1: the steps of the strong form

`d` is a fusion of side `σ`, `c` a comparison before it, `L` its slit, `F = place d c` the chart of the tip of `L` in the parent's outward half-plane.
`str d c` is the first line of the front of `c`: the line of angle `σ.θ` from the tip of `L`. The set of cuts is `cuts K w u`: stop at the first hit of a
closed disk with rational data. `seen d` is the projection of the intrinsic cover to the half-plane of the cell, `outChart d` the chart of the cell.

* `FitStep` (almost sure): the first line of the front is regular, and its pieces are beginnings of the front.
* `GeoStep` (almost sure): at a real point `y₀` of the cell over a real point `x` of the parent there is a comparison `c` whose first line passes `x` at a
  time `T`; shortly after `T` the chart of the cell near `y₀` is the chart of that line near a point `p₀` on the side `σ` (`Chart`); next to `y₀`, before it
  in the direction of the front, there are first points `ξ` of the rational disks at which the line is cut.
* `ArmStep` (almost sure): at a contact of the bank with a real image, the line of the gap `b` which starts at such a first point `ξ`, close to `y₀` and before
  it, contains the bank on both sides of the contact, within any given distance. Only the fusion occurs, not the comparison.
* `ShoreStep` (almost sure): the line of the gap `b` from `ξ` is, in the parent, the beginning of the line behind the cut.
* `SideStep`, `GlueStep` (deterministic): the side of `x`, and all clauses of the witness.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Lib.N64_3Fin (outChart)
export IGBlueprint.Lib.N65_2Fin (Good Open64_4)
open IGBlueprint.Lib.N27_4Fin (zipMap)
open IGBlueprint.Lib.N42_1Fin (Reg StrandOK)
open IGBlueprint.Lib.N47_3Fin (hitTurn)
open IGBlueprint.Lib.N63_6Fin (Sym lft hd)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (later)

/-! ### The cuts -/

/-- The closed disk with the data `m`. -/
def disk (m : ℚ × ℚ × ℚ) : Set Sph := pt '' closedBall ((m.1 : ℂ) + (m.2.1 : ℂ) * Complex.I) (m.2.2 : ℝ)

/-- The first hit of a disk in the parent's outward half-plane. -/
def cutT (c : Candidate) (s : Side) (m : ℚ × ℚ × ℚ) : BoundaryTurn := hitTurn c.outward (disk m) s.θ

def cuts (K : ℝ) (w : Word) (u : ℂ) : Set BoundaryTurn := {τ | ∃ c ∈ radialComparisons K w u, ∃ s m, τ = cutT c s m}

/-! ### The first line of the front -/

section Objects

variable (d : Fusion) (c : Candidate)

/-- The slit. -/
def slt : Outward := c.slit d.K d.w d.g
/-- The chart of its tip, in the parent's outward half-plane. -/
def place : SphereMap := c.outward ∘ (slt d c).state.chart
/-- The state before the first turn. -/
def ini : Outward := Outward.initial (dual d.K) ((slt d c).stepMean (dual d.K)) (slt d c).state.h
/-- The word, the line and the field of the angle `σ.θ`. -/
def strW : Word := (ini d c).state.turn (dual d.K) (Fusion.side d).θ
def str : Stage := (ini d c).state.strand (dual d.K) (Fusion.side d).θ
def strF : HField := shift (ini d c).state.h ((Fusion.side d).θ * chi (dual d.K))

/-- The held turn with the gap `b`. -/
def heldT (b : ℝ) : BoundaryTurn := foreverTurn ((Fusion.side d).θ - (Fusion.side d).sign*b/chi (dual d.K)) (Fusion.side d)
/-- The state after `n` steps of the plan `[cut, held turn]`. -/
def run (m : ℚ × ℚ × ℚ) (b : ℝ) (n : ℕ) : Outward :=
  Outward.atStage (dual d.K) ((slt d c).stepMean (dual d.K)) [shiftT (slt d c).log (cutT c (Fusion.side d) m), heldT d b] (slt d c).state.h n

/-- From the intrinsic cover to the half-plane of the cell. -/
def seen : SphereMap := coverOut Complex.I ∘ (Fusion.side d).toRight

end Objects

/-- **The first line of the front is regular.** The chart of the slit is read from its log, and at the rational times the rest of the line is regular. -/
structure Fit (d : Fusion) (c : Candidate) : Prop where
  late : ∃ r, N60_3Fin.Late d c r
  log : ∀ z : N47_3Fin.HP, pt (N47_3Fin.mv (slt d c).log z) = (slt d c).state.chart (pt z)
  runs : (ini d c).state.runs (dual d.K) (Fusion.side d).θ
  ok : StrandOK (dual d.K) (strW d c) (str d c)
  rat : ∀ j : ℚ, 0 < (j : ℝ).toNNReal → ((j : ℝ).toNNReal : ℝ≥0∞) < (str d c).life →
    Rst (str d c) (later (str d c) (strW d c) (j : ℝ).toNNReal) (j : ℝ).toNNReal ∧
      Reg ((str d c).reword (strW d c) (j : ℝ).toNNReal) (later (str d c) (strW d c) (j : ℝ).toNNReal)
  pre : ∀ s : ℝ≥0, (s : ℝ≥0∞) < (str d c).life → (((str d c).segment s).map (place d c)).Prefix (c.front d.K d.w d.g (Fusion.side d))

/-- **Regularity of the first line.** -/
def FitStep : Prop := Open35_3 → N47_2Fin.Statement → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
    ∀ c ∈ radialComparisons K w u, before d c → Fit d c

/-! ### The chart of the cell at the front -/

/-- **The chart of the cell near `y₀` is the chart of the first line at the time `t₁` near `p₀`.** The line is at the image of `y₀` at the time `T < t₁`. In the unit
disk `z` stands for the point `y₀ + ρ₀ z` of the cell and the point `p₀ + E₀ z` of the line. The fields agree up to a constant. -/
structure Chart (d : Fusion) (c : Candidate) (y₀ : ℝ) (T t₁ : ℝ≥0) (p₀ ρ₀ e₀ : ℝ) (E₀ θ₀ : ℂ → ℂ) : Prop where
  lt : T < t₁
  life : (t₁ : ℝ≥0∞) < (str d c).life
  hit : zipMap (str d c) t₁ p₀ = (str d c).η T
  ray : p₀ ∈ (Fusion.side d).ray
  rho : 0 < ρ₀
  sym : Sym E₀ θ₀
  traced : Over (str d c) t₁ ((fun s : ℝ => p₀ + (E₀ s).re) '' Ioo (-1) 1)
  chart : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → outChart d (pt (y₀ + ρ₀*z)) = place d c (pt (zipMap (str d c) t₁ (p₀ + E₀ z)))
  field : coordField (hCap 1) (fun z => y₀ + ρ₀*z) (fun _ => 0) (chi (dual d.K)) (Fusion.unsigned d) =
    coordField (hCap 1) (fun z => p₀ + E₀ z) (fun z => (θ₀ z).im) (chi (dual d.K)) (shift ((str d c).active (dual d.K) (strF d c) t₁) e₀)

/-- The points before `y₀` in the direction of the front, up to the distance `ε`. -/
def Prior (d : Fusion) (y₀ ε : ℝ) : Set ℝ := {y | 0 < (Fusion.side d).sign * (y - y₀) ∧ |y - y₀| < ε}

/-- The points of `[α, β]` over a disk, and the first of them in the direction of the front. -/
def hits (d : Fusion) (m : ℚ × ℚ × ℚ) (α β : ℚ) : Set ℝ := {y ∈ Icc (α:ℝ) β | outChart d (realPt y) ∈ disk m}
def entry (d : Fusion) (m : ℚ × ℚ × ℚ) (α β : ℚ) : ℝ := (Fusion.side d).select (sInf (hits d m α β)) (sSup (hits d m α β))

/-- All first points. They are read from the chart of the cell. -/
def Entries (d : Fusion) : Set ℝ := {ξ | ∃ m α β, (hits d m α β).Nonempty ∧ ξ = entry d m α β}

/-- The first line is cut at the time `t'`, which is its first time in the disk, in the open half-plane. -/
structure IsCut (d : Fusion) (c : Candidate) (m : ℚ × ℚ × ℚ) (t' : ℝ≥0) : Prop where
  pos : 0 < t'
  first : IsLeast {s : ℝ≥0 | place d c (pt ((str d c).η s)) ∈ disk m} t'
  inner : 0 < ((str d c).η t').im

/-- **The front at a real point of the lap.** -/
def GeoStep : Prop := Open35_3 → N47_2Fin.Statement → N60_4Fin.Statement → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
    ∀ y₀ : ℝ, outChart d (realPt y₀) ∈ range realPt → ∃ c ∈ radialComparisons K w u, before d c ∧
      ∃ T : ℝ≥0, 0 < T ∧ (T : ℝ≥0∞) < (str d c).life ∧ ((str d c).η T).im = 0 ∧ ∀ t₃ > T, ∃ t₁ < t₃, ∃ p₀ ρ₀ e₀ E₀ θ₀,
        Chart d c y₀ T t₁ p₀ ρ₀ e₀ E₀ θ₀ ∧ ∃ δ > 0, ∀ α β : ℝ, α < β → Ioo α β ⊆ Prior d y₀ δ → ∃ ξ ∈ Ioo α β ∩ Entries d, ∃ m, ∃ t' < T,
          IsCut d c m t' ∧ zipMap (str d c) t₁ (p₀ + E₀ (((ξ - y₀)/ρ₀ : ℝ) : ℂ)) = (str d c).η t'

/-! ### The line from a first point -/

/-- **A piece of the line of the gap `b` from the real point `ξ` of the cell.** `D` is the piece in the unit half-disk, where `z` stands for `ξ + ρ z`. The
line itself is a sample of `U` in any real conformal chart `L`; near its root the boundary values are the constant `σ (lam k - b)`. -/
def Line (U : Set (Word × (Curve × HField))) (d : Fusion) (b ξ ρ : ℝ) (D : Curve) : Prop :=
  ∃ (v : Word) (β : Curve) (h : HField) (L θ : ℂ → ℂ) (e r s : ℝ), Sym L θ ∧ (v, (β, h)) ∈ U ∧
    (∃ δ > 0, ∀ x : ℝ, x ≠ 0 → |x| < δ → x ∉ v.marks ∧ v.heights (dual d.K) x = (Fusion.side d).sign * (lam (dual d.K) - b)) ∧
    coordField (hCap 1) L (fun z => (θ z).im) (chi (dual d.K)) h =
      coordField (hCap 1) (fun z => ξ + ρ*z) (fun _ => 0) (chi (dual d.K)) (shift (Fusion.unsigned d) e) ∧
    r ∈ Ioo (0:ℝ) 1 ∧ s ∈ unitInterval ∧ D.trace ⊆ pt '' hd r ∧ ContinuousOn D.run unitInterval ∧ D.map (lft L) = β.part 0 s

/-- `D` in the half-plane of the cell. -/
def spread (ξ ρ : ℝ) (D : Curve) : Curve := D.map (lft fun z => ξ + ρ*z)

/-- The bank `e` near its time `t` is a piece of the curve `X` in the half-plane of the cell. -/
def Holds (d : Fusion) (e : Side) (t : ℝ) (X : Curve) : Prop :=
  ∃ p ∈ Ioo 0 t, ∃ q ∈ Ioc t (beforeFoot d e), (((rootedArm d e).part p q).map (seen d)).subarc X

/-- **The contacts of the banks.** -/
def ArmStep : Prop := Open35_3 → N57_2Fin.Statement → N63_7Fin.Goal → Open64_4 → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ U, MarkSet (dual K) U → ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
    ∀ e : Side, N64_4Fin.Arm (rootedArm d e) ∧ ∀ t ∈ (rootedArm d e).lapContacts ∩ Iio (beforeFoot d e), outChart d (seen d ((rootedArm d e).run t)) ∈ range realPt →
      let b := forwardGap d e ((rootedArm d e).number t)
      0 < b ∧ b < 2*lam K ∧ ∃ y₀ : ℝ, seen d ((rootedArm d e).run t) = realPt y₀ ∧
        (∀ ε > 0, ∃ y ∈ Prior d y₀ ε, outChart d (realPt y) ∈ range realPt) ∧
        ∀ ε > 0, ∃ α β : ℝ, α < β ∧ Ioo α β ⊆ Prior d y₀ ε ∧ ∀ ξ ∈ Ioo α β ∩ Entries d, ∃ ρ > 0, ∃ D, |ξ - y₀| + ρ < ε ∧
          Line U d b ξ ρ D ∧ Holds d e t (spread ξ ρ D)

/-! ### The line behind the cut -/

/-- **The strand `a` at the side `s`.** Nothing is said about the other side: there the readings of a turned line can go below `crit k`, and then the
line can end at a mark. -/
structure SideOK (k : ℝ) (s : Side) (v : Word) (a : Stage) : Prop where
  reg : Reg v a
  pos : 0 < a.life
  visit : ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) ≤ a.life → ∀ x ∈ s.ray, a.η t = (x : ℂ) → x ∉ v.sites s ∧ v.cum s |x| < avoid k

/-- **The curve `X` in the half-plane of the cell is, in the parent, a beginning of the line behind the cut.** -/
structure Ran (d : Fusion) (c : Candidate) (m : ℚ × ℚ × ℚ) (b : ℝ) (X : Curve) : Prop where
  sub : X.trace ⊆ closure half
  runs : (run d c m b 1).state.runs (dual d.K) (heldT d b).θ
  ok : SideOK (dual d.K) (Fusion.side d).opp ((run d c m b 1).state.turn (dual d.K) (heldT d b).θ)
    ((run d c m b 1).state.strand (dual d.K) (heldT d b).θ)
  same : ∃ s ∈ unitInterval, X.map (outChart d) =
    (((run d c m b 1).state.strand (dual d.K) (heldT d b).θ).path.part 0 s).map (place d c ∘ (run d c m b 1).state.chart)

/-- **The shore line.** -/
def ShoreStep : Prop := Open35_3 → N47_2Fin.Statement → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ U, MarkSet (dual K) U → ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
    ∀ c ∈ radialComparisons K w u, before d c → ∀ T : ℝ≥0, 0 < T → (T : ℝ≥0∞) < (str d c).life → ((str d c).η T).im = 0 →
      ∀ n : ℤ, let b := n * (period (dual K)/2)
        0 < b → b < 2*lam K → ∃ t₃ > T, ∀ t₁ < t₃, ∀ y₀ p₀ ρ₀ e₀ E₀ θ₀, Chart d c y₀ T t₁ p₀ ρ₀ e₀ E₀ θ₀ →
          (∀ ε > 0, ∃ y ∈ Prior d y₀ ε, outChart d (realPt y) ∈ range realPt) →
          ∃ ε > 0, ∀ ξ ∈ Prior d y₀ ε, ∀ m, ∀ t' < T, IsCut d c m t' → zipMap (str d c) t₁ (p₀ + E₀ (((ξ - y₀)/ρ₀ : ℝ) : ℂ)) = (str d c).η t' →
            ∀ ρ > 0, |ξ - y₀| + ρ < ε → ∀ D, Line U d b ξ ρ D → Ran d c m b (spread ξ ρ D)

/-! ### The deterministic steps -/

/-- **The real point is on the other side.** There are regular restarts right before `T`. -/
def SideStep : Prop := ∀ (w : Word) (a : Stage) (σ : Side) (T t₁ : ℝ≥0) (p₀ r : ℝ), Reg w a →
  (∀ t₂ < T, ∃ t', t₂ < t' ∧ t' < T ∧ Rst a (later a w t') t' ∧ Reg (a.reword w t') (later a w t')) → 0 < T → T < t₁ → (t₁ : ℝ≥0∞) < a.life → (a.η T).im = 0 →
  zipMap a t₁ p₀ = a.η T → p₀ ∈ σ.ray → 0 < r → Over a t₁ (Ioo (p₀ - r) (p₀ + r)) → ∃ x ∈ σ.opp.ray, a.η T = (x : ℝ)

/-- **All clauses of the witness.** -/
def GlueStep : Prop := ∀ (d : Fusion) (e : Side) (t : ℝ) (c : Candidate) (m : ℚ × ℚ × ℚ) (T t₁ t' : ℝ≥0) (y₀ p₀ ρ₀ e₀ ξ : ℝ) (E₀ θ₀ : ℂ → ℂ) (X : Curve),
  let b := forwardGap d e ((rootedArm d e).number t)
  narrow d.K → Good d → Fit d c → N64_4Fin.Arm (rootedArm d e) → t ∈ (rootedArm d e).lapContacts ∩ Iio (beforeFoot d e) → 0 < b → b < 2*lam d.K →
  seen d ((rootedArm d e).run t) = realPt y₀ → outChart d (realPt y₀) ∈ range realPt → Chart d c y₀ T t₁ p₀ ρ₀ e₀ E₀ θ₀ →
  (∃ x ∈ (Fusion.side d).opp.ray, (str d c).η T = (x : ℝ)) → t' < T → IsCut d c m t' →
  zipMap (str d c) t₁ (p₀ + E₀ (((ξ - y₀)/ρ₀ : ℝ) : ℂ)) = (str d c).η t' → |ξ - y₀| < ρ₀ →
  Ran d c m b X → Holds d e t X → ∃ v : ℝ, body d e t c (shiftT (c.slit d.K d.w d.g).log (cutT c (Fusion.side d) m)) 1 2 v

end IGBlueprint.Lib.N65_1Fin
