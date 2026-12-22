import IGBlueprint.S28ReturnsData
import IGBlueprint.S28Loops
import IGBlueprint.Lib.N27_5Defs

/-! Definitions of the root check of node 28.2. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5

def Listed (D : Window) : Prop :=
  ∃ x y r : ℚ, 0 < r ∧
    points D = Metric.ball ((x : ℂ) + (y : ℂ) * Complex.I) (r : ℝ)

def Seen (R : N27_5.Test) (p : Seed) {U : Window} (h : Fld U) (γ : Ray)
    (θ s : ℝ) : Prop :=
  ∀ (j : ℤ) (ε : ℝ), 0 < ε →
    ∃ (D : Window) (l : Sheet), Listed D ∧ insideCompactly D U ∧
      Ray.atPoint U 0 γ s ∈ points D ∧
      points D ⊆ Metric.ball (Ray.atPoint U 0 γ s) ε ∧
      l.z = 0 ∧ l.«over» D ∧ l.marked U γ s j ∧
      Visible R (l.field D p h) (Passage.fromRay U 0 γ p θ j) s

def AtPlane (R : N27_5.Test) (p : Seed) (x : PlanePair p) (i : ℤ) (s : ℝ) :=
  Seen R p x.2.rep (x.1.addIndex i).sequence 0 s

def Before (e : PlaneRay) (c u t : ℝ) :=
  c < u ∧ e.closes u t ∧ InjOn e.η (Ico c t)

def Room (e : PlaneRay) (c u t T : ℝ) : Prop :=
  ∃ (a b d S : ℝ) (O : Window) (l : Sheet),
    a ∈ Ioo c u ∧ u < d ∧ d < b ∧ b < t ∧ T < S ∧
    InjOn e.η (Icc t S) ∧
    (∀ y ∈ Ioc t S, e.η y ∈ e.η '' Icc u t → e.η y ∈ e.η '' Ioo u d) ∧
    IsConnected (points O) ∧ IsCompact (closure (points O)) ∧
    l.z = 0 ∧ l.«over» O ∧ MapsTo e.η (Icc a d ∪ Icc b S) (points O)

def Access (p : Seed) : Prop :=
  ∀ τ, RecordStop p.rayLaw PlaneRay.past τ →
    ∀ᵐ e ∂p.rayLaw, ∀ c u T, Before e c u (τ e) → e.intervalRule (τ e) →
      τ e ≤ T → InjOn e.η (Icc (τ e) T) → Room e c u (τ e) T

def Across (p : Seed) (x : PlanePair p) (i j : ℤ) (t T : ℝ) (B : HelperTest) : Prop :=
  let γ := (x.1.addIndex i).sequence
  let a := Passage.fromRay ⊤ 0 γ p 0 j
  let β := j * p.r / p.σ
  ∃ (V O : Window) (l : Sheet) (z : ℂ),
    Disk V ∧ insideCompactly O V ∧ IsConnected (points O) ∧
    l.z = 0 ∧ l.«over» O ∧ z ∈ points O ∧
    ∃ y ∈ B V z β, let b := Passage.ray V z y.1 p.q β;
      moveField O (-z) (-β*chi p.q) y.2 = l.field O p x.2.rep ∧
      ∃ r s v w, r < t ∧ T < s ∧ Icc r s ⊆ a.I ∧
        MapsTo a.pos (Icc r s) (points O) ∧
        (∀ q ∈ Icc r s, l.marked ⊤ γ q j) ∧
        b.freshInterval v w ∧ a.agreesOn b p.q r s v w

def Bridge (p : Seed) (R : N27_5.Test) : Prop :=
  ∀ τ, RecordStop p.rayLaw PlaneRay.past τ →
    ∀ B, typicalHelper p.q B →
    ∀ᵐ x ∂entrance p, ∀ i : ℤ, (x.1.addIndex i).aligned p x.2.rep →
      ∀ c u T, let t := τ x.1;
        Before x.1 c u t → x.1.intervalRule t → t ≤ T → Room x.1 c u t T →
        (∀ s ∈ Ioo c t, AtPlane R p x i s) →
        ∀ j : ℤ, Across p x i j t T B

def PlaneAll (p : Seed) (R : N27_5.Test) : Prop :=
  ∀ᵐ x ∂entrance p, ∀ i : ℤ, (x.1.addIndex i).aligned p x.2.rep →
    ∀ s, AtPlane R p x i s

def AllVisits (p : Seed) (R : N27_5.Test) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → Ray), b.fits p → IsProbabilityMeasure P →
    HasLawOn P h b.law → RaySample b p P 0 θ h γ →
    ∀ᵐ x ∂P, ∀ s, Ray.live (around b.U 0) (γ x) s →
      Seen R p (h x) (γ x) θ s

end IGBlueprint.Lib.N28_2
