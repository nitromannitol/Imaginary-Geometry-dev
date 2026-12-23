import IGBlueprint.S33AreaData
import IGBlueprint.S35FusionData

/-!
# Node 33.1: the separate steps

Statements of the steps, each a `def … : Prop`. `P = paired K w`, `x = (c, h)`, with `8 ≤ K` and `w` filling.

* `Fills19_2`, `Reverses19_3`: the frozen statements of 19.2 and 19.3 (only the last clause of 33.1 uses 19.3).
* `HoleStep`: no holes, and the pole is visited only at time `1` (uses 19.2).
* `BoundaryStep`: target change at a real point, jointly with the field (free of §19).
* `CircularStep`: the circular word is legal, of total `K - 6` and strength `0` (algebra).
* `InteriorStep`: **the hard step**. The chord up to its first visit of an interior point `u` is the radial path of the
  transported field: a radial path `R x` has with it the law `diskK`, and its trace is the chord.
* `FieldStep`: the filling chord determines the field (uses 19.2).
* `ChartStep`: reading curves and fields in the chart `f` loses nothing (no probability).
* `AreaStep`: the multiple points are null, every time interval covers a positive area (uses 19.2).
* `TransportStep`, `ClockStep`, `ReadStep`, `RevStep`: deterministic facts on the area clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The frozen statement of 19.2. -/
def Fills19_2 : Prop :=
  ∀ (K : ℝ) (_ : 8 ≤ K) (w : Word) (_ : w.filling K) (U : Region) (x y : Sph) (f : SphereMap) (_ : StripChart f U x y),
    ∀ᵐ c ∂chordIn f K w, c.trace = closure U

/-- The frozen statement of 19.3. -/
def Reverses19_3 : Prop :=
  ∀ (K : ℝ) (_ : 8 ≤ K) (w : Word) (_ : w.filling K) (_ : w.nonneg) (U : Region) (x y : Sph) (f : SphereMap)
    (_ : StripChart f U x y), backwards (chordIn f K w) = chordIn (f ∘ exchange) K (w.complement K)

/-- **Step 1: no holes.** -/
def HoleStep : Prop :=
  Fills19_2 → ∀ {K : ℝ} {w : Word}, 8 ≤ K → w.filling K →
    ∀ᵐ c ∂chordal K w, c.noHoles ∧ c.times pole = {1}

/-- **Step 2: the target change at a real point.** -/
def BoundaryStep : Prop :=
  ∀ {K : ℝ} {w : Word}, 8 ≤ K → w.filling K → ∀ e : ℝ, e ≠ 0 →
    (w.retarget K e).legal ∧
    HasLawOn (paired K w) (fun x => ((x.1.through {realPt e}).map (targetMap (-e)), targetField K e x.2))
      (paired K (w.retarget K e))

/-- **Step 3: the circular word.** -/
def CircularStep : Prop :=
  ∀ {K : ℝ} {w : Word}, 8 ≤ K → w.filling K → ∀ u ∈ H,
    (w.circular K u).legal ∧ (w.circular K u).total = K - 6 ∧ (w.circular K u).strength K = 0

/-- The chord seen from the interior point `u` is a radial path, jointly with the field. -/
def SeenFrom (K : ℝ) (w : Word) (u : ℂ) : Prop :=
  ∃ R : Curve × HField → Radial,
    HasLawOn (paired K w) (fun x => (R x, diskTargetField K u x.2)) (diskK K 0 (w.diskConstant K u) (w.circular K u)) ∧
    ∀ᵐ x ∂paired K w, x.1.through {pt u} = (R x).path.map (diskToHalf u)

/-- **Step 4: the target change at an interior point.** -/
def InteriorStep : Prop :=
  Fills19_2 → ∀ {K : ℝ} {w : Word}, 8 ≤ K → w.filling K → ∀ u ∈ H, SeenFrom K w u

/-- **Step 5: the filling chord determines the field.** -/
def FieldStep : Prop :=
  Fills19_2 → ∀ {K : ℝ} {w : Word}, 8 ≤ K → w.filling K → Recovers (paired K w) Prod.fst Prod.snd

/-- **Step 6: nothing is lost in the chart.** -/
def ChartStep : Prop :=
  ∀ (K : ℝ) (U : Window) (x y : Sph) (f : SphereMap), StripChart f (onSphere U) x y →
    (∃ g : Curve → Curve, Measurable g ∧ ∀ c : Curve, c.trace ⊆ closure half → g (c.map f) = c) ∧
    ∀ a, Lift (points U) (localCoord (InverseOn f half)) a →
      Measurable (fieldIn U f a K) ∧ ∃ B : Fld U → HField, Measurable B ∧ ∀ h, B (fieldIn U f a K h) = h

/-- The multiple points are null and every time interval covers a positive area. -/
def Grows (U : Window) (c : Curve) : Prop :=
  volume (points U ∩ pt ⁻¹' c.multiple) = 0 ∧
    ∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < volume (points U ∩ pt ⁻¹' (c.run '' Icc a b))

/-- **Step 7: the area grows.** -/
def AreaStep : Prop :=
  Fills19_2 → ∀ {K : ℝ} {w : Word}, 8 ≤ K → w.filling K → ∀ᵐ c ∂chordal K w, Grows hWin c

/-- **Step 8: the growth in the chart.** -/
def TransportStep : Prop :=
  ∀ (U : Window) (x y : Sph) (f : SphereMap), StripChart f (onSphere U) x y →
    ∀ c : Curve, c.trace ⊆ closure half → Grows hWin c → Grows U (c.map f)

/-- **Step 9: the area clock.** -/
def ClockStep : Prop :=
  ∀ U : Window, Bornology.IsBounded (points U) → (points U).Nonempty → ∀ c : Curve, onSphere U ⊆ c.trace → Grows U c →
    ∃! a, areaClock U c a

/-- **Step 10: the area parametrization is measurable.** -/
def ReadStep : Prop :=
  ∀ U : Window, Bornology.IsBounded (points U) → (points U).Nonempty → ∀ μ : Measure Curve,
    (∀ᵐ c ∂μ, onSphere U ⊆ c.trace ∧ Grows U c) → AEMeasurable (areaPath U) μ

/-- **Step 11: the clock of the reversed curve.** -/
def RevStep : Prop :=
  ∀ (U : Window) (c : Curve), (∃! a, areaClock U c a) → ∀ t, areaPath U c.rev t = areaPath U c (areaLength U - t)

end IGBlueprint.Lib.N33_1Fin
