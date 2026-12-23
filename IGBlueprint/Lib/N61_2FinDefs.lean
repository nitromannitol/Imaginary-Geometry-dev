import IGBlueprint.S61JumpData
import IGBlueprint.Lib.N58_1FinDefs
import IGBlueprint.Lib.N49_3FinCrv

/-!
# Node 61.2: the statement, and the steps

Only one input is used: `Open35_3`. 47.2, 51.1, 58.1, 60.1 are not needed; of 58.1 only the proved step `ClearStep` is used, of 60.1 the
proved steps `ScreenStep`, `EarlyStep`, `EndStep`, `NestStep`.

The proof. `T` is the time of the full fusion, `W` the driver, `b` the word of the marks at the time `t`.
* The rest of the path after `t` is a radial path of the word `b` (`MarkovStep`). For a pole `e` which stays with the target up to the landing it is,
  up to a turn and marks of weight zero, the path to an interior target of a word in the half-plane (`WordStep`); this path agrees up to the
  landing with the chordal path to the pole, for which 61.1 holds (`JumpStep`). The pole may be moved a little (`MoveStep`), so countably many poles
  are enough (`LandStep`).
* `Land A w₀ g M` is the last chart in terms of angles (`ChartStep`): `A` lands at the angle `w₀ + ψ`, the pole is at `w₀ + g`.
* Near the fusion the last chart exists (`NearStep`, `TendStep`; the marks are missed by `ClearStep`).
* The accesses of the cut at `t` over visited original points have measure zero (`NullStep`), and a landing on the original boundary is a landing at
  such an access (`AccessStep`). The event is measurable (`HitMeas`), so it can be tested in the disintegration.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Fusion (clearCut closingSegment lastChart)
export IGBlueprint (radialTarget interiorTarget interiorGraph)
export IGBlueprint (targetBranch)
export IGBlueprint.Lib.N36_2Fin (Open35_3)

/-! ### The statement -/

section Rep

/-- **61.2**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K)
    (_hw : w.branching K) (_hu : u ∈ H),
    let P := w.field K
    let D := fun g => fusedAt K w g u
    (∀ᵐ g ∂P, (Fusion.past (D g)).finish ∈ half ∧ ∃ q : ℚ, lastChart (D g) (q : ℝ).toNNReal) ∧
    ∀ q : ℚ, let t := (q : ℝ).toNNReal
             Conditional P (fun g => (Fusion.r (D g)).past t) id (fun _ J =>
               ∀ N, circleNull N → ∀ᵐ g ∂J,
                 lastChart (D g) t → (closingSegment (D g) t).finish ∉ N)

end Rep

/-! ### The last chart in terms of angles -/

section Chart

/-- The path of the driver `W` up to the time `T`. -/
def arcW (W : Angle) (T : ℝ≥0) : Curve := Curve.ofFun fun v => pt (radialTip W ((T : ℝ) * v).toNNReal)

/-- `A` ends on the circle at the angle `w₀ + ψ`. Seen from the pole `w₀ + g` it jumps there over the points of `M`, which lie on the same side. -/
def Over (A : Curve) (w₀ g : ℝ) (M : Set Sph) : Prop := ∃ ψ : ℝ, A.finish = cpt (w₀ + ψ) ∧
  ((ψ ∈ Ioo 0 g ∧ (∃ η < ψ, ∀ φ ∈ Ioo 0 g, cpt (w₀ + φ) ∈ A.run '' Ico 0 1 → φ ≤ η) ∧ ∀ z ∈ M, ∃ φ ∈ Ioo 0 ψ, z = cpt (w₀ + φ)) ∨
    (ψ ∈ Ioo g fullTurn ∧ (∃ η > ψ, ∀ φ ∈ Ioo g fullTurn, cpt (w₀ + φ) ∈ A.run '' Ico 0 1 → η ≤ φ) ∧
      ∀ z ∈ M, ∃ φ ∈ Ioo ψ fullTurn, z = cpt (w₀ + φ)))

/-- The pole `w₀ + g` stays with the target, and `A` jumps over `M`. -/
structure Land (A : Curve) (w₀ g : ℝ) (M : Set Sph) : Prop where
  sub : A.trace ⊆ closure disc
  gap : g ∈ Ioo 0 fullTurn
  tog : availableTogether disc (pt 0) (cpt (w₀ + g)) A 1
  jump : Over A w₀ g M

/-- The last chart of the frozen statement, for a curve `A` which starts at `p`. -/
def Jump (A : Curve) (p : Sph) (I : Set Sph) : Prop := A.finish ∈ unitCircle ∧
  ∃ e ∈ unitCircle, ∃ F, StripChart F disc p e ∧ availableTogether disc (pt 0) e A 1 ∧
    ∃ s x, (A.map (InverseOn F (closure half))).skips s 1 x ∧
      ∀ z ∈ closure I, ∃ y : ℝ, F (realPt y) = z ∧ y ∈ s.ray ∧ s.sign*y < s.sign*x

/-- **The last chart in terms of angles.** -/
def ChartStep : Prop := ∀ (A : Curve) (w₀ : ℝ) (I : Set Sph), A.trace ⊆ closure disc →
  (Jump A (cpt w₀) I ↔ ∃ g, Land A w₀ g (closure I))

/-- **The pole may be moved a little.** -/
def MoveStep : Prop := ∀ (A : Curve) (w₀ g : ℝ) (M : Set Sph), Land A w₀ g M → ∀ᶠ g' in 𝓝 g, Land A w₀ g' M

end Chart

/-! ### The law of the landing -/

section Law

open IGBlueprint.Lib.N35_2Fin (Cls)

/-- **A word in the half-plane for a word on the circle and a pole.** The three marks which are added have weight zero. -/
def WordStep : Prop := ∀ (K ε : ℝ) (a b : CircleWord) (g : ℝ), narrow K → 0 < ε → Cls a ε b → a.total = K - 6 → (∀ i, b.offset i = 0) →
  (∀ i, b.gap i ∈ Ioo 0 fullTurn) → g ∈ Ioo 0 fullTurn → (∀ i, b.gap i ≠ g) →
    ∃ (w : Word) (u : ℂ), w.branching K ∧ u ∈ H ∧ 2 * u.arg = fullTurn - g ∧
      (∀ x ∈ w.marks, x ≠ 0 → ∃ i, roundIn u (realPt x) = cpt (b.v i + (2 * u.arg - b.w))) ∧
      (radial K 0 (w.circular K u)).map Radial.W = (radial K 0 b).map (fun r t => r.W t + (2 * u.arg - b.w))

/-- **61.1 for an interior target.** The pole is the closing. -/
def JumpStep : Prop := Open35_3 → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ N, circleNull N →
  ∀ᵐ h ∂w.field K, ∀ T M, let A := arcW (radialTarget K w u h).W T
    Land A (2 * u.arg) (fullTurn - 2 * u.arg) M → (∀ x ∈ w.marks, x ≠ 0 → roundIn u (realPt x) ∈ M) → A.finish ∉ N

/-- **The landing over the marks avoids a null set**, for a driver with the law of the word `b`. -/
def LandStep : Prop := Open35_3 → ∀ (K ε : ℝ) (a b : CircleWord), narrow K → 0 < ε → Cls a ε b → a.total = K - 6 →
  (∀ i, b.offset i = 0) → (∀ i, b.gap i ∈ Ioo 0 fullTurn) → ∀ (J : Measure HField) (f : HField → Angle), IsProbabilityMeasure J →
    HasLawOn J f ((radial K 0 b).map Radial.W) → (∀ᵐ g ∂J, Continuous (f g)) → ∀ N, circleNull N →
      ∀ᵐ h ∂J, ∀ T g M, let A := arcW (f h) T
        Land A b.w g M → (∀ i, cpt (b.v i) ∈ M) → A.finish ∉ N

/-- **The rest of the path after a fixed time.** Under the conditional law the past is fixed. -/
def MarkovStep : Prop := Open35_3 → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∃ ε > 0, ∀ t : ℝ≥0,
  Conditional (w.field K) (fun g => (radialTarget K w u g).past t) id fun _ J => IsProbabilityMeasure J ∧
    ∃ b, Cls (w.circular K u) ε b ∧ (∀ᵐ g ∂J, (radialTarget K w u g).atCut (w.circular K u) t = b) ∧
      (∃ W₀ : Angle, ∀ᵐ g ∂J, Continuous (radialTarget K w u g).W ∧ ∀ s ≤ t, (radialTarget K w u g).W s = W₀ s) ∧
      HasLawOn J (fun g => ((radialTarget K w u g).rest t).W) ((radial K 0 b).map Radial.W)

end Law

/-! ### Near the fusion -/

section Near

open IGBlueprint.Lib.N49_3Fin (Run toH)

/-- The time `t` is shortly before the full fusion, and off the contacts of the marks. In a window which contains the fusion time the driver
moves little and the gaps stay on one side. -/
def Near (a : CircleWord) (r : Radial) (t : ℝ≥0) : Prop :=
  0 < t ∧ t < r.firstFull a ∧ (∀ i, r.gap a i t ∈ Ioo 0 fullTurn) ∧ ∃ n : ℕ, r.firstFull a ≤ t + 1 / ((n : ℝ≥0) + 6) ∧
    (∀ v ≤ 1 / ((n : ℝ≥0) + 6), |r.W (t + v) - r.W t| ≤ π / 16) ∧
      ((∀ v ≤ 1 / ((n : ℝ≥0) + 6), ∀ i, r.gap a i (t + v) ≤ 3 * π / 4) ∨ ∀ v ≤ 1 / ((n : ℝ≥0) + 6), ∀ i, 5 * π / 4 ≤ r.gap a i (t + v))

/-- **Near the fusion the last chart exists** (deterministic). -/
def NearStep : Prop := ∀ (a : CircleWord) (r : Radial) (q : ℚ), a.data ≠ [] → (∀ i, a.offset i = 0) → (∀ t, Monotone fun i => r.gap a i t) →
  Run a r → N58_1Fin.Clear a r → let t := (q : ℝ).toNNReal
    Near a r t → (r.spanAt a t).Nonempty ∧ ∃ g, Land ((r.rest t).arc (r.firstFull a - t)) (r.W t) g (closure (cpt '' r.spanAt a t))

/-- **Such times come up to the fusion** (deterministic). -/
def TendStep : Prop := ∀ (a : CircleWord) (r : Radial), Run a r → ∃ s < r.firstFull a,
  (∀ t, s < t → t < r.firstFull a → (∀ i, r.gap a i t ∈ Ioo 0 fullTurn) → Near a r t) ∧
    ∀ s' < r.firstFull a, ∃ q : ℚ, s' < (q : ℝ).toNNReal ∧ (q : ℝ).toNNReal < r.firstFull a ∧ ∀ i, r.gap a i (q : ℝ).toNNReal ∈ Ioo 0 fullTurn

/-- The accesses of the domain at the time `t` over the closing and over the visited original boundary points. -/
def Acc (u : ℂ) (r : Radial) (t : ℝ≥0) : Set Sph := {z | ∃ θ : ℝ, z = cpt θ ∧ (toH u (r.inv t (cis θ)) = pole ∨
  (toH u (r.inv t (cis θ)) ∈ frontier half ∧ toH u (r.inv t (cis θ)) ∈ ((r.arc t).map (diskToHalf u)).trace))}

/-- The path is at the time `T` at the closing, or at an original boundary point which was visited up to the time `t`. -/
def Hit (u : ℂ) (r : Radial) (T t : ℝ≥0) : Prop := toH u (r.tip T) = pole ∨
  (toH u (r.tip T) ∈ frontier half ∧ toH u (r.tip T) ∈ ((r.arc t).map (diskToHalf u)).trace)

/-- **These accesses have measure zero.** -/
def NullStep : Prop := Open35_3 → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ t : ℝ≥0, ∀ᵐ g ∂w.field K,
  t < Fusion.time (fusedAt K w g u) → circleNull (Acc u (radialTarget K w u g) t)

/-- **A landing on the original boundary** is a landing at such an access. -/
def AccessStep : Prop := Open35_3 → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K,
  let r := radialTarget K w u g
  let T := r.firstFull (w.circular K u)
  (toH u (r.tip T) ∈ frontier half → ∃ s < T, ∀ t, s < t → t < T → Hit u r T t) ∧
    ∀ t < T, ((r.rest t).arc (T - t)).finish ∈ unitCircle → Hit u r T t → ((r.rest t).arc (T - t)).finish ∈ Acc u r t

/-- **The event is measurable.** -/
def HitMeas : Prop := Open35_3 → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ t : ℝ≥0,
  NullMeasurableSet {g : HField | let r := radialTarget K w u g
    Near (w.circular K u) r t ∧ Hit u r (r.firstFull (w.circular K u)) t} (w.field K)

end Near

end IGBlueprint.Lib.N61_2Fin
