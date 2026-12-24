import IGBlueprint.Lib.N56_7FinPair
import IGBlueprint.Lib.N56_7FinRad

/-!
# Node 56.11: variance restriction in the disk simplicity test: the steps and their assembly

No open input is used; 55.1 is not needed. The interior point of multiplicity two comes from the chord:

* `OpenStep`: for `avoid q ≤ ρ` the gap is open at all positive times, from every start.
* `SimpleStep`: for `q ≤ 4` and `avoid q ≤ ρ` the disk path is simple and inside the disk after the start.
* `CircStep`: for `4 < K < 8`, `avoid K ≤ ρ` the original circle is met in dimension `2 - 8 / K` (38.3).
* `ChordStep`: a chord with two weights above the critical one has no triple point, does not come back to `0`, and has double points in the
  open half-plane at every distance from `0`.
* `PairStep`: the same read from the driver, in time (`Dbl`).
* `AliveStep` (deterministic): while the gap is open some circle point is alive up to every finite time. So half-plane windows
  see the disk path on every finite time interval.
* `WindowStep`: from these to the disk path (`DiskTwo`).
* `CountStep` (deterministic): the level two of the path in the open disk is not empty.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_11Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_1Fin (Many)
open IGBlueprint.Lib.N38_3Fin (Pair Live)
open IGBlueprint.Lib.N38_6Fin (Vis)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- The gap to the force is open at all positive times. -/
def Opn (r : Radial) : Prop := ∀ t > 0, r.oneGap t ∈ Ioo 0 fullTurn

/-- The disk path has a double point off the centre, and no triple point, in the open disk. -/
structure DiskTwo (W : Angle) : Prop where
  some : ∃ z ∈ D, z ≠ 0 ∧ Vis W 2 z
  none : ∀ z ∈ D, ¬ Vis W 3 z

/-- The visits of a chord. -/
structure Twice (c : Curve) : Prop where
  three : ∀ z, ¬ Many c 3 z
  zero : ¬ Many c 2 (pt 0)
  near : ∀ R > 0, ∃ z ∈ H, ‖z‖ < R ∧ Many c 2 (pt z)

/-- The same for the trace of a driver `w`, in time. -/
def Dbl (w _u : ℝ≥0 → ℝ) : Prop :=
  ∃ η : ℝ≥0 → ℂ, IsGeneratingTrace w ⊤ η ∧ Continuous w ∧
    (∀ s t u : ℝ≥0, s < t → t < u → η s = η t → η t = η u → False) ∧
    ∀ T > 0, ∃ s t : ℝ≥0, s < t ∧ t ≤ T ∧ η s = η t ∧ 0 < (η s).im

def OpenStep : Prop := ∀ q ρ μ w v : ℝ, 0 < q → -2 < ρ → avoid q ≤ ρ → v ∈ Icc (0 : ℝ) (2 * π) →
  ∀ᵐ a ∂OneRadial q ρ μ w v, Opn a

def SimpleStep : Prop := ∀ q ρ μ w v : ℝ, ordinary q → avoid q ≤ ρ → v ∈ Icc (0 : ℝ) (2 * π) →
  ∀ᵐ a ∂OneRadial q ρ μ w v, a.path.Simple ∧ a.path.openTrace ⊆ disc

def CircStep : Prop := ∀ K ρ μ w v : ℝ, narrow K → avoid K ≤ ρ → sidedStart v →
  ∀ᵐ a ∂OneRadial K ρ μ w v, dimH (a.path.finiteTrace ∩ a.original) = ENNReal.ofReal (2 - 8 / K)

def ChordStep : Prop := ∀ K l r : ℝ, narrow K → crit K < l → crit K < r → ∀ᵐ c ∂adjLaw K l r, Twice c

def PairStep : Prop := ∀ K ρ : ℝ, narrow K → crit K < ρ → (∀ᵐ c ∂adjLaw K 0 ρ, Twice c) → Pair K ρ Dbl

/-- A force line which starts at the full turn and stays strictly on one side of the driver leaves living points. -/
def AliveStep : Prop := ∀ W V : ℝ≥0 → ℝ, Continuous W → Continuous V → V 0 = W 0 + 2 * π → (∀ t > 0, V t - W t ∈ Ioo 0 (2 * π)) →
  (∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ => V s.toNNReal) (Real.cot ((V t.toNNReal - W t.toNNReal) / 2)) t) →
    ∀ T : ℝ, 0 ≤ T → ∃ a, Live W a T

def WindowStep : Prop := OpenStep → AliveStep → ∀ K ρ μ w v : ℝ, narrow K → avoid K ≤ ρ → sidedStart v → Pair K ρ Dbl →
  ∀ᵐ a ∂OneRadial K ρ μ w v, DiskTwo a.W

def CountStep : Prop := ∀ a : Radial, AllGen a.W → Tendsto a.tip atTop (𝓝 0) → DiskTwo a.W →
  ({z ∈ D \ {0} | a.path.visits (pt z) = 2}).Nonempty

/-- The statement of the node, with the two definitions `openGap` and `exactLevel` written out. -/
def Target : Prop := ∀ μ w : ℝ,
  (∀ q ρ : ℝ, ordinary q → avoid q ≤ ρ → ∀ v ∈ Icc 0 fullTurn,
    ∀ᵐ a ∂OneRadial q ρ μ w v, Opn a ∧ a.path.Simple ∧ a.path.openTrace ⊆ disc) ∧
  ∀ v, sidedStart v → ∀ᵐ a ∂OneRadial 6 2 μ w v,
    Opn a ∧ dimH (a.path.finiteTrace ∩ a.original) = ENNReal.ofReal (2/3) ∧
    ({z ∈ D \ {0} | a.path.visits (pt z) = 2}).Nonempty

/-- **The assembly.** -/
theorem assembly (h1 : OpenStep) (h2 : SimpleStep) (h3 : CircStep) (h4 : ChordStep) (h5 : PairStep) (h6 : AliveStep)
    (h7 : WindowStep) (h8 : CountStep) : Target := by
  intro μ w
  refine ⟨fun q ρ hq ha v hv => ?_, fun v hv => ?_⟩
  · have hρ : -2 < ρ := by have := hq.1; unfold avoid at ha; linarith
    filter_upwards [h1 q ρ μ w v hq.1 hρ ha hv, h2 q ρ μ w v hq ha hv] with a a1 a2 using ⟨a1, a2⟩
  · have hx := (show v ∈ Icc (0 : ℝ) (2 * π) from by
      have := Real.pi_pos
      rcases hv with rfl | rfl
      · exact ⟨by unfold fullTurn; positivity, le_rfl⟩
      · exact ⟨le_rfl, by positivity⟩)
    have hK : narrow 6 := ⟨by norm_num, by norm_num⟩
    have ha : avoid 6 ≤ 2 := by unfold avoid; norm_num
    have hc : crit 6 < 2 := by unfold crit; norm_num
    have h0 : crit 6 < 0 := by unfold crit; norm_num
    filter_upwards [h1 6 2 μ w v (by norm_num) (by norm_num) ha hx, h3 6 2 μ w v hK ha hv,
      h7 h1 h6 6 2 μ w v hK ha hv (h5 6 2 hK hc (h4 6 0 2 hK h0 hc)),
      N23_1Fin.ae_allGen (μ := μ) (w := w) (by norm_num : (0 : ℝ) < 6) (by norm_num : (-2 : ℝ) < 2) hx,
      (N20_1.n20_1_from_planeLaw 6 2 μ (by norm_num) (by norm_num) (N20_0.exists_planeLaw (by norm_num) (by norm_num))).1 w v hx]
      with a a1 a2 a3 a4 a5
    refine ⟨a1, ?_, h8 a a4 a5.1 a3⟩
    rw [a2]; norm_num

end IGBlueprint.Lib.N56_11Fin
