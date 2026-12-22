import IGBlueprint.Lib.N35_3FinDetPole
import IGBlueprint.Lib.N35_3FinDetClrB
import IGBlueprint.Lib.N35_3FinTop
import IGBlueprint.Lib.N35_3FinZerOpen
import IGBlueprint.Lib.N35_3TurnWord

/-!
# Node 35.3: the chordal branch and a radial branch, through far interior targets

The chordal branch is compared only at the launch, with the radial branches to interior targets which tend
to infinity.
* `ChordLaunch35`: the chordal branch and the branch to `v` agree while the latter stays in a half disc at `0`
  which is small against `v`.
* `DiskFollow35`: the branch to `u` passes through every cut of the branch to `v` at which the two targets are together.
A cut of the branch to `u` which keeps a half disc at infinity lies on the branches to all far targets by the second
statement, and on the chordal branch by the first one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

/-- The chordal branch and the branch to `v` agree at the launch, as long as the latter stays in the half disc of
radius `R/2`. The number `e` is an auxiliary pole which is not a mark.

Test. The marks in the disc of radius `3R` are force points of both branches with the same weights; `v`, `e` and
infinity are outside. The merged sums of a branching word are above `-2`, so there is one continuation at every mark. -/
def ChordLaunch35 : Prop :=
  ∀ (K : ℝ) (w : Word) (_ : 4 < K) (_ : w.branching K) (v : ℂ) (_ : v ∈ H) (_ : interiorGraph K w v)
    (e R : ℝ) (_ : 0 < R) (_ : 3*R < e) (_ : e ∉ w.marks) (_ : 8*R < ((e:ℂ)*v/(e-v)).im),
    ∀ᵐ h ∂w.field K, let r := radialTarget K w v h
      ∀ q : ℝ≥0, (∀ s ≤ q, ∃ ζ : ℂ, diskToHalf v (pt (r.tip s)) = pt ζ ∧ ‖ζ‖ ≤ R/2) →
        ∃ t ∈ unitInterval, (graphPath K w h).part 0 t = radialCut35 r v q

/-- The branch to `u` passes through the cuts of the branch to `v` at which the targets are together. -/
def DiskFollow35 : Prop :=
  ∀ (K : ℝ) (w : Word) (_ : 4 < K) (_ : w.branching K) (v u : ℂ) (_ : v ∈ H) (_ : u ∈ H) (_ : u ≠ v)
    (_ : interiorGraph K w v) (_ : interiorGraph K w u),
    ∀ᵐ h ∂w.field K, let r := radialTarget K w v h
      ∀ q : ℝ≥0, (u-v)/(u-star v) ∈ r.dom q →
        ∃ s ∈ unitInterval, (interiorTarget K w u h).part 0 s = radialCut35 r v q

/-- Every interior target of a branching word has its graph. -/
theorem interiorGraph_all35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K) (u : ℂ) (hu : u ∈ H) :
    interiorGraph K w u := by
  have h0 : 0 < K := by linarith
  have ha := circular35 K w hK hw u hu
  have hv := (reader35 K h0).2 (w.diskConstant K u) (w.circular K u) ha.1
  have hd := diskPair35 K w hK hw u hu ha hv
  have ht : -2 < (w.circular K u).total := by rw [ha.2.1]; linarith
  have h2 := n35_2 K 0 (w.diskConstant K u) (w.circular K u) h0 ha.1 ht
  have hr := transfer35 K h0 (w.circular K u) ha.1 (w.diskConstant K u)
    (w.field K) (radialTarget K w u) (diskTargetField K u) hd.2 h2.1
    (fun h => h2.2 (by rw [ha.2.1]; linarith))
  exact ⟨ha.1, ha.2.1, ha.2.2, hd.1, hd.2, hr.mono fun h hh => ⟨hh.1, hh.2.1, hh.2.2.1⟩⟩

/-- A cut of a branch at a parameter before the target is a cut at a finite radial time. -/
theorem finiteParam35 {r : Radial} (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    {v : ℂ} (hv : v ∈ H) {t : ℝ} (ht : t ∈ unitInterval)
    (hvB : pt v ∉ ((r.path.map (diskToHalf v)).part 0 t).trace) :
    ∃ τ : ℝ≥0, (r.path.map (diskToHalf v)).part 0 t = radialCut35 r v τ := by
  obtain ⟨hm, hc⟩ := map_path35 r hr v hv
  obtain ⟨φ, hmo, hsur, hφ⟩ := N5_2Fin.exists_clock hc
  obtain ⟨x, hx⟩ := hsur ⟨t, ht⟩
  have htx : (φ x : ℝ) = t := by rw [hx]
  have hpart : (r.path.map (diskToHalf v)).part 0 t
      = Curve.ofFun (fun s => diskToHalf v (diskPath35 r ((x:ℝ) * s))) := by
    rw [hm, ← htx, part_zero_ofFun35 hc hmo hsur hφ x]
    rfl
  have hGc : ContinuousOn (fun s => diskToHalf v (diskPath35 r ((x:ℝ) * s))) unitInterval :=
    hc.comp (continuous_const.mul continuous_id).continuousOn
      fun s hs => ⟨mul_nonneg x.2.1 hs.1, mul_le_one₀ x.2.2 hs.1 hs.2⟩
  have hx1 : (x:ℝ) < 1 := by
    refine lt_of_le_of_ne x.2.2 fun h => hvB ?_
    rw [hpart, N5_2.trace_ofFun hGc]
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    show diskToHalf v (diskPath35 r ((x:ℝ) * 1)) = pt v
    rw [mul_one, h, diskPath35, if_neg (lt_irrefl _), diskToHalf_zero35]
  have h1x : 0 < 1 - (x:ℝ) := by linarith
  refine ⟨((x:ℝ)/(1-x)).toNNReal, ?_⟩
  have hτr : ((((x:ℝ)/(1-x)).toNNReal : ℝ≥0) : ℝ) = (x:ℝ)/(1-x) :=
    Real.coe_toNNReal _ (div_nonneg x.2.1 h1x.le)
  rw [hpart, (radialCut_eq35 r hr v hv _).2, hτr]
  have e : (x:ℝ)/(1-x)/(1 + (x:ℝ)/(1-x)) = x := by
    have : 1 + (x:ℝ)/(1-x) = 1/(1-x) := by field_simp; ring
    rw [this]
    field_simp
  rw [e]

end IGBlueprint.Lib.N35_3
