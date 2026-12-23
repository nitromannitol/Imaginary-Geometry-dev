import IGBlueprint.Lib.N35_3FinZerDefs

/-!
# Node 35.3: the change of target at a common cut, explicit form

An automorphism of the disk is written `d ↦ cis θ (d+c)/(1+c̄d)`, with the branch `θ - 2 arg(1+c̄d)` of the
argument of its derivative. The same real number `θ` lifts the action on the angles of the marks, so the
pair `(θ,c)` determines the new word. This makes the new word a measurable function of the old word.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib

/-- The automorphism of the disk with `0 ↦ cis θ * c` and derivative argument `θ` at `0`. -/
def mob35 (θ : ℝ) (c : ℂ) : ℂ → ℂ := fun d => cis θ * ((d + c)/(1 + star c * d))

/-- The branch of `arg (mob35 θ c)'` with value `θ` at `0`. -/
def marg35 (θ : ℝ) (c : ℂ) : ℂ → ℝ := fun d => θ - 2*(1 + star c * d).arg

/-- The inverse of `mob35 θ c` on the circle, on lifted angles. It is increasing and commutes with `2π`. -/
def lift35 (θ : ℝ) (c : ℂ) (x : ℝ) : ℝ := x - θ - 2*(1 - star c * cis (x-θ)).arg

/-- The word `a` seen through `mob35 θ c`: same weights and turns, all angles moved by `lift35 θ c`. -/
def pull35 (θ : ℝ) (c : ℂ) (a : CircleWord) : CircleWord :=
  ⟨lift35 θ c a.w, a.data.map fun x => (lift35 θ c x.1, x.2)⟩

/-- The constant of the disk word does not depend on the target. -/
def DiskConst35 : Prop :=
  ∀ (K : ℝ) (w : Word), 4 < K → w.legal → ∀ v ∈ H, ∀ u ∈ H, w.diskConstant K u = w.diskConstant K v

/-- The change of target at a common cut. The two charts differ by an automorphism of the disk
which carries the lifted angles of the tip and of every mark, the field, and the inverse maps.
At `p = σ = 0` one has `θ = 2 arg (1 - (u-v)/(u-star v))`. -/
def RebaseLift35 : Prop :=
  ∀ (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (v u : ℂ) (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v)
    (hiv : interiorGraph K w v) (hiu : interiorGraph K w u),
    ∀ᵐ h ∂w.field K, let r := radialTarget K w v h
      let r2 := radialTarget K w u h
      ∀ p σ : ℝ≥0, (u-v)/(u-star v) ∈ r.dom p → radialCut35 r2 u σ = radialCut35 r v p →
      ∃ θ : ℝ, ∃ c ∈ D,
        r2.atCut (w.circular K u) σ = pull35 θ c (r.atCut (w.circular K v) p) ∧
        mob35 θ c 0 = r.g p ((u-v)/(u-star v)) ∧
        r2.rechart ((w.circular K u).strength K) (chi K) 0 σ (diskTargetField K u h) =
          coordField dWin (mob35 θ c) (marg35 θ c) (chi K)
            (r.rechart ((w.circular K v).strength K) (chi K) 0 p (diskTargetField K v h)) ∧
        ∀ d ∈ closure D, diskToHalf u (pt (r2.inv σ d)) = diskToHalf v (pt (r.inv p (mob35 θ c d)))

/-- Two radial branches of one field agree near the start, seen from the targets `0` and `mob35 θ c 0`. -/
def ZeroLift35 : Prop :=
  ∀ (K : ℝ) (hK : 4 < K) (a : CircleWord) (C : ℝ) (θ : ℝ) (c : ℂ) (hc : c ∈ D)
    (ha : a.legal) (hat : a.total = K-6)
    (F : DiskField → Radial) (hF : DiskVersion K 0 C (pull35 θ c a) F),
    ∀ᵐ x ∂diskK K 0 C a, let r' := F (coordField dWin (mob35 θ c) (marg35 θ c) (chi K) x.2)
      ∀ q' : ℝ≥0, (∀ y ∈ D, y ∉ x.1.dom q' → ‖y - cis a.w‖ < (1 - ‖c‖)/50) →
        ∃ s' ∈ unitInterval, (r'.path.map (sphT35 (mob35 θ c))).part 0 s' =
          Curve.ofFun fun s => pt (x.1.tip ((q':ℝ)*s).toNNReal)

end IGBlueprint.Lib.N35_3
