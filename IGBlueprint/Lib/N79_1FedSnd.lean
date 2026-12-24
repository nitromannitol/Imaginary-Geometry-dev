import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.N79_1ForceWord

/-!
# Node 79.1: `follows_edge` for either line

`FollowsEdgeAt s`: the text of `QLines.follows_edge` for the line `s` (`false` the first one, from the driver; `true` the second one, from the force).
The kernel `L`, the constant `refC p`, the disk field and its reading `toCollar` are the same for both. Only the word of the path changes:

* `refWordAt p I true = forceWord w v p.right p.left`: the path starts at the mark `v = refForce I`, with the weights `p.right` and `p.left` next to it and the weight 2 at the tip `w`.
* `RefLineAt I x r true A`: as `RefLine`, with the start `I.start true`. The clause that the line continues the stub is asked for the first line only.

`followsEdgeAt_false`: for `s = false` this is the statement of the other group. `refWordAt_harmonic`, `refWordAt_strength`: the mean and the insertion of the disk field are the same
for both words, so `L (refWordAt p I true)` has the disk field of the first reference (`refLaw`). `const_right`: the constant which makes the path of `forceWord` a line of angle 0
is `refC p + p.d`; so for the field with the constant `refC p` it is the line of angle `p.d / χ = pathAngle p true`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1F

/-- The word of the reference path of the line `s`. -/
def refWordAt (p : PairParameters) (I : AnnularCut) (s : Bool) : CircleWord :=
  if s then forceWord ((refRay I).w I.time) (refForce I) p.right p.left else refWord p I

/-- What the curve `A` has to do with the radial path `r`, for the line `s`. -/
def RefLineAt (I : AnnularCut) (x : ℝ) (r : Radial) (s : Bool) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start s ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base ∧
    A.finish ∈ QLines.level x ∧ A.firstTime (QLines.level x) = 1 ∧
    (s = false → ∃ e : PlaneRay, e.U = glued I r ∧ e.generated ∧ I.stub = e.prefixTo I.time ∧
      ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t) ∧ RefPath I x r A

/-- **`follows_edge` for the line `s`.** -/
def FollowsEdgeAt (s : Bool) : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
    ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L →
    ∀ᵐ y ∂L (refWordAt p I s), ∀ A : Curve, RefLineAt I x y.1 s A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base →
      ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
        ((t = 0 ∧ a = 0 ∧ y = if s then I.force else I.driver) ∨ (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
        ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p s)).ready ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.edgeLine p s c ε y h)

theorem refLineAt_false {I : AnnularCut} {x : ℝ} {r : Radial} {A : Curve} : RefLineAt I x r false A ↔ RefLine I x r A := by
  simp only [RefLineAt, RefLine, forall_const]

/-- **For the first line it is the statement of the other group.** -/
theorem followsEdgeAt_false : FollowsEdgeAt false ↔ QLines.FollowsEdgeStep := by
  simp only [FollowsEdgeAt, QLines.FollowsEdgeStep, refLineAt_false, refWordAt, Bool.false_eq_true, ite_false]

/-! ### The two words have one disk field -/

variable (p : PairParameters) (I : AnnularCut)

theorem weights : p.right + p.left + 2 = p.ρ := by unfold PairParameters.ρ; ring

theorem refWordAt_harmonic (s : Bool) (C : ℝ) : (refWordAt p I s).harmonic p.q C = (refWord p I).harmonic p.q C := by
  cases s
  · rfl
  · show (forceWord ((refRay I).w I.time) (refForce I) p.right p.left).harmonic p.q C = _
    rw [forceWord_harmonic, weights]; rfl

theorem refWordAt_strength (s : Bool) : (refWordAt p I s).strength p.q = (refWord p I).strength p.q := by
  cases s
  · rfl
  · show (forceWord ((refRay I).w I.time) (refForce I) p.right p.left).strength p.q = _
    have h : (refWord p I).total = p.ρ := Fin.sum_univ_one _
    unfold CircleWord.strength
    rw [forceWord_total, h, ← weights p]; ring

/-- The weights next to the second line are admissible. -/
theorem weights_gt (hp : p.good) : -2 < p.right ∧ -2 < p.left := by
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have h1 := div_pos hp.2.1 hl
  have h2 := div_pos (sub_pos.2 hp.2.2) hl
  unfold PairParameters.right PairParameters.left
  constructor <;> linarith

theorem refWordAt_ordered (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (s : Bool) : (refWordAt p I s).ordered := by
  cases s
  · exact ref_ordered p I hp hI hs ht
  · have h := (ref_force_mem hI ht).2 hs
    exact forceWord_ordered ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **The disk field of both references has one law.** -/
theorem snd_law (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {L : CircleWord → Measure DiskPair}
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (s : Bool) : (L (refWordAt p I s)).map Prod.snd = refLaw p I := by
  rw [(hL.2 _ (refWordAt_ordered p I hp hI hs ht s)).1.2, refWordAt_harmonic]; rfl

/-- The heights of the word `forceWord w v α β` next to its start are `π χ / 2 + λ (1 + α)` and `π χ / 2 - λ (1 + β)` for the constant `π χ / 2 + λ (1 + (α - β) / 2)`.
For the weights of the second line this constant is `refC p + p.d`. -/
theorem const_right (hp : p.good) : π * chi p.q / 2 + lam p.q * (1 + (p.right - p.left) / 2) = refC p + p.d := by
  have hl : lam p.q ≠ 0 := by unfold lam; exact (div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)).ne'
  unfold refC PairParameters.ρ PairParameters.right PairParameters.left
  field_simp
  ring

end IGBlueprint.Lib.N79_1FedSnd
