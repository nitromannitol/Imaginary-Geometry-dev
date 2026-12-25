import IGBlueprint.Lib.PrintedP5B7LineProof
import IGBlueprint.Lib.PrintedP5HeightMean

/-!
# IG IV, Theorem 1.7, part B, one line alone

`nor_line`: the law of every test given one whole line and its height, from `nor_line_of_mean` and `mean_of_height`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- **One line.** Every test given the whole line and its height is normal, with variance the Green covariance
off the line. -/
theorem nor_line {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U)
    {v : ℝ} {F : Fld b.U → OffRay} (hF : OffGraph b p u v F)
    {W : ArcRule} {N : ℝ → Fld b.U → ℤ} (hN : IsHeight b p v F W N)
    {T : ℕ → Fld b.U → ℝ} (hT : ∀ n, LineStop b F (T n))
    (hm : ∀ᵐ f ∂b.law, Monotone fun n => T n f)
    (he : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F f).size t ≤ T n f)
    (φ : Test b.U) (hφ : b.U = ⊤ → resonant (period p.q) φ) :
    AEStronglyMeasurable[readSigma b.law (lineRecord b F N)]
        (fun f => greenCov (points b.U \ offWhole (F f).sample) φ φ) b.law ∧
      NorZ b.law (readSigma b.law (lineRecord b F N)) univ (fun f => f φ)
        (fun f => greenCov (points b.U \ offWhole (F f).sample) φ φ) :=
  nor_line_of_mean hb hp hk h0 hu hF hN hT hm he
    (fun _ _ hS hM _ hq => mean_of_height hb hp hk h0 hu hF hN hS hM hq) φ hφ

end IGBlueprint.PrintedP5
