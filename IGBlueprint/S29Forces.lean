import IGBlueprint.ForceMeans
import IGBlueprint.Lib.N29_4Assembly

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 29.4. The dense sets may depend on the realization. At the
conclusion the formula itself supplies a simultaneous version of the
conditional mean on surviving tests. The simple-path alternative
does not assume local martingales or a quadratic variation. -/
theorem n29_4 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (hF : F.IsRightContinuous)
    (X : Ω → HalfPath) (hX : ∀ᵐ x ∂P, (X x).valid)
    (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    (q : ℝ) (hq : 0 < q) (hq' : q ≠ 4) (w : Word) (hw : w.legal)
    (d : Steps) (hd : d.valid) (b : ℝ) (hb : ∀ᶠ r in atTop, d.value r = b)
    (h : Ω → HField) (hh : GFF P h d.mean)
    (M : ChordMeans Ω) (hm : IsMeanProcess P F X h M)
    (S : Ω → Set ℝ≥0) (W : Ω → ℝ≥0 → ℝ) (n : Ω → ℝ≥0 → ℤ) (p : ℝ)
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ 0 ∈ S x ∧
      ∀ t ∈ S x, (X x).formula q w b t (W x t) (n x t * p) (M x t))
    (hp : AllowedShifts P F X w S W n p)
    (hc : GreenBrackets P F X M ∨
      (p = 0 ∧ ExteriorCovariance P F X h M ∧
        ∀ᵐ x ∂P, Function.Injective (X x).η ∧ (X x).driven (W x) ∧ S x = univ)) :
    ∃ Y : Ω → Stage, HasLawOn P Y (stageLaw q w) ∧
      ∃ N : ChordMeans Ω, IsMeanProcess P F X h N ∧
        ∀ᵐ x ∂P, (X x).collapse (Y x) ∧
          (∀ t ∈ S x, W x t = (Y x).W ((X x).cap t) ∧
            (0 < (X x).cap t → n x t = 0)) ∧
          ∀ t, (X x).formula q w b t ((Y x).W ((X x).cap t)) 0 (N x t) := by
  exact Lib.N29_4.n29_4_assembly P F hF X hX hA q hq hq' w hw d hd b hb h hh M hm S W n p hs hp hc

end IGBlueprint
