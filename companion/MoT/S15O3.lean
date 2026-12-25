import MoT.S15O3D
import MoT.S15O3F

/-!
# 15.O3: the sampled fields are in `H^{-1/8}_loc` (`21-thin` 385-391, `22-zip` 868-873)

* `S15O3A`: functions in `L²_loc` are in the class (clause 5); almost sure properties of image laws.
* `S15O3B`, `C`, `D`: the norm of Gagliardo and the change of variables (clause 4).
* `S15O3E`, `F`: free fields, lateral fields, and the sampled fields (clauses 1 to 3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15O3

/-- **15.O3: the sampled fields are in `H^{-1/8}_loc`.** 1. All beads of a wedge; 2. almost every field of a bead measure (disks);
3. the cone on the whole plane, `0` included; 4., 5. the class is kept by conformal charts and by adding a continuous function. -/
theorem fields {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ W, 0 < W → ∀ᵐ r ∂rawWedge γ W, ∀ i l h, r i = some (l, h) → NegSobolev (1 / 8) h) ∧
    (∀ c, 0 < c → ∀ᵐ h ∂beadMeasure γ c, NegSobolev (1 / 8) h) ∧
    (∀ W, 0 < W → ∀ᵐ h ∂coneField γ W, NegSobolev (1 / 8) h) ∧
    (∀ (U V : Window) (f : ℂ → ℂ) (h : Fld U), Conf f V U → NegSobolev (1 / 8) h → NegSobolev (1 / 8) (chg γ V f h)) ∧
    ∀ (U : Window) (u : ℂ → ℝ) (h : Fld U), ContinuousOn u (points U) → NegSobolev (1 / 8) h → NegSobolev (1 / 8) (h + regular U u) := by
  exact ⟨fun W _ => ae_wedge hγ W, fun c _ => ae_bead γ c, fun W _ => ae_cone γ W,
    fun _ _ _ _ hf hh => chg_neg γ hf (by norm_num) (by norm_num) hh, fun _ _ _ hu hh => add_cont hu (by norm_num) hh⟩

end MoT.S15O3
