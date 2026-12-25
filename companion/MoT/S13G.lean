import MoT.S13GN
import MoT.S13GO

/-!
# 13.G and 13.G', gluing by rigidity (`18-cyclic.tex` 137 to 154)

Both are `glue` (part N) for the configuration of `inner_ae` (part O).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint

namespace MoT.S13G

open MoT.Anc MoT.Sk13

open scoped NNReal ENNReal Real Classical in
/-- **13.G.** -/
theorem glue_left : ∀ {γ x y z : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hk : γ ^ 2 / 2 < x + y)
    (hl : HasLawOn (cutWedge γ x y) (sides γ) ((auxLaw γ x).prod (auxLaw γ y))) (hm : CutMatches γ (cutWedge γ x y))
    (hAB : HasLawOn (fan3 γ x y z (rawWedge γ (x + y + z))) (fun r => (sector γ 0 r, sector γ 1 r)) ((auxLaw γ x).prod (auxLaw γ y)))
    (hs : ∀ᵐ r ∂fan3 γ x y z (rawWedge γ (x + y + z)), SeamAt γ 0 r),
    ∃ f : Chain (Bead γ) × Chain (Bead γ) → Chain (Bead γ), Measurable f ∧
      ((auxLaw γ x).prod (auxLaw γ y)).map f = wedge γ (x + y) ∧
      ∀ᵐ r ∂fan3 γ x y z (rawWedge γ (x + y + z)), sector γ 0 (keep 1 r) = f (sector γ 0 r, sector γ 1 r) := by
  intro γ x y z hγ hx hy hz hk hl hm hAB hs
  have hρ : ∀ᵐ r ∂rawWedge γ (x + y + z), S13C0.Labelled r := (S13V.reg_raw hγ (by linarith)).mono fun _ h => h.labels
  refine glue hγ hx hy hk hl hm hAB fun R hR => ?_
  refine inner_ae (s := .left) (j := 1) (j' := 0) (i := fun σ => σ.select 0 1) hγ hx hy hz (by linarith) (fun c h => h.2.2.2)
    (fun c σ => by cases σ <;> simp [walls, Side.select, Side.opp]) ?_ ?_ ?_ hx hy hAB hR
  · have e1 : ∑ i ∈ Finset.Iic (Fin.castSucc (1 : Fin 2)), (![x, y, z] : Fin 3 → ℝ) i = x + y := by
      rw [show Finset.Iic (Fin.castSucc (1 : Fin 2)) = {0, 1} by decide]; simp
    show γ ^ 2 / 2 ≤ ∑ i ∈ Finset.Iic (Fin.castSucc (1 : Fin 2)), (![x, y, z] : Fin 3 → ℝ) i
    rw [e1]; exact hk.le
  · filter_upwards [S13S1.sectors_of_sector hγ hx hy hz hρ] with r hr d hd e he
    obtain ⟨f, hf⟩ := (hr d hd).2 e he
    have e1 : (fun σ : Side => d (σ.select 0 1)) = fun σ => σ.select (d 0) (d 1) := by funext σ; cases σ <;> rfl
    exact ⟨f, e1 ▸ hf⟩
  · filter_upwards [hs] with r hr d hd using (hr d hd).1

open scoped NNReal ENNReal Real Classical in
/-- **13.G'.** -/
theorem glue_right : ∀ {γ x y z : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hk : γ ^ 2 / 2 < y + z)
    (hl : HasLawOn (cutWedge γ y z) (sides γ) ((auxLaw γ y).prod (auxLaw γ z))) (hm : CutMatches γ (cutWedge γ y z))
    (hBC : HasLawOn (fan3 γ x y z (rawWedge γ (x + y + z))) (fun r => (sector γ 1 r, sector γ 2 r)) ((auxLaw γ y).prod (auxLaw γ z)))
    (hs : ∀ᵐ r ∂fan3 γ x y z (rawWedge γ (x + y + z)), SeamAt γ 1 r),
    ∃ f : Chain (Bead γ) × Chain (Bead γ) → Chain (Bead γ), Measurable f ∧
      ((auxLaw γ y).prod (auxLaw γ z)).map f = wedge γ (y + z) ∧
      ∀ᵐ r ∂fan3 γ x y z (rawWedge γ (x + y + z)), sector γ 1 (keep 0 r) = f (sector γ 1 r, sector γ 2 r) := by
  intro γ x y z hγ hx hy hz hk hl hm hBC hs
  have hρ : ∀ᵐ r ∂rawWedge γ (x + y + z), S13C0.Labelled r := (S13V.reg_raw hγ (by linarith)).mono fun _ h => h.labels
  refine glue hγ hy hz hk hl hm hBC fun R hR => ?_
  refine inner_ae (s := .right) (j := 0) (j' := 1) (i := fun σ => σ.select 1 2) hγ hx hy hz (by linarith) (fun c h => h.2.2.1)
    (fun c σ => by cases σ <;> simp [walls, Side.select, Side.opp]) ?_ ?_ ?_ hy hz hBC hR
  · have e1 : ∑ i ∈ Finset.Iic (Fin.castSucc (0 : Fin 2)), (![x, y, z] : Fin 3 → ℝ) i = x := by
      rw [show Finset.Iic (Fin.castSucc (0 : Fin 2)) = {0} by decide]; simp
    have e2 : ∑ i, (![x, y, z] : Fin 3 → ℝ) i = x + y + z := by rw [Fin.sum_univ_three]; rfl
    show γ ^ 2 / 2 ≤ ∑ i, (![x, y, z] : Fin 3 → ℝ) i - ∑ i ∈ Finset.Iic (Fin.castSucc (0 : Fin 2)), (![x, y, z] : Fin 3 → ℝ) i
    rw [e1, e2]; linarith
  · filter_upwards [S13S1.sectors_of_sector hγ hx hy hz hρ] with r hr d hd e he
    obtain ⟨f, hf⟩ := (hr d hd).1 e he
    have e1 : (fun σ : Side => d (σ.select 1 2)) = fun σ => σ.select (d 1) (d 2) := by funext σ; cases σ <;> rfl
    exact ⟨f, e1 ▸ hf⟩
  · filter_upwards [hs] with r hr d hd using (hr d hd).1

end MoT.S13G
