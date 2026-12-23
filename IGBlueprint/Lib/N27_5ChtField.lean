import IGBlueprint.Lib.N27_5FinConE
import IGBlueprint.Lib.N27_5FinLRRead
import IGBlueprint.Lib.N43_1FinGr

/-!
# Node 27.5, the conic side: the constant of the field and the rotation of the conditional laws

`cl_cst`: a constant added to the field is a rotation in the conditional law. `sheetF_seen`: the field on a sheet
from the field seen from the seed. `hitsK_sheet`: so representations without rotation for the field seen from the
seed are representations with rotation for the field on the sheet.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N25_1Fin (mem_around)
open IGBlueprint.Lib.N27_3K8 (seen)
open IGBlueprint.Lib.N27_5FinLR (cst_apply)

/-- Moving there and back. -/
theorem move_seen {U O B : Window} (hB : B ≤ O) (hO : O ≤ U) (z : ℂ) (c : ℝ) (h : Fld U) :
    (moveField B (-z) 0 (restrictField (around O z) (moveField (around U z) z c h)) : Fld B) =
      restrictField B h + cst B c := by
  have h1 : ∀ w ∈ points B, w + -z ∈ points (around O z) := fun w hw => mem_around.2 (by
    rw [neg_add_cancel_right]; exact hB hw)
  refine N25_2.fld_ext fun ψ => ?_
  rw [N43_1Fin.restrict_move hO, moveField_apply h1, moveField_apply around_maps, mass_bk, zero_mul, add_zero,
    N25_2.restrictField_eq hO, InteractingSLE.GFF.restrictDist_apply]
  show _ = restrictField B h ψ + cst B c ψ
  rw [cst_apply, N25_2.restrictField_eq (hB.trans hO), InteractingSLE.GFF.restrictDist_apply]
  congr 2
  ext w
  rw [InteractingSLE.GFF.coe_testIncl hO, InteractingSLE.GFF.coe_testIncl (hB.trans hO), bk_apply, bk_apply]
  congr 1; ring

/-- **The field on the sheet from the field seen from the seed.** -/
theorem sheetF_seen {b : Background} {O O₁ B W : Window} {l : Sheet} (hO : O ≤ b.U) (hl : l.over O) (hO₁ : O₁ ≤ b.U)
    (hB : B ≤ O) (hB₁ : B ≤ O₁) (hW : W ≤ B) (p : Seed) (θ : ℝ) (m : ℤ) (h : Fld b.U) :
    restrictField W (sheetF p l m B (seen b p l.z θ O₁ h)) =
      restrictField W (l.field O p h) + cst W (θ * p.σ + m * p.r) := by
  have hc : ∀ (V : Window) (c : ℝ), LocallyIntegrableOn (fun _ : ℂ => c) (points V) := fun V c =>
    continuousOn_const.locallyIntegrableOn V.isOpen.measurableSet
  have hi : LocallyIntegrableOn (l.insertion p) (points B) :=
    ((continuousOn_insertion hl p).mono hB).locallyIntegrableOn B.isOpen.measurableSet
  unfold sheetF seen
  rw [move_seen hB₁ hO₁, restrict_field (hW.trans hB) hO hl]
  unfold Sheet.field cst
  rw [restrict_self, N4_1.restrictField_add hW, N4_1.restrictField_add hW, N4_1.restrictField_add hW,
    N4_1.restrictField_regular hW (hc _ _), N4_1.restrictField_regular hW (hc _ _), N4_1.restrictField_regular hW hi,
    restrict_restrict hW (hB.trans hO)]
  refine N25_2.fld_ext fun ψ => ?_
  show restrictField W h ψ + cst W _ ψ + regular W _ ψ + cst W _ ψ = restrictField W h ψ + regular W _ ψ + cst W _ ψ
  rw [cst_apply, cst_apply, cst_apply]
  ring

/-- **A constant is a rotation.** -/
theorem cl_cst (p : Seed) (z : ℂ) (c : ℝ) (W O : Window) (y : Fld O) :
    cl p z 0 W O (y + cst O c) = cl p z c W O y := by
  have h1 : (moveField (around O z) z 0 (y + cst O c) : Fld (around O z)) = moveField (around O z) z c y := by
    refine N25_2.fld_ext fun ψ => ?_
    rw [moveField_apply around_maps, moveField_apply around_maps, zero_mul, add_zero]
    show y _ + cst O c _ = _
    rw [cst_apply, mass_bk]
  unfold cl
  rw [Kernel.map_apply _ (measurable_tr z), Kernel.map_apply _ (measurable_tr z), Kernel.comap_apply, Kernel.comap_apply, h1]

/-- **Representations given the field on the sheet.** -/
theorem hitsK_sheet {ι : Type} {q : ℕ → ℂ} {w : ι → Window × Window}
    {b : Background} {O O₁ B : Window} {l : Sheet} (hO : O ≤ b.U) (hl : l.over O) (hO₁ : O₁ ≤ b.U) (hB : B ≤ O)
    (hB₁ : B ≤ O₁) {p p₀ : Seed} {θ : ℝ} {m : ℤ} {c : ℝ} (hc : θ * p.σ + m * p.r = c) {h : Fld b.U} {O' D : Set ℂ}
    {A : Curve} (hD : D ⊆ points B) (H : HitsK p₀ 0 q w (sheetF p l m B (seen b p l.z θ O₁ h)) O' D A) :
    HitsK p₀ c q w (l.field O p h) O' D A := by
  obtain ⟨j, i, h1, h2, h3⟩ := H
  refine ⟨j, i, h1, h2, fun h4 => h3 ?_⟩
  have hW : (w i).2 ≤ B := subset_closure.trans (h2.trans hD)
  rw [sheetF_seen hO hl hO₁ hB hB₁ hW, hc, cl_cst]
  exact h4

end IGBlueprint.Lib.N27_5Fin
