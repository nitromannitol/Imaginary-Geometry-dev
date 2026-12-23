import IGBlueprint.Lib.N62_8FinPrFre
import IGBlueprint.Lib.N43_1FinTwin
import IGBlueprint.Lib.N28_4FinFld
import IGBlueprint.Lib.N29_2Reindex

/-!
# Node 62.8: an ordinary ray moved to the root zero

`exists_root`: the ray from `z` in the field `h` is, after the translation by `z`, a ray from `0` in a field `h'`, which is
the moved field up to a multiple of the period. In the plane the lift of the ray is changed by the same multiple.
`sample_moved`: a ray of a proper window, moved by `z`, with a constant added to the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k θ : ℝ} {z : ℂ}

theorem move_move {U V W : Window} {u v : ℂ} {c d : ℝ} (hV : ∀ w ∈ points V, w + u ∈ points U)
    (hW : ∀ w ∈ points W, w + v ∈ points V) (h : Fld U) :
    moveField W v d (moveField V u c h) = moveField W (v + u) (c + d) h := by
  have hWU : ∀ w ∈ points W, w + (v + u) ∈ points U := fun w hw => by rw [← add_assoc]; exact hV _ (hW w hw)
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply hW, moveField_apply hV, moveField_apply hWU, mass_bk]
  have : bk u hV (bk v hW φ) = bk (v + u) hWU φ := by
    ext w
    rw [bk_apply, bk_apply, bk_apply]
    congr 1; ring
  rw [this]; ring

theorem move_zero {U V : Window} (hV : V ≤ U) (h : Fld U) : moveField V 0 0 h = restrictField V h := by
  have h0 : ∀ w ∈ points V, w + (0 : ℂ) ∈ points U := fun w hw => by rw [add_zero]; exact hV hw
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply h0, N25_2.restrictField_eq hV, InteractingSLE.GFF.restrictDist_apply]
  have : bk 0 h0 φ = InteractingSLE.GFF.testIncl V U φ := by
    ext w
    rw [bk_apply, sub_zero]
    exact (congrFun (InteractingSLE.GFF.coe_testIncl hV φ) w).symm
  rw [this]; ring

theorem around_around {U : Window} (u v : ℂ) : around (around U u) v = around U (v + u) := by
  refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
  show w ∈ points (around (around U u) v) ↔ w ∈ points (around U (v + u))
  rw [N25_1Fin.mem_around, N25_1Fin.mem_around, N25_1Fin.mem_around, add_assoc]

/-- A law of rays with their moved fields, when the window is written in another way. -/
theorem law_window {W W' : Window} (e : W' = W) {γ : Ω → Ray} {p : Seed} {m m' : ℂ → ℝ} (hm : m' = m) {f : Ω → Fld W}
    {f' : Ω → Fld W'} (hf : ∀ x, HEq (f' x) (f x)) (h : HasLawOn P (fun x => (γ x, f x)) (maximal p W m)) :
    HasLawOn P (fun x => (γ x, f' x)) (maximal p W' m') := by
  subst e hm
  have : f' = f := funext fun x => eq_of_heq (hf x)
  rw [this]; exact h

theorem move_heq {U W W' : Window} (e : W' = W) {u u' : ℂ} (hu : u' = u) {c c' : ℝ} (hc : c' = c) (h : Fld U) :
    HEq (moveField W' u' c' h) (moveField W u c h) := by
  subst e hu hc; rfl

/-- **A ray of a proper window, moved.** -/
theorem sample_moved {U V : Window} {p : Seed} (hσ : p.σ ≠ 0) (hU : U ≠ ⊤) (hV : V ≠ ⊤) (hUV : U = around V z) {m : ℂ → ℝ} {w : ℂ}
    {g : Ω → Fld U} {γ : Ω → Ray} (hs : RaySample (.proper U m) p P w θ g γ) (c : ℝ) :
    RaySample (.proper V fun y => m (y + -z) + c) p P (w + z) (θ - c / p.σ) (fun x => moveField V (-z) c (g x)) γ := by
  obtain ⟨h1, h2, h3⟩ := hs
  have h3' := (ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hU) ▸ h3 : HasLawOn P _ _)
  have h1' : w ∈ points U := h1
  refine ⟨N25_1Fin.mem_around.1 (hUV ▸ h1'), h2, (ite_eq_right (show ¬ (Background.proper V _).U = ⊤ from hV)).mpr ?_⟩
  have e1 : around V (w + z) = around U w := by rw [hUV, around_around]
  have hc : c + (θ - c / p.σ) * p.σ = θ * p.σ := by field_simp; ring
  refine law_window e1 ?_ (fun x => ?_) h3'
  · funext y
    show m (y + (w + z) + -z) + c + (θ - c / p.σ) * p.σ = m (y + w) + θ * p.σ
    rw [add_assoc, hc]; congr 2; ring
  · have hb : ∀ y ∈ points V, y + -z ∈ points U := fun y hy => by rw [hUV]; exact maps_around y hy
    show HEq (moveField (around V (w + z)) (w + z) _ (moveField V (-z) c (g x))) (moveField (around U w) w _ (g x))
    rw [move_move hb around_maps]
    exact move_heq e1 (by ring) hc _

end IGBlueprint.Lib.N62_8Fin
