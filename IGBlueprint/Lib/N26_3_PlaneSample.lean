import IGBlueprint.Lib.N26_3_PlaneRead
import IGBlueprint.Lib.N26_3_MoveCode

/-! 26.3: the record of the entrance ray is a reading of the translated plane geometry. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem plane_sample {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    (hp : p.good) {e : Ω → PlaneRay} {F : Ω → WPField p.r} {γ : Ω → Ray}
    (hl : HasLawOn P (fun x => (e x,F x)) (entrance p))
    (ha : ∀ᵐ x ∂P, ∃ i : ℤ, γ x = ((e x).addIndex i).sequence) (z : ℂ) (t : ℝ) :
    Recovers P (fun x => Ray.geometry ⊤ z (γ x)) (fun x => (e x).record p.ρ t) := by
  have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  obtain ⟨hZm, g, hg, he⟩ := plane_read hp t
  have hZ' := hZm
  rw [← hl.2] at hZ'
  have hZx := hZ'.comp_aemeasurable hl.1
  have he' := he
  rw [← hl.2] at he'
  have heq := ae_of_ae_map hl.1 he'
  have hadm : ∀ᵐ x ∂entrance p, x.1.admissible := hE.2.1.2.2.1
  rw [← hl.2] at hadm
  have hadm' := ae_of_ae_map hl.1 hadm
  have hgeo : ∀ᵐ x ∂P, Ray.geometry ⊤ z (γ x) = shiftCode z
      (fun n => (e x).exitPath (exhauster ⊤ n)) := by
    filter_upwards [hadm', ha] with x hx hax
    obtain ⟨i, hi⟩ := hax
    have hgen : (e x).generated := fun T => (hx.2 T).1
    have hcont : Continuous (e x).η := (N21_3.admissible_cont hx).1.2
    have htop : around ⊤ z = (⊤ : Window) := if_pos rfl
    funext n
    show (Ray.code (around ⊤ z) (γ x) n).map (translate z) = _
    rw [htop, hi, plane_paths hgen hcont i n]
    rfl
  refine ⟨((shift_code z).1.comp_aemeasurable hZx).congr (hgeo.mono fun x hx => hx.symm),
    fun Z => g (shiftCode (-z) Z), hg.comp (shift_code (-z)).1, ?_⟩
  filter_upwards [hgeo, heq] with x hx hgx
  show g (shiftCode (-z) (Ray.geometry ⊤ z (γ x))) = (e x).record p.ρ t
  rw [hx, (shift_code z).2]
  exact hgx

end IGBlueprint.Lib.N26_3
