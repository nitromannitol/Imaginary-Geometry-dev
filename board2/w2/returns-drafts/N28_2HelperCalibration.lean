import IGBlueprint.CommonGate
import IGBlueprint.Lib.N4_3
import IGBlueprint.Lib.N4_1CorrH

set_option autoImplicit false
noncomputable section

open Set
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The ordinary helper seed carries no logarithmic insertion. -/
theorem ordinary_seed_calibration {k : ℝ} (hk : flowing k) :
    (Seed.flow k 0 0).good ∧ (Seed.flow k 0 0).r = period k ∧
      (Seed.flow k 0 0).A = 0 := by
  have hλ := N4_3.lam_pos hk.1
  have hper := (div_eq_iff hλ.ne').1 (N4_3.period_div_lam hk.1)
  have hρ : (Seed.flow k 0 0).ρ = 2-k := by simp [Seed.flow]
  have hr : (Seed.flow k 0 0).r = period k := by
    unfold Seed.r
    rw [hρ]
    change (2-k+2)*lam k = period k
    rw [hper]
    ring
  refine ⟨⟨hk.1,by rw [hρ]; linarith [hk.2]⟩,hr,?_⟩
  unfold Seed.A
  rw [hr]
  unfold period fullTurn Seed.σ
  change 2*π*chi k/(2*π)-chi k = 0
  field_simp
  ring

/-- The helper angle in the precise return predicate absorbs the
selected deck offset, with no residual period ambiguity. -/
theorem helper_offset {p : Seed} (hχ : p.σ ≠ 0) (U V : Window)
    (z : ℂ) (γ δ : Ray) (θ : ℝ) (j : ℤ) :
    (Passage.fromRay U 0 γ p θ j).offset =
      (Passage.ray V z δ p.q (θ+j*p.r/p.σ)).offset := by
  change -θ*p.σ-j*p.r = -(θ+j*p.r/p.σ)*chi p.q-((0 : ℤ) : ℝ)*(Seed.flow p.q 0 0).r
  rw [← show p.σ = chi p.q from rfl]
  push_cast
  field_simp
  ring

/-- On any ordinary helper sheet the field is just the restricted
absolute regular field. -/
theorem ordinary_sheet_field {k : ℝ} (hk : flowing k) (l : Sheet) (O : Window)
    {V : Window} (h : Fld V) :
    l.field O (.flow k 0 0) h = restrictField O h := by
  have hA := (ordinary_seed_calibration hk).2.2
  have he : l.insertion (.flow k 0 0) = fun _ => 0 := by
    funext w
    unfold Sheet.insertion
    rw [hA,show (Seed.flow k 0 0).b = 0 from rfl]
    simp
  unfold Sheet.field
  rw [he,N25_2.regular_zero,add_zero]

end IGBlueprint.Lib.N28_2
