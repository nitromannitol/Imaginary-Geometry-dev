import IGBlueprint.Lib.N48_2FinCol
import IGBlueprint.Lib.N48_2FinPly
import IGBlueprint.Lib.N31_7FinFork
import IGBlueprint.Lib.N43_3FinLaw

/-!
# Node 48.2: the almost sure facts on the rays

`Rdy`: the rays of the field and of the exchanged field, their indices, their mergers and their codes. `Env.rdy_ae`: these hold almost surely.
`Env.neg_ae`: the field with the opposite sign. `cvr_of`: the covering of the rays from the field of the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N32_3Fin (gfld)
open IGBlueprint.Lib.N36_2Fin (swp measurable_swp law_swp ray_swp stp)
open IGBlueprint.Lib.N36_2Fin.Fie (bas)
open IGBlueprint.Lib.N43_1Fin (codeO ratW RatIx)
open IGBlueprint.Lib.N48_3Fin (JJ)

/-- The exchange of the colors is a shift. -/
theorem swp_shift {k : ℝ} (hk : flowing k) (h : PlaneField) : ∃ m : ℤ, swp k h = shift h ((sd k).r / 2 + m * (sd k).r) := by
  obtain ⟨m, hm⟩ := rep_nf (N21_2.seed_r_pos (good hk)) 0 ((sd k).r / 2) h
  refine ⟨m, hm.trans (N25_2.fld_ext fun φ => ?_)⟩
  rw [N25_2Pin.shift_apply, moveField_apply (maps_top 0), N25_2Pin.shift_apply]
  have : bk 0 (maps_top 0) φ = φ := by ext w; rw [bk_apply, sub_zero]
  rw [this]; ring

/-- The ground field with half a turn is the field with exchanged colors, up to the period. -/
theorem half_swp {k : ℝ} (hk : flowing k) (A : PlaneField → Ray) (h : PlaneField) (W : Window) :
    fieldCongr (sd k).r (restrictField W (swp k h)) (restrictField W (shift (gfld k A h) (-(chi k * π)))) := by
  obtain ⟨m, hm⟩ := swp_shift hk h
  have hr : (sd k).r = 2 * π * chi k := sd_r hk
  refine ⟨(A h).groundIndex - m - 1, ?_⟩
  rw [← N29_12Fin.restrict_shift (le_top : W ≤ ⊤), hm, N25_2Pin.shift_shift]
  congr 1
  show shift (shift h (((A h).groundIndex : ℝ) * (sd k).r)) _ = _
  rw [N25_2Pin.shift_shift]
  congr 1
  rw [hr]; push_cast; ring

/-- **The facts on the rays of one plane field.** -/
structure Rdy {k : ℝ} (F : WPField (sd k).r → PlaneRay) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (h : PlaneField) : Prop where
  W : World k (rays F (π / 2) h) (rays F (-π / 2) h) (range q)
  W' : World k (rays F (-π / 2) h) (rays F (π / 2) h) (range q)
  idx : ∀ i, ∃ n : ℤ, wls (L i h) (R i h) = ((rays F (π / 2) h (q i)).sequence, ((rays F (-π / 2) h (q i)).addIndex n).sequence)
  idx' : ∀ i, ∃ n : ℤ, wls (L i (swp k h)) (R i (swp k h)) = ((rays F (-π / 2) h (q i)).sequence, ((rays F (π / 2) h (q i)).addIndex n).sequence)
  fL : ∀ i, N31_7Fin.Fork (pos (rays F (π / 2) h (q i)) (q i)) fun u => pos (rays F (π / 2) h u) u
  fR : ∀ i, N31_7Fin.Fork (pos (rays F (-π / 2) h (q i)) (q i)) fun u => pos (rays F (-π / 2) h u) u
  code : ∀ s : Side, ∀ a (j : RatIx univ), q a ∈ points (ratW univ j).1 → codeO (sd k) (q a) (s.θ * (sd k).σ) (ratW univ j).1 (ratW univ j).2
    (restrictField (ratW univ j).2 (swp k h)) = stp (ray F s.θ (q a) (swp k h)) (ratW univ j).1 (q a)

theorem θ_left : Side.left.θ = π / 2 := by unfold Side.θ; simp only [Side.sign]; ring
theorem θ_right : Side.right.θ = -π / 2 := by unfold Side.θ; simp only [Side.sign]; ring

namespace Env
variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} (E : Env K G F q L R)
include E

theorem rdy_ae : ∀ᵐ h ∂plaw (sd (dual K)), Rdy F q L R h := by
  have hk := E.flow
  have hP := E.prob
  have hS := countable_range q
  have w1 := worldStep hk E.ver (range q) hS
  have l1 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ i, (∃ a : ℤ, L i h = ((ray F (π / 2) (q i) h).addIndex a).sequence) ∧
      ∃ a : ℤ, R i h = ((ray F (-π / 2) (q i) h).addIndex a).sequence := ae_all_iff.2 fun i =>
    (N28_4Fin.sample_ray hk E.ver (N32_3Fin.id_law _) (N32_3Fin.Smp.ray hk ((E.base 0).left i).2)).and
      (N28_4Fin.sample_ray hk E.ver (N32_3Fin.id_law _) (N32_3Fin.Smp.ray hk ((E.base 0).right i).2))
  have sw : ∀ {p : PlaneField → Prop}, (∀ᵐ h ∂plaw (sd (dual K)), p h) → ∀ᵐ h ∂plaw (sd (dual K)), p (swp (dual K) h) := fun hp => by
    rw [← law_swp hk] at hp
    exact ae_of_ae_map (measurable_swp hk).aemeasurable hp
  have c1 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ s : Side, ∀ a (j : RatIx univ), q a ∈ points (ratW univ j).1 →
      codeO (sd (dual K)) (q a) (s.θ * (sd (dual K)).σ) (ratW univ j).1 (ratW univ j).2 (restrictField (ratW univ j).2 h) =
        stp (ray F s.θ (q a) h) (ratW univ j).1 (q a) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun a => ae_all_iff.2 fun j => ?_
    by_cases hj : q a ∈ points (ratW univ j).1
    · exact (N36_2Fin.ae_codeO hk E.ver ((N43_1Fin.ratW_basis univ).pair j) hj).mono fun h h1 _ => h1
    · exact ae_of_all _ fun _ h1 => absurd h1 hj
  filter_upwards [w1, sw w1, l1, sw l1, ae_all_iff.2 fun i => N31_7Fin.forkStep hk E.ver (π / 2) (q i),
    ae_all_iff.2 fun i => N31_7Fin.forkStep hk E.ver (-π / 2) (q i), sw c1] with h g1 g2 g3 g4 g5 g6 g7
  obtain ⟨r1, r2⟩ := ray_swp (F := F) hk h
  rw [r1, r2] at g2
  refine ⟨g1, g2, fun i => ?_, fun i => ?_, g5, g6, g7⟩
  · obtain ⟨⟨a, ha⟩, a', ha'⟩ := g3 i
    exact ⟨a' - a, by rw [ha, ha']; exact wls_eq (g1.nL _ (mem_range_self i)) a a'⟩
  · obtain ⟨⟨a, ha⟩, a', ha'⟩ := g4 i
    have e1 : ray F (π / 2) (q i) (swp (dual K) h) = ray F (-π / 2) (q i) h := congrFun r1 (q i)
    have e2 : ray F (-π / 2) (q i) (swp (dual K) h) = ray F (π / 2) (q i) h := congrFun r2 (q i)
    refine ⟨a' - a, ?_⟩
    rw [ha, ha', e1, e2]
    exact wls_eq (g2.nL _ (mem_range_self i)) a a'

omit E in
/-- The signed field with the opposite sign. -/
theorem _root_.IGBlueprint.Lib.N48_2Fin.neg_ae {p : HField → Prop} (h : ∀ᵐ g ∂((criticalPair K).unsigned K).law, p g) : ∀ᵐ g ∂JJ K, p (-g) := by
  rw [← N43_3Fin.field_unsigned K (criticalPair K)] at h
  exact ae_of_ae_map (N34_5FinDsk.meas_neg).aemeasurable h

/-- **The rays of the exchanged field are covered**, for almost every signed field on a fixed disk. -/
theorem cvr_ae {l : Lens} (hv : l.valid) (hi : InjOn l.project H) (b i : ℕ) : ∀ᵐ g ∂JJ K, ∀ h, Rdy F q L R h → lE K b q L R i h = l → gG K b q L R i h = g →
    ∀ s : Side, ∀ a, Cvr (dual K) s.θ ((criticalPair K).unsigned K) l (q i) (-g) (ray F s.θ (q a) (swp (dual K) h)) (q a) := by
  have h1 : ∀ s : Side, _ := fun s => neg_ae (ae_cvr E.flow (N43_3Fin.steps_valid K (criticalPair K)) hv hi (q i) s.θ q)
  filter_upwards [ae_all_iff.2 h1] with g hg h H hl hgG s a
  refine hg s (gfld (dual K) (L i) h) ?_ (fun a => ray F s.θ (q a) (swp (dual K) h)) (fun a j ha => ?_) a
  · rw [← hgG, ← hl]; rfl
  · rw [← H.code s a j ha]
    exact (N36_2Fin.codeO_congr (half_swp E.flow (L i) h _)).symm

end Env
end IGBlueprint.Lib.N48_2Fin
