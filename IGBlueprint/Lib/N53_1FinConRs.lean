import IGBlueprint.Lib.N53_1FinConPln
import IGBlueprint.Lib.N53_1FinKCvr
import IGBlueprint.Lib.N40_3FinWall

/-!
# Node 53.1: a field of the plane whose raised field has all properties of the plane rays

`Rs`: the field `shift g (π χ)` has the rays of the two opposite angles, the merging near simple points, and its curves in windows are its stopped rays. `rs_ae`: almost every
field of the plane is of this kind. `ln_up`: the rays of the raised field of the angle `ang e` are the rays of the field of the angle `aa e`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin (World rays pth)
open IGBlueprint.Lib.N43_1Fin (codeO ratW ratW_basis)
open IGBlueprint.Lib.N36_2Fin (ang Wp stp)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {S : Set ℂ} {g : PlaneField}

/-- **The raised field turns the rays.** -/
theorem ray_up (e : Side) (z : ℂ) (g : PlaneField) : ray F (ang e) z (shift g (π * chi k)) = ray F (ang e + π) z g := by
  unfold ray nf
  rw [N29_8Prop.moveField_shift (U := ⊤) (V := ⊤) (fun w _ => trivial)]
  have e1 : ang e * (sd k).σ + π * chi k = (ang e + π) * (sd k).σ := by
    show ang e * chi k + π * chi k = (ang e + π) * chi k; ring
  rw [e1]

theorem ln_up (e : Side) (z : ℂ) (g : PlaneField) : ln F (ang e) z (shift g (π * chi k)) = ln F (ang e + π) z g := by unfold ln; rw [ray_up]

/-- The rays of the raised field from the points of `S`. -/
structure Rs (F : WPField (sd k).r → PlaneRay) (S : Set ℂ) (g : PlaneField) : Prop where
  world : World k (rays F (π / 2) (shift g (π * chi k))) (rays F (-π / 2) (shift g (π * chi k))) S
  fork : ∀ e : Side, ∀ a ∈ S, N31_7Fin.Fork (ln F (ang e) a (shift g (π * chi k))) fun u => ln F (ang e) u (shift g (π * chi k))
  cod : ∀ e : Side, ∀ a ∈ S, ∀ i₂ : Wp, a ∈ points (ratW _ i₂).1 →
    codeO (sd k) a (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 (shift g (π * chi k))) =
      stp (ray F (ang e) a (shift g (π * chi k))) (ratW _ i₂).1 a

/-- A property of the class of the field holds for the raised field. -/
theorem plaw_raise {s : Seed} (hs : s.good) {Q : PlaneField → Prop} (hQ : ∀ g g', fieldCongr s.r g g' → Q g → Q g') (h : ∀ᵐ g ∂plaw s, Q g) (c : ℝ) :
    ∀ᵐ g ∂plaw s, Q (shift g c) := by
  have hr := N21_2.seed_r_pos hs
  have h1 := N40_3Fin.of_plaw hs h
  have hm : Measurable fun g : PlaneField => reduceField s.r (shift g c) := (N22_1Fin.measurable_reduceField s.r).comp (N25_2.measurable_add_fld _)
  have h2 : (plaw s).map (fun g => reduceField s.r (shift g c)) = wpField s.r := by
    unfold plaw
    rw [N28_3.plane_background_law hs, Measure.map_map hm (N21_2.measurable_rep hr)]
    exact N29_1.wpField_map_raise hs c
  rw [← h2] at h1
  filter_upwards [ae_of_ae_map hm.aemeasurable h1] with g hg
  exact hQ _ _ (N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr _).symm |> N29_12Fin.fc_symm) hg

theorem ray_cls {θ : ℝ} {z : ℂ} {g g' : PlaneField} (h : fieldCongr (sd k).r g g') : ray F θ z g = ray F θ z g' := by
  unfold ray nf
  rw [N29_12Fin.fc_move (U := ⊤) (fun v _ => trivial) h]

/-- **Almost every field of the plane.** -/
theorem rs_ae (hk : flowing k) (hF : PlaneVersion (sd k) F) (hS : S.Countable) : ∀ᵐ g ∂plaw (sd k), Rs F S g := by
  let Q : PlaneField → Prop := fun g => World k (rays F (π / 2) g) (rays F (-π / 2) g) S ∧ (∀ e : Side, ∀ a ∈ S, N31_7Fin.Fork (ln F (ang e) a g) fun u => ln F (ang e) u g) ∧
    ∀ e : Side, ∀ a ∈ S, ∀ i₂ : Wp, a ∈ points (ratW _ i₂).1 →
      codeO (sd k) a (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 g) = stp (ray F (ang e) a g) (ratW _ i₂).1 a
  have h : ∀ᵐ g ∂plaw (sd k), Q g := by
    refine (N32_1Fin.worldStep hk hF S hS).and (.and ?_ ?_)
    · exact ae_all_iff.2 fun e => (ae_ball_iff hS).2 fun a _ => N31_7Fin.forkStep hk hF (ang e) a
    · refine ae_all_iff.2 fun e => (ae_ball_iff hS).2 fun a _ => ae_all_iff.2 fun i₂ => ?_
      by_cases ha : a ∈ points (ratW (univ : Set ℂ) i₂).1
      · exact (N36_2Fin.ae_codeO hk hF ((ratW_basis (univ : Set ℂ)).pair i₂) ha).mono fun g hg _ => hg
      · exact ae_of_all _ fun g h => absurd h ha
  have hQ : ∀ g g', fieldCongr (sd k).r g g' → Q g → Q g' := by
    intro g g' hc
    have e1 : ∀ θ z, ray F θ z g = ray F θ z g' := fun θ z => ray_cls hc
    have e2 : ∀ θ, rays F θ g = rays F θ g' := fun θ => funext fun z => e1 θ z
    have e3 : ∀ θ z, ln F θ z g = ln F θ z g' := fun θ z => by unfold ln; rw [e1]
    rintro ⟨h1, h2, h3⟩
    refine ⟨by rw [← e2, ← e2]; exact h1, fun e a ha => ?_, fun e a ha i₂ hi => ?_⟩
    · have := h2 e a ha
      simp only [e3] at this; exact this
    · rw [← e1, ← h3 e a ha i₂ hi]
      exact (N36_2Fin.codeO_congr (N29_12Fin.fc_restrict le_top hc)).symm
  exact (plaw_raise (good hk) hQ h (π * chi k)).mono fun g hg => ⟨hg.1, hg.2.1, hg.2.2⟩

end IGBlueprint.Lib.N53_1Fin
