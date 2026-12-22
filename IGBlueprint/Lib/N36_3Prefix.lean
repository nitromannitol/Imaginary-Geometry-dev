import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.StrongMarkovPrefix

/-!
# Node 36.3: an initial piece of a parametrized curve is a prefix of it

For any continuous parametrization, constant intervals allowed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

theorem prefix_ofFun {F : ℝ → Sph} (hF : ContinuousOn F I) {u : ℝ} (hu : u ∈ I) :
    (Curve.ofFun fun x => F (u*x)).Prefix (Curve.ofFun F) := by
  set p : RawCurve := ⟨fun t => F t, continuousOn_iff_continuous_restrict.1 hF⟩ with hp
  set c := Curve.ofFun F with hc
  have hcp : c = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hux : ∀ x ∈ I, u*x ∈ I := fun x hx => unitInterval.mul_mem hu hx
  have zero : (∀ x ∈ I, F (u*x) = c.run 0) → (Curve.ofFun fun x => F (u*x)).Prefix c := by
    intro h
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, N1_2.ofFun_congr fun x hx => ?_⟩
    rw [sub_zero, zero_mul, zero_add, h x hx]
  by_cases hL : 0 < Curve.clock p 1
  swap
  · have hconst : ∀ a b : I, p a = p b := fun a b => by
      by_contra h
      exact hL (N5_2.clock_pos_of_ne p h)
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [StrongMarkov.part_zero_one']
    exact N1_2.ofFun_congr fun x hx => hconst ⟨x, hx⟩ ⟨_, hux x hx⟩
  set s := N4_3Rep.Phi p ⟨u, hu⟩ with hs
  have hrun : ∀ t : I, c.run (N4_3Rep.Phi p t) = F t := by
    intro t
    rw [N1_2.run_eq_rep, hcp]
    exact N1_1.rep_ofRaw_Phi hL t
  set φ : ℝ → I := fun x => N4_3Rep.Phi p (Set.projIcc (0:ℝ) 1 zero_le_one (u*x)) with hφ
  have hφF : ∀ x ∈ I, c.run (φ x) = F (u*x) := by
    intro x hx
    show c.run (N4_3Rep.Phi p (Set.projIcc (0:ℝ) 1 zero_le_one (u*x))) = _
    rw [projIcc_of_mem _ (hux x hx)]
    exact hrun ⟨_, hux x hx⟩
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hφ0 : φ 0 = 0 := by
    show N4_3Rep.Phi p (Set.projIcc (0:ℝ) 1 zero_le_one (u*0)) = 0
    rw [mul_zero, projIcc_of_mem _ h0]
    exact N4_3Rep.Phi_zero p hL
  have hφ1 : φ 1 = s := by
    show N4_3Rep.Phi p (Set.projIcc (0:ℝ) 1 zero_le_one (u*1)) = s
    rw [mul_one, projIcc_of_mem _ hu]
  have hmono : Monotone φ := fun a b hab =>
    N4_3Rep.Phi_mono p (monotone_projIcc _ (mul_le_mul_of_nonneg_left hab hu.1))
  rcases eq_or_lt_of_le s.2.1 with hs0 | hs0
  · refine zero fun x hx => ?_
    have e : (φ x : ℝ) = 0 := le_antisymm (hs0 ▸ hφ1 ▸ hmono hx.2) (φ x).2.1
    rw [← hφF x hx, e]
  refine ⟨s, s.2, ?_⟩
  set G : ℝ → Sph := fun y => c.run ((s : ℝ) * y) with hG
  have hGc : ContinuousOn G I :=
    (N1_2.continuousOn_run c).comp (continuous_const.mul continuous_id).continuousOn
      fun y hy => unitInterval.mul_mem s.2 hy
  set ψ : ℝ → ℝ := fun x => (φ x : ℝ) / s with hψ
  have hψm : ∀ x ∈ I, ψ x ∈ I := fun x hx =>
    ⟨div_nonneg (φ x).2.1 hs0.le, (div_le_one hs0).2 (hφ1 ▸ hmono hx.2)⟩
  have hψc : Continuous ψ :=
    (continuous_subtype_val.comp ((N4_3Rep.Phi_continuous p).comp
      (continuous_projIcc.comp (continuous_const.mul continuous_id)))).div_const _
  have key := N5_2.ofFun_comp hGc hψm hψc.continuousOn
    (fun a _ b _ hab => div_le_div_of_nonneg_right (hmono hab) hs0.le)
    (by simp [hψ, hφ0]) (by simp only [hψ, hφ1]; exact div_self hs0.ne')
  have e1 : c.part 0 s = Curve.ofFun G := by
    refine N1_2.ofFun_congr fun x _ => ?_
    rw [sub_zero, zero_add]
  rw [e1, ← key]
  refine N1_2.ofFun_congr fun x hx => ?_
  show c.run ((s : ℝ) * ((φ x : ℝ) / s)) = F (u*x)
  rw [mul_div_cancel₀ _ hs0.ne', hφF x hx]

end IGBlueprint.Lib.N36_3
