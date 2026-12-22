import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N5_2W

/-! Sub-arcs of a curve given by any continuous parametrization. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N4_3Rep

theorem exit_clock_pos {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) {a b : ℝ}
    (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) (h : F a ≠ F b) :
    0 < Curve.clock (N5_2.rawOf F) 1 := by
  have h1 : ∀ u : unitInterval, N5_2.rawOf F u = F u := N1_2.ofFun_spec hF
  exact N5_2.clock_pos_of_ne (N5_2.rawOf F) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    (by rw [h1, h1]; exact h)

/-- A sub-arc of the curve of `F` between two clock times is the curve of `F` between the
matching parameters. -/
theorem exit_part_between {F : ℝ → Sph} (hF : ContinuousOn F unitInterval)
    (hL : 0 < Curve.clock (N5_2.rawOf F) 1) (u1 u2 : unitInterval)
    (hlt : (Phi (N5_2.rawOf F) u1 : ℝ) < Phi (N5_2.rawOf F) u2) :
    (Curve.ofFun F).part (Phi (N5_2.rawOf F) u1) (Phi (N5_2.rawOf F) u2) =
      Curve.ofFun (fun x => F ((u1 : ℝ) + ((u2 : ℝ) - u1) * x)) := by
  set r : ℝ := (Phi (N5_2.rawOf F) u1 : ℝ) with hr
  set s : ℝ := (Phi (N5_2.rawOf F) u2 : ℝ) with hs
  have h12 : (u1 : ℝ) ≤ u2 := by
    by_contra! h
    have := Phi_mono (N5_2.rawOf F) (show u2 ≤ u1 from h.le)
    exact absurd hlt (not_lt.2 this)
  have hr0 : 0 ≤ r := (Phi (N5_2.rawOf F) u1).2.1
  have hs1 : s ≤ 1 := (Phi (N5_2.rawOf F) u2).2.2
  have hsr : 0 < s - r := by linarith
  set c := Curve.ofFun F with hc
  set G : ℝ → Sph := fun x => c.run (r + (s - r) * x) with hG
  have hGc : ContinuousOn G unitInterval := by
    refine (N1_2.continuousOn_run c).comp (by fun_prop : Continuous _).continuousOn ?_
    intro x hx
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  let w : ℝ → unitInterval := fun x => projIcc 0 1 zero_le_one ((u1 : ℝ) + ((u2 : ℝ) - u1) * x)
  have hw : ∀ x ∈ unitInterval, ((w x : unitInterval) : ℝ) = u1 + ((u2 : ℝ) - u1) * x := by
    intro x hx
    show ((projIcc (0 : ℝ) 1 zero_le_one _ : unitInterval) : ℝ) = _
    rw [projIcc_of_mem]
    exact ⟨by nlinarith [hx.1, u1.2.1], by nlinarith [hx.1, hx.2, u2.2.2]⟩
  let φ : ℝ → ℝ := fun x => ((Phi (N5_2.rawOf F) (w x) : ℝ) - r) / (s - r)
  have hwc : Continuous w := continuous_projIcc.comp
    (continuous_const.add (continuous_const.mul continuous_id))
  have hφc : Continuous φ :=
    ((continuous_subtype_val.comp ((Phi_continuous _).comp hwc)).sub continuous_const).div_const _
  have hwm : Monotone w := fun x y hxy =>
    monotone_projIcc zero_le_one (by nlinarith)
  have hw0 : w 0 = u1 := by
    show projIcc (0 : ℝ) 1 zero_le_one ((u1 : ℝ) + ((u2 : ℝ) - u1) * 0) = u1
    rw [mul_zero, add_zero, projIcc_val]
  have hw1 : w 1 = u2 := by
    show projIcc (0 : ℝ) 1 zero_le_one ((u1 : ℝ) + ((u2 : ℝ) - u1) * 1) = u2
    rw [mul_one, add_sub_cancel, projIcc_val]
  have h0 : φ 0 = 0 := by
    show ((Phi (N5_2.rawOf F) (w 0) : ℝ) - r) / (s - r) = 0
    rw [hw0, ← hr, sub_self, zero_div]
  have h1 : φ 1 = 1 := by
    show ((Phi (N5_2.rawOf F) (w 1) : ℝ) - r) / (s - r) = 1
    rw [hw1, ← hs, div_self hsr.ne']
  have hmono : Monotone φ := fun x y hxy => by
    have h' : (Phi (N5_2.rawOf F) (w x) : ℝ) ≤ Phi (N5_2.rawOf F) (w y) :=
      Phi_mono _ (hwm hxy)
    exact div_le_div_of_nonneg_right (by linarith) hsr.le
  have hmap : ∀ x ∈ unitInterval, φ x ∈ unitInterval := fun x hx =>
    ⟨by have := hmono hx.1; rwa [h0] at this, by have := hmono hx.2; rwa [h1] at this⟩
  have hcomp := N5_2.ofFun_comp hGc hmap hφc.continuousOn (hmono.monotoneOn _) h0 h1
  have hpart : c.part r s = Curve.ofFun G := rfl
  rw [hpart, ← hcomp]
  refine N1_2.ofFun_congr fun x hx => ?_
  have h3 : r + (s - r) * φ x = Phi (N5_2.rawOf F) (w x) := by
    simp only [φ]
    rw [mul_div_cancel₀ _ hsr.ne']
    ring
  show c.run (r + (s - r) * φ x) = F ((u1 : ℝ) + ((u2 : ℝ) - u1) * x)
  rw [h3, N5_2.run_Phi hF hL, hw x hx]

theorem exit_simple_ofFun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval)
    (hi : InjOn F unitInterval) : (Curve.ofFun F).Simple := by
  have hL : 0 < Curve.clock (N5_2.rawOf F) 1 := by
    refine exit_clock_pos hF (a := 0) (b := 1) (by simp) (by simp) fun h => ?_
    exact zero_ne_one (hi (by simp) (by simp) h)
  intro t ht t' ht' h
  obtain ⟨u, hu⟩ := Phi_surj (N5_2.rawOf F) hL ⟨t, ht⟩
  obtain ⟨u', hu'⟩ := Phi_surj (N5_2.rawOf F) hL ⟨t', ht'⟩
  have e : t = Phi (N5_2.rawOf F) u := (congrArg Subtype.val hu).symm
  have e' : t' = Phi (N5_2.rawOf F) u' := (congrArg Subtype.val hu').symm
  rw [e, e', N5_2.run_Phi hF hL, N5_2.run_Phi hF hL] at h
  have huu : u = u' := Subtype.ext (hi u.2 u'.2 h)
  rw [e, e', huu]

theorem exit_nontrivial_ofFun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) {a b : ℝ}
    (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) (h : F a ≠ F b) :
    (Curve.ofFun F).Nontrivial := by
  unfold Curve.Nontrivial
  rw [N4_1.trace_ofFun_closed hF]
  exact ⟨F a, mem_image_of_mem F ha, F b, mem_image_of_mem F hb, h⟩

/-- Every sub-interval of the parameter is a sub-arc of the curve. -/
theorem exit_exists_part {F : ℝ → Sph} (hF : ContinuousOn F unitInterval)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hne : F a ≠ F b) :
    ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧
      (Curve.ofFun F).part u v = Curve.ofFun (fun x => F (a + (b - a) * x)) := by
  have haI : a ∈ unitInterval := ⟨ha, hab.le.trans hb⟩
  have hbI : b ∈ unitInterval := ⟨ha.trans hab.le, hb⟩
  have hL : 0 < Curve.clock (N5_2.rawOf F) 1 := exit_clock_pos hF haI hbI hne
  have hlt : (Phi (N5_2.rawOf F) ⟨a, haI⟩ : ℝ) < Phi (N5_2.rawOf F) ⟨b, hbI⟩ := by
    refine lt_of_le_of_ne (Phi_mono _ (show (⟨a, haI⟩ : unitInterval) ≤ ⟨b, hbI⟩ from hab.le))
      fun h => ?_
    have h1 : ∀ u : unitInterval, N5_2.rawOf F u = F u := N1_2.ofFun_spec hF
    have h2 := eq_of_Phi_eq (N5_2.rawOf F) hL (Subtype.ext h)
    rw [h1, h1] at h2
    exact hne h2
  exact ⟨_, _, (Phi (N5_2.rawOf F) _).2.1, hlt, (Phi (N5_2.rawOf F) _).2.2,
    exit_part_between hF hL _ _ hlt⟩

end IGBlueprint.Lib.N27_5
