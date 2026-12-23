import IGBlueprint.Lib.N72_7FinFloChr
import IGBlueprint.Lib.N72_3FinMet
import IGBlueprint.Lib.N72_3FinRooFoo

/-!
# Node 72.7, `FlankB`: the regular path

`pre_ae`: the path of one mark at the driver is regular, for each weight `c > -2` (ADAPTED COPY of a part of `Flk.nic_ae`). `rg_one`: so it satisfies `Flo.Rg`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Kfb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)
open _root_.IGBlueprint.Lib.N21_3 (Cset)

/-- **The regular path**, for each weight. -/
theorem pre_ae {K c μ : ℝ} (hK0 : 0 < K) (hc : -2 < c) : ∀ᵐ r ∂radial K μ (.one 0 0 c), Whole r ∧ AllGen r.W ∧ r ∈ Cset ∧ (∀ t, r.oneGap t ∈ Icc 0 (2 * π)) ∧
    ∀ t, noCollisionTime r.oneGap t ∧ r.V 0 t = r.W 0 + cotInt r.oneGap t := by
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have hl : (CircleWord.one 0 0 c).legal := by
    have := N35_2Fin.one_legal (w := 0) (x := 0) h0 hc
    rwa [add_zero] at this
  obtain ⟨ε, he, hcl⟩ := N35_2Fin.exists_cls hl
  have hS : ∀ᵐ r ∂radial K μ (.one 0 0 c), r ∈ Cset ∧ ∃ B : Angle, r.solves K μ (.one 0 0 c) B := by
    obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := exists_radialCode_experiment (μ := μ) hK0 hcl.ord (hcl.not_killed he)
    rw [← hL]
    exact ae_radial_of_experiment hX.2.1 hXc (hX.2.2.2.2.mono fun a ha => ⟨hXc a, _, ha⟩)
  have hW : ∀ᵐ r ∂radial K μ (.one 0 0 c), Whole r ∧ AllGen r.W := by
    have := Roo.ae_whole (μ := μ) (w := 0) hK0 hc h0
    have e1 : OneRadial K c μ 0 0 = radial K μ (.one 0 0 c) := by
      show radial K μ (.one 0 (0 + 0) c) = _
      rw [add_zero]
    rwa [e1] at this
  filter_upwards [hS, hW, one_start (μ := μ) hK0 hc] with r ⟨a1, B, a2⟩ ⟨a3, a4⟩ ⟨_, a6, _⟩
  have hg : r.gap (.one 0 0 c) (0 : Fin 1) = r.oneGap := by
    funext t
    show r.V 0 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = r.V 0 t - r.W t
    simp
  have a7 := fun t : ℝ≥0 => a2.2 t (by rw [a3.life]; exact le_top)
  refine ⟨a3, a4, a1, fun t => ?_, fun t => ?_⟩
  · have h := (a7 t).1.2 ((finCongr (N33_1Fin.cut_len r (.one 0 0 c) t)).symm (0 : Fin 1))
    rw [N33_1Fin.cut_gap] at h
    rw [← hg]; exact h
  · have h := (a7 t).2.2.1 (0 : Fin 1)
    rw [hg] at h
    exact ⟨h.1, by rw [a6]; exact h.2⟩

/-- The path of one mark satisfies `Rg`. -/
theorem rg_one {K c μ : ℝ} (hK0 : 0 < K) (hc : -2 < c) : ∀ᵐ r ∂radial K μ (.one 0 0 c), Flo.Rg r := by
  filter_upwards [pre_ae (μ := μ) hK0 hc] with r ⟨_, a2, a3, a4, a5⟩
  have b3 : r.oneGap 0 = 0 := by
    have := (a5 0).2
    rw [show cotInt r.oneGap 0 = 0 by unfold cotInt; simp, add_zero] at this
    unfold Radial.oneGap; rw [this, sub_self]
  exact ⟨a2, ⟨(a3.2 0).sub a3.1, a4, fun t => (a5 t).1, fun t => by rw [b3, add_zero, ← (a5 t).2]; unfold Radial.oneGap; ring⟩, b3⟩

end IGBlueprint.Lib.N72_7Fin.Kfb
