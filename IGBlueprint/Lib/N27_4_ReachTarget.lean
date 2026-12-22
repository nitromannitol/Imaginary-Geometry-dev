import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4StageRestart
import IGBlueprint.Lib.N27_4_CapSmall
import IGBlueprint.Lib.N27_4_LateTrace

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper.RS (shiftDrive)

theorem reach_target {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {j : LocalRecSpec p} {Q : Stage}
    {P f : ℂ → ℂ} {K S : Set ℂ}
    {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₀ t₀ t₁ : ℝ} {σ : ℝ}
    {h : HeldCut σ Q P f K S a b X φ s₀ t₀ t₁}
    {K' : Set ℂ} {J G : ℂ → ℂ} {ε : ℝ}
    (c : CapChart h K' (localRec_F Ψ j w) G)
    (hb : b = fun v => value ((Ψ w).2.run v))
    (he : 0 < ε) (hg : CapInverse J G ε j.q_scale) (hi : InjOn J (ball 0 (2*ε)))
    (hu : MapsTo J (halfDisk (2*ε)) H)
    (hr : ∀ z ∈ ball (0 : ℂ) (2*ε), z.im = 0 → (J z).im = 0)
    (hs : MapsTo J (ball 0 (capRatio*ε)) (ball (J 0) ((j.q_scale : ℝ)/4)))
    (hk : K' ⊆ ball j.D.center (j.D.rad : ℝ))
    {t : ℝ} (ht : t ∈ Ico t₁ 1) (htR : (Q.η (φ t)).im = 0)
    (hw : ∀ u ∈ Icc (0 : ℝ) ((φ t : ℝ) - (φ t₁ : ℝ)),
      ‖loewnerTip (shiftDrive Q.toDrive.realDriver (φ t₁)) u‖ < capRatio*ε) :
    (∃ l ∈ Ioo t 1, ∀ v ∈ Icc t₁ l,
      dist (value ((Ψ w).2.run v)) j.D.center < (j.D.rad : ℝ) ∧
      ‖localRec_invExt Ψ j w (value ((Ψ w).2.run v))‖ ≤ 1/2) ∧
    b t ∈ localRec_Fext Ψ j w '' (Complex.ofReal '' Ioo (-1) 1) := by
  obtain ⟨l, hl, hlt⟩ := late_trace h ht hw
  have hk4 : closedHalf 2 ⊆ shoreDisk 4 := closedHalf_subset (by norm_num)
  have hext : localRec_Fext Ψ j w = extH (localRec_F Ψ j w) := localRec_Fext_eq_extH
  have hcont : ContinuousOn (localRec_Fext Ψ j w) (closedHalf 2) := by
    rw [hext]; exact c.ext_cont.mono hk4
  have hinj : InjOn (localRec_Fext Ψ j w) (closedHalf 2) := by
    rw [hext]; exact c.ext_inj.mono hk4
  have key : ∀ v ∈ Icc t₁ l, ∃ y : ℂ, y ∈ shoreDisk (1/4) ∧ localRec_Fext Ψ j w y = b v ∧
      ((Q.η (φ v)).im = 0 → y.im = 0) ∧
      dist (value ((Ψ w).2.run v)) j.D.center < (j.D.rad : ℝ) ∧
      localRec_invExt Ψ j w (value ((Ψ w).2.run v)) = y := by
    intro v hv
    obtain ⟨z, hz, hzb, hzr⟩ := hlt v hv
    obtain ⟨y, hy, hGy, hyr⟩ := cap_small he j.hq_scale hg hi hu hr hs hz
    have hy2 : y ∈ closedHalf 2 := ⟨hy.1, le_of_lt (hy.2.trans (by norm_num))⟩
    have hy4 : y ∈ shoreDisk 4 := hk4 hy2
    have hsp := c.spec hy4
    have hv1 : v < 1 := hv.2.trans_lt hl.2
    have hv0 : 0 < v := h.t₁_pos.trans_le hv.1
    have hFy : extH (localRec_F Ψ j w) y = b v :=
      h.f_inj (c.ext_H hy4) (h.b_H v ⟨hv0, hv1⟩) (by rw [hsp.2.1, hGy, hzb])
    have hFy' : localRec_Fext Ψ j w y = b v := by rw [hext]; exact hFy
    have hbv : value ((Ψ w).2.run v) = b v := by rw [hb]
    refine ⟨y, hy, hFy', fun h0 => hyr (hzr h0), ?_, ?_⟩
    · rw [hbv, ← hFy]; exact mem_ball.1 (hk hsp.1)
    · rw [hbv, ← hFy']; exact invExt_Fext hcont hinj hy2
  refine ⟨⟨l, hl, fun v hv => ?_⟩, ?_⟩
  · obtain ⟨y, hy, -, -, hd, hiv⟩ := key v hv
    refine ⟨hd, ?_⟩
    rw [hiv]; linarith [hy.2]
  · obtain ⟨y, hy, hFy, hyr, -, -⟩ := key t ⟨ht.1, hl.1.le⟩
    have hyre : y = (y.re : ℂ) := Complex.ext (by simp) (by simpa using hyr htR)
    have h1 : |y.re| ≤ ‖y‖ := Complex.abs_re_le_norm y
    have h2 : |y.re| < 1 := by linarith [hy.2]
    exact ⟨y, ⟨y.re, abs_lt.1 h2, hyre.symm⟩, hFy⟩

end IGBlueprint.Lib.N27_4
