import IGBlueprint.Lib.N4_7Meas
import IGBlueprint.Lib.N9_5FinCpl

/-!
# Node 18.1, the critical coupling: facts for every parameter below eight

* `ae_dim`: the interior dimension of the path is at most `1 + k/8`, for `0 < k < 8` (node 4.7 states it for `k ≤ 4`);
* `ae_thin8`: so the trace is null and thin;
* `ae_sob`, `ae_sobJ`: the field of an adjacent word and its reversed reading are regular, for `0 < k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N9_5Fin
open IGBlueprint.Lib.N7_1F (J)

section Dim
open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N4_7Dim

attribute [local instance] sphMetric sph_secondCountable

/-- **The interior dimension** of the path, for every parameter below eight. -/
theorem ae_dim {k : ℝ} (hk : 0 < k) (hk8 : k < 8) {w : Word} (hw : w.ordered) :
    ∀ᵐ c ∂chordal k w, dimH (IGBlueprint.H ∩ c.finiteTrace) ≤ ENNReal.ofReal (1 + k / 8) := by
  have hS := N4_7Meas.measurableSet_dimH_le
  have hSL : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (IGBlueprint.Lib.StageLaw.exists_isStageLaw hk hw)
  obtain ⟨e, X, hR, hXa, hlaw⟩ := hSL
  have hrun : ∀ᵐ ω ∂e.law, dimH (IGBlueprint.H ∩ (X ω).path.finiteTrace) ≤ ENNReal.ofReal (1 + k / 8) := by
    obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
    have := hEv.1
    filter_upwards [ae_dimH_le hk hk8 hEv.2, hae] with ω hd hfg
    exact (dimH_mono (finiteTrace_subset hfg.2)).trans (hd (X ω).η hfg.2.1)
  show ∀ᵐ c ∂(stageLaw k w).map Stage.path, _
  rw [ae_map_iff (aemeasurable_path hk hw) (hS _)]
  have h1 : ∀ᵐ a ∂stageLaw k w, a ∈ good ∧
      dimH (IGBlueprint.H ∩ (Curve.ofRaw (raw a)).finiteTrace) ≤ ENNReal.ofReal (1 + k / 8) := by
    rw [← hlaw, ae_map_iff (p := fun a : Stage => a ∈ good ∧
      dimH (IGBlueprint.H ∩ (Curve.ofRaw (raw a)).finiteTrace) ≤ ENNReal.ofReal (1 + k / 8)) hXa
      (measurableSet_good.inter (measurable_path' (hS _)))]
    filter_upwards [hrun, hR.2.2] with ω hd hfg
    have hg := good_of_generated hfg.2
    exact ⟨hg, by rw [← path_eq_raw hg]; exact hd⟩
  filter_upwards [h1] with a ha
  rw [path_eq_raw ha.1]
  exact ha.2

end Dim

variable {k : ℝ}

theorem ae_thin8 (hk : 0 < k) (hk8 : k < 8) {w : Word} (hw : w.ordered) :
    ∀ᵐ c ∂chordal k w, dimH (IGBlueprint.H ∩ c.finiteTrace) < 2 ∧
      volume (IGBlueprint.H ∩ c.finiteTrace) = 0 := by
  filter_upwards [ae_dim hk hk8 hw] with c h
  refine ⟨h.trans_lt ?_, N28_4Fin.volume_zero_of_dimH (d := 1 + k / 8) (by linarith) h⟩
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)

theorem snd_two (hk : 0 < k) {l r : ℝ} (hw : (Word.adjacent l r).ordered) :
    (paired k (.adjacent l r)).map Prod.snd =
      gffLaw hWin (two (lam k * (1 + r)) (-lam k * (1 + l))) :=
  (N37_3.paired_snd hk hw).trans (N15_6.gffLaw_congr (mean_adj k _ _))

/-- The field is regular. -/
theorem ae_sob (hk : 0 < k) {l r : ℝ} (hw : (Word.adjacent l r).ordered) :
    ∀ᵐ x ∂paired k (.adjacent l r), ∀ s : ℝ, 0 < s → NegSobolev s x.2 := by
  have h := neg_smooth N7_1F.hWin_adm (two_ext (lam k * (1 + r)) (-lam k * (1 + l))).1
  rw [← snd_two hk hw] at h
  exact ae_of_ae_map measurable_snd.aemeasurable h

/-- The reversed and re-lifted field is regular. -/
theorem ae_sobJ (hk : 0 < k) {l r : ℝ} (hw : (Word.adjacent l r).ordered) :
    ∀ᵐ x ∂paired k (.adjacent l r), ∀ s : ℝ, 0 < s →
      NegSobolev s (pullAdd hWin J (fun z => 2 * lift k z) x.2) := by
  set A := lam k * (1 + r)
  set B := -lam k * (1 + l)
  have hh : ∀ A B : ℝ, InnerProductSpace.HarmonicOnNhd (two A B) hWin := fun A B => (two_ext A B).1
  have hc : ContinuousOn (two A B) (points hWin) := fun z hz =>
    (hh A B z hz).1.continuousAt.continuousWithinAt
  have e2 : (gffLaw hWin (two A B)).map (pullAdd hWin J fun z => 2 * lift k z) =
      gffLaw hWin (two (B - π * chi k) (A + π * chi k)) := by
    refine (pull_law N7_1F.hWin_adm N7_1F.hWin_adm J_bij hc (cont_two_lift k)).trans
      (N15_6.gffLaw_congr fun z hz => ?_)
    have hp := Real.pi_pos.ne'
    show two A B (J z) + 2 * lift k z = _
    unfold two lift
    rw [arg_J hz]
    field_simp
    ring
  have h := neg_smooth N7_1F.hWin_adm (hh (B - π * chi k) (A + π * chi k))
  rw [← e2, ← snd_two hk hw] at h
  exact ae_of_ae_map measurable_snd.aemeasurable
    (ae_of_ae_map (meas_pull J_bij (cont_two_lift k)).aemeasurable h)

end IGBlueprint.Lib.N18_1Fin
