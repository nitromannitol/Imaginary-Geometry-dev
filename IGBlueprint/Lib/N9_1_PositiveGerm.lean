import IGBlueprint.Lib.N6_3Field
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N6_3Match
import IGBlueprint.Lib.N7_1All
import IGBlueprint.Lib.N7_1
import IGBlueprint.Profiles

/-!
# Node 9.1: the initial germ for every positive k
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3

/-- Exact `0 < k` version of `N6_3.init_germ_of` (never uses `k < 4`). -/
theorem init_germ_of_pos {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) (hseed : SeedExt k w)
    (T : Set Curve) (hT : Germ stubSeq T) :
    chordal k w T = adjLaw k (w.cum .left 0) (w.cum .right 0) T := by
  have hS : IsStageLaw k w (stageLaw k w) := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw.1)
  obtain ⟨e, X, hR, hlaw⟩ := hS
  obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := hR
  haveI := hE.1
  have hζ : ∀ᵐ ω ∂e.law, (Drive.life ∘ (Stage.toDrive ∘ X)) ω = ⊤ :=
    InteractingSLE.Theorem14.GW0.ae_lifetime_eq_top_of_neg_two_lt hw.1 (leftAdm hw)
      (rightAdm hw) hE.2
  have hgood : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ ∧ Continuous (X ω).W ∧ (X ω).W 0 = 0 := by
    filter_upwards [hζ, hE.2.2.2.2.2] with ω h1 hp
    rw [h1] at hp
    exact ⟨h1, continuousOn_univ.1 (by simpa using hp.2.2.2.1), hp.1⟩
  have ha : -2 < w.cum .left 0 := hw.2 .left 0 le_rfl
  have hb : -2 < w.cum .right 0 := hw.2 .right 0 le_rfl
  obtain ⟨nL, nR, xL, xR, ρL, ρR, VL', VR', pL, pR, hord, hpL, hpR, hsL, hsR, hE'⟩ :=
    hseed e.law F _ _ _ B _ hE.2
  have hΦ : ∀ᵐ ω ∂e.law, ((fun t => (X ω).W t) ∈ germA T hT ↔
      adjLaw k (w.cum .left 0) (w.cum .right 0) T = 1) := by
    refine InteractingSLE.CfNoReturn.Germ.ae_of_twoSeed hk hord hpL hpR hE' hζ
      (Φ := fun x => (x ∈ germA T hT ↔ adjLaw k (w.cum .left 0) (w.cum .right 0) T = 1)) ?_ ?_
    · intro x x' _ _ _ _ hxx' hx
      rwa [← germ_local (germA_past hT) hxx']
    · intro Q _ 𝓖 Gw Gl Gr Bh ζG hG
      rw [hsL, hsR] at hG
      exact twoSeed_ae hk ha hb hG hT
  have hm : MeasurableSet {ω | (X ω).W ∈ germA T hT} :=
    (measurable_stageW.comp hXm) (measurableSet_germA hT)
  have hval : e.law {ω | (X ω).W ∈ germA T hT} = adjLaw k (w.cum .left 0) (w.cum .right 0) T := by
    rcases adj_germ_zeroOne k _ _ hk ha hb T hT with h0 | h1
    · rw [h0, measure_eq_zero_iff_ae_notMem]
      filter_upwards [hΦ] with ω h hmem
      rw [h0] at h
      exact zero_ne_one (h.1 hmem)
    · rw [h1, ← prob_compl_eq_zero_iff hm, measure_eq_zero_iff_ae_notMem]
      filter_upwards [hΦ] with ω h hmem
      exact hmem (h.2 h1)
  calc chordal k w T = (e.law.map X).map Stage.path T := by
        unfold chordal
        rw [← hlaw.2]
    _ = e.law {ω | (X ω).W ∈ germA T hT} := stage_germ ⟨hXm, ⟨F, B, hE⟩, hae⟩ hgood hT
    _ = _ := hval

/-- Initial germ identification for every `0 < k` and every `legal` word `w`. -/
theorem init_germ_pos {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal)
    (T : Set Curve) (hT : Germ stubSeq T) :
    chordal k w T = adjLaw k (w.cum .left 0) (w.cum .right 0) T := by
  have hpL : (seeded w).xL ⟨0, by simp [seeded]⟩ = 0 := rfl
  have hpR : (seeded w).xR ⟨0, by simp [seeded]⟩ = 0 := rfl
  rw [← chordal_more hk hw.1, init_germ_of_pos hk (legal_more hw)
    (seedExt_of_marks (ordered_more hw.1) hpL hpR) T hT, cum_more, cum_more]

end IGBlueprint.Lib.N9_1
