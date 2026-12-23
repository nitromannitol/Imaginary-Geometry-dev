import IGBlueprint.Lib.N72_6FinJoi
import IGBlueprint.Lib.N72_2FinFuse
import IGBlueprint.Lib.N72_2FinWrd

/-!
# Node 72.6, `CritStep`: from the avoiding weight on nothing joins

`no_join`: for `avoid p.K ≤ p.c` the marks never fuse, the collision time is read as `0`, and no disk contains the beginning of the path. So the clause of the
disks after the joining one is empty for these profiles (72.1 needs it).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N60_4Fin (ft_mem)

variable {p : ConeProfile}

/-- What holds for the path of every good profile with a legal word: it lives for ever, it starts at `1`, and all its restarts are generated. -/
theorem ae_start (hp : p.good) (hc : -2 < p.c) : ∀ᵐ x ∂markedLaw p, Whole x.1 ∧ N23_1Fin.AllGen x.1.W ∧ x.1.W 0 = 0 := by
  have hK : 0 < p.K := by linarith [hp.1]
  have hl := N72_2Fin.marked_legal hp hc
  refine N72_2Fin.ae_of_radial hp (Q := fun r => Whole r ∧ N23_1Fin.AllGen r.W ∧ r.W 0 = 0) ?_
  have ht : -2 < (N72_2Fin.markedWord p).total := by rw [N72_2Fin.marked_total p]; exact hc
  have hk : ¬ (N72_2Fin.markedWord p).killed := N35_4FinRad.not_killed hK hl ht
  have h1 : ∀ᵐ r ∂radial p.K (N72_2Fin.drift p) (N72_2Fin.markedWord p), ∃ B : Angle, B 0 = 0 ∧ r.solves p.K (N72_2Fin.drift p) (N72_2Fin.markedWord p) B := by
    obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := exists_radialCode_experiment (μ := N72_2Fin.drift p) hK hl.1 hk
    rw [← hL]
    refine ae_radial_of_experiment hX.2.1 hXc ?_
    filter_upwards [hX.2.2.2.2] with c hc
    exact ⟨_, codeNoise_zero c, hc⟩
  filter_upwards [N35_4FinRad.ae_fine (μ := N72_2Fin.drift p) hK hl ht, h1, ae_radial_live_cuts (μ := N72_2Fin.drift p) hK hl.1 hk,
    ae_radialValidityEvent (μ := N72_2Fin.drift p) hK hl.1] with r a1 ⟨B, a2, a3⟩ a4 a5
  exact ⟨N72_2Fin.fine_whole a1, N40_2Cor.allGen_of_event a1.life a4.1 a5, (radial_initial_state a3 a2).1⟩

/-- **From the avoiding weight on no disk joins.** -/
theorem no_join (hp : p.good) (hc : avoid p.K ≤ p.c) : ∀ᵐ x ∂markedLaw p, ∀ B, ¬joinsAt p x B := by
  have hc2 : -2 < p.c := by have h : p.K / 2 - 2 ≤ p.c := hc; linarith [hp.1]
  filter_upwards [ae_start hp hc2, N72_2Fin.fuseStep p hp hc] with x ⟨hw, hg, h0⟩ hf B hB
  obtain ⟨⟨-, a, -, b, c, -⟩, d, -⟩ := N72_3Fin.lift_spec hw hg h0 p x.2
  have c' : ContinuousOn coneProjection (p.lift x).trace := N17_2Rev.continuous_dilation_neg_one.comp_continuousOn c
  obtain ⟨-, t, ht, e⟩ := hB
  have hT : collisionTime p x = 0 := by
    have h1 : N72_3Fin.fusionTime p x.1 = ⊤ := by
      refine sInf_eq_top.2 ?_
      rintro _ ⟨s, -, hs⟩
      exact (hf s hs).elim
    show (N72_3Fin.fusionTime p x.1).toNNReal = 0
    rw [h1]; rfl
  have ht0 : 0 < t := (ft_mem _ _).1.trans_lt ht.1
  have ht1 : t ≤ 1 := ht.2.le.trans (ft_mem _ _).2
  have hsub : ((p.lift x).part 0 t).trace ⊆ (p.lift x).trace := by
    rw [N15_1.trace_part _ le_rfl ht0.le ht1]; exact image_mono (Icc_subset_Icc le_rfl ht1)
  have key : ∀ s ∈ Icc 0 t, coneProjection ((p.lift x).run s) = pt (x.1.tip 0) := fun s hs => by
    have h1 : coneProjection ((p.lift x).run s) ∈ (x.1.arc 0).trace := by
      rw [← hT, ← e, (N7_4Fin.map_facts' (c'.mono hsub)).2.2, N15_1.trace_part _ le_rfl ht0.le ht1]
      exact mem_image_of_mem _ (mem_image_of_mem _ hs)
    rw [hw.arc_trace] at h1
    obtain ⟨_, ⟨v, hv, rfl⟩, e1⟩ := h1
    rw [← e1, le_antisymm hv.2 hv.1]
  obtain ⟨s, hs, hne⟩ := moves a d b le_rfl ht0 ht1
  exact hne ((key s hs).trans (key 0 ⟨le_rfl, ht0.le⟩).symm)

end IGBlueprint.Lib.N72_6Fin
