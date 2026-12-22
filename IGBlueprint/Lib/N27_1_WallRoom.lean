import IGBlueprint.Lib.N27_1_WallClock
import IGBlueprint.Lib.N27_1PrefixMap
import IGBlueprint.Lib.N9_8D

/-! # Piece 5e of node 27.1: the range bound of the wall ray is read from rational times -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items

section
namespace WallReadout

variable {k d : ℝ} {e : Side} {x : WallSample} {R : Reader}

theorem wallRoom (hk : flowing k) (ht : typical k e d x)
    (hr : correct WallU R) :
    room R x.1 ↔ Ray.rangeAt hWin Complex.I x.1 ⊆ ball 0 2 := by
  obtain ⟨hT, hpt⟩ := wallPoint hk ht hr
  obtain ⟨ho, -⟩ := wallOrder hk ht
  have hmono : StrictMono (Ray.endTime WallU x.1) :=
    strictMono_nat_of_lt_succ fun m => (ho m).1
  have hgeo : ∀ i, (x.1 i).geometricTo (Ray.endTime WallU x.1 i) := fun i => (ht.2.1 i).2.1
  have hF : ∀ i, (Ray.geometry hWin Complex.I x.1 i).finiteTrace =
      insert Complex.I ((fun t => (x.1 i).η t + Complex.I) '' Iic (Ray.endTime WallU x.1 i)) :=
    fun i => PrefixMap.finiteTrace_prefixTo_map (hgeo i) Complex.I
  constructor
  · intro hroom w hw
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    rw [hF i] at hi
    rcases hi with rfl | ⟨t, hti, rfl⟩
    · simp
    obtain ⟨r, hr2, hrm⟩ := hroom (i+1)
    have hlt : t < Ray.endTime WallU x.1 (i+1) := lt_of_le_of_lt hti (ho i).1
    have heq : (x.1 i).η t = (x.1 (i+1)).η t :=
      add_right_cancel ((wallEta hk ht hti).symm.trans (wallEta hk ht hlt.le))
    have hbound : ‖(x.1 (i+1)).η t + Complex.I‖ ≤ (r : ℝ) := by
      by_contra hcon
      push Not at hcon
      have hc : ContinuousAt (fun s => ‖(x.1 (i+1)).η s + Complex.I‖) t :=
        (((hgeo (i+1)).2.2.1.continuousAt (Iic_mem_nhds hlt)).add continuousAt_const).norm
      have hev : ∀ᶠ s in 𝓝 t, s < Ray.endTime WallU x.1 (i+1) ∧
          (r : ℝ) < ‖(x.1 (i+1)).η s + Complex.I‖ :=
        Filter.Eventually.and (eventually_lt_nhds hlt) (hc.eventually (lt_mem_nhds hcon))
      obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (hab.1.trans hab.2)
      have hq : (q : ℝ) < Ray.endTime WallU x.1 (i+1) ∧
          (r : ℝ) < ‖(x.1 (i+1)).η q + Complex.I‖ := hsub ⟨hq1, hq2⟩
      have h := hrm q (by rw [hT]; exact hq.1)
      rw [hpt _ ⟨i+1, hq.1.le⟩, wallEta hk ht hq.1.le] at h
      exact absurd h (not_le.2 hq.2)
    rw [mem_ball, dist_zero_right]
    show ‖(x.1 i).η t + Complex.I‖ < 2
    rw [heq]
    exact lt_of_le_of_lt hbound (by exact_mod_cast hr2)
  · intro hsub m
    set K := (Ray.geometry hWin Complex.I x.1 m).finiteTrace with hK
    have hKsub : K ⊆ ball 0 2 := fun w hw => hsub (mem_iUnion.2 ⟨m, hw⟩)
    have hKc : IsCompact K :=
      Metric.isCompact_of_isClosed_isBounded
        ((N9_8.isClosed_trace _).preimage OnePoint.continuous_coe)
        (isBounded_ball.subset hKsub)
    have hne : K.Nonempty := ⟨Complex.I, by rw [hK, hF m]; exact mem_insert _ _⟩
    obtain ⟨w0, hw0, hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
    have h0 : ‖w0‖ < 2 := by simpa using hKsub hw0
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h0
    refine ⟨r, by exact_mod_cast hr2, fun t htm => ?_⟩
    rw [hT] at htm
    rw [hpt _ ⟨m, htm.le⟩, wallEta hk ht htm.le]
    have hmem : (x.1 m).η t + Complex.I ∈ K := by
      rw [hK, hF m]
      exact mem_insert_of_mem _ ⟨t, htm.le, rfl⟩
    exact (hmax hmem).trans hr1.le

end WallReadout
end
end Items
end IGBlueprint.Lib.N27_1.Q025
