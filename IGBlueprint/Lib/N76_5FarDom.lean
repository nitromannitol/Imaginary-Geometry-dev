import IGBlueprint.Lib.N76_5FarDomA
import IGBlueprint.Lib.N76_5FarDomB

/-! Lemma 76.5, far field: the law of the code of the marked bead, conditioned on the event, is
dominated by one finite measure, uniformly in the scale, and that measure is absolutely continuous
with respect to the codes of the beads of an unconditioned sample. The code of a bead consists of
its field normalized to left length one, the difference of the two shore totals before it divided
by its left length, and the counts of the later beads rescaled by that length. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.N765

open IGBlueprint.Lib.N76_4Poisson

set_option maxHeartbeats 4000000 in
/-- **The domination.** -/
theorem far_dom {γ W : ℝ} {M : Measure BeadSequence} (hγ : 0 < γ) (hW : W < γ ^ 2 / 2)
    (hdisk : DiskReadings γ W) (hBW : BeadWindow γ W) (h : quantumWedge γ W M)
    (hLib : LibraryPoisson)
    (hfin : ∀ N, diskHeightLaw γ W N → PoissonCounts M beadMeasure
        ((volume.restrict (Ioi 0)).prod N) →
      ∀ s (ε : ℝ≥0∞), 0 < ε → N {f | ε < beadLen γ s f} < ⊤) :
    ∃ (N : Measure (Fld quantumStrip)) (_ : SigmaFinite N) (L : Measure FarCode) (c : ℝ),
      IsFiniteMeasure L ∧ 0 < c ∧
      (∀ᵐ E ∂M, ∀ k, beadMeasure E (farS N k) < ⊤) ∧
      (∀ᵐ E ∂M, ∀ n, (E n).1 ∈ Icc (1 : ℝ) 2 → 0 < farSize γ (beadPoint E n) →
        ∀ k, (farSuffix γ W (E n).1 (farSize γ (beadPoint E n)) (beadMeasure E))
          (farS N k) < ⊤) ∧
      (∀ (r : ℝ) (H : Set FarCode), MeasurableSet H →
        (M.prod (volume.restrict (Icc (1 : ℝ) 2)))
            {p | ∃ n, beadAt γ r p.1 p.2 n ∧ farCode γ W N p.1 n ∈ H}
          ≤ L H / ENNReal.ofReal c *
            (M.prod (volume.restrict (Icc (1 : ℝ) 2))) {p | ∃ n, beadAt γ r p.1 p.2 n}) ∧
      ((∃ r, (M.prod (volume.restrict (Icc (1 : ℝ) 2))) {p | ∃ n, beadAt γ r p.1 p.2 n} ≠ 0) →
        L ≪ Measure.sum fun n => (M.restrict {E | (E n).1 ∈ Icc (1 : ℝ) 2 ∧
          0 < farGap γ E (E n).1 ∧ 0 < farSize γ (beadPoint E n)}).map
            fun E => farCode γ W N E n) := by
  have hMp : IsProbabilityMeasure M := h.1
  obtain ⟨N, hs, hN, hP, hpalm⟩ := far_palm hγ hdisk h hLib
  have hNfin := hfin N hN hP
  obtain ⟨c, hc, hwin⟩ := hBW N hN hNfin
  have hfinS : FarPieces N M := far_pieces hP
  have hcomp : FarComp γ W N M := far_comp hpalm
  have hevent := far_event hfinS hcomp
  have hα := far_alpha_pos hγ hW
  have hden := far_den h hevent c hwin
  have hbound := far_event_le (M := M) hγ hdisk hN hα
  have hbfin : N (farPair γ ⁻¹' farBstar) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono fun g hg => ?_)
      (hNfin .left (ENNReal.ofReal 1) (by simp))
    have h1 : (8 / 5 : ℝ) < (beadLen γ .left g).toReal := hg.1.1
    have h2 : ENNReal.ofReal 1 < ENNReal.ofReal (beadLen γ .left g).toReal :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) h1)).2 (lt_trans (by norm_num) h1)
    exact h2.trans_le ENNReal.ofReal_toReal_le
  have hLfin : IsFiniteMeasure (farL γ N M) := by
    have : IsFiniteMeasure (N.restrict (farPair γ ⁻¹' farBstar)) :=
      isFiniteMeasure_restrict.2 hbfin.ne
    exact Measure.isFiniteMeasure_map _ _
  refine ⟨N, hs, farL γ N M, c, hLfin, hc, hfinS, far_suffix_finite hfinS hcomp,
    fun r H hH => ?_, fun ⟨r, hr⟩ => far_ac hγ hdisk hN hfinS hcomp r c (hden r) hr⟩
  unfold FarEvent at hevent
  obtain ⟨hSm, hsum⟩ := hevent r H hH
  have e : {p : BeadSequence × ℝ | ∃ n, beadAt γ r p.1 p.2 n ∧ farCode γ W N p.1 n ∈ H}
      = ⋃ n, {p | beadAt γ r p.1 p.2 n ∧ farCode γ W N p.1 n ∈ H} := by
    ext p; simp
  have hδ : 0 < Real.exp (-γ * r / 2) := Real.exp_pos _
  rw [e, hden r]
  refine (measure_iUnion_le _).trans ?_
  rw [hsum]
  refine (hbound r H hH).trans_eq ?_
  have hc0 : ENNReal.ofReal c ≠ 0 := by rwa [Ne, ENNReal.ofReal_eq_zero, not_le]
  set a := ENNReal.ofReal (Real.exp (-γ * r / 2) ^ (-(farAlpha γ W)))
  set J := farI γ M (Real.exp (-γ * r / 2))
  calc a * farL γ N M H * J = farL γ N M H / ENNReal.ofReal c * ENNReal.ofReal c * (a * J) := by
        rw [ENNReal.div_mul_cancel hc0 ENNReal.ofReal_ne_top]; ring
    _ = _ := by ring

end IGBlueprint.N765
