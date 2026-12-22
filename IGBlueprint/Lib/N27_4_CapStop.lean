import IGBlueprint.Lib.N27_4ClearEvent
import IGBlueprint.Lib.N27_4CapAngle
import IGBlueprint.Lib.N27_4HeldCap
import IGBlueprint.Lib.N27_4HeldExit
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N27_4LocalRecGeom
import IGBlueprint.Lib.N27_4StageRestart
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 27.4: the landing cap stops at its exit and reads the restarted segment (card 43)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open Sec2.Assembly Exist.Param12

theorem cap_stop {k δ_col : ℝ} {e : Side} {g : GatePair}
    {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {j : LocalRecSpec p} {w : Fld p.obsWin}
    {Q_q : Stage} {P f₀ : ℂ → ℂ} {X : ℝ → ℝ} {φ_y : ℝ → ℝ≥0} {t₀ : ℝ} {S : Set ℂ}
    (h : N27_4HeldCut.HeldCut e.opp.sign Q_q P f₀ (Metric.closedBall j.D.center (j.D.rad : ℝ))
      S (fun u => value ((Ψ w).1.run u)) (fun u => value ((Ψ w).2.run u))
      X φ_y (localRec_sRec Ψ j w) t₀ (localRec_tRec Ψ j w))
    {G : ℂ → ℂ} (c : N27_4HeldCut.CapChart h
      (Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)) (localRec_F Ψ j w) G)
    (htf : localRec_tFin Ψ j w < 1) (W : Word) (α : ℂ → ℝ) :
    let R := localRec_Robs Ψ j w
    let b := boundaryPassage k g.β (Ψ w).2
    let L : Launch := ⟨W, pt ∘ G ∘ value, α⟩
    (∀ t ∈ Ico R.incoming R.finish, b.pos t ∈ R.chart.f '' (closure H ∩ Metric.ball 0 1)) ∧
    b.pos R.finish ∈ R.chart.f '' (closure H ∩ circle) ∧
    L.segment (N6_3Nest.semiNest 1) (Q_q.liftedFuture (φ_y R.incoming)) = R.segment b := by
  intro R b L
  obtain ⟨R', hR'g, hR'c, hlift, hR'0, hR'H, hR'e⟩ :=
    N27_4StageRestart.exists_restart h.gen h.cont h.zero h.life h.τ_pos
  have hsub : N27_4CapBoundary.closedHalf 2 ⊆ N27_4CapBoundary.shoreDisk 4 :=
    N27_4CapBoundary.closedHalf_subset (by norm_num)
  have hEc : ContinuousOn (localRec_Fext Ψ j w) (N27_4CapBoundary.closedHalf 2) := by
    rw [localRec_Fext_eq_extH]; exact c.ext_cont.mono hsub
  have hEi : InjOn (localRec_Fext Ψ j w) (N27_4CapBoundary.closedHalf 2) := by
    rw [localRec_Fext_eq_extH]; exact c.ext_inj.mono hsub
  have h12 : N27_4CapBoundary.closedHalf 1 ⊆ N27_4CapBoundary.closedHalf 2 := fun z hz =>
    ⟨hz.1, hz.2.trans one_le_two⟩
  have hinv : ∀ z ∈ N27_4CapBoundary.closedHalf 1,
      localRec_invExt Ψ j w (N27_4CapBoundary.extH (localRec_F Ψ j w) z) = z := fun z hz => by
    rw [← localRec_Fext_eq_extH]; exact invExt_Fext hEc hEi (h12 hz)
  have hr : 0 < (j.D.rad : ℝ) := j.hDv.1
  have hK' : ∀ y ∈ Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8),
      dist y j.D.center < (j.D.rad : ℝ) := fun y hy => by
    rw [Metric.mem_closedBall] at hy; linarith
  have hex : localRec_tRec Ψ j w < localRec_tFin Ψ j w ∧
      ∃ z : ℝ → ℂ, ContinuousOn z (Icc (localRec_tRec Ψ j w) (localRec_tFin Ψ j w)) ∧
        z (localRec_tRec Ψ j w) = 0 ∧
        (∀ u ∈ Ico (localRec_tRec Ψ j w) (localRec_tFin Ψ j w),
          z u ∈ N27_4CapBoundary.shoreDisk 1) ∧
        z (localRec_tFin Ψ j w) ∈ N27_4CapBoundary.closedHalf 1 ∧
        ‖z (localRec_tFin Ψ j w)‖ = 1 ∧
        ∀ u ∈ Icc (localRec_tRec Ψ j w) (localRec_tFin Ψ j w),
          N27_4CapBoundary.extH (localRec_F Ψ j w) (z u) = value ((Ψ w).2.run u) ∧
            G (z u) = R'.η (φ_y u - φ_y (localRec_tRec Ψ j w)) :=
    c.exit hR'c hR'0 hR'H hR'e hinv hK' htf
  obtain ⟨h1, z, hzc, -, hzin, hzf, hzn, hz⟩ := hex
  have hcl : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
  have hE : ∀ u ∈ Icc (localRec_tRec Ψ j w) (localRec_tFin Ψ j w),
      localRec_Fext Ψ j w (z u) = value ((Ψ w).2.run u) := fun u hu => by
    rw [localRec_Fext_eq_extH]; exact (hz u hu).1
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have ht' : t ∈ Ico (localRec_tRec Ψ j w) (localRec_tFin Ψ j w) := ht
    have h2 := hzin t ht'
    refine ⟨z t, ⟨by rw [hcl]; exact h2.1, mem_ball_zero_iff.2 h2.2⟩, ?_⟩
    exact hE t ⟨ht'.1, ht'.2.le⟩
  · refine ⟨z (localRec_tFin Ψ j w), ⟨by rw [hcl]; exact hzf.1,
      mem_sphere_zero_iff_norm.2 hzn⟩, ?_⟩
    exact hE _ ⟨h1.le, le_rfl⟩
  · have hL : L.segment (N6_3Nest.semiNest 1) (Q_q.liftedFuture (φ_y (localRec_tRec Ψ j w))) =
        (R'.path.through ((pt ∘ G ∘ value) '' (N6_3Nest.arc 1).trace)).map
          (InverseOn (pt ∘ G ∘ value)
            (closure (onSphere (N6_3Nest.semiCap 3).inside))) := by
      have h3 : (N6_3Nest.semiNest 1).outer = N6_3Nest.semiCap 3 := by
        change N6_3Nest.semiCap (3 * 1) = N6_3Nest.semiCap 3
        rw [mul_one]
      rw [hlift]
      unfold Launch.segment
      rw [h3]
      rfl
    change L.segment (N6_3Nest.semiNest 1) (Q_q.liftedFuture (φ_y (localRec_tRec Ψ j w))) = R.segment b
    rw [hL, c.segment_eq hR'g hR'c h1 htf hzc hzin hzf hzn (fun u hu => (hz u hu).2)]
    refine N17_2Chart.ofFun_congr fun s => ?_
    set u : ℝ := localRec_tRec Ψ j w + (s : ℝ) * (localRec_tFin Ψ j w - localRec_tRec Ψ j w)
      with hudef
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hu : u ∈ Icc (localRec_tRec Ψ j w) (localRec_tFin Ψ j w) := by
      constructor
      · have := mul_nonneg hs0 (sub_nonneg.2 h1.le)
        linarith
      · have := mul_le_mul_of_nonneg_right hs1 (sub_nonneg.2 h1.le)
        linarith
    have hz1 : z u ∈ N27_4CapBoundary.closedHalf 1 := by
      rcases hu.2.lt_or_eq with hlt | heq
      · have h2 := hzin u ⟨hu.1, hlt⟩
        exact ⟨h2.1, h2.2.le⟩
      · rw [heq]; exact hzf
    have hcl2 : closure (halfDisk 2) = N27_4CapBoundary.closedHalf 2 := closure_halfDisk_eq two_pos
    have hmem : z u ∈ closure (halfDisk 2) := by rw [hcl2]; exact h12 hz1
    have hinvu : R.chart.inv (value ((Ψ w).2.run u)) = z u := by
      have hex : ∃ x, x ∈ closure (halfDisk 2) ∧
          localRec_Fext Ψ j w x = value ((Ψ w).2.run u) := ⟨z u, hmem, hE u hu⟩
      have hsp := Classical.epsilon_spec hex
      refine hEi (hcl2 ▸ hsp.1) (h12 hz1) ?_
      exact hsp.2.trans (hE u hu).symm
    change pt (z u) = pt (R.chart.inv (value ((Ψ w).2.run u)))
    rw [hinvu]

end IGBlueprint.Lib.N27_4
