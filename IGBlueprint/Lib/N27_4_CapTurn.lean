import IGBlueprint.Lib.N27_4ClearEvent
import IGBlueprint.Lib.N27_4CapAngle
import IGBlueprint.Lib.N27_4HeldCap
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N27_4LocalRecGeom
import IGBlueprint.Lib.N27_4_TurnLock
import IGBlueprint.Lib.N27_4_TurnRead
import IGBlueprint.Lib.N27_4_CalShift

/-!
# Node 27.4: the calibrated turn of the landing cap (card 42)

`h0` (the incoming curve starts on `ℝ`) was added to the card: without it `b.arg` is an
unconstrained choice.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open Sec2.Assembly Exist.Param12

theorem cap_turn {k δ_col : ℝ} {e : Side} {g : GatePair}
    {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {j : LocalRecSpec p} {w : Fld p.obsWin}
    (hw : w ∈ localRec_Bobs Ψ e j)
    {Q_q : Stage} {P f₀ : ℂ → ℂ} {X : ℝ → ℝ} {φ_y : ℝ → ℝ≥0} {t₀ : ℝ} {S : Set ℂ}
    (h : N27_4HeldCut.HeldCut e.opp.sign Q_q P f₀ (Metric.closedBall j.D.center (j.D.rad : ℝ))
      S (fun u => value ((Ψ w).1.run u)) (fun u => value ((Ψ w).2.run u))
      X φ_y (localRec_sRec Ψ j w) t₀ (localRec_tRec Ψ j w))
    {G : ℂ → ℂ} (c : N27_4HeldCut.CapChart h
      (Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)) (localRec_F Ψ j w) G)
    (hΨ2_sim : (Ψ w).2.Simple)
    (h0 : (value ((Ψ w).2.run 0)).im = 0)
    (hΨ2_fin : ∀ t ∈ Ico (0 : ℝ) 1, (Ψ w).2.run t ≠ pole) :
    let R := localRec_Robs Ψ j w
    let a := boundaryPassage k g.α (Ψ w).1
    let b := boundaryPassage k g.β (Ψ w).2
    R.chart.withLift R.arg ∧
    (∃ x y, R.chart.realizes e a b R.old R.incoming x y ∧
      ∀ᶠ v in 𝓝[<] R.incoming, b.arg v R.incoming - R.chart.turn (y v) 0 = e.select 0 Real.pi) ∧
    (∀ᶠ v in 𝓝[<] (localRec_tRec Ψ j w), ∀ y : ℝ, y ∈ Icc (-1 : ℝ) 1 →
      e.opp.sign * y < 0 → localRec_Fext Ψ j w y = value ((Ψ w).2.run v) →
      (boundaryPassage k g.β (Ψ w).2).arg v (localRec_tRec Ψ j w) -
        localRec_turn Ψ j w y 0 = e.select 0 Real.pi) := by
  intro R a b
  have hpre : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf) :=
    hw.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub : N27_4CapBoundary.closedHalf 2 ⊆ N27_4CapBoundary.shoreDisk 4 :=
    N27_4CapBoundary.closedHalf_subset (by norm_num)
  have hEc : ContinuousOn (localRec_Fext Ψ j w) (N27_4CapBoundary.closedHalf 2) := by
    rw [localRec_Fext_eq_extH]; exact c.ext_cont.mono hsub
  have hEi : InjOn (localRec_Fext Ψ j w) (N27_4CapBoundary.closedHalf 2) := by
    rw [localRec_Fext_eq_extH]; exact c.ext_inj.mono hsub
  have hcl : closure (halfDisk 2) = N27_4CapBoundary.closedHalf 2 := closure_halfDisk_eq two_pos
  have hEc' : ContinuousOn (localRec_Fext Ψ j w) (closure (halfDisk 2)) := by rw [hcl]; exact hEc
  have hEi' : InjOn (localRec_Fext Ψ j w) (closure (halfDisk 2)) := by rw [hcl]; exact hEi
  have hop : IsOpen (halfDisk 2) := N26_2.isOpen_halfDisk 2
  have hconf := localRec_F_conformal_of_preconnected Ψ j hpre
  obtain ⟨-, -, -, -, hFd, -, -, -, -, -, hFl⟩ := hconf
  have hEF : EqOn (localRec_Fext Ψ j w) (localRec_F Ψ j w) (halfDisk 2) := fun z hz => if_pos hz.1
  have hEd : DifferentiableOn ℂ (localRec_Fext Ψ j w) (halfDisk 2) :=
    (hFd.mono inter_subset_left).congr hEF
  have hEl : Lift (halfDisk 2) (localRec_Fext Ψ j w) (localRec_arg Ψ j w) := by
    refine ⟨hFl.1.mono inter_subset_left, fun z hz => ?_⟩
    rw [(hEF.deriv hop) hz]
    exact hFl.2 z hz.1
  have hex := exists_pairLift_matching_arg hEc' hEi' hEd hEl
  have hturn : localRec_turn Ψ j w = hex.choose := by
    funext z₁ z₂
    unfold localRec_turn
    rw [dif_pos hex]
  have hTboth : PairLift (closure (halfDisk 2)) (localRec_Fext Ψ j w) (localRec_turn Ψ j w) ∧
      ∀ z ∈ halfDisk 2, Tendsto (localRec_turn Ψ j w z) (𝓝[≠] z) (𝓝 (localRec_arg Ψ j w z)) := by
    rw [hturn]; exact hex.choose_spec
  obtain ⟨hT, hTt⟩ := hTboth
  obtain ⟨x, hx0, hx⟩ := c.front_param
  obtain ⟨y, hy0, hy⟩ := c.back_param
  have hopp : e.opp.sign = -e.sign := N6_6.opp_sign e
  have hfront : ∀ᶠ u in 𝓝[>] (localRec_sRec Ψ j w),
      x u ∈ e.opp.ray ∧ localRec_Fext Ψ j w (x u) = a.pos u := by
    filter_upwards [hx] with u hu
    refine ⟨hu.2.1, ?_⟩
    rw [localRec_Fext_eq_extH]; exact hu.2.2
  have hback : ∀ᶠ v in 𝓝[<] (localRec_tRec Ψ j w),
      y v ∈ e.ray ∧ localRec_Fext Ψ j w (y v) = b.pos v := by
    filter_upwards [hy] with v hv
    have h1 : 0 < e.sign * y v := by
      have h2 := hv.2.1
      rw [hopp, neg_mul] at h2
      linarith
    refine ⟨h1, ?_⟩
    rw [localRec_Fext_eq_extH]; exact hv.2.2
  have hE0b : localRec_Fext Ψ j w 0 = value ((Ψ w).2.run (localRec_tRec Ψ j w)) := by
    rw [localRec_Fext_eq_extH]; exact c.ext_zero
  have hreal : R.chart.realizes e a b R.old R.incoming x y := by
    refine ⟨two_pos, hEc', hEi', hEd, hT, ?_, hE0b, hx0, hy0, hfront, hback⟩
    exact hE0b.trans h.land.symm
  have hmem : ∀ z : ℝ, z ∈ Icc (-1 : ℝ) 1 → (z : ℂ) ∈ N27_4CapBoundary.closedHalf 2 :=
    fun z hz => by
      refine ⟨by simp, ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.2 hz).trans one_le_two
  have him : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (value ((Ψ w).2.run t)).im := fun t ht =>
    le_of_lt (h.b_H t ht)
  have hspec := boundaryPassage_spec (k := k) (θ := g.β) (c := (Ψ w).2) hΨ2_fin
    (hΨ2_sim.mono Ico_subset_Icc_self) h0 him
  have hbt : b.localArc (localRec_tRec Ψ j w) :=
    hspec.2.2 _ ⟨h.t₁_pos, h.t_mem.2.2⟩
  obtain ⟨n, hn⟩ := exists_calibrated_shift (V := R.chart) hbt hreal
  have hinv : ∀ᶠ v in 𝓝[<] (localRec_tRec Ψ j w),
      localRec_invExt Ψ j w (value ((Ψ w).2.run v)) = (y v : ℂ) := by
    filter_upwards [hy, hback] with v hv hv'
    have h1 : localRec_Fext Ψ j w (y v) = value ((Ψ w).2.run v) := hv'.2
    rw [← h1]
    exact invExt_Fext hEc hEi (hmem _ hv.1)
  have hnear : ∀ᶠ v in 𝓝[<] (localRec_tRec Ψ j w),
      b.arg v (localRec_tRec Ψ j w) -
        (localRec_turn Ψ j w (localRec_invExt Ψ j w (value ((Ψ w).2.run v))) 0 +
          (n : ℝ) * fullTurn) = e.select 0 Real.pi := by
    filter_upwards [hn, hinv] with v h1 h2
    rw [h2]; exact h1
  have hread : ∀ᶠ v in 𝓝[<] (localRec_tRec Ψ j w), ∀ q : ℚ, (q : ℝ) = v →
      secArgLift (Ψ w).2 q (localRec_tRec Ψ j w) = b.arg v (localRec_tRec Ψ j w) ∧
      localRec_turnLift Ψ j w q =
        localRec_turn Ψ j w (localRec_invExt Ψ j w (value ((Ψ w).2.run v))) 0 := by
    filter_upwards [hy, hback, hinv, Ioo_mem_nhdsLT h.t₁_pos] with v hv hv' hi hvI q hq
    subst hq
    refine ⟨secArgLift_eq_boundaryPassage_arg (k := k) (θ := g.β) hvI.1.le hvI.2 h.t_mem.2.2
      ⟨hspec.1, hspec.2.1⟩, ?_⟩
    rw [hi]
    have hylt : |y (q : ℝ)| < 2 := lt_of_le_of_lt (abs_le.2 hv.1) one_lt_two
    have hyne : y (q : ℝ) ≠ 0 := fun hz => by
      have h1 := hv.2.1
      rw [hz, mul_zero] at h1
      exact lt_irrefl _ h1
    exact turn_read hylt hyne hEc' hEi' hEd hEl hv'.2 hE0b hT hTt
  have hn0 : n = 0 := turn_lock hw hnear hread
  have hcal : ∀ᶠ v in 𝓝[<] (localRec_tRec Ψ j w),
      b.arg v (localRec_tRec Ψ j w) - localRec_turn Ψ j w (y v) 0 = e.select 0 Real.pi := by
    filter_upwards [hn] with v hv
    change b.arg v (localRec_tRec Ψ j w) -
      (localRec_turn Ψ j w (y v) 0 + (n : ℝ) * fullTurn) = e.select 0 Real.pi at hv
    rw [hn0, Int.cast_zero, zero_mul, add_zero] at hv
    exact hv
  refine ⟨⟨hEl, hTt⟩, ⟨x, y, hreal, hcal⟩, ?_⟩
  filter_upwards [hcal, hy, hback] with v h1 h2 h3 y' hy' _ hval
  have he : (y' : ℂ) = (y v : ℂ) := hEi (hmem _ hy') (hmem _ h2.1) (hval.trans h3.2.symm)
  rw [he]; exact h1

end IGBlueprint.Lib.N27_4
