import IGBlueprint.Lib.N27_4ClearEvent
import IGBlueprint.Lib.N27_4CapAngle
import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N27_4LocalRecGeom

/-!
# Node 27.4: the held cut and the word at the landing record (card 41)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open Sec2.Assembly Exist.Param12

theorem record_end {k d δ_col : ℝ} {e : Side} {g : GatePair}
    {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {j : LocalRecSpec p} {w : Fld p.obsWin}
    (hw : w ∈ localRec_Bobs Ψ e j) (hside : CapSide Ψ j w)
    {Q_q : Stage} {B_q : ℝ≥0 → ℝ}
    {f₀ : ℂ → ℂ}
    {P : ℂ → ℂ} {X : ℝ → ℝ} {φ_y : ℝ → ℝ≥0} {s₁ t₀ : ℝ}
    (hcut : N27_4HeldCut.PocketCut e.opp.sign Q_q P f₀ (fun u => value ((Ψ w).1.run u))
      (fun u => value ((Ψ w).2.run u)) X φ_y s₁ t₀)
    (hpast : ∀ u ∈ Ioc (0 : ℝ) t₀,
      value ((Ψ w).2.run u) ∉ Metric.closedBall j.D.center (j.D.rad : ℝ))
    {Rcv : Stage} (hbank : ∀ x : ℝ, 1 < e.opp.sign * x → P x ∈ Set.range Rcv.η)
    (hQ_hp : IsIntegratedSLEPath k (Word.one e.opp e.opp.sign (d / lam k - 2)).xL
      (Word.one e.opp e.opp.sign (d / lam k - 2)).xR
      (Word.one e.opp e.opp.sign (d / lam k - 2)).ρL
      (Word.one e.opp e.opp.sign (d / lam k - 2)).ρR Q_q.W
      (fun i => Q_q.toDrive.left (Word.one e.opp e.opp.sign (d / lam k - 2)) i)
      (fun i => Q_q.toDrive.right (Word.one e.opp e.opp.sign (d / lam k - 2)) i) B_q Q_q.life)
    (hΨ1_sim : (Ψ w).1.Simple) (hΨ2_sim : (Ψ w).2.Simple)
    (hΨ1_fin : ∀ t ∈ Ico (0 : ℝ) 1, (Ψ w).1.run t ≠ pole) (hΨ2_fin : ∀ t ∈ Ico (0 : ℝ) 1, (Ψ w).2.run t ≠ pole) :
    let τ := φ_y (localRec_tRec Ψ j w)
    let W := Word.one e.opp e.opp.sign (d / lam k - 2)
    (N27_4HeldCut.HeldCut e.opp.sign Q_q P f₀ (Metric.closedBall j.D.center (j.D.rad : ℝ))
      (Set.range Rcv.η) (fun u => value ((Ψ w).1.run u)) (fun u => value ((Ψ w).2.run u))
      X φ_y (localRec_sRec Ψ j w) t₀ (localRec_tRec Ψ j w)) ∧
    Q_q.landingEnd W e.opp (d / lam k - 2) τ ∧
    Q_q.reword W τ = Word.one e.opp 0 (d / lam k - 2) := by
  intro τ W
  have htimes := localRec_times_of_Bobs (k := k) hw hΨ1_sim hΨ2_sim hΨ1_fin hΨ2_fin
  obtain ⟨ht_lo, ht_hi, hs_lo, hsu, hu_hi, -, -, hland, hfirst, hball, -⟩ := htimes
  have hs_hi := hsu.trans hu_hi
  have hland' : value ((Ψ w).1.run (localRec_sRec Ψ j w)) =
      value ((Ψ w).2.run (localRec_tRec Ψ j w)) := hland
  have hK : IsCompact (Metric.closedBall j.D.center (j.D.rad : ℝ)) := isCompact_closedBall _ _
  have hKH : Metric.closedBall j.D.center (j.D.rad : ℝ) ⊆ H := j.hD_sub.trans p.obsWin_sub_H
  have hH : N27_4HeldCut.HeldCut e.opp.sign Q_q P f₀ (Metric.closedBall j.D.center (j.D.rad : ℝ))
      (Set.range Rcv.η) (fun u => value ((Ψ w).1.run u)) (fun u => value ((Ψ w).2.run u))
      X φ_y (localRec_sRec Ψ j w) t₀ (localRec_tRec Ψ j w) := by
    have hmem : value ((Ψ w).2.run (localRec_tRec Ψ j w)) ∈
        Metric.closedBall j.D.center (j.D.rad : ℝ) := by
      rw [← hland']
      exact Metric.mem_closedBall.2 (hball _ ⟨le_rfl, hsu⟩)
    -- The landing point lies in the disk, which the incoming curve avoids up to the cut.
    have ht₀ : t₀ < localRec_tRec Ψ j w := by
      by_contra hle
      exact hpast _ ⟨j.hq_inc.1.trans ht_lo, not_lt.1 hle⟩ hmem
    refine hcut.heldCut hbank hK hKH hpast ⟨hs_lo, hs_hi⟩ ⟨ht₀, ht_hi⟩ hland' hmem
      ⟨max t₀ (j.q_inc : ℝ), ⟨le_max_left _ _, max_lt ht₀ ht_lo⟩, fun u hu' => ?_⟩
    have hu : u ∈ Ioo (j.q_inc : ℝ) (localRec_tRec Ψ j w) :=
      ⟨(le_max_right _ _).trans_lt hu'.1, hu'.2⟩
    · rintro ⟨v, hv, hva⟩
      have hu0 : 0 ≤ u := (j.hq_inc.1.trans hu.1).le
      have h1 : (Ψ w).1.run v = (Ψ w).2.run u := by
        rw [← N74_1Full.pt_value (hΨ1_fin v ⟨hv.1.le, hv.2⟩),
          ← N74_1Full.pt_value (hΨ2_fin u ⟨hu0, hu.2.trans ht_hi⟩)]
        exact congrArg pt hva
      exact hfirst u ⟨hu.1.le, hu.2⟩ ⟨v, ⟨hv.1.le, hv.2.le⟩, h1⟩
  have hτlife : (τ : ℝ≥0∞) < Q_q.life := by rw [hcut.life]; exact ENNReal.coe_lt_top
  obtain ⟨s, hrec⟩ := hcut.simple.2.1 τ hH.τ_pos hτlife hH.land_real
  have htip : 1 < e.opp.sign * (Q_q.η τ).re := hH.tip_gt
  have hs : s = e.opp := by
    have h1 : 0 < s.sign * (Q_q.η τ).re := hrec.2.1
    revert h1 htip
    cases s <;> cases e <;> simp [Side.sign, Side.opp] <;> intros <;> linarith
  rw [hs] at hrec
  have hσ : e.opp.sign * e.opp.sign = 1 := N6_6.sign_mul_self e.opp
  have habs : |e.opp.sign| = 1 := by cases e <;> simp [Side.sign, Side.opp]
  have hre : 1 ≤ |(Q_q.η τ).re| := by
    have h1 : |e.opp.sign * (Q_q.η τ).re| = |(Q_q.η τ).re| := by rw [abs_mul, habs, one_mul]
    rw [← h1]
    exact (htip.trans_le (le_abs_self _)).le
  refine ⟨hH, ⟨hτlife, hrec, ?_, word_one_cum_abs hre, hH.land_gap⟩, ?_⟩
  · intro hm
    rcases word_one_mem_marks.1 hm with h0 | h0
    · rw [h0, mul_zero] at htip; linarith
    · rw [h0, hσ] at htip; exact lt_irrefl _ htip
  · exact reword_word_one_shifted_eq_origin (k := k) hcut.gen hQ_hp hτlife hrec
      (by rw [hσ]; exact htip.le)

end IGBlueprint.Lib.N27_4
