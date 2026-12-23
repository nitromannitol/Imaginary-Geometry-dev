import IGBlueprint.Lib.N25_1FinRand
import IGBlueprint.Lib.N29_1ShortBankTransport
import IGBlueprint.Lib.N29_1CenteredTransport
import IGBlueprint.Lib.N29_1CutBankCentered
import IGBlueprint.Lib.N29_1CutBankMeas
import IGBlueprint.Lib.N23_1AccessAtCut

/-!
# Node 25.1: the bank reading at time zero as a plane test

The bank tests of the exterior chart are plane tests off the trace, with the same mass and with the
Green variance of the disk, so their variance tends to zero (`bank_push`). If `M₀` represents the
lifted mean plus `n` turns, the reading of a field `H` is `(H - M₀)` on these tests, plus `n` turns,
up to an error tending to zero (`bank_read`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real NNReal

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric N22_1Fin N29_1 N29_2 N21_3
open N21_2Fin (IsPush exists_push exists_test_window)

/-- the `n`th bank test at time zero -/
def bk (p : Seed) (e : PlaneRay) (n : ℕ) : Test punctured :=
  puncturedBankTest (e.w 0) (e.v 0) p.ρ (cutOpeningCode p e 0) n

/-- The residual at time zero is the whole disk. -/
theorem residual_zero {e : PlaneRay} : (e.inward 0).residual 0 ⊆ points dWin := by
  rw [N21_1Pair.points_diskWin]; exact sdiff_subset

theorem bank_push {e : PlaneRay} (he : e.generated) (ψ : Test punctured) :
    ∃ Φ : TestC, tsupport Φ ⊆ e.exterior 0 ∧ mass Φ = mass ψ ∧
      (∀ u : ℂ → ℝ, ∫ y, u y * Φ y = ∫ z, u (localCoord (e.inv 0) z) * ψ z) ∧
      (∀ (a : ℂ → ℝ), ContinuousOn a (points punctured) → ∀ g : PlaneField,
        pullAdd punctured (localCoord (e.inv 0)) a g ψ = g Φ + ∫ z, a z * ψ z) ∧
      ∀ ψ' : Test dWin, (ψ' : ℂ → ℝ) = ψ →
        greenCov (e.outside 0) Φ Φ = greenCov ((e.inward 0).residual 0) ψ' ψ' := by
  obtain ⟨hd, hi, hm⟩ := N21_2Fin.chart_conf he 0
  have hf := N21_2Fin.rd he 0
  have hmT : MapsTo (localCoord (e.inv 0)) (points punctured) (points ⊤) := fun _ _ => mem_univ _
  obtain ⟨Φ, hp, hs⟩ := exists_push (U := (⊤ : Window)) hd hi hmT ψ
  have hsE : tsupport (Φ : ℂ → ℝ) ⊆ e.exterior 0 :=
    hs.trans ((image_mono ψ.tsupport_subset).trans (image_subset_iff.2 hm))
  refine ⟨Φ, hsE, hp.mass hd hi hmT, hp.integral hd hi hmT, fun a ha g => hp.apply hd hi hmT ha g,
    fun ψ' hψ' => ?_⟩
  let E : Window := planePart (unboundedComp (e.trace 0)) hf.1.1.2.1.1
  have hE : (E : Set ℂ) = e.exterior 0 := rfl
  have himg : localCoord (e.inv 0) '' points punctured = e.exterior 0 := by
    rw [N21_2Fin.points_punctured]; exact exterior_eq hf
  obtain ⟨φ, hφ⟩ := exists_test_window (W := E) Φ hsE
  have hback : IsPush (e.jCoord 0) E Φ ψ := by
    refine hp.inv hd hi (fun z hz => ?_) (fun y hy => ?_) ?_ (fun z hz => ?_)
    · exact image_eq_zero_of_notMem_tsupport fun h => hz (ψ.tsupport_subset h)
    · exact hsE (subset_tsupport _ hy)
    · rw [himg]; exact le_refl (e.exterior 0)
    · rw [N21_2Fin.points_punctured] at hz
      exact jCoord_chart hf hz
  have h := N21_2Fin.green_step he 0 0 (W := E) (le_refl (e.exterior 0)) (φ := φ) (ψ := ψ')
    (by rw [hφ, hψ']; exact hback)
  rw [NNReal.coe_zero, add_zero, hφ] at h
  exact h

/-- The bank tests at time zero have vanishing variance. -/
theorem bank_var {p : Seed} (hp : p.good) {e : PlaneRay} (he : e.generated) {Φ : ℕ → TestC}
    (hΦ : ∀ n, ∀ ψ' : Test dWin, (ψ' : ℂ → ℝ) = bk p e n →
      greenCov (e.outside 0) (Φ n) (Φ n) = greenCov ((e.inward 0).residual 0) ψ' ψ') :
    Tendsto (fun n => greenCov (e.outside 0) (Φ n) (Φ n)) atTop (𝓝 0) := by
  obtain ⟨hv, -, hI, -⟩ := cutOpening_ready hp he 0
  have h0 := diskBankTest_variance hv hI
  have hD : (e.inward 0).residual 0 = points dWin := by
    rw [N21_1Pair.points_diskWin]
    refine sdiff_eq_left.2 (disjoint_left.2 fun z hz ht => ?_)
    obtain ⟨u, hu, rfl⟩ := ht
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    subst hu0
    have h1 : ‖(e.inward 0).tip 0‖ = 1 := by
      have h3 : diskGenerated (e.inward 0).W 0 :=
        (((he 0).2.2.2 0 le_rfl).2.2.2 0 (by simp)).1
      have h4 : (e.inward 0).tip 0 = cis ((e.inward 0).W 0) := N23_1.radialTip_at_zero h3
      rw [h4]; exact norm_cis1 _
    have h2 : ‖(e.inward 0).tip 0‖ < 1 := mem_ball_zero_iff.1 hz
    linarith
  refine h0.congr fun n => ?_
  rw [hΦ n (diskBankTest (e.w 0) (e.v 0) p.ρ (cutOpeningCode p e 0) n) rfl, hD]

theorem bank_read {p : Seed} (hp : p.good) {e : PlaneRay} (he : e.generated) {M₀ : PlaneField}
    {n : ℤ} (hM : Represents M₀ (e.outside 0) (fun z => e.mean p 0 z + n * p.r)) (H : PlaneField) :
    Tendsto (fun k => cutBankRead p e 0 H k -
      (pullAdd punctured (localCoord (e.inv 0)) (fun _ => 0) (H - M₀) (bk p e k) + n * p.r))
      atTop (𝓝 0) := by
  have hf := N21_2Fin.rd he 0
  obtain ⟨hv, -, hI, -⟩ := cutOpening_ready hp he 0
  have hmass := BankTest.eventually_mass_bankTest hv
  rw [hI] at hmass
  have hb := cutBank_centered_bias hp he 0 H
  refine hb.congr' ?_
  filter_upwards [hmass] with k hk
  have hk1 : mass (bk p e k) = 1 :=
    (bankPush_pairing (e.w 0) (e.v 0) p.ρ p.q p.b (cutOpeningCode p e 0) k).2.2.trans hk
  obtain ⟨Φ, hΦs, hΦm, hΦi, hΦp, -⟩ := bank_push he (bk p e k)
  have hcc := cutCorrection_continuous he p 0
  have hmc : ContinuousOn ((e.lifted p.ρ 0).harmonic p.q p.C) (points punctured) := by
    rw [PlaneTurn.points_punctured]
    exact (harmonicOnNhd_harmonic _ _ _).continuousOn.mono sdiff_subset
  have e1 : cutExteriorField p e 0 H (bk p e k) =
      H Φ + ∫ z, cutCorrection p e 0 z * bk p e k z := hΦp _ hcc H
  have e2 : pullAdd punctured (localCoord (e.inv 0)) (fun _ => 0) (H - M₀) (bk p e k) =
      H Φ - M₀ Φ := by
    rw [hΦp _ continuousOn_const (H - M₀)]
    simp
  have i1 := N4_6FieldCompose.integrable_mul_test hmc (bk p e k)
  have i2 := N4_6FieldCompose.integrable_mul_test hcc (bk p e k)
  have i3 := N4_6FieldCompose.integrable_mul_test
    (continuousOn_const (s := points punctured) (c := (n : ℝ) * p.r)) (bk p e k)
  have e3 : M₀ Φ = (∫ z, (e.lifted p.ρ 0).harmonic p.q p.C z * bk p e k z) -
      (∫ z, cutCorrection p e 0 z * bk p e k z) + n * p.r := by
    rw [hM Φ (hΦs.trans (exterior_subset_outside hf)), hΦi]
    have h1 : (fun z => (e.mean p 0 (localCoord (e.inv 0) z) + n * p.r) * bk p e k z) =
        fun z => ((e.lifted p.ρ 0).harmonic p.q p.C z * bk p e k z -
          cutCorrection p e 0 z * bk p e k z) + n * p.r * bk p e k z := by
      funext z
      by_cases hz : z ∈ points punctured
      · have h2 := meanDisc_eq_harmonic_sub_correction he p 0 hz
        have hz' : z ∈ (puncDisc : Set ℂ) := by rwa [← N21_2Fin.points_punctured]
        have h3 := meanDisc_eq hf p hz'
        have h4 : e.mean p 0 (localCoord (e.inv 0) z) = e.extMean p 0 (localCoord (e.inv 0) z) :=
          ite_eq_left (chart_mem_exterior hf hz')
        rw [h4, show e.extMean p 0 (localCoord (e.inv 0) z) = _ from h3.symm, h2]
        ring
      · have h5 : bk p e k z = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hz ((bk p e k).tsupport_subset h)
        rw [h5]; ring
    have h6 := (integral_add (i1.sub i2) i3).trans
      (congrArg₂ (· + ·) (integral_sub i1 i2) (integral_const_mul (n * p.r) (bk p e k)))
    rw [show (∫ z, bk p e k z) = 1 from hk1, mul_one] at h6
    exact (congrArg (fun f => ∫ z, f z) h1).trans h6
  rw [e2, e3]
  show cutBankRead p e 0 H k - (cutExteriorField p e 0 H (bk p e k) -
    ∫ z, (e.lifted p.ρ 0).harmonic p.q p.C z * bk p e k z) = _
  rw [e1]
  ring

end IGBlueprint.Lib.N25_1Fin
