import IGBlueprint.Lib.N72_7FinFloImm
import IGBlueprint.Lib.N72_7FinFloStp
import IGBlueprint.Lib.N72_3FinNor
import IGBlueprint.Lib.N21_1PairMarkovGiven

/-!
# Node 72.7, `LeftStep`

`left_ae`: at a return to the least real value so far the path visits accesses just to the left of the driver at once; for each weight `-2 < c < avoid K`. The return is the
stop "first zero of `mo q` after `q'`" for rational times `q < q'` between the last visit and the return. By the strong Markov property of 21.1 the rest has the law of the path
of one mark at some gap, so `lft_ae` applies.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Flo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_2Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.RadSew (shiftW)

variable {r : Radial} {K c μ : ℝ}

/-- **The return is the stop.** -/
theorem stop_eq (hA : AllGen r.W) {t q q' σ n : ℝ≥0} {y : ℝ} (htq : t ≤ q) (hqq : q < q') (hq' : q' ≤ σ) (hn : σ < n) (ht : cv r t = y) (hσ : cv r σ = y)
    (hm : ∀ s ≤ σ, ∀ y' : ℝ, cv r s = y' → y ≤ y') (hno : ∀ s ∈ Ico q σ, cv r s ≠ y) : visitStop (mo q) 0 q' n r = σ := by
  have hc := mo_cont hA q
  have hl : lw q r = y := lw_val hA htq ht fun s hs => hm s (hs.trans (hqq.le.trans hq'))
  refine le_antisymm ((visitStop_le_iff hc hn).2 ⟨σ, ⟨hq', le_rfl⟩, (mo_zero hA (hqq.trans_le hq')).2 ⟨y, hl.ge, hσ⟩⟩) (not_lt.1 fun hlt => ?_)
  have h1 : q' ≤ visitStop (mo q) 0 q' n r := le_visitStop (hq'.trans hn.le)
  obtain ⟨y', h2, h3⟩ := (mo_zero hA (hqq.trans_le h1)).1 (visitStop_val hc (hlt.trans hn))
  have h4 : y' = y := le_antisymm (h2.trans hl.le) (hm _ hlt.le y' h3)
  exact hno _ ⟨hqq.le.trans h1, hlt⟩ (by rw [h3, h4])

/-- **At a return to the least real value so far the path goes to the left at once.** -/
theorem left_ae (hK : 4 < K) (hc : -2 < c) (h2 : c < avoid K) : ∀ᵐ r ∂radial K μ (.one 0 0 c), ∀ (t u σ : ℝ≥0) (y : ℝ), t ≤ u → u < σ →
    cv r t = y → cv r σ = y → (∀ s ≤ σ, ∀ y' : ℝ, cv r s = y' → y ≤ y') → (∀ s ∈ Ico u σ, cv r s ≠ y) → Lft (shiftW r.W σ) := by
  have hK0 : 0 < K := by linarith
  have hx0 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have hl : (CircleWord.one 0 0 c).legal := by
    have := one_legal (w := 0) (x := 0) hx0 hc
    rwa [add_zero] at this
  obtain ⟨ε, he, hcl⟩ := exists_cls hl
  have := N24_2Fin.prob_radial (μ := μ) hK0 hl.1
  have hgood := ae_good (μ := μ) hK0 he hcl
  have hgen : ∀ᵐ r ∂radial K μ (.one 0 0 c), AllGen r.W := by
    have := N23_1Fin.ae_allGen (w := 0) (μ := μ) hK0 hc hx0
    have e1 : OneRadial K c μ 0 0 = radial K μ (.one 0 0 c) := by
      show radial K μ (.one 0 (0 + 0) c) = _
      rw [add_zero]
    rwa [e1] at this
  have hrec : ∀ r : Radial, Good (.one 0 0 c) ε K μ r → ∀ t, r.oneGap t ∈ Icc 0 (2 * π) ∧ r.atCut (.one 0 0 c) t = .one (r.W t) (r.W t + r.oneGap t) c := fun r hr t => by
    have e : r.atCut (.one 0 0 c) t = .one (r.W t) (r.W t + r.oneGap t) c := by
      rw [_root_.IGBlueprint.Lib.RMk.atCut_one]; congr 1; show r.V 0 t = r.W t + (r.V 0 t - r.W t); ring
    have h3 := (hr.cut t).ord
    rw [e] at h3
    have h4 := h3.2 (0 : Fin 1)
    have h5 : (CircleWord.one (r.W t) (r.W t + r.oneGap t) c).gap (0 : Fin 1) = r.oneGap t := by
      show (r.W t + r.oneGap t) + 2 * π * ((0 : ℤ) : ℝ) - r.W t = _; push_cast; ring
    rw [h5] at h4
    exact ⟨h4, e⟩
  have key : ∀ (q q' : ℚ) (n : ℕ), (q' : ℝ).toNNReal ≤ n → ∀ᵐ r ∂radial K μ (.one 0 0 c), r.rest (visitStop (mo (q : ℝ).toNNReal) 0 (q' : ℝ).toNNReal n r) ∈ Gd := fun q q' n hn => by
    have hτ : RecordStop (radial K μ (.one 0 0 c)) Radial.past (visitStop (mo (q : ℝ).toNNReal) 0 (q' : ℝ).toNNReal n) :=
      recordStop_visitStop (obs_mo _) (hgen.mono fun r h => mo_cont h _) 0 hn
    have hG := N21_1Pair.radialMarkov_given_all hK0 hl.1 _ hτ
    rw [Measure.restrict_eq_self_of_ae_mem (by
      filter_upwards [hgood] with r hr
      show ((_ : ℝ≥0) : ℝ≥0∞) < r.life
      rw [hr.1.life]; exact ENNReal.coe_lt_top)] at hG
    have h3 := N72_3Fin.giv_out hG (N := {z | z.2 ∈ Gdᶜ}) (measurable_snd meas_gd.compl)
      (R := {z | ∃ w, ∃ x ∈ Icc (0 : ℝ) (2 * π), z.2.2 = .one w (w + x) c}) (by
        rintro z ⟨w, x, hx, hz⟩
        rw [hz]
        filter_upwards [lft_ae (μ := μ) hK hc h2 w hx] with y hy hn
        exact hn ((gd_iff hy.1).2 hy.2))
    filter_upwards [h3, hgood] with r h4 hr
    by_contra h5
    exact h4 ⟨_, _, (hrec r hr.1 _).1, (hrec r hr.1 _).2⟩ h5
  have key' : ∀ᵐ r ∂radial K μ (.one 0 0 c), ∀ (q q' : ℚ) (n : ℕ), (q' : ℝ).toNNReal ≤ n → r.rest (visitStop (mo (q : ℝ).toNNReal) 0 (q' : ℝ).toNNReal n r) ∈ Gd :=
    ae_all_iff.2 fun q => ae_all_iff.2 fun q' => ae_all_iff.2 fun n => by
      by_cases hn : (q' : ℝ).toNNReal ≤ n
      · exact (key q q' n hn).mono fun _ h _ => h
      · exact ae_of_all _ fun _ h => absurd h hn
  filter_upwards [key', hgen] with r hk hA t u σ y htu huσ ht hσ hm hno
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 huσ)
  obtain ⟨q', hq3, hq4⟩ := exists_rat_btwn hq2
  obtain ⟨n, hn⟩ := exists_nat_gt σ
  have hq0 : (0 : ℝ) ≤ q := u.2.trans hq1.le
  have hq0' : (0 : ℝ) ≤ q' := hq0.trans hq3.le
  have e1 : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
  have e2 : (((q' : ℝ).toNNReal : ℝ≥0) : ℝ) = q' := Real.coe_toNNReal _ hq0'
  have a1 : u ≤ (q : ℝ).toNNReal := by rw [← NNReal.coe_le_coe, e1]; exact hq1.le
  have a2 : (q : ℝ).toNNReal < (q' : ℝ).toNNReal := by rw [← NNReal.coe_lt_coe, e1, e2]; exact hq3
  have a3 : (q' : ℝ).toNNReal ≤ σ := by rw [← NNReal.coe_le_coe, e2]; exact hq4.le
  have h4 := hk q q' n (a3.trans hn.le)
  rw [stop_eq hA (htu.trans a1) a2 a3 hn ht hσ hm fun s hs => hno s ⟨a1.trans hs.1, hs.2⟩] at h4
  exact (gd_iff (r := r.rest σ) (N28_1Fin.allGen_shift hA σ)).1 h4

/-- **Part B of `OnceStep`.** -/
theorem leftStep : LeftStep := fun _ _ _ hK h1 h2 => left_ae hK (by unfold crit at h1; linarith) h2

end IGBlueprint.Lib.N72_7Fin.Flo
