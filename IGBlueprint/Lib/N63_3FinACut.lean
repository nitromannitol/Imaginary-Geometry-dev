import IGBlueprint.Lib.N57_2FinAer
import IGBlueprint.Lib.N65_4FinK3
import IGBlueprint.Lib.N14_2Chord

/-!
# Node 63.3: the visits of the radial path to the circle

`Vis r`: after the time `0` the path `r` is never at its first point and at no point with a rational angle, and it touches the circle on both sides of its
first point. `vis_ae`: this holds for the path to a fixed target, for almost every field: the first claim from the early cuts of the chord (57.1), the second
from the argument of 65.4 for a fixed point of the line, the third since the chord starts along both rays (15.1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Open35_3 bare_branching bare_legal)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N49_1Fin (RT fineStep)
open IGBlueprint.Lib.N49_2Fin (branch_clock tipH)
open IGBlueprint.Lib.N49_3Fin (toH)
open IGBlueprint.Lib.N51_1Fin.Tre (Av split_ae)
open IGBlueprint.Lib.N57_1Fin (Early Leaves split_pos)
open IGBlueprint.Lib.N57_2Fin (Rcut lc lc_exp lc_zero lc_cont lc_im)

local notation "tB" => IGBlueprint.Lib.N36_2Fin.targetBranch
local notation "iT" => IGBlueprint.Lib.N33_1Rep.interiorTarget

variable {K : ℝ} {v : ℂ} {r : Radial}

/-- **The visits of the path to the circle.** -/
structure Vis (r : Radial) : Prop where
  ret : ∀ t : ℝ≥0, 0 < t → r.tip t ≠ r.tip 0
  mis : ∀ (θ : ℚ) (t : ℝ≥0), 0 < t → r.tip t ≠ cis θ
  two : ∀ s : Side, ∃ t, (lc r t).im = 0 ∧ 0 < s.sign * (lc r t).re

/-! ### The chord of the bare word -/

theorem bare_two (hK : narrow K) : Word.bare.twoEnded K := ⟨bare_legal, fun e r _ => by
  rw [show Word.bare.cum e r = 0 by cases e <;> rfl]; unfold avoid; linarith [hK.1]⟩

theorem bare_chord (hK : narrow K) : ∀ᵐ c ∂chordal K .bare, halfChord c ∧ EndScreen c ∧ Early c ∧ RayStart c := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h1 := N57_1Fin.early_right hK (N17_1Fin.crit_lt hK)
  have h2 := N16_1Fin.ae_halfChord hK0 (show (-2 : ℝ) < 0 by norm_num) (show (-2 : ℝ) < 0 by norm_num)
  rw [N14_2.zero_pair hK0] at h1 h2
  filter_upwards [h1, h2, (n15_1 K hK.1).1 .bare N1_3.bare_ready] with c a b h
  have h3 := h.2 fun s => by
    rw [show Word.bare.cum s 0 = 0 by cases s <;> rfl]
    unfold avoid
    exact ⟨by norm_num, by linarith [hK.1]⟩
  exact ⟨b, h3.2.1, a, h3.1⟩

theorem bare_pos {e : ℝ} (_he : 0 < e) : Word.bare.positiveTarget K e = ⟨[(-e, K-6)], []⟩ := by
  have ht : ∀ s, Word.bare.total s = 0 := fun s => by cases s <;> exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  unfold Word.positiveTarget Word.balance
  rw [ht, ht]
  simp [Word.bare]

theorem bare_retarget (hK : narrow K) {e : ℝ} (he : e ≠ 0) : (Word.bare.retarget K e).twoEnded K := by
  have h1 : K - 6 < avoid K := by unfold avoid; linarith [hK.2]
  have h2 : 0 < avoid K := by unfold avoid; linarith [hK.1]
  have key : ∀ {a : ℝ}, 0 < a → ∀ (s : Side) (x : ℝ), (Word.bare.positiveTarget K a).cum s x < avoid K := fun {a} ha s x => by
    rw [bare_pos ha, N35_3.cum_wt]
    cases s
    · show N35_3.wt ((-a, K-6) :: []) _ < _
      rw [N35_3.wt_cons]
      split_ifs
      · simpa [N35_3.wt] using h1
      · simpa [N35_3.wt] using h2
    · show N35_3.wt [] _ < _
      simpa [N35_3.wt] using h2
  refine ⟨N35_3.sums35 K _ hK.1 (bare_branching hK.1) e he, fun s x _ => ?_⟩
  unfold Word.retarget
  by_cases hp : 0 < e
  · rw [ite_eq_left hp]; exact key hp s x
  · have hn : 0 < -e := neg_pos.2 (lt_of_le_of_ne (not_lt.1 hp) he)
    rw [ite_eq_right hp, N5_4.cum_swap]
    exact key hn s.opp x

/-! ### The path to a fixed target -/

theorem tip_start (hA : AllGen r.W) (h0 : r.W 0 = 2 * v.arg) : r.tip 0 = cis (2 * v.arg) := by
  rw [← lc_exp hA v h0, lc_zero hA, mul_zero, Complex.exp_zero, mul_one]

/-- The path to `v` and the chord have a common beginning. -/
theorem bare_agree (h35 : Open35_3) (hK : narrow K) (hv : v ∈ H) : ∀ᵐ g ∂Word.bare.field K,
    agreeToSplit half pole (pt v) (graphPath K .bare g) ((RT K v g).path.map (diskToHalf v)) := by
  filter_upwards [split_ae h35 hK (bare_branching hK.1) N17_2Chart.pole_mem (subset_closure ⟨v, hv, rfl⟩ : pt v ∈ closure half)
    (OnePoint.coe_ne_infty v).symm] with g h
  have e1 : tB K .bare pole g = graphPath K .bare g := by
    unfold N36_2Fin.targetBranch
    rw [ite_eq_right (show pole ≠ pt 0 from (OnePoint.coe_ne_infty (0 : ℂ)).symm), ite_eq_left rfl]
  rw [e1, N49_5Fin.target_int hv g] at h
  exact h

theorem bare_cuts (h35 : Open35_3) (hK : narrow K) (hv : v ∈ H) : ∀ᵐ g ∂Word.bare.field K, ∀ ε > 0, ∃ t < ε, Rcut (RT K v g) t := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨g1, -⟩ := h35 K .bare hK.1 (bare_branching hK.1) half (pt 0) pole id N17_2Close.stripChart_id
  filter_upwards [N57_1Fin.of_graph hK0 bare_legal.1 g1 (bare_chord hK), N60_2Fin.pathStep (N51_1Fin.diskLaw h35) K _ hK (bare_branching hK.1) v hv,
    bare_agree h35 hK hv] with g a ⟨b, _⟩ c
  exact N57_2Fin.rcut_of b.whole (N59_2Fin.continuous_diskToHalf v hv) (N36_2Fin.inj_toHalf hv)
    (N57_1Fin.branchStep _ _ v hv a.1 a.2.1 a.2.2.1 b.whole.life b.whole.valid b.whole.lim b.whole.cont c).1

/-- **A fixed point of the line is not on the path.** -/
theorem bare_miss (h35 : Open35_3) (hK : narrow K) (hv : v ∈ H) {p : Sph} (hp : p ∈ frontier half) (h0 : p ≠ pt 0) :
    ∀ᵐ g ∂Word.bare.field K, p ∉ (iT K .bare v g).trace := by
  have hb := bare_branching (K := K) hK.1
  have hpv : p ≠ pt v := fun e => (N60_1Fin.half_open.frontier_eq ▸ hp : p ∈ closure half \ half).2 (e ▸ ⟨v, hv, rfl⟩)
  have h1 : ∀ᵐ g ∂Word.bare.field K, N36_2Fin.Ends (tB K .bare p g) p ∧ ∃ ρ ∈ Ico (0:ℝ) 1, ¬ Av p (pt v) ((tB K .bare p g).part 0 ρ) := by
    rcases N17_2Far.frontier_half_cases hp with rfl | ⟨x, rfl⟩
    · filter_upwards [N65_4Fin.pole_cut h35 hK (bare_two hK)] with g g1
      have ep : tB K .bare pole g = graphPath K .bare g := by
        unfold N36_2Fin.targetBranch; rw [ite_eq_right h0, ite_eq_left rfl]
      rw [ep]; exact ⟨g1.1, g1.2 v hv⟩
    · have hx : x ≠ 0 := fun h => h0 (by rw [h]; simp)
      filter_upwards [N65_4Fin.real_cut h35 hK hb hx (bare_retarget hK hx)] with g g1 using ⟨g1.1, g1.2 v hv⟩
  filter_upwards [h1, N60_2Fin.pathStep (N51_1Fin.diskLaw h35) K _ hK hb v hv,
    split_ae h35 hK hb (frontier_subset_closure hp) (subset_closure ⟨v, hv, rfl⟩) hpv] with g ⟨g1, g1'⟩ ⟨g2, g3⟩ g4 hq
  have h2 := N65_4Fin.free_at g1 hv g1'
  rw [g4, N49_5Fin.target_int hv g] at h2
  exact h2 (N65_4Fin.reach_at g2.whole hv hpv hq)

/-! ### The sides -/

/-- A real point near the first point is on the side given by the angle. -/
theorem angle_side (hv : v ∈ H) : ∃ η > 0, ∀ θ y : ℝ, |θ| < η → diskToHalf v (pt (cis (2 * v.arg) * Complex.exp (Complex.I * θ))) = realPt y →
    ∀ s : Side, 0 < s.sign * y → 0 < s.sign * θ := by
  have hvi : (0 : ℝ) < v.im := hv
  have hB : ContinuousAt (fun θ : ℝ => (v * Complex.exp (Complex.I * (θ / 2 : ℝ))).im) 0 := by fun_prop
  have hB0 : (v * Complex.exp (Complex.I * ((0 : ℝ) / 2 : ℝ))).im = v.im := by simp
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff.1 (hB.eventually (lt_mem_nhds (show (0 : ℝ) < (v * Complex.exp (Complex.I * ((0 : ℝ) / 2 : ℝ))).im by rw [hB0]; exact hvi)))
  refine ⟨min η 1, lt_min hη one_pos, fun θ y hθ h s hs => ?_⟩
  have h2 := h1 (show dist θ 0 < η by rw [Real.dist_eq, sub_zero]; exact hθ.trans_le (min_le_left _ _))
  have hθ1 : |θ| < 1 := hθ.trans_le (min_le_right _ _)
  set c := cis (2 * v.arg) with hc
  have hcv : c * star v = v := N59_2Fin.star_mul_cis v
  set e := Complex.exp (Complex.I * (θ / 2 : ℝ)) with he
  have hee : Complex.exp (Complex.I * θ) = e * e := by rw [he, ← Complex.exp_add]; congr 1; push_cast; ring
  have hes : star e * e = 1 := by
    rw [Complex.star_def, Complex.conj_mul', he, Complex.norm_exp_I_mul_ofReal]; norm_num
  rw [hee] at h
  have h3 : (v - c * (e * e) * star v) / (1 - c * (e * e)) = y ∧ c * (e * e) ≠ 1 := by
    have h' : (if c * (e * e) = 1 then pole else pt ((v - c * (e * e) * star v) / (1 - c * (e * e)))) = pt (y : ℂ) := h
    split_ifs at h' with h4
    · exact absurd h'.symm (OnePoint.coe_ne_infty _)
    · exact ⟨OnePoint.coe_injective h', h4⟩
  obtain ⟨h3, h4⟩ := h3
  rw [div_eq_iff (sub_ne_zero.2 fun e => h4 e.symm)] at h3
  have h5 : (y : ℂ) * (star v * star e - v * e) = v * star v * (star e - e) := by
    linear_combination (-(star e) * star v) * h3 + (-(e * v * star v) + (y : ℂ) * v * e) * hes + (-(star e * e * e * star v) + (y : ℂ) * star e * e * e) * hcv
  have h6 := congrArg Complex.im h5
  have h7 : (star v * star e - v * e).im = -(2 * (v * e).im) := by
    rw [← star_mul', Complex.sub_im, Complex.star_def, Complex.conj_im]; ring
  have h8 : e.im = Real.sin (θ / 2) := by rw [he, mul_comm, Complex.exp_ofReal_mul_I_im]
  have h9 : (star e - e).im = -(2 * Real.sin (θ / 2)) := by rw [Complex.sub_im, Complex.star_def, Complex.conj_im, h8]; ring
  have h10 : v * star v = ((Complex.normSq v : ℝ) : ℂ) := Complex.mul_conj v
  rw [h10, Complex.im_ofReal_mul, Complex.im_ofReal_mul, h7, h9] at h6
  have hN : 0 < Complex.normSq v := Complex.normSq_pos.2 fun h => by rw [h] at hvi; exact lt_irrefl _ hvi
  have h11 : y * (v * e).im = Complex.normSq v * Real.sin (θ / 2) := by linarith
  obtain ⟨a1, a2⟩ := abs_lt.1 hθ1
  have hpi := Real.pi_gt_three
  cases s
  · simp only [Side.sign] at hs ⊢
    have h12 : Real.sin (θ / 2) < 0 := by
      by_contra! hn
      nlinarith [mul_nonneg hN.le hn, mul_pos (show 0 < -y by linarith) h2]
    by_contra! hn
    exact absurd (Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ / 2 by linarith) (by linarith)) (not_le.2 h12)
  · simp only [Side.sign] at hs ⊢
    have h12 : 0 < Real.sin (θ / 2) := by
      by_contra! hn
      nlinarith [mul_nonneg hN.le (neg_nonneg.2 hn), mul_pos (show 0 < y by linarith) h2]
    by_contra! hn
    exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (show θ / 2 ≤ 0 by linarith) (by linarith)) (not_le.2 h12)

theorem start_zero (hv : v ∈ H) : diskToHalf v (pt (cis (2 * v.arg))) = pt 0 := by
  have h2 : coverDisk v pole = pt (cis (2 * v.arg)) := by
    rw [← N57_2Fin.wp_zero, N57_2Fin.cover_wp, mul_zero, Complex.exp_zero, mul_one]
  have h3 : diskToHalf v (coverDisk v pole) = pt 0 := N56_9Fin.coverIn_pole hv
  rw [← h2]; exact h3

/-- A point of the disk which goes to the line is on the circle. -/
theorem real_norm (hv : v ∈ H) {p : ℂ} {y : ℝ} (h : diskToHalf v (pt p) = realPt y) : ‖p‖ = 1 := by
  have h' : (if p = 1 then pole else pt ((v - p * star v) / (1 - p))) = pt (y : ℂ) := h
  split_ifs at h' with h4
  · rw [h4, norm_one]
  have h3 := OnePoint.coe_injective h'
  rw [div_eq_iff (sub_ne_zero.2 fun e => h4 e.symm)] at h3
  have h5 : p * star (v - y) = v - y := by
    have h6 : star (y : ℂ) = y := Complex.conj_ofReal y
    rw [star_sub, h6]
    linear_combination -h3
  have h6 : 0 < ‖v - y‖ := norm_pos_iff.2 fun e => by
    have := congrArg Complex.im e
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at this
    exact (show (0 : ℝ) < v.im from hv).ne' this
  have h7 := congrArg norm h5
  rw [norm_mul, norm_star] at h7
  exact mul_right_cancel₀ h6.ne' (h7.trans (one_mul _).symm)

/-- **The visits of the path to a fixed target**, for almost every field. -/
theorem vis_ae (h35 : Open35_3) (hK : narrow K) (hv : v ∈ H) : ∀ᵐ g ∂Word.bare.field K, Vis (RT K v g) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨g1, -⟩ := h35 K .bare hK.1 (bare_branching hK.1) half (pt 0) pole id N17_2Close.stripChart_id
  have hmis : ∀ᵐ g ∂Word.bare.field K, ∀ θ : ℚ, toH v (cis θ) ≠ pt 0 → toH v (cis θ) ∉ (iT K .bare v g).trace := ae_all_iff.2 fun θ => by
    by_cases h : toH v (cis θ) = pt 0
    · exact ae_of_all _ fun _ h' => absurd h h'
    · filter_upwards [bare_miss h35 hK hv (N49_3Fin.toH_frontier hv (Complex.norm_exp_ofReal_mul_I _)) h] with g hg _ using hg
  filter_upwards [N57_1Fin.of_graph hK0 bare_legal.1 g1 (bare_chord hK), N60_2Fin.pathStep (N51_1Fin.diskLaw h35) K _ hK (bare_branching hK.1) v hv,
    bare_agree h35 hK hv, bare_cuts h35 hK hv, hmis] with g a ⟨b, h0⟩ c hcut hm
  have hw := b.whole
  have hA := b.gen
  have hret : ∀ t : ℝ≥0, 0 < t → (RT K v g).tip t ≠ (RT K v g).tip 0 := fun t ht e => by
    obtain ⟨t', h7, h8⟩ := hcut t ht
    exact h8.1.ne (h8.2 0 bot_le t h7.le e.symm).1
  obtain ⟨Φ, hm1, hI, hrun, -, hsur, -⟩ := branch_clock hw hv
  refine ⟨hret, fun θ t ht e => ?_, fun s => ?_⟩
  · by_cases h : toH v (cis θ) = pt 0
    · refine hret t ht ?_
      rw [e, tip_start hA h0]
      exact OnePoint.coe_injective (N36_2Fin.inj_toHalf hv ((h : diskToHalf v (pt (cis θ)) = pt 0).trans (start_zero hv).symm))
    · refine hm θ h ⟨Φ t, ⟨(hI t).1, (hI t).2.le⟩, (hrun t).trans ?_⟩
      show diskToHalf v (pt ((RT K v g).tip t)) = _
      rw [e]; rfl
  · obtain ⟨η, hη, hang⟩ := angle_side hv
    have h1 : ∀ᶠ t : ℝ≥0 in 𝓝 0, ‖lc (RT K v g) t‖ < η :=
      (lc_cont hA).norm.continuousAt.eventually (gt_mem_nhds (show ‖lc (RT K v g) 0‖ < η by rw [lc_zero hA, norm_zero]; exact hη))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    set δ : ℝ≥0 := ⟨ε / 2, by positivity⟩ with hδ
    have hδ0 : 0 < δ := by rw [← NNReal.coe_pos]; exact (by positivity : 0 < ε / 2)
    have hΦ : 0 < Φ δ := (hI 0).1.trans_lt (hm1 hδ0)
    obtain ⟨-, σ, hσ, τ, hτ, he, -⟩ := split_pos hv a.1.1 c
    obtain ⟨t₁, ht₁, hr⟩ := a.2.2.2 s (min σ (σ * (Φ δ / τ))) (lt_min hσ.1 (mul_pos hσ.1 (div_pos hΦ hτ.1)))
    have h3 := ht₁.2.trans_le (min_le_left _ _)
    have h4 : t₁ / σ < 1 := (div_lt_one hσ.1).2 (h3.trans_le (min_le_left _ _))
    have h5 : t₁ / σ < Φ δ / τ := by rw [div_lt_iff₀ hσ.1, mul_comm]; exact h3.trans_le (min_le_right _ _)
    have h6 : 0 ≤ t₁ / σ := (div_pos ht₁.1 hσ.1).le
    have h7 := he _ ⟨h6, h4.le⟩
    rw [mul_div_cancel₀ _ hσ.1.ne'] at h7
    have h8 : τ * (t₁ / σ) < Φ δ := by rw [mul_comm]; exact (lt_div_iff₀ hτ.1).1 h5
    obtain ⟨t, ht⟩ := hsur (τ * (t₁ / σ)) ⟨mul_nonneg hτ.1.le h6, h8.trans (hI δ).2⟩
    have h9 : t < δ := hm1.lt_iff_lt.1 (ht ▸ h8)
    obtain ⟨y, hy, hy'⟩ := hr
    rw [h7, ← ht, hrun] at hy'
    have h10 : diskToHalf v (pt ((RT K v g).tip t)) = realPt y := hy'.symm
    have h11 := lc_exp hA v h0 t
    have h12 : (lc (RT K v g) t).im = 0 := by
      have := real_norm hv h10
      rw [← h11, norm_mul, show ‖cis (2 * v.arg)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul, Complex.norm_exp, Real.exp_eq_one_iff] at this
      simpa using this
    have h13 : lc (RT K v g) t = ((lc (RT K v g) t).re : ℝ) := Complex.ext rfl (by rw [h12, Complex.ofReal_im])
    refine ⟨t, h12, hang _ y ?_ ?_ s hy⟩
    · have h14 := h2 (show dist t 0 < ε by
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
        have : (t : ℝ) < ε / 2 := h9
        linarith)
      rw [h13, Complex.norm_real] at h14
      exact h14
    · rw [← h13, h11]; exact h10

end IGBlueprint.Lib.N63_3Fin
