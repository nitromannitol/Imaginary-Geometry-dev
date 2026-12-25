import IGBlueprint.Lib.PrintedP8b
import IGBlueprint.Lib.N29_11FinRule

/-!
# Every stretch of a conic line is followed from another rational start

A line of the conic field started away from the singularity, at a time `t` at which it is not at its own
start.

* `near_start`: for one field with good plane fields on all discs. There is a rational point near the
  line at time `t`, not its start, and a branch of the logarithm there, such that every continuation from
  that point shares with the line a stretch around `t`, and stays near the line until the end of that stretch.
* `conic_off_near_start`: almost surely this holds for all times and all distances at once, and the second
  line contains the first one from then on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.HalfDisc

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin

section

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w u₀ : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U}

/-- **Another rational start**, for one field. -/
theorem near_start (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) {a : OffRay}
    (ha : a.continuation p u₀ v h) {t : ℝ} (ht : 0 < t) (hne : a.pos t ≠ w) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : ℂ), Complex.exp c = rs n ∧ rs n ≠ w ∧ rs n ∈ points U ∧
      rs n ∈ Metric.ball (a.pos t) ε ∧
      ∀ a' : OffRay, a'.continuation p c v h → ∃ s₀ s₁ t₀ t₁ : ℝ, 0 < s₀ ∧ s₀ < t ∧ t < s₁ ∧
        0 < t₀ ∧ t₀ < t₁ ∧ a.passage.piece s₀ s₁ = a'.passage.piece t₀ t₁ ∧
        ∀ r ≤ t₁, a'.pos r ∈ Metric.ball (a.pos t) ε := by
  have hxU : a.pos t ∈ points U \ {0} := ha.1.2.2.1 ⟨t, rfl⟩
  obtain ⟨d, l, hd, hin, hl0, hl, hlog, -⟩ := exists_travel (U := U) hxU.1 (c := a.u t) rfl
  obtain ⟨L, g, hL, hg, hf, hwin, hlogs, hread⟩ := reading (hk := hk) (hG := hG) hv hh hd hl0 hl
  have hcol := inside_sub_collar d hd.1
  have hxc : a.pos t ∈ points d.collar := hcol (subset_closure hin)
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 d.inside.isOpen (a.pos t) hin
  have hdw : 0 < dist (a.pos t) w := dist_pos.2 hne
  obtain ⟨η, hη, h1, h2, h3⟩ : ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < δ ∧ η < dist (a.pos t) w := by
    have h0 : 0 < min ε (min δ (dist (a.pos t) w)) := lt_min hε (lt_min hδ hdw)
    refine ⟨min ε (min δ (dist (a.pos t) w)) / 2, half_pos h0, ?_, ?_, ?_⟩
    · exact (half_lt_self h0).trans_le (min_le_left _ _)
    · exact (half_lt_self h0).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · exact (half_lt_self h0).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- the ordinary ray from a rational seed near the line
  obtain ⟨j, τ, τ', hτ, -, hgm, him⟩ := (fl_of_cont hv hh ha ht).chart hL hg hf
    (by rw [hwin]; exact hxc) ((hlogs hxc).symm.trans hlog) hη
  have hgm' : Germ a.pos (ln F φ (rs j) g) t τ := hgm
  have him' : ∀ q ≤ τ', ln F φ (rs j) g q ∈ Metric.ball (a.pos t) η := him
  have hR : Ridge (ln F φ (rs j) g) (rs j) := (hg.rd (j + 1)).ridge
  have hz : rs j ∈ Metric.closedBall (a.pos t) η :=
    Metric.closure_ball_subset_closedBall (seed_mem hR him')
  rw [Metric.mem_closedBall] at hz
  have hzi : rs j ∈ points d.inside := hδs (Metric.mem_ball.2 (hz.trans_lt h2))
  have hzε : rs j ∈ Metric.ball (a.pos t) ε := Metric.mem_ball.2 (hz.trans_lt h1)
  have hzw : rs j ≠ w := fun e => by
    rw [e, dist_comm] at hz
    exact absurd hz (not_le.2 h3)
  have hzc : rs j ∈ points d.collar := hcol (subset_closure hzi)
  have hzU : rs j ∈ points U := hL.le (by rw [hwin]; exact hzc)
  obtain ⟨T, H⟩ := hread (j + 1) hzi
  change Rdg hk hG F φ w h d l (rs j) (d.read p (rs j) v l h) L g T at H
  have hT : τ' < T := by
    by_contra hcon
    exact H.exit (hδs (Metric.ball_subset_ball h2.le (him' T (not_lt.1 hcon))))
  obtain ⟨c, hcd⟩ : ∃ c, c = l.log (rs j) := ⟨_, rfl⟩
  have hc : Complex.exp c = rs j := by
    rw [hcd, hl.2 _ hzc, hl0, sub_zero]
  refine ⟨j, c, hc, hzw, hzU, hzε, fun a' ha' => ?_⟩
  -- the continuation from there begins with this ray
  have k1 : Complex.exp c ∈ points d.inside := by rw [hc]; exact hzi
  have k2 : l.log (Complex.exp c) = c := by rw [hc]; exact hcd.symm
  obtain ⟨t', ht', hfr⟩ := ha'.2.1 d hd k1 l hl0 hl k2
  have hfr' : a'.front t' = d.read p (rs j) v l h := by rw [← hc]; exact hfr
  have he : arc (ini (rs j) (ln F φ (rs j) g) T) 0 1 = arc a'.pos 0 t' := H.read.symm.trans hfr'.symm
  have hu : Continuous a.pos := Complex.continuous_exp.comp ha.1.1
  have hu' : Continuous a'.pos := Complex.continuous_exp.comp ha'.1.1
  obtain ⟨σ, hσ0, -, hσ⟩ := fol_of_arcs zero_lt_one ht' (ini_continuous hR T).continuousOn
    (fun q hq => ini_arc hR hq.1) hu'.continuousOn
    (fun q hq => locArc_of (ha'.1.2.2.2.1 q hq.1)) he
  obtain ⟨s, hs⟩ : ∃ s, s = Real.exp (τ - T) := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s', s' = Real.exp (τ' - T) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.exp_pos _
  have hss : s < s' := by rw [hs, hs']; exact Real.exp_lt_exp.2 (by linarith)
  have hs1 : s' < 1 := by rw [hs']; exact Real.exp_lt_one_iff.2 (by linarith)
  have hls : T + Real.log s = τ := by rw [hs, Real.log_exp]; ring
  have hls' : Real.log s' = τ' - T := by rw [hs', Real.log_exp]
  have hg1 : Germ (ini (rs j) (ln F φ (rs j) g) T) (ln F φ (rs j) g) s τ := by
    have := germ_ini (z := rs j) (x := ln F φ (rs j) g) (T := T) hs0
    rwa [hls] at this
  have hg2 : Germ a.pos a'.pos t (σ s) :=
    (hgm'.trans (Lib.N29_11Fin.Germ.symm hg1)).trans (germ_of_fol hσ ⟨hs0, hss.trans hs1⟩)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, (hss.trans hs1).le⟩
  have m2 : s' ∈ Icc (0 : ℝ) 1 := ⟨(hs0.trans hss).le, hs1.le⟩
  have hσs : 0 < σ s := by
    have := hσ.mono m0 m1 hs0
    rwa [hσ0] at this
  have hσs' : σ s < σ s' := hσ.mono m1 m2 hss
  obtain ⟨ρ, hρ, ψ, hψt, hψ⟩ := hg2
  -- a short stretch around the time
  have hψc : ContinuousAt ψ t := hψ.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hev : ∀ᶠ r in 𝓝 t, ψ r ∈ Ioo 0 (σ s') :=
    hψc.eventually_mem (by rw [hψt]; exact Ioo_mem_nhds hσs hσs')
  obtain ⟨κ, hκ, hκs⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨ρ', r0, r1, r2, r3⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧ ρ' < κ ∧ ρ' < t := by
    have h0 : 0 < min ρ (min κ t) := lt_min hρ (lt_min hκ ht)
    refine ⟨min ρ (min κ t) / 2, half_pos h0, ?_, ?_, ?_⟩
    · exact (half_lt_self h0).le.trans (min_le_left _ _)
    · exact (half_lt_self h0).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · exact (half_lt_self h0).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have b0 : ψ (t - ρ') ∈ Ioo 0 (σ s') := hκs (by
    rw [Real.dist_eq, show t - ρ' - t = -ρ' by ring, abs_neg, abs_of_pos r0]; exact r2)
  have b1 : ψ (t + ρ') ∈ Ioo 0 (σ s') := hκs (by
    rw [Real.dist_eq, show t + ρ' - t = ρ' by ring, abs_of_pos r0]; exact r2)
  have hlt : t - ρ' < t + ρ' := by linarith
  have hψ' : Fol a.pos a'.pos (t - ρ') (t + ρ') ψ := hψ.mono' (by linarith) (by linarith)
  refine ⟨t - ρ', t + ρ', ψ (t - ρ'), ψ (t + ρ'), by linarith, by linarith, by linarith, b0.1,
    hψ'.mono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt,
    arc_of_fol hlt hu.continuousOn hu'.continuousOn hψ', fun r hr => ?_⟩
  rcases le_or_gt r 0 with h0 | h0
  · have e : a'.pos r = rs j := by
      show Complex.exp (a'.u r) = rs j
      rw [ha'.1.2.1 r h0, hc]
    rw [e]; exact hzε
  · have hmem : r ∈ Icc (σ 0) (σ s') := ⟨by rw [hσ0]; exact h0.le, hr.trans b1.2.le⟩
    obtain ⟨q, hq, rfl⟩ := intermediate_value_Icc m2.1
      (hσ.cont.mono (Icc_subset_Icc le_rfl m2.2)) hmem
    rw [hσ.pos q ⟨hq.1, hq.2.trans m2.2⟩]
    rcases hq.1.lt_or_eq with h4 | h4
    · rw [ini_pos h4]
      refine Metric.ball_subset_ball h1.le (him' _ ?_)
      have := Real.log_le_log h4 hq.2
      linarith
    · rw [← h4, ini_nonpos le_rfl]; exact hzε

end

/-- The branches of the logarithm at the rational points. -/
def ratLog (n : ℕ) (N : ℤ) : ℂ := Complex.log (rs n) + N * (2 * π * Complex.I)

theorem exists_ratLog {c : ℂ} {n : ℕ} (hc : Complex.exp c = rs n) : ∃ N : ℤ, c = ratLog n N := by
  have h0 : rs n ≠ 0 := by rw [← hc]; exact Complex.exp_ne_zero c
  exact Complex.exp_eq_exp_iff_exists_int.1 (hc.trans (Complex.exp_log h0).symm)

/-- **Every stretch of a conic line is followed from another rational start.** Almost surely, for every
time `t` at which the line is not at its start and every `ε`: a second line of the same field, from a
rational point other than the start, contains the line from a time before `t` on, and until a time after
`t` it has not left the ball of radius `ε`. -/
theorem conic_off_near_start (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (h₀ : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) :
    ∀ᵐ h ∂b.law, ∀ t : ℝ, 0 < t → (offGraph b p u v h).pos t ≠ Complex.exp u →
      ∀ ε : ℝ, 0 < ε → ∃ c : ℂ, ratPoint (Complex.exp c) ∧ Complex.exp c ≠ Complex.exp u ∧
        Complex.exp c ∈ points b.U ∧
        Complex.exp c ∈ Metric.ball ((offGraph b p u v h).pos t) ε ∧
        ∃ s₀ s₁ t₀ t₁ : ℝ, 0 < s₀ ∧ s₀ < t ∧ t < s₁ ∧ 0 < t₀ ∧ t₀ < t₁ ∧
          (offGraph b p u v h).passage.piece s₀ s₁ = (offGraph b p c v h).passage.piece t₀ t₁ ∧
          (∀ r ≤ t₁, (offGraph b p c v h).pos r ∈ Metric.ball ((offGraph b p u v h).pos t) ε) ∧
          ∀ S, s₁ < S → ∃ T, t₁ < T ∧
            (offGraph b p u v h).passage.piece s₀ S = (offGraph b p c v h).passage.piece t₀ T := by
  have h273 : Frozen27_3 := IGBlueprint.Lib.N29_12Fin.frozen27_3
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := IGBlueprint.Lib.N29_12Fin.frozen27_5
  have h28 : Frozen28_2 := IGBlueprint.n28_2
  have hf := flowing_of hp hk
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hf
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  have hall : ∀ᵐ h ∂b.law, ∀ (n : ℕ) (N : ℤ), Complex.exp (ratLog n N) ∈ points b.U →
      Complex.exp u ≠ Complex.exp (ratLog n N) →
        (offGraph b p (ratLog n N) v h).continuation p (ratLog n N) v h ∧
        ∀ s₀ s₁ t₀ t₁ : ℝ, 0 < s₀ → s₀ < s₁ → 0 < t₀ → t₀ < t₁ →
          (offGraph b p u v h).passage.piece s₀ s₁ =
            (offGraph b p (ratLog n N) v h).passage.piece t₀ t₁ →
          ∀ S, s₁ < S → ∃ T, t₁ < T ∧ (offGraph b p u v h).passage.piece s₀ S =
            (offGraph b p (ratLog n N) v h).passage.piece t₀ T := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun N => ?_
    by_cases hc : Complex.exp (ratLog n N) ∈ points b.U ∧ Complex.exp u ≠ Complex.exp (ratLog n N)
    swap
    · exact ae_of_all _ fun h h1 h2 => absurd ⟨h1, h2⟩ hc
    filter_upwards [(part_one h273 h27 h28 hp hk hb v hc.1).2,
      conic_off_no_separate b p u (ratLog n N) v v hp hk hb h₀ hu hc.1 hc.2] with h h1 h2 _ _
    exact ⟨h1.1, h2⟩
  filter_upwards [(part_one h273 h27 h28 hp hk hb v hu).2, hall,
    ae_gh h273 h27 h28 hp hf hb hG hF (v / (sd p.q).σ) (Complex.exp u)] with h h1 h2 h3
  intro t ht hne ε hε
  obtain ⟨n, c, hc, hcw, hcU, hcε, H⟩ :=
    near_start (hk := hf) (hG := hG) (div_mul_cancel₀ v hσ) h3 h1.1 ht hne hε
  obtain ⟨N, rfl⟩ := exists_ratLog hc
  have e1 : Complex.exp (ratLog n N) ∈ points b.U := by rw [hc]; exact hcU
  have e2 : Complex.exp u ≠ Complex.exp (ratLog n N) := by rw [hc]; exact hcw.symm
  obtain ⟨g1, g2⟩ := h2 n N e1 e2
  obtain ⟨s₀, s₁, t₀, t₁, a1, a2, a3, a4, a5, a6, a7⟩ := H _ g1
  exact ⟨ratLog n N, by rw [hc]; exact ratPoint_iff.2 ⟨_, rfl⟩, e2.symm, e1, by rw [hc]; exact hcε,
    s₀, s₁, t₀, t₁, a1, a2, a3, a4, a5, a6, a7,
    g2 s₀ s₁ t₀ t₁ a1 (a2.trans a3) a4 a5 a6⟩

end IGBlueprint.PrintedIV.HalfDisc
