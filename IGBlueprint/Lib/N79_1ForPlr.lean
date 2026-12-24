import IGBlueprint.Lib.N79_1ForPd

/-!
# Node 79.1: the plane line follows short disk rays, at every real time

`partFollow_all` speaks of the line after the capacity time 1. A second line leaves the stub of the first one at any time, so `partFollowR_all` is the same
at every real time `s`: only the times in the last step of `partFollow_of` change.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N79_1ForP

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1ChartClause IGBlueprint.Lib.N79_1FollowedTransfer
  IGBlueprint.Lib.N79_1RadialRay IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

noncomputable section

/-- the plane line, divided by `R` -/
def rLine (x : ℝ → ℂ) (R : ℕ) (s : ℝ) : ℂ := x s / (R : ℂ)

/-- the line `γ` follows, near the real time `s`, rays of angle `0` of the field `ψ` from the points of `Z` -/
def FollowsR (k : ℝ) (Ω : Set ℂ) (Z : ℕ → ℂ) (γ : ℝ → ℂ) (ψ : DiskField) (s : ℝ) : Prop :=
  ∀ N ∈ 𝓝 (γ s), ∀ e : ℝ, 0 < e →
    ∃ (n : ℕ) (c : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ N ∩ Ω ∧
      Z n ∈ Metric.ball c δ ∧ a < s ∧ s < b ∧ s - e < a ∧ b < s + e ∧
      (Curve.ofFun fun u => pt (γ (a + (b - a) * u))).subarc
        (ray k 0 0 (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (Z n) ψ)

/-- `PartFollow` at every real time. -/
def PartFollowR (p : PairParameters) (w : ℕ → ℂ) : Prop :=
  ∀ᵐ x ∂entrance (planeSeed p), ∀ R : ℕ, 0 < R →
    ∀ (a0 : ℂ) (ρ0 : ℝ) (lg : ℂ → ℂ) (m j : ℤ) (ψ : DiskField), Metric.ball a0 ρ0 ⊆ D \ {0} →
      DifferentiableOn ℂ lg (Metric.ball ((R : ℂ) * a0) (R * ρ0)) →
      (∀ z ∈ Metric.ball ((R : ℂ) * a0) (R * ρ0), Complex.exp (lg z) = z) →
      ∀ s : ℝ, rLine x.1.η R s ∈ Metric.ball a0 ρ0 →
        (∀ i : ℤ, (x.1.addIndex i).aligned (planeSeed p) x.2.rep →
          (⟨0, lg⟩ : Sheet).marked ⊤ (x.1.addIndex i).sequence s m) →
        (∀ (c : ℂ) (ρ : ℝ), Metric.ball c ρ ⊆ Metric.ball a0 ρ0 →
          restrictField (win (Metric.ball c ρ)) ψ =
            pullAdd (win (Metric.ball c ρ)) (fun ζ => (R : ℂ) * ζ)
              (fun ζ => -(planeSeed p).A * (lg ((R : ℂ) * ζ)).im + m * (planeSeed p).r +
                j * (Seed.flow p.q 0 0).r) x.2.rep) →
        FollowsR p.q (Metric.ball a0 ρ0) (fun n => w n / (R : ℂ)) (rLine x.1.η R) ψ s

/-- **The disk rays follow the plane line, at every real time.** The proof of `partFollow_of`. -/
theorem partFollowR_of (p : PairParameters) (w : ℕ → ℂ) (hp : p.good) (hG : PlaneGraph (sd p.q))
    (h1 : PartMerge p w ⟨hp.1.1, hp.1.2⟩ hG) (h2 : PartDisk p w ⟨hp.1.1, hp.1.2⟩ hG) : PartFollowR p w := by
  have hs : (planeSeed p).good := planeSeed_good hp
  filter_upwards [h1, h2, ae_entrance_aligned hs, ae_nice hs hp.1.2] with x x1 x2 ⟨j0, hj0⟩ hn
  intro R hR a0 ρ0 lg m j ψ hball hlg hexp s htb hmk hψ N hN e he
  have hmk0 := hmk j0 hj0
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  set γ0 : ℂ := rLine x.1.η R s with hγ0
  have hηs : x.1.η s = (R : ℂ) * γ0 := by
    change x.1.η s = (R : ℂ) * (x.1.η s / (R : ℂ))
    rw [mul_div_cancel₀ _ hRc]
  -- a small disc about the visit
  obtain ⟨κ, hκ, hκsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (isOpen_ball.mem_nhds htb))
  have hRκ : 0 < (R : ℝ) * κ := mul_pos hR' hκ
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show (R : ℝ) * κ / 8 < R * κ / 4 by linarith)
  have hρ0 : (0 : ℝ) < ρ := lt_trans (by linarith) hρ1
  have hρq : 0 < ρ := by exact_mod_cast hρ0
  obtain ⟨c, hc⟩ := exists_ratC ((R : ℂ) * γ0) (show (0 : ℝ) < ρ / 8 by linarith)
  have hsub : closedBall (ratC c) ρ ⊆ ball ((R : ℂ) * γ0) (R * κ) := by
    intro y hy
    rw [mem_ball]
    have := dist_triangle y (ratC c) ((R : ℂ) * γ0)
    have := mem_closedBall.1 hy
    linarith
  have hback : ∀ y ∈ closedBall (ratC c) (ρ : ℝ), y / (R : ℂ) ∈ N ∩ ball a0 ρ0 := by
    intro y hy
    refine hκsub ?_
    have h3 := mem_ball.1 (hsub hy)
    rw [mem_ball, dist_eq_norm]
    have e1 : y / (R : ℂ) - γ0 = (y - (R : ℂ) * γ0) / (R : ℂ) := by field_simp
    rw [e1, norm_div, Complex.norm_natCast, div_lt_iff₀ hR', ← dist_eq_norm]
    exact h3.trans_eq (mul_comm _ _)
  have hbig : closedBall (ratC c) (ρ : ℝ) ⊆ ball ((R : ℂ) * a0) (R * ρ0) := by
    intro y hy
    have h3 := mem_ball.1 (hback y hy).2
    rw [dist_eq_norm] at h3
    rw [mem_ball, dist_eq_norm]
    have e1 : y - (R : ℂ) * a0 = (R : ℂ) * (y / (R : ℂ) - a0) := by field_simp
    rw [e1, norm_mul, Complex.norm_natCast]
    exact mul_lt_mul_of_pos_left h3 hR'
  have h0 : (0 : ℂ) ∉ closedBall (ratC c) (ρ : ℝ) := by
    intro h
    have h3 := (hball (hback 0 h).2).2
    exact h3 (by rw [zero_div]; rfl)
  have hηball : x.1.η s ∈ ball (ratC c) ((ρ : ℝ) / 4) := by
    rw [mem_ball, hηs, dist_comm]
    linarith
  -- the branch of the logarithm
  have hlgc : ContinuousOn lg (ball (ratC c) (ρ : ℝ)) :=
    hlg.continuousOn.mono (ball_subset_closedBall.trans hbig)
  obtain ⟨n, hn'⟩ := sheet_of_log hρ0 h0 hlgc fun z hz => hexp z (hbig (ball_subset_closedBall hz))
  have hmk1 : (discSheet 0 (ratC c) n).marked ⊤ (x.1.addIndex j0).sequence s m := by
    have hat : Ray.atPoint ⊤ 0 (x.1.addIndex j0).sequence s = x.1.η s := by
      change N25_6Fin.posAt (around ⊤ 0) (x.1.addIndex j0).sequence s + 0 = x.1.η s
      rw [hn.posAt, add_zero]
    have hm : x.1.η s ∈ ball (ratC c) (ρ : ℝ) := ball_subset_ball (by linarith) hηball
    unfold Sheet.marked at hmk0 ⊢
    change (discSheet 0 (ratC c) n).log (Ray.atPoint ⊤ 0 (x.1.addIndex j0).sequence s) = _
    change lg (Ray.atPoint ⊤ 0 (x.1.addIndex j0).sequence s) = _ at hmk0
    rw [hat] at hmk0 ⊢
    rw [← hn' hm]
    exact hmk0
  obtain ⟨i, d, e', r, t', hd, hde, heρ, hwi, hrs, hst, hfol⟩ := x1 j0 hj0 c ρ n m hρq h0 s hmk1 hηball
  obtain ⟨ε, hε1, hε2⟩ := exists_between heρ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hde0 : (d : ℝ) < e' := by exact_mod_cast hde
  have hε1' : (e' : ℝ) < ε := by exact_mod_cast hε1
  have hε2' : (ε : ℝ) < ρ / 2 := by
    have := (Rat.cast_lt (K := ℝ)).2 hε2
    simpa using this
  have hεsub : closedBall (ratC c) (ε : ℝ) ⊆ closedBall (ratC c) (ρ : ℝ) := closedBall_subset_closedBall (by linarith)
  -- the discs after rescaling
  have hscale : ∀ (y : ℂ) (a : ℝ), y ∈ ball (ratC c / (R : ℂ)) (a / R) ↔ (R : ℂ) * y ∈ ball (ratC c) a := by
    intro y a
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, lt_div_iff₀ hR']
    have e1 : (R : ℂ) * y - ratC c = (R : ℂ) * (y - ratC c / (R : ℂ)) := by field_simp
    rw [e1, norm_mul, Complex.norm_natCast, mul_comm]
  have hεN : ball (ratC c / (R : ℂ)) ((ε : ℝ) / R) ⊆ N ∩ ball a0 ρ0 := by
    intro y hy
    have h3 := hback _ (hεsub (ball_subset_closedBall ((hscale y ε).1 hy)))
    rwa [mul_div_cancel_left₀ _ hRc] at h3
  have hrat : ratPoint (ratC c / (R : ℂ)) := by
    refine ⟨c.1 / R, c.2 / R, ?_⟩
    have e1 : ratC c = (c.1 : ℂ) + (c.2 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [ratC]
    rw [e1]
    push_cast
    ring
  -- the times
  set a : ℝ := max (s - e / 2) ((r + s) / 2) with ha
  set b : ℝ := min (s + e / 2) ((t' + s) / 2) with hb
  have hat : a < s := max_lt (by linarith) (by linarith)
  have htb' : s < b := lt_min (by linarith) (by linarith)
  have hta : s - e < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hbt : b < s + e := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have har : r < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hbr : b < t' := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hdisk := x2 R hR c d e' ε i hd hde hε1 hwi (fun h => h0 (hεsub h))
    (hεN.trans fun y hy => (hball hy.2).1) lg m j ψ
    (hlg.mono (ball_subset_closedBall.trans (hεsub.trans hbig)))
    (fun z hz => hexp z (hbig (hεsub (ball_subset_closedBall hz))))
    (hψ (ratC c / (R : ℂ)) ((e' : ℝ) / R)
      (((ball_subset_ball (by gcongr)).trans hεN).trans inter_subset_right))
  have hcf : cfield p lg m x.2.rep (win (ball (ratC c) e')) =
      cfield p (discSheet 0 (ratC c) n).log m x.2.rep (win (ball (ratC c) e')) := by
    refine IGBlueprint.Lib.N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z hz => ?_) _
    have hz' : z ∈ ball (ratC c) (ρ : ℝ) := ball_subset_ball (by linarith) (interior_subset hz)
    simp only [hn' hz']
  rw [hcf] at hdisk
  refine ⟨i, ratC c / (R : ℂ), d / R, e' / R, ε / R, a, b, hrat, ?_, ?_, ?_, ?_, hat, htb', hta, hbt, ?_⟩
  · have : (d : ℚ) / R < e' / R := div_lt_div_of_pos_right hde (by exact_mod_cast hR)
    exact this
  · exact div_lt_div_of_pos_right hε1 (by exact_mod_cast hR)
  · push_cast
    exact hεN
  · push_cast
    rw [hscale]
    rwa [mul_div_cancel₀ _ hRc]
  · push_cast
    rw [hdisk]
    have hrt : r < t' := hrs.trans hst
    set F : ℝ → Sph := fun u => pt (x.1.η (r + (t' - r) * u)) with hF
    have hηc : Continuous x.1.η := hn.cont
    have hFc : Continuous F := (OnePoint.continuous_coe.comp hηc).comp (by fun_prop)
    set α : ℝ := (a - r) / (t' - r) with hα
    set β : ℝ := (b - r) / (t' - r) with hβ
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hαβ : α ≤ β := div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hβ1 : β ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hwin := IGBlueprint.Lib.N79_1SubarcKit.ofFun_window_subarc hFc.continuousOn hα0 hαβ hβ1
    have h3 := IGBlueprint.Lib.N63_1Fin.subarc_trans hwin hfol
    have hdil : Continuous (dilation ((R : ℝ)⁻¹)) :=
      IGBlueprint.Lib.N17_2Rev.continuous_dilation (inv_pos.2 hR')
    have h4 := IGBlueprint.Lib.N60_1Fin.subarc_map h3 hdil.continuousOn
    have hwc : Continuous fun u => F (α + (β - α) * u) := hFc.comp (by fun_prop)
    rw [IGBlueprint.Lib.N5_2.map_ofFun hwc.continuousOn hdil] at h4
    have hcurve : (Curve.ofFun fun u => pt (rLine x.1.η R (a + (b - a) * u))) =
        Curve.ofFun (dilation ((R : ℝ)⁻¹) ∘ fun u => F (α + (β - α) * u)) := by
      refine IGBlueprint.Lib.N5_2.ofFun_congr fun u hu => ?_
      have e1 : r + (t' - r) * (α + (β - α) * u) = a + (b - a) * u := by
        have : t' - r ≠ 0 := by linarith
        rw [hα, hβ]
        field_simp
        ring
      simp only [Function.comp, F, e1]
      change pt (x.1.η (a + (b - a) * u) / (R : ℂ)) = pt ((((R : ℝ)⁻¹ : ℝ) : ℂ) * x.1.η (a + (b - a) * u))
      congr 1
      push_cast
      rw [div_eq_inv_mul]
    rw [hcurve]
    exact h4

/-- For good parameters and a dense sequence of seeds. -/
theorem partFollowR_all (p : PairParameters) (w : ℕ → ℂ) (hp : p.good) (hG : PlaneGraph (sd p.q)) (hw : DenseRange w) : PartFollowR p w :=
  partFollowR_of p w hp hG (partMerge_all p w hp hG hw) (partDisk_all p w hp hG)

end

end IGBlueprint.Lib.N79_1ForP
