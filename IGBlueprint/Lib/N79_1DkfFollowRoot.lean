import IGBlueprint.Lib.N79_1DkfStubRoot
import IGBlueprint.Lib.N28_4FinAlign
import IGBlueprint.Lib.N28_4FinRay
import IGBlueprint.Lib.N28_4FinWin
import IGBlueprint.Lib.N28_4FinFresh
import IGBlueprint.Lib.N28_2FinCast
import IGBlueprint.Lib.N28_2FinJoint
import IGBlueprint.Lib.N60_1FinRun
import IGBlueprint.Lib.N63_1FinCvd
import IGBlueprint.Lib.N79_1SubarcKit
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N17_2Rev

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1FollowRoot.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged. -/


/-!
# The rays of the disk field follow the plane line, from two parts

`partFollow_of`: the clause of following from `PartMerge` (at every marked visit the plane line runs for a while along
the exit curve of a short ordinary ray from a seed of the dense family, read in the field on a small disc) and
`PartDisk` (the disk ray of the rescaled field is that exit curve, rescaled).
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.QLines

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1ChartClause IGBlueprint.Lib.N79_1FollowedTransfer
  IGBlueprint.Lib.N79_1RadialRay IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

noncomputable section

/-- The field of the plane line on a disc, on the sheet `lg` and at the height `m`. -/
def cfield (p : PairParameters) (lg : ℂ → ℂ) (m : ℤ) (h : PlaneField) (B : Window) : Fld B :=
  pullAdd B (fun ζ => ζ) (fun ζ => -(planeSeed p).A * (lg ζ).im + m * (planeSeed p).r) h

/-- The exit curve from the disc `ball c d` of the ordinary ray from `z`, read from the field on `ball c e`. -/
def rd {q : ℝ} (hq : flowing q) (hG : PlaneGraph (sd q)) (z c : ℂ) (d e : ℝ) (f : Fld (win (ball c e))) : Curve :=
  (lg hq hG (around (win (ball c d)) z) (around (win (ball c e)) z)
    (reduceField (sd q).r (moveField (around (win (ball c e)) z) z 0 f))).map (translate z)

/-- At every marked visit the plane line runs along a short ordinary ray from a seed of the family. -/
def PartMerge (p : PairParameters) (w : ℕ → ℂ) (hq : flowing p.q) (hG : PlaneGraph (sd p.q)) : Prop :=
  ∀ᵐ x ∂entrance (planeSeed p), ∀ j0 : ℤ, (x.1.addIndex j0).aligned (planeSeed p) x.2.rep →
    ∀ (c : ℚ × ℚ) (ρ : ℚ) (N m : ℤ), 0 < ρ → (0 : ℂ) ∉ closedBall (ratC c) ρ → ∀ s : ℝ,
      (discSheet 0 (ratC c) N).marked ⊤ (x.1.addIndex j0).sequence s m →
      x.1.η s ∈ ball (ratC c) ((ρ : ℝ) / 4) →
      ∃ (i : ℕ) (d e : ℚ) (r t : ℝ), 0 < d ∧ d < e ∧ e < ρ / 2 ∧ w i ∈ ball (ratC c) (d : ℝ) ∧ r < s ∧ s < t ∧
        (Curve.ofFun fun u => pt (x.1.η (r + (t - r) * u))).subarc
          (rd hq hG (w i) (ratC c) d e (cfield p (discSheet 0 (ratC c) N).log m x.2.rep _))

/-- The disk ray of the rescaled field is the rescaled exit curve of the plane field. -/
def PartDisk (p : PairParameters) (w : ℕ → ℂ) (hq : flowing p.q) (hG : PlaneGraph (sd p.q)) : Prop :=
  ∀ᵐ x ∂entrance (planeSeed p), ∀ R : ℕ, 0 < R → ∀ (c : ℚ × ℚ) (d e ε : ℚ) (i : ℕ), 0 < d → d < e → e < ε →
    w i ∈ ball (ratC c) (d : ℝ) → (0 : ℂ) ∉ closedBall (ratC c) (ε : ℝ) →
    ball (ratC c / (R : ℂ)) ((ε : ℝ) / R) ⊆ D →
    ∀ (lg : ℂ → ℂ) (m j : ℤ) (ψ : DiskField), DifferentiableOn ℂ lg (ball (ratC c) (ε : ℝ)) →
      (∀ z ∈ ball (ratC c) (ε : ℝ), Complex.exp (lg z) = z) →
      restrictField (win (ball (ratC c / (R : ℂ)) ((e : ℝ) / R))) ψ =
        pullAdd (win (ball (ratC c / (R : ℂ)) ((e : ℝ) / R))) (fun ζ => (R : ℂ) * ζ)
          (fun ζ => -(planeSeed p).A * (lg ((R : ℂ) * ζ)).im + m * (planeSeed p).r + j * (Seed.flow p.q 0 0).r)
          x.2.rep →
      ray p.q 0 0 (win (ball (ratC c / (R : ℂ)) ((d : ℝ) / R))) (win (ball (ratC c / (R : ℂ)) ((e : ℝ) / R)))
          (win (ball (ratC c / (R : ℂ)) ((ε : ℝ) / R))) (w i / (R : ℂ)) ψ =
        (rd hq hG (w i) (ratC c) d e (cfield p lg m x.2.rep _)).map (dilation ((R : ℝ)⁻¹))

/-- A logarithm on a disc which misses the origin is one branch of the logarithm of the disc. -/
theorem sheet_of_log {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h0 : (0 : ℂ) ∉ closedBall c ρ) {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball c ρ)) (hexp : ∀ z ∈ ball c ρ, Complex.exp (f z) = z) :
    ∃ N : ℤ, EqOn f (discSheet 0 c N).log (ball c ρ) := by
  have hcρ : ρ < ‖c‖ := by
    have := mt mem_closedBall'.2 h0
    rw [dist_zero_right] at this
    exact not_le.1 this
  have hc : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hcρ
    linarith
  have hslit : ∀ z ∈ ball c ρ, z / c ∈ Complex.slitPlane := by
    intro z hz
    refine Or.inl ?_
    have h1 : ‖z / c - 1‖ < 1 := by
      rw [div_sub_one hc, norm_div, div_lt_one (norm_pos_iff.2 hc), ← dist_eq_norm]
      exact (mem_ball.1 hz).trans hcρ
    have h2 := (abs_le.1 (Complex.abs_re_le_norm (z / c - 1))).1
    rw [Complex.sub_re, Complex.one_re] at h2
    linarith
  set g : ℂ → ℂ := fun z => f z - (Complex.log c + Complex.log (z / c)) with hg
  have hgc : ContinuousOn g (ball c ρ) := by
    refine hf.sub (continuousOn_const.add ?_)
    exact (continuousOn_id.div_const c).clog hslit
  have hint : ∀ z ∈ ball c ρ, ∃ n : ℤ, g z = n * (2 * π * Complex.I) := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      exact Complex.slitPlane_ne_zero (hslit z hz) (by rw [h, zero_div])
    refine Complex.exp_eq_one_iff.1 ?_
    simp only [g]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log hc, Complex.exp_log (div_ne_zero hz0 hc), hexp z hz,
      mul_div_cancel₀ z hc, div_self hz0]
  set k : ℂ → ℝ := fun z => (g z).im / (2 * π) with hk
  have hkc : ContinuousOn k (ball c ρ) := (Complex.continuous_im.comp_continuousOn hgc).div_const _
  have hkint : ∀ z ∈ ball c ρ, ∀ n : ℤ, g z = n * (2 * π * Complex.I) → k z = n := by
    intro z _ n hn
    simp only [k, hn]
    have : ((n : ℂ) * (2 * π * Complex.I)).im = n * (2 * π) := by simp [Complex.mul_im]
    rw [this, mul_div_assoc, div_self (by positivity), mul_one]
  have hmem : c ∈ ball c ρ := mem_ball_self hρ
  obtain ⟨N, hN⟩ := hint c hmem
  have hconst : ∀ z ∈ ball c ρ, k z = N := by
    intro z hz
    obtain ⟨n, hn⟩ := hint z hz
    rw [hkint z hz n hn]
    have key : ∀ a b : ℂ, a ∈ ball c ρ → b ∈ ball c ρ → ∀ n n' : ℤ, k a = n → k b = n' → ¬ n < n' := by
      intro a b ha hb n n' e1 e2 hlt
      have h1 : (n : ℝ) + 1 ≤ n' := by exact_mod_cast hlt
      have h2 : (n : ℝ) + 1 / 2 ∈ Icc (k a) (k b) := by
        rw [e1, e2]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨y, hy, he⟩ := (convex_ball c ρ).isPreconnected.intermediate_value ha hb hkc h2
      obtain ⟨n'', hn''⟩ := hint y hy
      rw [hkint y hy n'' hn''] at he
      have h3 : (2 : ℝ) * n'' = 2 * n + 1 := by linarith
      have h4 : (2 : ℤ) * n'' = 2 * n + 1 := by exact_mod_cast h3
      omega
    have e1 := hkint z hz n hn
    have e2 := hkint c hmem N hN
    rcases lt_trichotomy n N with h | h | h
    · exact absurd h (key z c hz hmem n N e1 e2)
    · exact_mod_cast h
    · exact absurd h (key c z hmem hz N n e2 e1)
  refine ⟨N, fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := hint z hz
  have hnN : n = N := by
    have := (hkint z hz n hn).symm.trans (hconst z hz)
    exact_mod_cast this
  have : f z = Complex.log c + Complex.log (z / c) + N * (2 * π * Complex.I) := by
    rw [← hnN, ← hn]
    simp only [g]
    ring
  rw [this]
  simp only [discSheet, sub_zero, fullTurn]
  push_cast
  ring

/-- Rational points are dense. -/
theorem exists_ratC (z : ℂ) {e : ℝ} (he : 0 < e) : ∃ c : ℚ × ℚ, dist (ratC c) z < e := by
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - e / 2 < z.re + e / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - e / 2 < z.im + e / 2 by linarith)
  refine ⟨(a, b), ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  have h1 : |(ratC (a, b) - z).re| < e / 2 := by
    rw [Complex.sub_re, abs_lt]
    change -(e / 2) < (a : ℝ) - z.re ∧ (a : ℝ) - z.re < e / 2
    exact ⟨by linarith, by linarith⟩
  have h2 : |(ratC (a, b) - z).im| < e / 2 := by
    rw [Complex.sub_im, abs_lt]
    change -(e / 2) < (b : ℝ) - z.im ∧ (b : ℝ) - z.im < e / 2
    exact ⟨by linarith, by linarith⟩
  linarith

theorem planeSeed_good {p : PairParameters} (hp : p.good) : (planeSeed p).good := by
  have hq : 0 < p.q := hp.1.1
  have hlam : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
  refine ⟨hq, ?_⟩
  change -2 < p.left + p.right + 2
  have h1 : -2 < p.left := by
    unfold PairParameters.left
    have : 0 < (p.r - p.d) / lam p.q := div_pos (by linarith [hp.2.2]) hlam
    linarith
  have h2 : -2 < p.right := by
    unfold PairParameters.right
    have : 0 < p.d / lam p.q := div_pos hp.2.1 hlam
    linarith
  linarith

/-- **The disk rays follow the plane line.** -/
theorem partFollow_of (p : PairParameters) (w : ℕ → ℂ) (hp : p.good) (hG : PlaneGraph (sd p.q))
    (h1 : PartMerge p w ⟨hp.1.1, hp.1.2⟩ hG) (h2 : PartDisk p w ⟨hp.1.1, hp.1.2⟩ hG) : PartFollow p w := by
  have hs : (planeSeed p).good := planeSeed_good hp
  filter_upwards [h1, h2, ae_entrance_aligned hs, ae_nice hs hp.1.2] with x x1 x2 ⟨j0, hj0⟩ hn
  intro R hR a0 ρ0 lg m j ψ hball hlg hexp t ht htb hmk hψ N hN e he
  have hmk0 := hmk j0 hj0
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  set γ0 : ℂ := sLine x.1.η R t with hγ0
  set s : ℝ := 1 + (t : ℝ) with hsdef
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
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  set a : ℝ := max ((t : ℝ) - min e t / 2) ((r - 1 + t) / 2) with ha
  set b : ℝ := min ((t : ℝ) + e / 2) ((t' - 1 + t) / 2) with hb
  have hrs' : r - 1 < t := by linarith
  have hst' : (t : ℝ) < t' - 1 := by linarith
  have hat : a < t := max_lt (by have := lt_min he ht0; linarith) (by linarith)
  have htb' : (t : ℝ) < b := lt_min (by linarith) (by linarith)
  have ha0 : 0 < a := lt_of_lt_of_le (by have := min_le_right e (t : ℝ); linarith) (le_max_left _ _)
  have hta : (t : ℝ) - e < a := lt_of_lt_of_le (by have := min_le_left e (t : ℝ); linarith) (le_max_left _ _)
  have hbt : b < t + e := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have har : r - 1 < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hbr : b < t' - 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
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
  refine ⟨i, ratC c / (R : ℂ), d / R, e' / R, ε / R, a, b, hrat, ?_, ?_, ?_, ?_, ha0, hat, htb', hta, hbt, ?_⟩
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
    set α : ℝ := (1 + a - r) / (t' - r) with hα
    set β : ℝ := (1 + b - r) / (t' - r) with hβ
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
    have hcurve : (Curve.ofFun fun u => pt (sLine x.1.η R (a + (b - a) * u).toNNReal)) =
        Curve.ofFun (dilation ((R : ℝ)⁻¹) ∘ fun u => F (α + (β - α) * u)) := by
      refine IGBlueprint.Lib.N5_2.ofFun_congr fun u hu => ?_
      have h5 : 0 ≤ a + (b - a) * u := by
        have := mul_nonneg (sub_nonneg.2 (hat.trans htb').le) hu.1
        linarith
      have e1 : r + (t' - r) * (α + (β - α) * u) = 1 + (a + (b - a) * u) := by
        have : t' - r ≠ 0 := by linarith
        rw [hα, hβ]
        field_simp
        ring
      simp only [Function.comp, F, e1]
      change pt (x.1.η (1 + ((a + (b - a) * u).toNNReal : ℝ)) / (R : ℂ)) = _
      rw [Real.coe_toNNReal _ h5]
      change _ = pt ((((R : ℝ)⁻¹ : ℝ) : ℂ) * x.1.η (1 + (a + (b - a) * u)))
      congr 1
      push_cast
      rw [div_eq_inv_mul]
    rw [hcurve]
    exact h4

end

end IGBlueprint.QLines
