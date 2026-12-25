import IGBlueprint.Lib.PrintedR4ABranches
import IGBlueprint.Lib.PrintedR4AOffEnds
import IGBlueprint.Lib.N28_2FinCo

/-!
# No ring off the singular point is crossed infinitely often

`finiteStrands_of`: the statement `FiniteStrands` from three statements on the continued line.
`PassagesBounded`: in a closed disc of the domain the passages of one branch across a ring which
share no directed arc are bounded in number. `NoSelfArc`: at two different times on one branch the
line shares no directed arc with itself. `HalfTrap`: at a fixed real point where the data do not
change, a line which has been very near the point stays near it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib.N28_2Fin (Co)

namespace IGBlueprint.PrintedIV.R4A

/-- The regular field, seen from the singular point. -/
def strandBg (α β : ℝ) (z : ℂ) (b : Steps) : Background :=
  .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))

/-- The continued line of the field. -/
def strandLine (k α β θ : ℝ) (z u : ℂ) (b : Steps) (g : Fld (strandBg α β z b).U) : OffRay :=
  offGraph (strandBg α β z b) (.flow k α β) u (θ * chi k) g

/-- Passages of one branch across a ring which pairwise share no directed arc are bounded in number.
-/
def PassagesBounded (k α β θ : ℝ) (z u : ℂ) (b : Steps) : Prop :=
  ∀ᵐ g ∂(strandBg α β z b).law,
    let a := strandLine k α β θ z u b g
    ∀ (c : ℂ) (r : ℝ), 0 < r → r < ‖c‖ → closedBall c r ⊆ points (strandBg α β z b).U →
      ∀ (j : ℤ) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ r →
        ∃ N : ℕ, ∀ (n : ℕ) (s t : Fin n → ℝ),
          (∀ i, 0 ≤ s i ∧ s i < t i ∧ ‖a.pos (s i) - c‖ = r₁ ∧ ‖a.pos (t i) - c‖ = r₂ ∧
            (∀ q ∈ Ioo (s i) (t i), r₁ < ‖a.pos q - c‖ ∧ ‖a.pos q - c‖ < r₂) ∧
            ∀ q ∈ Icc (s i) (t i),
              a.u q = logBranch c (a.pos q) + (j : ℂ) * (2 * π * Complex.I)) →
          (∀ i i', i ≠ i' → ∀ p ∈ Ioo (s i) (t i), ∀ q ∈ Ioo (s i') (t i'),
            ¬ Co a.pos a.pos p q) →
          n ≤ N

/-- At two different times on one branch in a disc, the line shares no directed arc with itself. -/
def NoSelfArc (k α β θ : ℝ) (z u : ℂ) (b : Steps) : Prop :=
  ∀ᵐ g ∂(strandBg α β z b).law,
    let a := strandLine k α β θ z u b g
    ∀ (c : ℂ) (r : ℝ), 0 < r → r < ‖c‖ → closedBall c r ⊆ points (strandBg α β z b).U →
      ∀ (j : ℤ) (p q : ℝ), 0 < p → 0 < q → p ≠ q → ‖a.pos p - c‖ < r → ‖a.pos q - c‖ < r →
        a.u p = logBranch c (a.pos p) + (j : ℂ) * (2 * π * Complex.I) →
        a.u q = logBranch c (a.pos q) + (j : ℂ) * (2 * π * Complex.I) →
        ¬ Co a.pos a.pos p q

/-- At every real point where the data do not change, a line which has been very near the point
stays near it. -/
def HalfTrap (k α β θ : ℝ) (z u : ℂ) (b : Steps) : Prop :=
  ∀ p : ℝ, p ∉ b.changes → ∀ᵐ g ∂(strandBg α β z b).law,
    let a := strandLine k α β θ z u b g
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      a.pos s + z ∈ ball (p : ℂ) δ → a.pos t + z ∈ ball (p : ℂ) ε

theorem strandLine_maximal (k α β θ : ℝ) (z u : ℂ)
    (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid) (hu : Complex.exp u ∈ points (around hWin z)) :
    ∀ᵐ g ∂(strandBg α β z b).law, (strandLine k α β θ z u b g).maximal (around hWin z) u := by
  set m := mirrorMean b α β z with hmdef
  set V := around hWin z with hV
  set moved : Background := .proper V (fun w => m (w + z)) with hmoved
  have hm : Harmonic (points hWin) m := harmonic_mirrorMean hb α β hz
  have hz' : z ∈ points hWin := hz
  have hbg : (Background.proper hWin m).valid :=
    .inl ⟨IGBlueprint.Lib.N6_4Fin.greenian_hWin, IGBlueprint.Lib.N25_6Fin.hWin_ne_top, hm, rfl⟩
  have hconn : IsConnected (points (Background.proper hWin m).U) :=
    (convex_halfSpace_im_gt 0).isConnected ⟨z, hz'⟩
  have hU := IGBlueprint.Lib.N25_1.properData_around hbg hconn
    IGBlueprint.Lib.N25_6Fin.hWin_ne_top hz' 0
  rw [show (fun w => (Background.proper hWin m).m (w + z) + 0) =
    (fun w => m (w + z)) from funext fun w => add_zero _] at hU
  have hfit : moved.fits (Seed.flow k α β) := ⟨.inl ⟨hU.1, hU.2.2.2.1, hU.2.2.2.2, rfl⟩, hU.2.1,
    fun h => absurd h hU.2.2.2.1⟩
  have h0 : (0 : ℂ) ∈ points V :=
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.2 (by rw [zero_add]; exact hz')
  have hp : (Seed.flow k α β).good := (n28_3 k α β hk hα).1
  have hgraph := (n29_12 moved (Seed.flow k α β) u (θ * chi k) hp hk.2 hfit h0 hu).1
  filter_upwards [hgraph.2] with g hg
  exact hg.1.1

/-- A disc inside the domain: one path, without probability. -/
theorem no_crossings_inside (a : OffRay) (hau : Continuous a.u) (c : ℂ) (r M : ℝ) (hr : 0 < r)
    (hrc : r < ‖c‖)
    (h9 : ∀ (j : ℤ) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ r →
      ∃ N : ℕ, ∀ (n : ℕ) (s t : Fin n → ℝ),
        (∀ i, 0 ≤ s i ∧ s i < t i ∧ ‖a.pos (s i) - c‖ = r₁ ∧ ‖a.pos (t i) - c‖ = r₂ ∧
          (∀ q ∈ Ioo (s i) (t i), r₁ < ‖a.pos q - c‖ ∧ ‖a.pos q - c‖ < r₂) ∧
          ∀ q ∈ Icc (s i) (t i),
            a.u q = logBranch c (a.pos q) + (j : ℂ) * (2 * π * Complex.I)) →
        (∀ i i', i ≠ i' → ∀ p ∈ Ioo (s i) (t i), ∀ q ∈ Ioo (s i') (t i'), ¬ Co a.pos a.pos p q) →
        n ≤ N)
    (h10 : ∀ (j : ℤ) (p q : ℝ), 0 < p → 0 < q → p ≠ q → ‖a.pos p - c‖ < r → ‖a.pos q - c‖ < r →
      a.u p = logBranch c (a.pos p) + (j : ℂ) * (2 * π * Complex.I) →
      a.u q = logBranch c (a.pos q) + (j : ℂ) * (2 * π * Complex.I) → ¬ Co a.pos a.pos p q)
    (hM : ∀ t : ℝ, 0 ≤ t → ‖a.pos t - c‖ ≤ r → |(a.u t).im| ≤ M)
    (s t : ℕ → ℝ) (hst : ∀ n, 0 ≤ s n ∧ s n < t n ∧ t n < s (n + 1))
    (hs : ∀ n, ‖a.pos (s n) - c‖ ≤ r / 2) (ht : ∀ n, r ≤ ‖a.pos (t n) - c‖) : False := by
  have h12 : r / 2 < r := by linarith
  obtain ⟨j, σ, τ, hστ, hpass⟩ :=
    finite_branches a.u hau c r (r / 2) r hrc h12 le_rfl M hM s t hst hs ht
  obtain ⟨N, hN⟩ := h9 j (r / 2) r (by linarith) h12 le_rfl
  have hmono : StrictMono σ :=
    strictMono_nat_of_lt_succ fun n => (hστ n).2.1.trans (hστ n).2.2
  have apart : ∀ m n : ℕ, m < n → τ m < σ n := fun m n h =>
    (hστ m).2.2.trans_le (hmono.monotone (Nat.succ_le_of_lt h))
  have key : N + 1 ≤ N := by
    refine hN (N + 1) (fun i => σ i) (fun i => τ i) (fun i => ?_) (fun i i' hne p hp q hq => ?_)
    · exact ⟨(hστ _).1, (hστ _).2.1, (hpass _).1, (hpass _).2.1, (hpass _).2.2.1, (hpass _).2.2.2⟩
    have hp0 : 0 < p := (hστ i).1.trans_lt hp.1
    have hq0 : 0 < q := (hστ i').1.trans_lt hq.1
    have hpq : p ≠ q := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact (hp.2.trans ((apart _ _ h).trans hq.1)).ne
      · exact (hq.2.trans ((apart _ _ h).trans hp.1)).ne'
    exact h10 j p q hp0 hq0 hpq ((hpass i).2.2.1 p hp).2 ((hpass i').2.2.1 q hq).2
      ((hpass i).2.2.2 p (Ioo_subset_Icc_self hp)) ((hpass i').2.2.2 q (Ioo_subset_Icc_self hq))
  omega

/-- A radius between `r / 2` and `r` whose circle meets no point of a finite set of real points. -/
theorem exists_free_radius (F : Finset ℝ) (C : ℂ) (r : ℝ) (hr : 0 < r) :
    ∃ ρ : ℝ, r / 2 < ρ ∧ ρ < r ∧ ∀ p ∈ F, ‖(p : ℂ) - C‖ ≠ ρ := by
  obtain ⟨ρ, hρ, hn⟩ := ((Ioo_infinite (show r / 2 < r by linarith)).sdiff
    (F.finite_toSet.image fun p : ℝ => ‖(p : ℂ) - C‖)).nonempty
  exact ⟨ρ, hρ.1, hρ.2, fun p hp h => hn ⟨p, hp, h⟩⟩

/-- **Finitely many strands.** The continued line crosses no ring off the singular point infinitely often. -/
theorem finiteStrands_of (k α β θ : ℝ) (z u : ℂ) (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid) (hu : Complex.exp u ∈ points (around hWin z))
    (h9 : PassagesBounded k α β θ z u b) (h10 : NoSelfArc k α β θ z u b)
    (hH : HalfTrap k α β θ z u b) : FiniteStrands k α β θ z u b := by
  -- one free radius for each rational disc, and the two points of its circle on the real line
  let ρf : ℚ × ℚ × ℚ → ℝ := fun i => Classical.epsilon fun ρ : ℝ =>
    (i.2.2 : ℝ) / 2 < ρ ∧ ρ < i.2.2 ∧
      ∀ p ∈ b.changes, ‖(p : ℂ) - ((i.1 : ℂ) + (i.2.1 : ℂ) * Complex.I)‖ ≠ ρ
  let P : (ℚ × ℚ × ℚ) × Bool → ℝ := fun i =>
    (i.1.1 : ℝ) + (if i.2 then 1 else -1) * Real.sqrt (ρf i.1 ^ 2 - (i.1.2.1 : ℝ) ^ 2)
  have hhalf : ∀ᵐ g ∂(strandBg α β z b).law, ∀ i : (ℚ × ℚ × ℚ) × Bool, P i ∉ b.changes →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        (strandLine k α β θ z u b g).pos s + z ∈ ball (P i : ℂ) δ →
        (strandLine k α β θ z u b g).pos t + z ∈ ball (P i : ℂ) ε := by
    refine ae_all_iff.2 fun i => ?_
    by_cases h : P i ∈ b.changes
    · exact Eventually.of_forall fun g h' => absurd h h'
    · filter_upwards [hH (P i) h] with g hg _
      exact hg
  unfold FiniteStrands
  change ∀ᵐ g ∂(strandBg α β z b).law,
    let a := strandLine k α β θ z u b g
    ∀ (c : ℂ) (r : ℚ), ratPoint (c + z) → 0 ≤ (c + z).im → (0:ℝ) < r → (r:ℝ) < ‖c‖ →
      ∀ M : ℝ, (∀ t : ℝ, 0 ≤ t → ‖a.pos t - c‖ ≤ r → |(a.u t).im| ≤ M) →
        ¬∃ s t : ℕ → ℝ, (∀ n, 0 ≤ s n ∧ s n < t n ∧ t n < s (n + 1)) ∧
          (∀ n, ‖a.pos (s n) - c‖ ≤ r / 2) ∧ (∀ n, (r:ℝ) ≤ ‖a.pos (t n) - c‖)
  filter_upwards [strandLine_maximal k α β θ z u hk hα hz b hb hu, h9, h10, hhalf]
    with g hmax g9 g10 gH
  intro a c r hrat _ hr hrc M hM ⟨s, t, hst, hs, ht⟩
  obtain ⟨hau, -, hran, -, -⟩ := hmax
  change Continuous a.u at hau
  change range a.pos ⊆ points (around hWin z) \ {0} at hran
  have hpos : Continuous a.pos := Complex.continuous_exp.comp hau
  have hH' : ∀ q : ℝ, 0 < (a.pos q + z).im := fun q =>
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.1 (hran (mem_range_self q)).1
  have hdom : ∀ w : ℂ, 0 < (w + z).im → w ∈ points (strandBg α β z b).U := fun w hw =>
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.2 hw
  obtain ⟨x, y, hxy⟩ := hrat
  set i : ℚ × ℚ × ℚ := (x, y, r) with hi
  have hρs : (r : ℝ) / 2 < ρf i ∧ ρf i < r ∧
      ∀ p ∈ b.changes, ‖(p : ℂ) - ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≠ ρf i :=
    Classical.epsilon_spec (exists_free_radius b.changes ((x : ℂ) + (y : ℂ) * Complex.I) r hr)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ρf i := ⟨_, rfl⟩
  rw [← hρ] at hρs
  obtain ⟨hρ1, hρ2, hρ3⟩ := hρs
  -- every passage meets the free circle
  have hτ : ∀ n, ∃ τ, s n < τ ∧ τ < t n ∧ ‖a.pos τ - c‖ = ρ := by
    intro n
    obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc (hst n).2.1.le
      (hpos.sub continuous_const).norm.continuousOn
      (show ρ ∈ Icc ‖a.pos (s n) - c‖ ‖a.pos (t n) - c‖ from
        ⟨(hs n).trans hρ1.le, hρ2.le.trans (ht n)⟩)
    change ‖a.pos τ - c‖ = ρ at e
    refine ⟨τ, lt_of_le_of_ne hτ.1 fun h => ?_, lt_of_le_of_ne hτ.2 fun h => ?_, e⟩
    · rw [← h] at e
      linarith [hs n]
    · rw [h] at e
      linarith [ht n]
  choose τ hτ1 hτ2 hτ3 using hτ
  obtain ⟨w, hw, φ, hφ, hlim⟩ := (isCompact_sphere c ρ).tendsto_subseq
    (x := fun n => a.pos (τ n)) fun n => mem_sphere_iff_norm.2 (hτ3 n)
  have hwρ : ‖w - c‖ = ρ := mem_sphere_iff_norm.1 hw
  have hwim : 0 ≤ (w + z).im :=
    ge_of_tendsto' ((Complex.continuous_im.tendsto _).comp (hlim.add_const z))
      fun n => (hH' _).le
  have hsm : Monotone s :=
    (strictMono_nat_of_lt_succ fun n => (hst n).2.1.trans (hst n).2.2).monotone
  have hτ0 : ∀ n, 0 ≤ τ n := fun n => (hst n).1.trans (hτ1 n).le
  rcases hwim.lt_or_eq with hin | hR
  · -- the limit point is inside: a small disc there is crossed infinitely often
    have hw0 : ρ < ‖c‖ := hρ2.trans hrc
    have hwn : 0 < ‖w‖ := by
      have := norm_sub_norm_le c w
      rw [norm_sub_rev, hwρ] at this
      linarith
    obtain ⟨d, hd, d1, d2, d3, d4⟩ : ∃ d : ℝ, 0 < d ∧ d < (w + z).im ∧ d < ‖w‖ ∧
        2 * d ≤ ρ - r / 2 ∧ d + ρ ≤ r := by
      refine ⟨min (min ((w + z).im / 2) (‖w‖ / 2)) (min ((ρ - r / 2) / 2) (r - ρ)), ?_, ?_, ?_,
        ?_, ?_⟩
      · exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
      · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
      · linarith [(min_le_right (min ((w + z).im / 2) (‖w‖ / 2))
          (min ((ρ - r / 2) / 2) (r - ρ))).trans (min_le_left _ _)]
      · linarith [(min_le_right (min ((w + z).im / 2) (‖w‖ / 2))
          (min ((ρ - r / 2) / 2) (r - ρ))).trans (min_le_right _ _)]
    have hsub : closedBall w d ⊆ points (strandBg α β z b).U := by
      intro v hv
      refine hdom v ?_
      have h1 := (Complex.abs_im_le_norm (v - w)).trans (mem_closedBall_iff_norm.1 hv)
      have h2 := (abs_le.1 h1).1
      simp only [Complex.sub_im, Complex.add_im] at h2 d1 ⊢
      linarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (d / 2) (by linarith)
    have hφs : ∀ n, s (φ (N + n) + 1) ≤ s (φ (N + (n + 1))) := fun n =>
      hsm (Nat.succ_le_of_lt (hφ (by omega)))
    refine no_crossings_inside a hau w d M hd d2 (g9 w d hd d2 hsub) (g10 w d hd d2 hsub) ?_
      (fun n => τ (φ (N + n))) (fun n => s (φ (N + n) + 1)) (fun n => ⟨hτ0 _, ?_, ?_⟩)
      (fun n => ?_) (fun n => ?_)
    · intro q hq hqd
      refine hM q hq ?_
      have := norm_sub_le_norm_sub_add_norm_sub (a.pos q) w c
      rw [hwρ] at this
      linarith
    · exact (hτ2 _).trans (hst _).2.2
    · exact (hφs n).trans_lt (hτ1 _)
    · have h1 := hN (N + n) (by omega)
      rw [Function.comp_apply, dist_eq_norm] at h1
      exact h1.le
    · have h1 := norm_sub_le_norm_sub_add_norm_sub w (a.pos (s (φ (N + n) + 1))) c
      rw [hwρ, norm_sub_rev w] at h1
      linarith [hs (φ (N + n) + 1)]
  · -- the limit point is real: it is one of the two points, and the line cannot leave it
    set p : ℝ := (w + z).re with hp
    have hwp : w + z = (p : ℂ) := Complex.ext (by simp [hp]) (by simpa using hR.symm)
    have hC : (p : ℂ) - ((x : ℂ) + (y : ℂ) * Complex.I) = w - c := by
      rw [← hwp, ← hxy]
      ring
    have hpc : p ∉ b.changes := fun h => hρ3 p h (by rw [hC, hwρ])
    have hsq : (p - x) ^ 2 + (y : ℝ) ^ 2 = ρ ^ 2 := by
      rw [← hwρ, ← hC, Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    obtain ⟨e, he⟩ : ∃ e : Bool, P (i, e) = p := by
      have h1 : Real.sqrt (ρ ^ 2 - (y : ℝ) ^ 2) = |p - x| := by
        rw [← hsq, add_sub_cancel_right, Real.sqrt_sq_eq_abs]
      rcases le_total (x : ℝ) p with h | h
      · refine ⟨true, ?_⟩
        change (x : ℝ) + (if true = true then 1 else -1) * Real.sqrt (ρf i ^ 2 - (y : ℝ) ^ 2) = p
        rw [← hρ, h1, abs_of_nonneg (sub_nonneg.2 h), ite_eq_left rfl]
        ring
      · refine ⟨false, ?_⟩
        change (x : ℝ) + (if false = true then 1 else -1) * Real.sqrt (ρf i ^ 2 - (y : ℝ) ^ 2) = p
        rw [← hρ, h1, abs_of_nonpos (sub_nonpos.2 h), ite_eq_right Bool.false_ne_true]
        ring
    obtain ⟨δ, hδ, htrap⟩ := gH (i, e) (by rwa [he]) ((r : ℝ) / 4) (by linarith)
    rw [he] at htrap
    have hlim' := hlim.add_const z
    rw [hwp] at hlim'
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hlim' δ hδ
    have hnear := hn n le_rfl
    simp only [Function.comp_apply] at hnear
    have h1 : τ (φ n) < s (φ n + 1) := (hτ2 _).trans (hst _).2.2
    have hsn := htrap _ (s (φ n + 1)) (hτ0 _) h1.le (mem_ball.2 hnear)
    have htn := htrap _ (t (φ n + 1)) (hτ0 _) (h1.trans (hst _).2.1).le (mem_ball.2 hnear)
    rw [mem_ball, dist_eq_norm] at hsn htn
    have h2 := norm_sub_le_norm_sub_add_norm_sub (a.pos (t (φ n + 1)) + z) (p : ℂ)
      (a.pos (s (φ n + 1)) + z)
    rw [add_sub_add_right_eq_sub, norm_sub_rev (p : ℂ)] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub (a.pos (t (φ n + 1))) (a.pos (s (φ n + 1))) c
    linarith [hs (φ n + 1), ht (φ n + 1)]

end IGBlueprint.PrintedIV.R4A
