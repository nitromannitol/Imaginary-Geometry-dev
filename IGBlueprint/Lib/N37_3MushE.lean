import IGBlueprint.Lib.N37_3Mush
import IGBlueprint.Lib.N37_3GlueA

/-!
# Node 37.3: the exhaustion by sheared caps

* `closure_pt`: a finite point of the closed inside of a valid cap is in the open upper half or on
  its flat.
* `within_tCap`: a valid cap is within a sheared cap as soon as the inverse shear maps its closed
  inside into the open disk of the radius.
* `exists_params`: for a compact set of the closed upper half meeting the real line inside `[l, r]`,
  rational shear parameters do this, with the outer flat of the sheared nest inside `I`.
* **`exists_exhaust`**: every open real interval containing `0` has an exhaustion
  (`N37_3Ed.Exhaust`).
* `exists_graph_general`: hence the glued graph of N37_3GlueA exists for every valid `v`, with the
  trace and edge clauses (the kernel clause is not part of it).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N37_3Mu

open IGBlueprint IGBlueprint.Lib.N6_3Nest

/-- **The closed inside of a valid cap** lies in the open upper half and on its flat. -/
theorem closure_pt {B : Cap} (hB : B.valid) {w : ℂ} (hw : pt w ∈ closure (onSphere B.inside)) :
    0 < w.im ∨ (w.im = 0 ∧ w.re ∈ Icc B.l B.r) := by
  obtain ⟨hl, hr, ⟨⟨-, hot, -, -⟩, -⟩, hst, hfi, ⟨z, -, hU⟩, hfr, -⟩ := hB
  have hlr : B.l ≤ B.r := (hl.trans hr).le
  have hreal : ∀ x : ℝ, x ∈ Icc B.l B.r → pt w = pt (x : ℂ) →
      0 < w.im ∨ (w.im = 0 ∧ w.re ∈ Icc B.l B.r) := fun x hx he => by
    have e : w = (x : ℂ) := OnePoint.coe_injective he
    subst e
    exact Or.inr ⟨by simp, by simpa using hx⟩
  rw [closure_eq_self_union_frontier, hfr] at hw
  rcases hw with hw | hw | ⟨x, hx, he⟩
  · rw [hU] at hw
    exact Or.inl (N17_2Chart.mem_half.1 (connectedComponentIn_subset _ _ hw).1)
  · obtain ⟨t, ht, hrun⟩ := hw
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · refine hreal B.l ⟨le_rfl, hlr⟩ ?_
      rw [← hrun, ← h0]; exact hst
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · refine hreal B.r ⟨hlr, le_rfl⟩ ?_
      rw [← hrun, h1]; exact hfi
    exact Or.inl (N17_2Chart.mem_half.1 (hrun ▸ hot ⟨t, ⟨h0, h1⟩, rfl⟩))
  · exact hreal x hx he.symm

/-- **Domination by a sheared cap.** -/
theorem within_tCap {B : Cap} (hB : B.valid) {m ε k R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (h : ∀ w, pt w ∈ closure (onSphere B.inside) → ‖shG m ε k w‖ < R) :
    B.within (tCap m ε k R) := by
  have hε' := hε.ne'
  obtain ⟨hl, hr, -, -, -, ⟨z, -, hU⟩, hfr, -⟩ := hB
  have hlr : B.l ≤ B.r := (hl.trans hr).le
  have hreal : ∀ x ∈ Icc B.l B.r, |x - m| < ε * R := fun x hx => by
    have hmem : pt (x : ℂ) ∈ closure (onSphere B.inside) :=
      frontier_subset_closure (by rw [hfr]; exact Or.inr ⟨x, hx, rfl⟩)
    have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) (h _ hmem)
    rw [shG_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, mul_one, abs_div,
      abs_of_pos hε, div_lt_iff₀ hε] at h1
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · show m - ε * R < B.l
    have := (abs_lt.1 (hreal B.l ⟨le_rfl, hlr⟩)).1
    linarith
  · show B.r < m + ε * R
    have := (abs_lt.1 (hreal B.r ⟨hlr, le_rfl⟩)).2
    linarith
  · rw [tCap_inside hε', onSphere_hCap]
    intro p hp
    have hpK : p ∈ closure (onSphere B.inside) := subset_closure hp
    have hph : p ∈ half := by
      rw [hU] at hp; exact (connectedComponentIn_subset _ _ hp).1
    obtain ⟨w, hwH, rfl⟩ := hph
    have hw : 0 < w.im := N17_2Chart.mem_half.1 ⟨w, hwH, rfl⟩
    refine ⟨pt (shG m ε k w), ⟨shG m ε k w, N26_2.mem_halfDisk.2 ⟨by rw [shG_im]; exact hw,
      by rw [Metric.mem_ball, dist_zero_right]; exact h w hpK⟩, rfl⟩, ?_⟩
    rw [shS_pt, shF_shG hε']
  · rw [tCap_trace hε', Set.disjoint_left]
    rintro p hpK ⟨q, hq, rfl⟩
    obtain ⟨s, -, rfl⟩ := mem_arc_trace hq
    rw [shS_pt] at hpK
    have := h _ hpK
    rw [shG_shF hε', norm_arcF hR.le] at this
    exact lt_irrefl _ this

/-- The admissible rational parameters: the sheared nest of radii `R, R+1, R+2` with
`ε = s / R` has its outer flat in `I`. -/
def GoodM (I : Set ℝ) (m s : ℚ) (R : ℕ) : Prop :=
  0 < (s : ℝ) ∧ 0 < R ∧ |(m : ℝ)| < s ∧
    Icc ((m : ℝ) - s * (R + 2) / R) ((m : ℝ) + s * (R + 2) / R) ⊆ I

theorem sq_room {M0 R y : ℝ} (hM0 : 0 ≤ M0) (h : 2 * M0 ≤ R) (hy2 : y ^ 2 ≤ M0 ^ 2) :
    3 * R ^ 2 / 4 ≤ R ^ 2 - y ^ 2 := by
  nlinarith

theorem near_ineq {a s δ R M0 y E : ℝ} (hδ : 0 < δ) (hs0 : 0 < s) (hs : δ ≤ 4 * s)
    (ha : a ^ 2 < (s - δ / 4) ^ 2) (hRR : 4 * s * M0 ^ 2 ≤ R ^ 2 * δ) (hy2 : y ^ 2 ≤ M0 ^ 2)
    (hE : 1 ≤ E ^ 2) (hRM : M0 ^ 2 ≤ R ^ 2) (hR : 0 < R ^ 2) :
    a ^ 2 * R ^ 2 < (R ^ 2 - y ^ 2) * (s ^ 2 * E ^ 2) := by
  have h1 : a ^ 2 * R ^ 2 < (s - δ / 4) ^ 2 * R ^ 2 := mul_lt_mul_of_pos_right ha hR
  have h2 : (s - δ / 4) ^ 2 ≤ s ^ 2 - s * δ / 4 := by
    nlinarith [mul_nonneg hδ.le (by linarith : (0 : ℝ) ≤ 4 * s - δ)]
  have h2' : (s - δ / 4) ^ 2 * R ^ 2 ≤ (s ^ 2 - s * δ / 4) * R ^ 2 :=
    mul_le_mul_of_nonneg_right h2 hR.le
  have h3 : (s ^ 2 - s * δ / 4) * R ^ 2 ≤ (R ^ 2 - M0 ^ 2) * s ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hRR hs0.le]
  have h4 : (R ^ 2 - M0 ^ 2) * s ^ 2 ≤ (R ^ 2 - y ^ 2) * s ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
  have h5 : (R ^ 2 - y ^ 2) * s ^ 2 ≤ (R ^ 2 - y ^ 2) * (s ^ 2 * E ^ 2) := by
    have hRy : 0 ≤ R ^ 2 - y ^ 2 := by linarith
    have : s ^ 2 ≤ s ^ 2 * E ^ 2 := le_mul_of_one_le_right (sq_nonneg s) hE
    exact mul_le_mul_of_nonneg_left this hRy
  linarith

theorem far_ineq {a Mp s E R y : ℝ} (h1 : a ^ 2 ≤ Mp ^ 2) (hsE : 2 * Mp < s * E) (hMp : 0 ≤ Mp)
    (hRy : 3 * R ^ 2 / 4 ≤ R ^ 2 - y ^ 2) (hR : 0 < R ^ 2) :
    a ^ 2 * R ^ 2 < (R ^ 2 - y ^ 2) * (s ^ 2 * E ^ 2) := by
  have h2 : (2 * Mp) ^ 2 < (s * E) ^ 2 := pow_lt_pow_left₀ hsE (by linarith) two_ne_zero
  have h3 : a ^ 2 * R ^ 2 ≤ Mp ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_right h1 hR.le
  have h4 : Mp ^ 2 * R ^ 2 < (s ^ 2 * E ^ 2) * (R ^ 2 / 4) := by nlinarith
  have h5 : (s ^ 2 * E ^ 2) * (R ^ 2 / 4) ≤ (R ^ 2 - y ^ 2) * (s ^ 2 * E ^ 2) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- **Rational shear parameters** for a compact set of the closed upper half that meets the real
line inside `[l, r] ⊆ I`. -/
theorem exists_params {Kc : Set ℂ} (hK : IsCompact Kc) {l r : ℝ} (hl : l < 0) (hr : 0 < r)
    (hKc : ∀ w ∈ Kc, 0 < w.im ∨ (w.im = 0 ∧ w.re ∈ Icc l r)) {I : Set ℝ} (hI : IsOpen I)
    (hc : I.OrdConnected) (hlI : l ∈ I) (hrI : r ∈ I) :
    ∃ (m s : ℚ) (R k : ℕ), GoodM I m s R ∧
      ∀ w ∈ Kc, ‖shG (m : ℝ) ((s : ℝ) / R) k w‖ < R := by
  obtain ⟨δ1, hδ1, hb1⟩ := Metric.isOpen_iff.1 hI l hlI
  obtain ⟨δ2, hδ2, hb2⟩ := Metric.isOpen_iff.1 hI r hrI
  set δ := min δ1 δ2 / 4 with hδdef
  have hδ : 0 < δ := by positivity
  have hd1 : 4 * δ ≤ δ1 := by rw [hδdef]; linarith [min_le_left δ1 δ2]
  have hd2 : 4 * δ ≤ δ2 := by rw [hδdef]; linarith [min_le_right δ1 δ2]
  have hlo : l - 3 * δ ∈ I := hb1 (by
    rw [Metric.mem_ball, Real.dist_eq, show l - 3 * δ - l = -(3 * δ) by ring, abs_neg,
      abs_of_pos (by linarith)]; linarith)
  have hhi : r + 3 * δ ∈ I := hb2 (by
    rw [Metric.mem_ball, Real.dist_eq, show r + 3 * δ - r = 3 * δ by ring,
      abs_of_pos (by linarith)]; linarith)
  have hII : Icc (l - 3 * δ) (r + 3 * δ) ⊆ I := hc.out hlo hhi
  obtain ⟨m, hm1, hm2⟩ := exists_rat_btwn (show (l + r) / 2 - δ / 8 < (l + r) / 2 + δ / 8 by
    linarith)
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show (r - l) / 2 + δ / 2 < (r - l) / 2 + 3 * δ / 4 by
    linarith)
  have hs0 : (0 : ℝ) < s := by linarith
  have hms : |(m : ℝ)| < s := abs_lt.2 ⟨by linarith, by linarith⟩
  have hnear : ∀ x ∈ Icc l r, |x - m| < (s : ℝ) - 3 * δ / 8 := fun x hx =>
    abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- the far points are high
  obtain ⟨y0, hy0, hfar⟩ : ∃ y0 > 0, ∀ w ∈ Kc, (s : ℝ) - δ / 4 ≤ |w.re - m| → y0 ≤ w.im := by
    set Far := Kc ∩ {w : ℂ | (s : ℝ) - δ / 4 ≤ |w.re - m|} with hFar
    have hFc : IsCompact Far := hK.inter_right
      (isClosed_le continuous_const ((Complex.continuous_re.sub continuous_const).abs))
    rcases Far.eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun w hw hf => ?_⟩
      have : w ∈ Far := ⟨hw, hf⟩
      rw [he] at this
      exact absurd this (notMem_empty w)
    · obtain ⟨w0, hw0, hmin⟩ := hFc.exists_isMinOn hne Complex.continuous_im.continuousOn
      refine ⟨w0.im, ?_, fun w hw hf => hmin ⟨hw, hf⟩⟩
      rcases hKc w0 hw0.1 with h | ⟨-, hx⟩
      · exact h
      · have h1 := hnear _ hx
        have h2 : (s : ℝ) - δ / 4 ≤ |w0.re - m| := hw0.2
        linarith
  -- bounds
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  set M0 := max M 0 with hM0def
  have hM0 : 0 ≤ M0 := le_max_right _ _
  have hMw : ∀ w ∈ Kc, ‖w‖ ≤ M0 := fun w hw => (hM w hw).trans (le_max_left _ _)
  set Mp := M0 + |(m : ℝ)| with hMp
  have hMp0 : 0 ≤ Mp := by positivity
  set R : ℕ := ⌈2 * M0 + 4 * s * M0 ^ 2 / δ + 8 * s / δ⌉₊ + 1 with hRdef
  have hRc : 2 * M0 + 4 * s * M0 ^ 2 / δ + 8 * s / δ + 1 ≤ (R : ℝ) := by
    rw [hRdef]; push_cast
    linarith [Nat.le_ceil (2 * M0 + 4 * s * M0 ^ 2 / δ + 8 * s / δ)]
  have ht1 : 0 ≤ 4 * s * M0 ^ 2 / δ := by positivity
  have ht2 : 0 ≤ 8 * s / δ := by positivity
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hR0 : (0 : ℝ) < R := by linarith
  have hR2M : 2 * M0 ≤ R := by linarith
  have hRM : 4 * s * M0 ^ 2 / δ ≤ R := by linarith
  have hR8 : 8 * s / δ ≤ R := by linarith
  set k : ℕ := ⌈2 * Mp / (s * y0)⌉₊ with hkdef
  have hk : 2 * Mp / (s * y0) ≤ k := Nat.le_ceil _
  have hky : 2 * Mp ≤ s * (k * y0) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < s * y0)).1 hk
    nlinarith
  refine ⟨m, s, R, k, ⟨hs0, by rw [hRdef]; exact Nat.succ_pos _, hms, ?_⟩, fun w hw => ?_⟩
  · have hsR : (s : ℝ) * (R + 2) / R ≤ s + δ / 4 := by
      rw [div_le_iff₀ hR0]
      have : 8 * s ≤ R * δ := by rwa [div_le_iff₀ hδ] at hR8
      nlinarith
    intro x hx
    apply hII
    constructor
    · linarith [hx.1]
    · linarith [hx.2]
  · set x := w.re
    set y := w.im
    have hy0' : 0 ≤ y := by
      rcases hKc w hw with h | ⟨h, -⟩
      · exact h.le
      · exact h.ge
    have hyM : y ≤ M0 := (le_abs_self y).trans ((Complex.abs_im_le_norm w).trans (hMw w hw))
    have hy2 : y ^ 2 ≤ M0 ^ 2 := pow_le_pow_left₀ hy0' hyM 2
    have hxm : |x - m| ≤ Mp := by
      calc |x - m| ≤ |x| + |(m : ℝ)| := abs_sub _ _
        _ ≤ M0 + |(m : ℝ)| := by linarith [(Complex.abs_re_le_norm w).trans (hMw w hw)]
    set E := Real.exp (k * y) with hEdef
    have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
    have hE0 : 0 < E := Real.exp_pos _
    have hRy : 3 * (R : ℝ) ^ 2 / 4 ≤ R ^ 2 - y ^ 2 := sq_room hM0 hR2M hy2
    have hR2 : (0 : ℝ) < R ^ 2 := by positivity
    have hRM2 : M0 ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ hM0 (by linarith) 2
    -- the key inequality
    have key : (x - m) ^ 2 * R ^ 2 < (R ^ 2 - y ^ 2) * (s ^ 2 * E ^ 2) := by
      by_cases hn : |x - m| < (s : ℝ) - δ / 4
      · have h1 : (x - m) ^ 2 < (s - δ / 4) ^ 2 := by
          rw [← sq_abs (x - m)]; exact pow_lt_pow_left₀ hn (abs_nonneg _) two_ne_zero
        have hRR : 4 * s * M0 ^ 2 ≤ (R : ℝ) ^ 2 * δ := by
          have h' : 4 * s * M0 ^ 2 ≤ R * δ := by rwa [div_le_iff₀ hδ] at hRM
          exact h'.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hR1 two_ne_zero) hδ.le)
        exact near_ineq hδ hs0 (by linarith) h1 hRR hy2 (one_le_pow₀ hE1) hRM2 hR2
      · push Not at hn
        have hyy : y0 ≤ y := hfar w hw hn
        have hEk : (k : ℝ) * y0 < E := by
          have h1 := Real.add_one_le_exp (k * y)
          have h2 : (k : ℝ) * y0 ≤ k * y := mul_le_mul_of_nonneg_left hyy (Nat.cast_nonneg k)
          linarith
        have hsE : 2 * Mp < s * E := lt_of_le_of_lt hky (mul_lt_mul_of_pos_left hEk hs0)
        have h1 : (x - m) ^ 2 ≤ Mp ^ 2 := by
          rw [← sq_abs (x - m)]; exact pow_le_pow_left₀ (abs_nonneg _) hxm 2
        exact far_ineq h1 hsE hMp0 hRy hR2
    have hsq : ‖shG (m : ℝ) ((s : ℝ) / R) k w‖ ^ 2 < (R : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, shG_re, shG_im]
      have hden : (0 : ℝ) < (s : ℝ) / R * E := by positivity
      have e : (x - m) / ((s : ℝ) / R * Real.exp (k * y)) * ((x - m) / ((s : ℝ) / R *
          Real.exp (k * y))) = (x - m) ^ 2 * R ^ 2 / (s ^ 2 * E ^ 2) := by
        rw [← hEdef]; field_simp
      rw [e]
      have hpos : (0 : ℝ) < s ^ 2 * E ^ 2 := by positivity
      have : (x - m) ^ 2 * R ^ 2 / (s ^ 2 * E ^ 2) < R ^ 2 - y ^ 2 := by
        rw [div_lt_iff₀ hpos]; linarith
      have hyy : y * y = y ^ 2 := by ring
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hR0.le hsq

/-! ### The exhaustion -/

/-- The sheared nest of rational parameters `(m, s, R, k)`, with `ε = s / R`. -/
def pNest (p : ℚ × ℚ × ℕ × ℕ) : Nest :=
  tNest p.1 ((p.2.1 : ℝ) / p.2.2.1) p.2.2.2 p.2.2.1

theorem pNest_valid {I : Set ℝ} {p : ℚ × ℚ × ℕ × ℕ} (hp : GoodM I p.1 p.2.1 p.2.2.1) :
    (pNest p).valid ∧ (pNest p).outer.flat ⊆ I := by
  obtain ⟨hs, hR, hm, hfl⟩ := hp
  have hR' : (0 : ℝ) < p.2.2.1 := Nat.cast_pos.2 hR
  have hε : (0 : ℝ) < (p.2.1 : ℝ) / p.2.2.1 := div_pos hs hR'
  have heR : (p.2.1 : ℝ) / p.2.2.1 * p.2.2.1 = p.2.1 := div_mul_cancel₀ _ hR'.ne'
  refine ⟨tNest_valid hε hR' (by rw [heR]; exact hm), ?_⟩
  show Icc ((p.1 : ℝ) - (p.2.1 : ℝ) / p.2.2.1 * (p.2.2.1 + 2))
    ((p.1 : ℝ) + (p.2.1 : ℝ) / p.2.2.1 * (p.2.2.1 + 2)) ⊆ I
  have e : (p.2.1 : ℝ) / p.2.2.1 * (p.2.2.1 + 2) = p.2.1 * (p.2.2.1 + 2) / p.2.2.1 := by ring
  rw [e]
  exact hfl

/-- **Every valid cap with flat in `I` is within the inner cap of an admissible sheared nest.** -/
theorem exists_good_within {I : Set ℝ} (hI : IsOpen I) (hc : I.OrdConnected) {B : Cap}
    (hB : B.valid) (hBI : B.flat ⊆ I) :
    ∃ p : ℚ × ℚ × ℕ × ℕ, GoodM I p.1 p.2.1 p.2.2.1 ∧ B.within (pNest p).inner := by
  set K := closure (onSphere B.inside) with hKdef
  have hpole : pole ∉ K := hB.2.2.2.2.2.2.2
  have hsub : K ⊆ range pt := fun q hq => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (show q ≠ pole from fun h => hpole (h ▸ hq))
    exact ⟨z, hz⟩
  have hKe : pt '' (pt ⁻¹' K) = K := image_preimage_eq_of_subset hsub
  have hKc : IsCompact (pt ⁻¹' K) := by
    have hcl : IsClosed (pt '' (pt ⁻¹' K)) := by rw [hKe]; exact isClosed_closure
    exact (OnePoint.isClosed_image_coe.1 hcl).2
  have hlr : B.l ≤ B.r := (hB.1.trans hB.2.1).le
  obtain ⟨m, s, R, k, hg, hn⟩ := exists_params hKc hB.1 hB.2.1 (fun w hw => closure_pt hB hw) hI
    hc (hBI ⟨le_rfl, hlr⟩) (hBI ⟨hlr, le_rfl⟩)
  have hR : (0 : ℝ) < R := Nat.cast_pos.2 hg.2.1
  exact ⟨(m, s, R, k), hg, within_tCap hB (div_pos hg.1 hR) hR fun w hw => hn w hw⟩

open scoped Classical in
/-- The `j`-th admissible parameter (the fixed `p0` where the enumeration is not admissible). -/
def pickM (I : Set ℝ) (p0 : ℚ × ℚ × ℕ × ℕ) (j : ℕ) : ℚ × ℚ × ℕ × ℕ :=
  if GoodM I (Denumerable.ofNat (ℚ × ℚ × ℕ × ℕ) j).1 (Denumerable.ofNat (ℚ × ℚ × ℕ × ℕ) j).2.1
    (Denumerable.ofNat (ℚ × ℚ × ℕ × ℕ) j).2.2.1 then Denumerable.ofNat (ℚ × ℚ × ℕ × ℕ) j else p0

theorem pick_good {I : Set ℝ} {p0 : ℚ × ℚ × ℕ × ℕ} (hp0 : GoodM I p0.1 p0.2.1 p0.2.2.1) (j : ℕ) :
    GoodM I (pickM I p0 j).1 (pickM I p0 j).2.1 (pickM I p0 j).2.2.1 := by
  unfold pickM
  split_ifs with h
  exacts [h, hp0]

theorem exists_pick {I : Set ℝ} {p0 p : ℚ × ℚ × ℕ × ℕ} (hp : GoodM I p.1 p.2.1 p.2.2.1) :
    ∃ j, pickM I p0 j = p := by
  obtain ⟨j, hj⟩ : ∃ j, Denumerable.ofNat (ℚ × ℚ × ℕ × ℕ) j = p := ⟨_, Denumerable.ofNat_encode p⟩
  refine ⟨j, ?_⟩
  unfold pickM
  rw [hj, if_pos hp]

/-- **The exhaustion.** Every open real interval containing `0` is exhausted by sheared nests. -/
theorem exists_exhaust {I : Set ℝ} (hI : IsOpen I) (hc : I.OrdConnected) (h0 : (0 : ℝ) ∈ I) :
    Nonempty (N37_3Ed.Exhaust I) := by
  obtain ⟨p0, hp0⟩ : ∃ p : ℚ × ℚ × ℕ × ℕ, GoodM I p.1 p.2.1 p.2.2.1 := by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hI 0 h0
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 4 by positivity)
    refine ⟨(0, s, 1, 0), hs1, Nat.one_pos, by rw [Rat.cast_zero, abs_zero]; exact hs1, ?_⟩
    rintro x ⟨h1, h2⟩
    apply hb
    push_cast at h1 h2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  exact ⟨⟨fun j => pNest (pickM I p0 j), fun j => (pNest_valid (pick_good hp0 j)).1,
    fun j => (pNest_valid (pick_good hp0 j)).2, fun B hB hBI => by
      obtain ⟨p, hp, hw⟩ := exists_good_within hI hc hB hBI
      obtain ⟨j, hj⟩ := exists_pick (p0 := p0) hp
      exact ⟨j, by rw [hj]; exact hw⟩⟩⟩

open MeasureTheory in
/-- **The graph for general `v` without the kernel clause**: a measurable graph with the trace
clause almost surely and the edge clause on every nest with outer flat in `I`. -/
theorem exists_graph_general {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) :
    ∃ G' : HField → Stage, Measurable G' ∧ (∀ᵐ h ∂gffLaw hWin v, d.trace (G' h)) ∧
      ∀ N : Nest, N.valid → N.outer.flat ⊆ d.I → ∃ f, atOpening N d.k d.word f ∧
        ∀ᵐ h ∂gffLaw hWin v, d.edge (G' h) N.inner = f (restrictField N.middle.inside h) := by
  obtain ⟨E⟩ := exists_exhaust hd.2.1 hd.2.2.1 hd.2.2.2.1
  exact N37_3Ed.exists_graph_glue hd E

end IGBlueprint.Lib.N37_3Mu
