import IGBlueprint.Lib.N1_2Clock
import IGBlueprint.Lib.CurveBorel

/-!
# Node 6.2: reduction to a germ statement about the stage

The conclusion of node 6.2 is read on the constant-clock representative `c.rep` of the chordal
curve. This file moves the property "the curve meets a set `A` at arbitrarily small positive
times" from the parametrization `Stage.fromTime` of a stage to that representative.

* `tvSet_bdd`, `tv_ge`: the truncated variation of a raw curve above a positive mesh is a
  bounded supremum, at least the truncated distance from the start.
* `const_of_clock_one`: a raw curve with clock zero at time one is constant.
* `clock_eq_zero_of_const`: a raw curve constant on `[0,t₀]` has clock zero at `t₀`.
* `hitsEarly_of_match`: if `matchCost q p = 0`, `q` has constant clock speed, `p` never returns
  to its start and `p` meets `A` at arbitrarily small positive times, then so does `q`.
* `path_hitsEarly`: the same for the path of a stage and its constant-clock representative.
* `n6_2_of_parts`: node 6.2 from measurability statements and almost sure stage properties.
  (`Measure.map` of a map that is not almost everywhere measurable is a Dirac mass, so the
  almost everywhere measurability of `Stage.path` is a genuine hypothesis.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_2

open IGBlueprint

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-! ### Truncated variation and clock -/

/-- The set whose supremum is the truncated variation. -/
def tvSet (p : RawCurve) (t : unitInterval) (δ : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (u : ℕ → unitInterval), Monotone u ∧ u 0 = 0 ∧ u n = t ∧
    r = ∑ i ∈ Finset.range n, max (sdist (p (u i)) (p (u (i+1))) - δ) 0}

theorem tv_eq (p : RawCurve) (t : unitInterval) (δ : ℝ) :
    Curve.truncatedVariation p t δ = sSup (tvSet p t δ) := rfl

/-- One step above the mesh costs at most a constant times its length in time. -/
theorem tv_term_le (p : RawCurve) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : unitInterval, a ≤ b →
      max (sdist (p a) (p b) - δ) 0 ≤ C * ((b : ℝ) - a) := by
  have huc := CompactSpace.uniformContinuous_of_continuous p.continuous
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨η, hη, hη'⟩ := huc (δ / 2) (by positivity)
  refine ⟨Real.pi / η, by positivity, fun a b hab => ?_⟩
  have hab' : (a : ℝ) ≤ b := hab
  by_cases hc : (b : ℝ) - a < η
  · have hd : dist a b < η := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      exact hc
    have h1 := hη' hd
    have h2 := CurveBorel.sdist_le_dist (p a) (p b)
    have hd0 : 0 ≤ dist (p a) (p b) := dist_nonneg
    have h3 : Real.pi / 2 * dist (p a) (p b) ≤ 2 * dist (p a) (p b) := by
      nlinarith [Real.pi_le_four]
    rw [max_eq_right (by linarith)]
    exact mul_nonneg (by positivity) (by linarith)
  · push_neg at hc
    have h1 := CurveBorel.sdist_le_pi (p a) (p b)
    have h2 : 1 ≤ ((b : ℝ) - a) / η := (one_le_div hη).2 hc
    have h3 : Real.pi ≤ Real.pi / η * ((b : ℝ) - a) := by
      have he : Real.pi / η * ((b : ℝ) - a) = Real.pi * (((b : ℝ) - a) / η) := by ring
      rw [he]
      exact le_mul_of_one_le_right Real.pi_pos.le h2
    exact max_le (by linarith) (by linarith [Real.pi_pos])

theorem tvSet_bdd (p : RawCurve) (t : unitInterval) {δ : ℝ} (hδ : 0 < δ) :
    BddAbove (tvSet p t δ) := by
  obtain ⟨C, hC, hC'⟩ := tv_term_le p hδ
  refine ⟨C, ?_⟩
  rintro r ⟨n, u, hu, hu0, hun, rfl⟩
  have ht : (t : ℝ) ≤ 1 := t.2.2
  have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  calc ∑ i ∈ Finset.range n, max (sdist (p (u i)) (p (u (i+1))) - δ) 0
      ≤ ∑ i ∈ Finset.range n, C * ((u (i+1) : ℝ) - u i) :=
        Finset.sum_le_sum fun i _ => hC' _ _ (hu (Nat.le_succ i))
    _ = C * ((u n : ℝ) - u 0) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => (u i : ℝ))]
    _ ≤ C := by
        rw [hu0, hun, h0, sub_zero]
        nlinarith

theorem tvSet_nonneg (p : RawCurve) (t : unitInterval) (δ : ℝ) :
    ∀ r ∈ tvSet p t δ, 0 ≤ r := by
  rintro r ⟨n, u, -, -, -, rfl⟩
  exact Finset.sum_nonneg fun i _ => le_max_right _ _

theorem tv_nonneg (p : RawCurve) (t : unitInterval) (δ : ℝ) :
    0 ≤ Curve.truncatedVariation p t δ :=
  Real.sSup_nonneg (tvSet_nonneg p t δ)

/-- The truncated variation is at least the truncated distance from the start. -/
theorem tv_ge (p : RawCurve) (t : unitInterval) {δ : ℝ} (hδ : 0 < δ) :
    max (sdist (p 0) (p t) - δ) 0 ≤ Curve.truncatedVariation p t δ := by
  rw [tv_eq]
  refine le_csSup (tvSet_bdd p t hδ) ⟨1, fun i => if i = 0 then 0 else t, ?_, rfl, rfl, ?_⟩
  · intro i j hij
    by_cases hi : i = 0
    · subst hi
      show (0 : unitInterval) ≤ if j = 0 then 0 else t
      split_ifs
      · exact le_rfl
      · exact t.2.1
    · have hj : j ≠ 0 := by omega
      simp only [hi, hj, ↓reduceIte, le_refl]
  · rw [Finset.sum_range_one]
    rfl

theorem clock_eq_tsum (p : RawCurve) (t : unitInterval) :
    Curve.clock p t = ∑' n : ℕ, (1/2 : ℝ) ^ (n+1) *
      Curve.truncatedVariation p t ((1/2 : ℝ) ^ (n+1)) /
        (1 + Curve.truncatedVariation p t ((1/2 : ℝ) ^ (n+1))) := rfl

theorem clockTerm_nonneg (p : RawCurve) (t : unitInterval) (n : ℕ) :
    0 ≤ (1/2 : ℝ) ^ (n+1) * Curve.truncatedVariation p t ((1/2 : ℝ) ^ (n+1)) /
      (1 + Curve.truncatedVariation p t ((1/2 : ℝ) ^ (n+1))) := by
  have hv := tv_nonneg p t ((1/2 : ℝ) ^ (n+1))
  positivity

theorem clockTerm_le (p : RawCurve) (t : unitInterval) (n : ℕ) :
    (1/2 : ℝ) ^ (n+1) * Curve.truncatedVariation p t ((1/2 : ℝ) ^ (n+1)) /
      (1 + Curve.truncatedVariation p t ((1/2 : ℝ) ^ (n+1))) ≤ (1/2 : ℝ) ^ n := by
  set v := Curve.truncatedVariation p t ((1/2 : ℝ) ^ (n+1))
  have hv : 0 ≤ v := tv_nonneg p t _
  have hδ : (0 : ℝ) ≤ (1/2 : ℝ) ^ (n+1) := by positivity
  have hle : (1/2 : ℝ) ^ (n+1) ≤ (1/2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hle hv, pow_nonneg (show (0 : ℝ) ≤ 1/2 by norm_num) n]

theorem clock_summable (p : RawCurve) (t : unitInterval) :
    Summable fun n : ℕ => (1/2 : ℝ) ^ (n+1) *
      Curve.truncatedVariation p t ((1/2 : ℝ) ^ (n+1)) /
        (1 + Curve.truncatedVariation p t ((1/2 : ℝ) ^ (n+1))) :=
  Summable.of_nonneg_of_le (clockTerm_nonneg p t) (clockTerm_le p t) summable_geometric_two

/-- A raw curve with clock zero at time one is constant. -/
theorem const_of_clock_one {q : RawCurve} (h : Curve.clock q 1 = 0) (t : unitInterval) :
    q t = q 0 := by
  rw [clock_eq_tsum] at h
  have hs := (clock_summable q 1).hasSum
  rw [h] at hs
  have hz := (hasSum_zero_iff_of_nonneg (clockTerm_nonneg q 1)).1 hs
  -- every truncated variation at time one vanishes
  have hv : ∀ n : ℕ, Curve.truncatedVariation q 1 ((1/2 : ℝ) ^ (n+1)) = 0 := by
    intro n
    have hn := congrFun hz n
    simp only [Pi.zero_apply] at hn
    have hδ : (0 : ℝ) < (1/2 : ℝ) ^ (n+1) := by positivity
    have hv0 := tv_nonneg q 1 ((1/2 : ℝ) ^ (n+1))
    rcases div_eq_zero_iff.1 hn with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hδ.ne'
      · exact h2
    · linarith
  -- the monotone sequence `0, t, 1` gives a lower bound
  have hd : ∀ n : ℕ, sdist (q 0) (q t) ≤ (1/2 : ℝ) ^ (n+1) := by
    intro n
    have hδ : (0 : ℝ) < (1/2 : ℝ) ^ (n+1) := by positivity
    have hb := tvSet_bdd q 1 hδ
    have hmem : max (sdist (q 0) (q t) - (1/2 : ℝ) ^ (n+1)) 0 +
        max (sdist (q t) (q 1) - (1/2 : ℝ) ^ (n+1)) 0 ∈ tvSet q 1 ((1/2 : ℝ) ^ (n+1)) := by
      refine ⟨2, fun i => if i = 0 then 0 else if i = 1 then t else 1, ?_, rfl, rfl, ?_⟩
      · refine monotone_nat_of_le_succ fun i => ?_
        rcases i with _ | _ | i
        · show (0 : unitInterval) ≤ t
          exact t.2.1
        · show t ≤ (1 : unitInterval)
          exact t.2.2
        · show (if i + 1 + 1 = 0 then (0 : unitInterval) else if i + 1 + 1 = 1 then t else 1) ≤
            if i + 1 + 1 + 1 = 0 then 0 else if i + 1 + 1 + 1 = 1 then t else 1
          have h1 : ¬ (i + 1 + 1 = 0) := by omega
          have h2 : ¬ (i + 1 + 1 = 1) := by omega
          have h3 : ¬ (i + 1 + 1 + 1 = 0) := by omega
          have h4 : ¬ (i + 1 + 1 + 1 = 1) := by omega
          simp only [h1, h2, h3, h4, if_false, le_refl]
      · rw [Finset.sum_range_succ, Finset.sum_range_one]
        rfl
    have hle := le_csSup hb hmem
    rw [← tv_eq, hv n] at hle
    have h1 := le_max_left (sdist (q 0) (q t) - (1/2 : ℝ) ^ (n+1)) 0
    have h2 := le_max_right (sdist (q t) (q 1) - (1/2 : ℝ) ^ (n+1)) 0
    linarith
  have hz : sdist (q 0) (q t) = 0 := by
    refine le_antisymm ?_ (N1_2.sdist_nonneg _ _)
    by_contra hpos
    push_neg at hpos
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (show (1/2 : ℝ) < 1 by norm_num)
    have h1 := hd n
    have h2 : (1/2 : ℝ) ^ (n+1) ≤ (1/2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    linarith
  exact (N1_2.eq_of_sdist_eq_zero hz).symm

/-- A raw curve constant on `[0,t₀]` has clock zero at `t₀`. -/
theorem clock_eq_zero_of_const {q : RawCurve} {t₀ : unitInterval}
    (h : ∀ u : unitInterval, u ≤ t₀ → q u = q 0) : Curve.clock q t₀ = 0 := by
  have hv : ∀ δ : ℝ, 0 ≤ δ → Curve.truncatedVariation q t₀ δ = 0 := by
    intro δ hδ
    refine le_antisymm ?_ (tv_nonneg q t₀ δ)
    rw [tv_eq]
    refine Real.sSup_le ?_ le_rfl
    rintro r ⟨n, u, hu, -, hun, rfl⟩
    refine Finset.sum_nonpos fun i hi => ?_
    have hi' : i + 1 ≤ n := Finset.mem_range.1 hi
    have h1 : q (u i) = q 0 := h _ (by rw [← hun]; exact hu (by omega))
    have h2 : q (u (i+1)) = q 0 := h _ (by rw [← hun]; exact hu hi')
    rw [h1, h2, N1_2.sdist_self]
    exact max_le (by linarith) le_rfl
  rw [clock_eq_tsum]
  have : ∀ n : ℕ, (1/2 : ℝ) ^ (n+1) * Curve.truncatedVariation q t₀ ((1/2 : ℝ) ^ (n+1)) /
      (1 + Curve.truncatedVariation q t₀ ((1/2 : ℝ) ^ (n+1))) = 0 := fun n => by
    rw [hv _ (by positivity)]
    simp
  simp only [this, tsum_zero]

/-! ### Matching cost zero and early visits -/

theorem match_seq {p q : RawCurve} (h : matchCost q p = 0) :
    ∃ e : ℕ → unitInterval ≃o unitInterval,
      ∀ k u, sdist (q u) (p (e k u)) < 1 / ((k : ℝ) + 1) := by
  choose e he using fun k : ℕ => N1_2.exists_match h (δ := 1 / ((k : ℝ) + 1)) (by positivity)
  exact ⟨e, he⟩

theorem tendsto_sdist_seq {a b : ℕ → Sph} (h : ∀ k, sdist (a k) (b k) < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k => sdist (a k) (b k)) atTop (𝓝 0) :=
  squeeze_zero (fun k => N1_2.sdist_nonneg _ _) (fun k => (h k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_of_sdist {a b : ℕ → Sph} {y : Sph}
    (hab : Tendsto (fun k => sdist (a k) (b k)) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 y)) : Tendsto a atTop (𝓝 y) := by
  have h1 : Tendsto (fun k => dist (a k) (b k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => dist_nonneg) (fun k => CurveBorel.dist_le_sdist _ _) hab
  rw [tendsto_iff_dist_tendsto_zero] at hb ⊢
  refine squeeze_zero (fun k => dist_nonneg) (fun k => dist_triangle (a k) (b k) y) ?_
  simpa using h1.add hb

/-- Every point of `p` is a point of `q` when `matchCost q p = 0`. -/
theorem limit_point {p q : RawCurve} (e : ℕ → unitInterval ≃o unitInterval)
    (he : ∀ k u, sdist (q u) (p (e k u)) < 1 / ((k : ℝ) + 1)) (s : unitInterval) :
    ∃ u : unitInterval, q u = p s := by
  obtain ⟨u, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun k => (e k).symm s) (fun _ => mem_univ _)
  refine ⟨u, ?_⟩
  have h1 : Tendsto (fun k => q ((e (φ k)).symm s)) atTop (𝓝 (q u)) :=
    (q.continuous.tendsto u).comp hlim
  have hd : ∀ k, sdist (q ((e k).symm s)) (p s) < 1 / ((k : ℝ) + 1) := fun k => by
    have := he k ((e k).symm s)
    rwa [OrderIso.apply_symm_apply] at this
  have h2 : Tendsto (fun k => q ((e k).symm s)) atTop (𝓝 (p s)) :=
    tendsto_of_sdist (b := fun _ => p s) (tendsto_sdist_seq hd) tendsto_const_nhds
  exact tendsto_nhds_unique h1 (h2.comp hφ.tendsto_atTop)

/-- **Early visits pass to a constant-clock curve at matching cost zero.** -/
theorem hitsEarly_of_match {p q : RawCurve} {A : Set Sph} (hm : matchCost q p = 0)
    (hq : ∀ t, Curve.clock q t = (t : ℝ) * Curve.clock q 1)
    (hp0 : ∀ s : unitInterval, 0 < (s : ℝ) → p s ≠ p 0)
    (hA : ∀ ε : ℝ, 0 < ε → ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < ε ∧ p s ∈ A) :
    ∀ ε : ℝ, 0 < ε → ∃ t : unitInterval, 0 < (t : ℝ) ∧ (t : ℝ) < ε ∧ q t ∈ A := by
  obtain ⟨e, he⟩ := match_seq hm
  have hq0 : q 0 = p 0 := N1_2.eq_at_of_match hm 0 fun e => N1_2.orderIso_zero e
  -- `q` is not constant on any initial interval
  have hnc : ∀ t₀ : unitInterval, 0 < (t₀ : ℝ) → ¬ ∀ u : unitInterval, u ≤ t₀ → q u = q 0 := by
    intro t₀ ht₀ hc
    have h1 := clock_eq_zero_of_const hc
    rw [hq t₀] at h1
    have h2 : Curve.clock q 1 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h ht₀.ne'
      · exact h
    obtain ⟨s, hs, -, -⟩ := hA 1 one_pos
    obtain ⟨u, hu⟩ := limit_point e he s
    rw [const_of_clock_one h2 u, hq0] at hu
    exact hp0 s hs hu.symm
  -- `q` does not return to its start
  have hnr : ∀ t₀ : unitInterval, 0 < (t₀ : ℝ) → q t₀ ≠ q 0 := by
    intro t₀ ht₀ hqt
    obtain ⟨σ, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
      (x := fun k => e k t₀) (fun _ => mem_univ _)
    have hd : ∀ k, sdist (p (e k t₀)) (q t₀) < 1 / ((k : ℝ) + 1) := fun k => by
      rw [N1_2.sdist_comm]; exact he k t₀
    have h1 : Tendsto (fun k => p (e (φ k) t₀)) atTop (𝓝 (p σ)) :=
      (p.continuous.tendsto σ).comp hlim
    have h2 : Tendsto (fun k => p (e k t₀)) atTop (𝓝 (q t₀)) :=
      tendsto_of_sdist (b := fun _ => q t₀) (tendsto_sdist_seq hd) tendsto_const_nhds
    have hpσ : p σ = q t₀ := tendsto_nhds_unique h1 (h2.comp hφ.tendsto_atTop)
    have hσ : σ = 0 := by
      by_contra hne
      have hpos : 0 < (σ : ℝ) :=
        lt_of_le_of_ne σ.2.1 (fun h => hne (Subtype.ext h.symm))
      exact hp0 σ hpos (by rw [hpσ, hqt, hq0])
    subst hσ
    refine hnc t₀ ht₀ fun u hu => ?_
    have hσu : Tendsto (fun k => e (φ k) u) atTop (𝓝 0) := by
      have hr : Tendsto (fun k => ((e (φ k) t₀ : unitInterval) : ℝ)) atTop (𝓝 0) :=
        (continuous_subtype_val.tendsto _).comp hlim
      have hr' : Tendsto (fun k => ((e (φ k) u : unitInterval) : ℝ)) atTop (𝓝 0) :=
        squeeze_zero (fun k => (e (φ k) u).2.1)
          (fun k => show ((e (φ k) u : unitInterval) : ℝ) ≤ e (φ k) t₀ from (e (φ k)).monotone hu)
          hr
      exact tendsto_subtype_rng.2 hr'
    have h3 : Tendsto (fun k => p (e (φ k) u)) atTop (𝓝 (p 0)) :=
      (p.continuous.tendsto 0).comp hσu
    have hd' : ∀ k, sdist (q u) (p (e (φ k) u)) < 1 / ((k : ℝ) + 1) := fun k => by
      have hk : (k : ℝ) ≤ φ k := by exact_mod_cast hφ.id_le k
      have h4 : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact (he (φ k) u).trans_le h4
    have h5 : Tendsto (fun _ : ℕ => q u) atTop (𝓝 (p 0)) :=
      tendsto_of_sdist (tendsto_sdist_seq hd') h3
    rw [hq0]
    exact tendsto_nhds_unique tendsto_const_nhds h5
  -- a positive distance from the start after time `ε`
  intro ε hε
  have hr : ∃ r : ℝ, 0 < r ∧ ∀ t : unitInterval, ε ≤ (t : ℝ) → r ≤ dist (q t) (q 0) := by
    set S : Set unitInterval := {t | ε ≤ (t : ℝ)}
    have hS : IsCompact S :=
      (isClosed_le continuous_const continuous_subtype_val).isCompact
    rcases S.eq_empty_or_nonempty with hE | hne
    · refine ⟨1, one_pos, fun t ht => ?_⟩
      have : t ∈ S := ht
      rw [hE] at this
      simp at this
    · obtain ⟨t₁, ht₁, hmin⟩ := hS.exists_isMinOn hne
        ((q.continuous.dist (continuous_const : Continuous fun _ : unitInterval => q 0)).continuousOn)
      refine ⟨dist (q t₁) (q 0), dist_pos.2 (hnr t₁ (lt_of_lt_of_le hε ht₁)), fun t ht => ?_⟩
      exact (isMinOn_iff.1 hmin) t ht
  obtain ⟨r, hr0, hr⟩ := hr
  have hcont := p.continuous.continuousAt (x := 0)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨η, hη, hη'⟩ := hcont r hr0
  obtain ⟨s, hs0, hsη, hsA⟩ := hA η hη
  have hps : dist (p s) (p 0) < r := by
    refine hη' ?_
    rw [Subtype.dist_eq, Real.dist_eq]
    show |(s : ℝ) - 0| < η
    rw [sub_zero, abs_of_pos hs0]
    exact hsη
  obtain ⟨u, hu⟩ := limit_point e he s
  refine ⟨u, ?_, ?_, by rw [hu]; exact hsA⟩
  · refine lt_of_le_of_ne u.2.1 fun h => ?_
    have hu0 : u = 0 := Subtype.ext h.symm
    rw [hu0, hq0] at hu
    exact hp0 s hs0 hu.symm
  · by_contra hge
    push_neg at hge
    have := hr u hge
    rw [hu, hq0] at this
    linarith

/-! ### The path of a stage -/

theorem fromTime_zero (a : Stage) : a.fromTime 0 = pt (a.η 0) := by
  simp [Stage.fromTime]

theorem fromTime_of_lt {a : Stage} {u : ℝ} (hu : u < 1) :
    a.fromTime u = pt (a.η (u / (1 - u)).toNNReal) := by
  simp [Stage.fromTime, hu]

theorem fromTime_one (a : Stage) : a.fromTime 1 = a.endPoint := by
  simp [Stage.fromTime]

/-- **Early visits of a stage pass to its constant-clock path.** -/
theorem path_hitsEarly {a : Stage} {A : Set Sph} (hc : ContinuousOn a.fromTime unitInterval)
    (hrep : N1_2.HasRep a.path) (hη0 : a.η 0 = 0) (h0 : ∀ v : ℝ≥0, 0 < v → a.η v ≠ 0)
    (hend : a.endPoint ≠ pt 0)
    (hA : ∀ δ : ℝ, 0 < δ → ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ) < δ ∧ pt (a.η v) ∈ A) :
    ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), a.path.run t ∈ A := by
  set p : RawCurve := Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = a.fromTime u
  have hp : ∀ u : unitInterval, p u = a.fromTime u := fun u => N1_2.ofFun_spec hc u
  have hq : Curve.ofRaw a.path.rep = Curve.ofRaw p := N1_2.ofRaw_rep hrep
  have hm : matchCost a.path.rep p = 0 :=
    CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact hq)
  have hp00 : p 0 = pt 0 := by
    rw [hp]
    show a.fromTime 0 = pt 0
    rw [fromTime_zero, hη0]
  have hp0 : ∀ s : unitInterval, 0 < (s : ℝ) → p s ≠ p 0 := by
    intro s hs
    rw [hp00, hp]
    rcases s.2.2.lt_or_eq with hlt | heq
    · rw [fromTime_of_lt hlt]
      intro hpt
      have hv : 0 < ((s : ℝ) / (1 - s)).toNNReal :=
        Real.toNNReal_pos.2 (div_pos hs (by linarith))
      exact h0 _ hv (OnePoint.coe_injective hpt)
    · rw [heq, fromTime_one]
      exact hend
  have hpA : ∀ ε : ℝ, 0 < ε → ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < ε ∧ p s ∈ A := by
    intro ε hε
    obtain ⟨v, hv0, hvε, hvA⟩ := hA ε hε
    have hv0' : (0 : ℝ) < v := hv0
    set x : ℝ := (v : ℝ) / (1 + v) with hxdef
    have hx0 : 0 < x := div_pos hv0' (by linarith)
    have hx1 : x < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hxv : x ≤ v := div_le_self hv0'.le (by linarith)
    refine ⟨⟨x, hx0.le, hx1.le⟩, hx0, lt_of_le_of_lt hxv hvε, ?_⟩
    rw [hp]
    show a.fromTime x ∈ A
    rw [fromTime_of_lt hx1]
    have hratio : x / (1 - x) = v := by
      have h1 : (1 : ℝ) + v ≠ 0 := by linarith
      have h1x : 1 - x = 1 / (1 + v) := by
        rw [hxdef]
        field_simp
        try ring
      rw [h1x, hxdef]
      field_simp
    rw [hratio, Real.toNNReal_coe]
    exact hvA
  have hqc : ∀ t, Curve.clock a.path.rep t = (t : ℝ) * Curve.clock a.path.rep 1 :=
    (Classical.epsilon_spec hrep).2
  intro ε hε
  obtain ⟨t, ht0, htε, htA⟩ :=
    hitsEarly_of_match hm hqc hp0 hpA (min 1 ε) (lt_min one_pos hε)
  refine ⟨t, ⟨ht0, htε⟩, ?_⟩
  rw [N1_2.run_eq_rep]
  exact htA

/-! ### Assembly of node 6.2 -/

/-- Node 6.2 from the measurability of its event and almost sure properties of the stage. -/
theorem n6_2_of_parts (k : ℝ) (w : Word) (s : Side)
    (hf : AEMeasurable Stage.path (stageLaw k w))
    (hmeas : MeasurableSet {c : Curve | ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay})
    (hstage : ∀ᵐ a ∂stageLaw k w, ContinuousOn a.fromTime unitInterval ∧ N1_2.HasRep a.path ∧
      a.η 0 = 0 ∧ (∀ v : ℝ≥0, 0 < v → a.η v ≠ 0) ∧ a.endPoint ≠ pt 0 ∧
      ∀ δ : ℝ, 0 < δ → ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ) < δ ∧ pt (a.η v) ∈ s.physicalRay) :
    ∀ᵐ c ∂chordal k w, ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo (0 : ℝ) (min 1 ε), c.run t ∈ s.physicalRay := by
  unfold chordal
  rw [ae_map_iff hf hmeas]
  filter_upwards [hstage] with a ha
  exact path_hitsEarly ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2

end IGBlueprint.Lib.N6_2
