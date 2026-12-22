import Mathlib

/-! # Node 4.1, the adapted image: jets of a random holomorphic map

A random map `F ω` is holomorphic near a random point `q ω`, and its values are known at countably
many random points `y k ω` that accumulate at `q ω`. Then the value, the derivative and the second
derivative of `F ω` at `q ω` are measurable (`measurable_jets`). Mathlib only. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N4_1Adapt

/-- The second derivative as a limit of second order difference quotients. -/
theorem tendsto_second {F : ℂ → ℂ} {O : Set ℂ} {q : ℂ} (hO : IsOpen O) (hq : q ∈ O)
    (hF : DifferentiableOn ℂ F O) :
    Tendsto (fun z => 2 * (((F z - F q) / (z - q) - deriv F q) / (z - q))) (𝓝[≠] q)
      (𝓝 (iteratedDeriv 2 F q)) := by
  have hOq : O ∈ 𝓝 q := hO.mem_nhds hq
  set D := dslope F q with hD
  have hDd : DifferentiableOn ℂ D O := (Complex.differentiableOn_dslope hOq).2 hF
  have hDq : D q = deriv F q := dslope_same F q
  have hDat : ∀ z ∈ O, DifferentiableAt ℂ D z := fun z hz => hDd.differentiableAt (hO.mem_nhds hz)
  have hD'at : ∀ z ∈ O, DifferentiableAt ℂ (deriv D) z := fun z hz =>
    (hDd.deriv hO).differentiableAt (hO.mem_nhds hz)
  -- the function through its slope
  have hFe : F = fun z => F q + (z - q) * D z := by
    funext z
    have := sub_smul_dslope F q z
    rw [smul_eq_mul] at this
    rw [hD, this]; ring
  have h1 : ∀ z ∈ O, deriv F z = D z + (z - q) * deriv D z := by
    intro z hz
    have h := (((hasDerivAt_id z).sub_const q).mul (hDat z hz).hasDerivAt).const_add (F q)
    have h2 := h.deriv
    simp only [id, one_mul] at h2
    rw [← h2]
    conv_lhs => rw [hFe]
    rfl
  have h2 : iteratedDeriv 2 F q = 2 * deriv D q := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have he : deriv F =ᶠ[𝓝 q] fun z => D z + (z - q) * deriv D z := by
      filter_upwards [hOq] with z hz using h1 z hz
    rw [he.deriv_eq]
    have h := (hDat q hq).hasDerivAt.add
      (((hasDerivAt_id q).sub_const q).mul (hD'at q hq).hasDerivAt)
    have h3 := h.deriv
    simp only [id, one_mul, sub_self, zero_mul, add_zero] at h3
    rw [two_mul]
    exact h3
  rw [h2]
  have h3 := (hasDerivAt_iff_tendsto_slope.1 (hDat q hq).hasDerivAt).const_mul 2
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ q := hz
  rw [slope_def_field, hDq, hD, dslope_of_ne _ hz', slope_def_field]

section Meas

variable {Ω : Type*} [MeasurableSpace Ω] {G : Set Ω} {V : ℕ → Set Ω} {y g : ℕ → Ω → ℂ} {q : Ω → ℂ}

/-- A measurable choice among countably many random points that accumulate at `q`. -/
theorem exists_index (hG : MeasurableSet G) (hV : ∀ k, MeasurableSet (V k))
    (hy : ∀ k, Measurable (y k)) (hq : Measurable q)
    (hex : ∀ ω ∈ G, ∀ n : ℕ, ∃ k, ω ∈ V k ∧ y k ω ≠ q ω ∧ dist (y k ω) (q ω) < 1 / ((n : ℝ) + 1)) :
    ∃ I : ℕ → Ω → ℕ, (∀ n, Measurable (I n)) ∧ ∀ ω ∈ G, (∀ n, ω ∈ V (I n ω)) ∧
      Tendsto (fun n => y (I n ω) ω) atTop (𝓝[≠] (q ω)) := by
  classical
  have hex' : ∀ (n : ℕ) (ω : Ω), ∃ k, ω ∈ Gᶜ ∪
      (V k ∩ ({ω | y k ω = q ω}ᶜ ∩ {ω | dist (y k ω) (q ω) < 1 / ((n : ℝ) + 1)})) := by
    intro n ω
    by_cases hω : ω ∈ G
    · obtain ⟨k, h1, h2, h3⟩ := hex ω hω n
      exact ⟨k, Or.inr ⟨h1, h2, h3⟩⟩
    · exact ⟨0, Or.inl hω⟩
  have hspec : ∀ ω ∈ G, ∀ n, ω ∈ V (Nat.find (hex' n ω)) ∧ y (Nat.find (hex' n ω)) ω ≠ q ω ∧
      dist (y (Nat.find (hex' n ω)) ω) (q ω) < 1 / ((n : ℝ) + 1) := fun ω hω n => by
    rcases Nat.find_spec (hex' n ω) with h | h
    · exact absurd hω h
    · exact ⟨h.1, h.2.1, h.2.2⟩
  refine ⟨fun n ω => Nat.find (hex' n ω), fun n => ?_, fun ω hω => ⟨fun n => (hspec ω hω n).1, ?_⟩⟩
  · refine measurable_find (hex' n) fun k => ?_
    exact hG.compl.union ((hV k).inter ((measurableSet_eq_fun (hy k) hq).compl.inter
      (measurableSet_lt ((hy k).dist hq) measurable_const)))
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hspec ω hω n).2.1⟩
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg)
      (fun n => (hspec ω hω n).2.2.le) tendsto_one_div_add_atTop_nhds_zero_nat)

theorem measurable_eval_index {I : Ω → ℕ} (hI : Measurable I) (hy : ∀ k, Measurable (y k)) :
    Measurable fun ω => y (I ω) ω := by
  have h : Measurable fun p : ℕ × Ω => y p.1 p.2 := measurable_from_prod_countable_right hy
  exact h.comp (hI.prodMk measurable_id)

theorem measurable_indicator_of_tendsto {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (hG : MeasurableSet G) {u : ℕ → Ω → E}
    {v : Ω → E} (hu : ∀ n, Measurable (u n)) (h : ∀ ω ∈ G, Tendsto (fun n => u n ω) atTop (𝓝 (v ω))) :
    Measurable (G.indicator v) := by
  refine measurable_of_tendsto_metrizable (f := fun n => G.indicator (u n))
    (fun n => (hu n).indicator hG) (tendsto_pi_nhds.2 fun ω => ?_)
  by_cases hω : ω ∈ G
  · simp only [indicator_of_mem hω]
    exact h ω hω
  · simp only [indicator_of_notMem hω]
    exact tendsto_const_nhds

/-- **The jets of a random holomorphic map at a random point are measurable.** -/
theorem measurable_jets (hG : MeasurableSet G) (hV : ∀ k, MeasurableSet (V k))
    (hy : ∀ k, Measurable (y k)) (hg : ∀ k, Measurable (g k)) (hq : Measurable q)
    (hex : ∀ ω ∈ G, ∀ n : ℕ, ∃ k, ω ∈ V k ∧ y k ω ≠ q ω ∧ dist (y k ω) (q ω) < 1 / ((n : ℝ) + 1))
    {F : Ω → ℂ → ℂ} (hF : ∀ ω ∈ G, ∃ O : Set ℂ, IsOpen O ∧ q ω ∈ O ∧ DifferentiableOn ℂ (F ω) O)
    (hval : ∀ ω ∈ G, ∀ k, ω ∈ V k → g k ω = F ω (y k ω)) :
    Measurable (G.indicator fun ω => F ω (q ω)) ∧
    Measurable (G.indicator fun ω => deriv (F ω) (q ω)) ∧
    Measurable (G.indicator fun ω => iteratedDeriv 2 (F ω) (q ω)) := by
  obtain ⟨I, hI, hIG⟩ := exists_index hG hV hy hq hex
  have hY : ∀ n, Measurable fun ω => y (I n ω) ω := fun n => measurable_eval_index (hI n) hy
  have hGv : ∀ n, Measurable fun ω => g (I n ω) ω := fun n => measurable_eval_index (hI n) hg
  have hgF : ∀ ω ∈ G, ∀ n, g (I n ω) ω = F ω (y (I n ω) ω) := fun ω hω n =>
    hval ω hω _ ((hIG ω hω).1 n)
  have h0 : Measurable (G.indicator fun ω => F ω (q ω)) := by
    refine measurable_indicator_of_tendsto hG hGv fun ω hω => ?_
    obtain ⟨O, hO, hqO, hd⟩ := hF ω hω
    simp only [hgF ω hω]
    exact (hd.differentiableAt (hO.mem_nhds hqO)).continuousAt.tendsto.comp
      ((hIG ω hω).2.mono_right nhdsWithin_le_nhds)
  have h1 : Measurable (G.indicator fun ω => deriv (F ω) (q ω)) := by
    refine measurable_indicator_of_tendsto hG (u := fun n ω =>
      (g (I n ω) ω - G.indicator (fun ω => F ω (q ω)) ω) / (y (I n ω) ω - q ω))
      (fun n => ((hGv n).sub h0).div ((hY n).sub hq)) fun ω hω => ?_
    obtain ⟨O, hO, hqO, hd⟩ := hF ω hω
    simp only [hgF ω hω, indicator_of_mem hω]
    have h := (hasDerivAt_iff_tendsto_slope.1
      (hd.differentiableAt (hO.mem_nhds hqO)).hasDerivAt).comp (hIG ω hω).2
    refine h.congr fun n => ?_
    rw [Function.comp_apply, slope_def_field]
  refine ⟨h0, h1, ?_⟩
  refine measurable_indicator_of_tendsto hG (u := fun n ω =>
    2 * (((g (I n ω) ω - G.indicator (fun ω => F ω (q ω)) ω) / (y (I n ω) ω - q ω) -
      G.indicator (fun ω => deriv (F ω) (q ω)) ω) / (y (I n ω) ω - q ω)))
    (fun n => measurable_const.mul ((((hGv n).sub h0).div ((hY n).sub hq)).sub h1 |>.div
      ((hY n).sub hq))) fun ω hω => ?_
  obtain ⟨O, hO, hqO, hd⟩ := hF ω hω
  simp only [hgF ω hω, indicator_of_mem hω]
  exact (tendsto_second hO hqO hd).comp (hIG ω hω).2

end Meas

end IGBlueprint.Lib.N4_1Adapt
