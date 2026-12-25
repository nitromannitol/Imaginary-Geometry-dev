import IGBlueprint.Lib.N72_3FinNulDefs

/-!
# Piece 8f, part D: tools for paths

* `mkP`: a continuous path decoded from its values; the identity on continuous paths.
* `hit f`: the first zero of a continuous function; Borel in `f`.
* `lft u t`: the real lift at the time `t` of a path `u` on the circle, as a limit of finite sums of angles. It uses `u` only up to `t`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped Real NNReal

namespace MoT.S08F

/-- The value of a random continuous path at a random time. -/
theorem measurable_at {X E : Type*} [MeasurableSpace X] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [TopologicalSpace.PseudoMetrizableSpace E] {p : X → C(ℝ≥0, E)} (hp : ∀ s, Measurable fun x => p x s) {t : X → ℝ≥0} (ht : Measurable t) :
    Measurable fun x => p x (t x) := by
  have h : Measurable (Function.uncurry fun (s : ℝ≥0) (x : X) => p x s) :=
    measurable_uncurry_of_continuous_of_measurable (fun x => (p x).continuous) hp
  exact h.comp (ht.prodMk measurable_id)

/-! ### Decoding -/

/-- The continuous path with the given values. -/
def mkP (g : ℝ≥0 → ℂ) : C(ℝ≥0, ℂ) :=
  ⟨fun t => (OneStrong.decP (fun s => (g s).re) t : ℂ) + (OneStrong.decP (fun s => (g s).im) t : ℂ) * Complex.I,
    (Complex.continuous_ofReal.comp (OneStrong.continuous_decP _)).add
      ((Complex.continuous_ofReal.comp (OneStrong.continuous_decP _)).mul continuous_const)⟩

theorem mkP_eq {g : ℝ≥0 → ℂ} (hg : Continuous g) (t : ℝ≥0) : mkP g t = g t := by
  show (OneStrong.decP (fun s => (g s).re) t : ℂ) + (OneStrong.decP (fun s => (g s).im) t : ℂ) * Complex.I = g t
  have h1 : Continuous fun s => (g s).re := Complex.continuous_re.comp hg
  have h2 : Continuous fun s => (g s).im := Complex.continuous_im.comp hg
  rw [OneStrong.decP_of_continuous h1, OneStrong.decP_of_continuous h2, Complex.re_add_im]

theorem measurable_mkP {X : Type*} [MeasurableSpace X] {g : X → ℝ≥0 → ℂ} (hg : ∀ s, Measurable fun x => g x s) : Measurable fun x => mkP (g x) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h1 : Measurable fun x => fun s => (g x s).re := measurable_pi_iff.2 fun s => Complex.measurable_re.comp (hg s)
  have h2 : Measurable fun x => fun s => (g x s).im := measurable_pi_iff.2 fun s => Complex.measurable_im.comp (hg s)
  have h3 := (measurable_pi_apply t).comp (OneStrong.measurable_decP.comp h1)
  have h4 := (measurable_pi_apply t).comp (OneStrong.measurable_decP.comp h2)
  exact (Complex.measurable_ofReal.comp h3).add ((Complex.measurable_ofReal.comp h4).mul_const _)

/-! ### The first zero -/

/-- The first zero. -/
def hit (f : C(ℝ≥0, ℝ)) : ℝ≥0 := sInf {s | f s = 0}

theorem hit_eq {f : C(ℝ≥0, ℝ)} {τ : ℝ≥0} (h0 : f τ = 0) (h : ∀ s < τ, f s ≠ 0) : hit f = τ :=
  le_antisymm (csInf_le (OrderBot.bddBelow _) h0) (le_csInf ⟨τ, h0⟩ fun s hs => not_lt.1 fun hlt => h s hlt hs)

theorem isClosed_hits (t : ℝ≥0) : IsClosed {f : C(ℝ≥0, ℝ) | ∃ s ≤ t, f s = 0} := by
  have h : {f : C(ℝ≥0, ℝ) | ∃ s ≤ t, f s = 0}ᶜ = {f : C(ℝ≥0, ℝ) | MapsTo f (Icc 0 t) {0}ᶜ} := by
    ext f
    simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and]
    exact ⟨fun h s hs => h s hs.2, fun h s hs => h ⟨bot_le, hs⟩⟩
  rw [← isOpen_compl_iff, h]
  exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_compl_singleton

theorem measurable_hit : Measurable hit := by
  refine measurable_of_Iic fun t => ?_
  have h : hit ⁻¹' Iic t = {f : C(ℝ≥0, ℝ) | ∃ s ≤ t, f s = 0} ∪ (⋃ n : ℕ, {f : C(ℝ≥0, ℝ) | ∃ s ≤ (n : ℝ≥0), f s = 0})ᶜ := by
    ext f
    simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_and]
    by_cases hn : ∃ s, f s = 0
    · have hc : IsClosed {s | f s = 0} := isClosed_eq f.continuous continuous_const
      have hm : f (hit f) = 0 := hc.csInf_mem hn (OrderBot.bddBelow _)
      constructor
      · exact fun h => Or.inl ⟨_, h, hm⟩
      · rintro (⟨s, hs, h0⟩ | h)
        · exact le_trans (show hit f ≤ s from csInf_le (OrderBot.bddBelow {s | f s = 0}) h0) hs
        · obtain ⟨n, hN⟩ := exists_nat_ge (hit f)
          exact absurd hm (h n _ hN)
    · have he : {s | f s = 0} = ∅ := eq_empty_iff_forall_notMem.2 fun s hs => hn ⟨s, hs⟩
      have h0 : hit f = 0 := by rw [hit, he, NNReal.sInf_empty]
      refine ⟨fun _ => Or.inr fun n s _ hs => hn ⟨s, hs⟩, fun _ => by rw [h0]; exact bot_le⟩
  rw [h]
  exact (isClosed_hits t).measurableSet.union (MeasurableSet.iUnion fun n : ℕ => (isClosed_hits n).measurableSet).compl

/-! ### The lift -/

/-- The point `t k/n` for `n + 1` in place of `n`. -/
def grid (t : ℝ≥0) (n k : ℕ) : ℝ≥0 := t * (k / ((n : ℝ≥0) + 1))

/-- The real lift of a path on the circle, from the angle in `(-π, π]` at the start. -/
def lft (u : C(ℝ≥0, ℂ)) (t : ℝ≥0) : ℝ :=
  (u 0).arg + limUnder atTop fun n : ℕ => ∑ k ∈ Finset.range (n + 1), (u (grid t n (k + 1)) / u (grid t n k)).arg

theorem measurable_lft {X : Type*} [MeasurableSpace X] {u : X → C(ℝ≥0, ℂ)} (hu : ∀ s, Measurable fun x => u x s) {t : X → ℝ≥0} (ht : Measurable t) :
    Measurable fun x => lft (u x) (t x) := by
  refine (Complex.measurable_arg.comp (hu 0)).add (StronglyMeasurable.limUnder (l := atTop) fun n => Measurable.stronglyMeasurable ?_).measurable
  exact Finset.measurable_fun_sum _ fun k _ =>
    Complex.measurable_arg.comp ((measurable_at hu (ht.mul_const _)).div (measurable_at hu (ht.mul_const _)))

theorem arg_cis_div {a b : ℝ} (h : |b - a| < π) : (cis b / cis a).arg = b - a := by
  have h1 : cis b / cis a = Complex.exp (((b - a : ℝ) : ℂ) * Complex.I) := by
    rw [cis, cis, ← Complex.exp_sub]; congr 1; push_cast; ring
  rw [h1, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩

/-- The lift of `cis ∘ W` is `W` up to a constant. -/
theorem lft_eq {u : C(ℝ≥0, ℂ)} {W : ℝ≥0 → ℝ} (hW : Continuous W) {t : ℝ≥0} (h : ∀ s ≤ t, u s = cis (W s)) :
    lft u t = (cis (W 0)).arg + (W t - W 0) := by
  rw [lft, h 0 bot_le]
  congr 1
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous (hW.continuousOn (s := Icc 0 t))) π Real.pi_pos
  have h1 : Tendsto (fun n : ℕ => (t : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
  filter_upwards [h1.eventually (gt_mem_nhds hδ)] with n hn
  have hle : ∀ k ≤ n + 1, grid t n k ≤ t := fun k hk => by
    refine mul_le_of_le_one_right bot_le ?_
    rw [div_le_one (by positivity)]; exact_mod_cast hk
  have hterm : ∀ k ∈ Finset.range (n + 1), (u (grid t n (k + 1)) / u (grid t n k)).arg = W (grid t n (k + 1)) - W (grid t n k) := fun k hk => by
    have hk1 := hle (k + 1) (Finset.mem_range.1 hk)
    have hk0 := hle k (Finset.mem_range.1 hk).le
    rw [h _ hk1, h _ hk0]
    refine arg_cis_div ?_
    rw [← Real.dist_eq]
    refine hu _ ⟨bot_le, hk1⟩ _ ⟨bot_le, hk0⟩ ?_
    rw [NNReal.dist_eq]
    have : ((grid t n (k + 1) : ℝ≥0) : ℝ) - grid t n k = t * (1 / ((n : ℝ) + 1)) := by
      simp only [grid]; push_cast; field_simp; ring
    rw [this, abs_of_nonneg (by positivity)]; exact hn
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun k => W (grid t n k))]
  have e1 : grid t n (n + 1) = t := by
    rw [grid]; push_cast; rw [div_self (by positivity), mul_one]
  have e2 : grid t n 0 = 0 := by simp [grid]
  rw [e1, e2]

end MoT.S08F
