import IGBlueprint.Lib.N26_1FinLabel

/-!
# Node 26.1, part 2: large capacity decides the label

`tail_bound`: the weight of `d` turns is at least one with probability at most `exp (-d² r² C / 8)`
on the event that the capacity is at least `C`. `decide`: along a fixed subsequence of the levels,
on the event that the capacities diverge, all these weights are eventually below one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB

/-! ## The estimate on one level -/

section Level

variable {U : Window} {m : ℂ → ℝ} {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {h M : Ω → Fld U} {K : Ω → Set ℂ}
  (hU : properData U m) (hG : GFF P h m) (hGm : G ≤ mΩ) (f : zsSub (U : Set ℂ))
  (hK : ∀ᵐ x ∂P, IsClosed (K x) ∧ plateau (K x) U f.1 1)
  (hM : GreenGiven P G h M fun x => points U \ K x)
include hU hG hGm hK hM

theorem aemeasurable_wt (t : ℝ) : AEMeasurable (fun x => wt U m f.1 t (M x) (K x)) P := by
  have hP := hG.1
  have hc := cond_dens hU hG hGm f rfl hK hM t
  exact (integrable_condExp.congr hc).aestronglyMeasurable.aemeasurable

theorem lintegral_wt (t : ℝ) : ∫⁻ x, ENNReal.ofReal (wt U m f.1 t (M x) (K x)) ∂P = 1 := by
  have hP := hG.1
  have hloc := locallyIntegrableOn_of_proper hU
  have hc := cond_dens hU hG hGm f rfl hK hM t
  have hQ := isProb_dens hU.1.2 hloc hG f t
  have hdi : Integrable (fun x => dens m f t (h x)) P := by
    have : (fun x => dens m f t (h x)) = fun x =>
        Real.exp (t * h x (cmTestOn f)) * Real.exp (-(t * ∫ z, m z * cmTestOn f z) -
          t ^ 2 * energy (points U) f.1 / 2) := by
      funext ω; exact Real.exp_add _ _
    rw [this]; exact (gff_exp hG _ _).mul_const _
  have h1 : ∫⁻ x, ENNReal.ofReal (dens m f t (h x)) ∂P = 1 := by
    have := hQ.measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_condExp.congr hc)
    (ae_of_all _ fun _ => (Real.exp_pos _).le), ← integral_congr_ae hc, integral_condExp hGm,
    ofReal_integral_eq_lintegral_ofReal hdi (ae_of_all _ fun _ => (Real.exp_pos _).le), h1]

theorem aemeasurable_capacity : AEMeasurable (fun x => capacity U (K x)) P := by
  have hP := hG.1
  have hUz : ZBAdmissible U := hU.1.2
  obtain ⟨v, hv, hve⟩ := exists_var_version hM (cmTestOn f)
  refine ⟨fun x => energy (points U) f.1 - v x, measurable_const.sub (hv.mono hGm le_rfl), ?_⟩
  filter_upwards [hve, hK] with x h1 h2
  rw [capacity_eq hUz h2.1 h2.2, ← h1]
  unfold plateQ plateVar
  rw [coe_cmTestOn f]

theorem tail_bound (s C : ℝ) :
    P {x | 1 ≤ wt U m f.1 (2 * s) (M x) (K x) ∧ C ≤ capacity U (K x)} ≤
      ENNReal.ofReal (Real.exp (-(s ^ 2 / 2 * C))) := by
  have h1 := mul_meas_ge_le_lintegral₀ (μ := P)
    (aemeasurable_wt hU hG hGm f hK hM s).ennreal_ofReal (ENNReal.ofReal (Real.exp (s ^ 2 / 2 * C)))
  rw [lintegral_wt hU hG hGm f hK hM s] at h1
  have h2 : {x | 1 ≤ wt U m f.1 (2 * s) (M x) (K x) ∧ C ≤ capacity U (K x)} ⊆
      {x | ENNReal.ofReal (Real.exp (s ^ 2 / 2 * C)) ≤
        ENNReal.ofReal (wt U m f.1 s (M x) (K x))} := by
    rintro x ⟨h3, h4⟩
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h5 : 0 ≤ 2 * s * plateB m f.1 (M x) - (2 * s) ^ 2 * capacity U (K x) / 2 :=
      Real.one_le_exp_iff.1 h3
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 h4)]
  refine (measure_mono h2).trans ?_
  have h3 : ENNReal.ofReal (Real.exp (s ^ 2 / 2 * C)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
  rw [← one_div]
  exact (ENNReal.le_div_iff_mul_le (Or.inl h3) (Or.inl ENNReal.ofReal_ne_top)).2 (by
    rwa [mul_comm])

end Level

/-! ## The subsequence -/

theorem decide {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (i : ℕ)
    {c : ℕ → Ω → ℝ} (hc : ∀ n, i ≤ n → AEMeasurable (c n) P) {W : ℤ → ℕ → Ω → ℝ} {δ : ℤ → ℝ}
    (hδ : ∀ d, d ≠ 0 → 0 < δ d)
    (hW : ∀ d, d ≠ 0 → ∀ n, i ≤ n → ∀ C : ℝ, 0 ≤ C →
      P {x | 1 ≤ W d n x ∧ C ≤ c n x} ≤ ENNReal.ofReal (Real.exp (-(δ d * C)))) :
    NullMeasurableSet {x | Tendsto (fun n => c n x) atTop atTop} P ∧
    ∃ φ : ℕ → ℕ, (∀ k, i ≤ φ k) ∧ ∀ᵐ x ∂P, Tendsto (fun n => c n x) atTop atTop →
      ∀ d, d ≠ 0 → ∀ᶠ k in atTop, W d (φ k) x < 1 := by
  set c' : ℕ → Ω → ℝ := fun n => if h : i ≤ n then (hc n h).mk (c n) else fun _ => 0 with hc'
  have hcm : ∀ n, Measurable (c' n) := fun n => by
    by_cases h : i ≤ n
    · simp only [hc', h, dite_true]; exact (hc n h).measurable_mk
    · simp only [hc', h, dite_false]; exact measurable_const
  have hce : ∀ᵐ x ∂P, ∀ n, i ≤ n → c n x = c' n x := by
    refine ae_all_iff.2 fun n => ?_
    by_cases h : i ≤ n
    · filter_upwards [(hc n h).ae_eq_mk] with x hx _
      simp only [hc', h, dite_true]; exact hx
    · exact ae_of_all _ fun x h' => absurd h' h
  set D : Set Ω := {x | ∀ k : ℕ, ∃ N, ∀ n, N ≤ n → (k : ℝ) ≤ c' n x} with hD
  have hDm : MeasurableSet D := by
    have : D = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, {x | (k : ℝ) ≤ c' n x} := by
      ext x; simp [hD]
    rw [this]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => measurableSet_le measurable_const (hcm n)
  have hDe : ∀ᵐ x ∂P, (Tendsto (fun n => c n x) atTop atTop ↔ x ∈ D) := by
    filter_upwards [hce] with x hx
    have h1 : (fun n => c n x) =ᶠ[atTop] fun n => c' n x :=
      (eventually_ge_atTop i).mono fun n hn => hx n hn
    rw [tendsto_congr' h1]
    constructor
    · intro h k
      exact eventually_atTop.1 (tendsto_atTop.1 h k)
    · intro h
      refine tendsto_atTop.2 fun b => ?_
      obtain ⟨k, hk⟩ := exists_nat_ge b
      obtain ⟨N, hN⟩ := h k
      exact eventually_atTop.2 ⟨N, fun n hn => hk.trans (hN n hn)⟩
  refine ⟨⟨D, hDm, ?_⟩, ?_⟩
  · filter_upwards [hDe] with x hx
    exact propext hx
  -- the capacities on level `n` are large off a small set
  set S : ℕ → ℕ → Set Ω := fun k N => D ∩ ⋃ n : ℕ, ⋃ _ : N ≤ n, {x | c' n x < k} with hS
  have hSm : ∀ k N, MeasurableSet (S k N) := fun k N =>
    hDm.inter (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      measurableSet_lt (hcm n) measurable_const)
  have hS0 : ∀ k, Tendsto (fun N => P (S k N)) atTop (𝓝 0) := by
    intro k
    have hanti : Antitone (S k) := by
      intro a b hab x hx
      obtain ⟨h1, h2⟩ := hx
      simp only [mem_iUnion] at h2
      obtain ⟨n, hn, h3⟩ := h2
      exact ⟨h1, by simp only [mem_iUnion]; exact ⟨n, hab.trans hn, h3⟩⟩
    have h1 := tendsto_measure_iInter_atTop (μ := P) (fun N => (hSm k N).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have h2 : ⋂ N, S k N = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      rw [mem_iInter] at hx
      obtain ⟨N, hN⟩ := (hx 0).1 k
      have h3 := (hx N).2
      simp only [mem_iUnion] at h3
      obtain ⟨n, hn, h4⟩ := h3
      exact absurd (hN n hn) (not_le.2 h4)
    rwa [h2, measure_empty] at h1
  have hchoose : ∀ k : ℕ, ∃ N, i ≤ N ∧ P (S k N) ≤ (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ k := ENNReal.pow_pos (by norm_num) k
    obtain ⟨N, h1, h2⟩ := (((hS0 k).eventually (gt_mem_nhds hpos)).and
      (eventually_ge_atTop i)).exists
    exact ⟨N, h2, h1.le⟩
  choose φ hφi hφ using hchoose
  refine ⟨φ, hφi, ?_⟩
  have hev : ∀ᵐ x ∂P, ∀ d : ℤ, d ≠ 0 → ∀ᶠ k in atTop, ¬ (x ∈ D ∧ 1 ≤ W d (φ k) x) := by
    refine ae_all_iff.2 fun d => ?_
    by_cases hd : d = 0
    · exact ae_of_all _ fun x h => absurd hd h
    have hbound : ∀ k : ℕ, P {x | x ∈ D ∧ 1 ≤ W d (φ k) x} ≤
        (1 / 2 : ℝ≥0∞) ^ k + ENNReal.ofReal (Real.exp (-δ d)) ^ k := by
      intro k
      have h1 : P {x | x ∈ D ∧ 1 ≤ W d (φ k) x} ≤
          P (S k (φ k) ∪ {x | 1 ≤ W d (φ k) x ∧ (k : ℝ) ≤ c (φ k) x}) := by
        refine measure_mono_ae ?_
        filter_upwards [hce] with x hx hxD
        by_cases hk : (k : ℝ) ≤ c' (φ k) x
        · exact Or.inr ⟨hxD.2, by rw [hx _ (hφi k)]; exact hk⟩
        · refine Or.inl ⟨hxD.1, ?_⟩
          simp only [mem_iUnion]
          exact ⟨φ k, le_rfl, not_le.1 hk⟩
      refine h1.trans ((measure_union_le _ _).trans (add_le_add (hφ k) ?_))
      refine (hW d hd (φ k) (hφi k) k (Nat.cast_nonneg k)).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2; ring
    have hsum : ∑' k : ℕ, P {x | x ∈ D ∧ 1 ≤ W d (φ k) x} ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
      rw [ENNReal.tsum_add]
      refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
      · rw [ENNReal.tsum_geometric]
        refine ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne'
        rw [one_div]; exact ENNReal.one_half_lt_one
      · rw [ENNReal.tsum_geometric]
        refine ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne'
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2
          (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_lt_zero.2 (hδ d hd)))
    have h0 := measure_setOfPred_frequently_eq_zero hsum
    have h2 : ∀ᵐ x ∂P, ¬ ∃ᶠ k in atTop, (x ∈ D ∧ 1 ≤ W d (φ k) x) := by
      rw [ae_iff]; simp only [not_not]; exact h0
    filter_upwards [h2] with x hx _
    exact not_frequently.1 hx
  filter_upwards [hev, hDe] with x h1 h2 h3 d hd
  filter_upwards [h1 d hd] with k hk
  exact not_le.1 fun h => hk ⟨h2.1 h3, h⟩

end IGBlueprint.Lib.N26_1Fin
