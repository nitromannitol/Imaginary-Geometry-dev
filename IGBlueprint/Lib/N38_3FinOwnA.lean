import IGBlueprint.Lib.ExtMillerWuDimS

/-!
# Node 38.3: the dimension of the points hit, at every scale

The good event of `ExtMillerWuUnif` holds at arbitrarily small scales, almost surely; so the lower bound for the dimension holds
in every interval `(0, e)`. The proofs are those of `Sys.ae_good` and `Sys.ae_dim_ge`, with the scale kept.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint.Lib.ExtMillerWu

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ}

/-- **The good event at arbitrarily small scales.** -/
theorem ae_good_small (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) (hn2 : ρ + 4 - κ / 2 < 2)
    (hfin : ∀ᵐ ω ∂P, ∀ x : ℝ, 0 < x → ∃ t : ℝ≥0, ¬ Alive (dr T V ω) x t)
    (hgerm : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ∃ x : ℝ, 0 < x ∧ ¬ Alive (dr T V ω) x t)
    (h01 : ∀ E : Set Ω, (∀ t : ℝ≥0, 0 < t → MeasurableSet[𝓕 t] E) → P E = 0 ∨ P E = 1)
    {γ : ℝ} (hγ : 0 < γ) (hγα : γ < 1 - al κ ρ) :
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧ ∀ᵐ ω ∂P, ∀ e : ℝ, 0 < e → ∃ R : ℝ, 0 < R ∧ 2 * R < e ∧
      ∀ N₀ : ℕ, ∃ N, N₀ ≤ N ∧ 1 ≤ N ∧ ω ∈ Gd (al κ ρ) γ c L (Hg T V R N) N := by
  have hPp := h.bm.isProbabilityMeasure'
  obtain ⟨c, L, p, hc, hL, hp, hprob⟩ := h.grid_prob hn hn2 hfin hγ hγα
  refine ⟨c, L, hc, hL, ?_⟩
  set r : ℕ → ℝ := fun m => (1 / 2) ^ m with hr
  have hr0 : ∀ m, 0 < r m := fun m => by positivity
  have hr1 : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  set A : ℕ → Set Ω := fun m => limsup (fun N => Gd (al κ ρ) γ c L (Hg T V (r m) N) N) atTop with hA
  set At : ℝ≥0 → ℕ → Set Ω := fun t m =>
    limsup (fun N => Gd (al κ ρ) γ c L (Hgt T V t (r m) N) N) atTop with hAt
  set E : Set Ω := limsup A atTop with hE
  set τ : ℕ → ℝ≥0 := fun k => 1 / ((k : ℝ≥0) + 1) with hτ
  have hτ0 : ∀ k, 0 < τ k := fun k => by positivity
  set E' : Set Ω := limsup (fun k => limsup (At (τ k)) atTop) atTop with hE'
  have hGm : ∀ m N, MeasurableSet (Gd (al κ ρ) γ c L (Hg T V (r m) N) N) := fun m N =>
    measurableSet_Gd _ _ _ _ (fun i hi => h.meas_Hg (hr0 m) N i hi) N
  have hAm : ∀ m, MeasurableSet (A m) := fun m => MeasurableSet.measurableSet_limsup fun N => hGm m N
  have hAp : ∀ m, ENNReal.ofReal p ≤ P (A m) := fun m => le_limsup_measure (fun N => hGm m N) (by
    filter_upwards [eventually_ge_atTop 1] with N hN using hprob (r m) N (hr0 m) hN)
  have hEp : ENNReal.ofReal p ≤ P E := le_limsup_measure hAm (Eventually.of_forall hAp)
  -- the germ version
  have hEE : ∀ᵐ ω ∂P, ω ∈ E ↔ ω ∈ E' := by
    filter_upwards [hgerm] with ω hω
    have key : ∀ t : ℝ≥0, 0 < t → (ω ∈ limsup (At t) atTop ↔ ω ∈ E) := fun t ht => by
      obtain ⟨x, hx, hxt⟩ := hω (t / 2) (half_pos ht)
      have hev : ∀ᶠ m in atTop, (ω ∈ At t m ↔ ω ∈ A m) := by
        have h1 : ∀ᶠ m in atTop, 2 * r m < x := by
          have := hr1.const_mul 2
          rw [mul_zero] at this
          exact this.eventually (Iio_mem_nhds hx)
        filter_upwards [h1] with m hm
        have h2 : ∀ N, 1 ≤ N → ∀ i, 1 ≤ i → i ≤ 2 * N →
            (ω ∈ Hgt T V t (r m) N i ↔ ω ∈ Hg T V (r m) N i) := fun N hN i hi hi2 => by
          have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
          have hle : gr (r m) N i ≤ x := by
            have h3 : (i : ℝ) ≤ 2 * N := by exact_mod_cast hi2
            have h4 := mul_le_mul_of_nonneg_right h3
              (show 0 ≤ r m / (8 * N) by have := hr0 m; positivity)
            have h5 : 2 * (N : ℝ) * (r m / (8 * N)) = r m / 4 := by field_simp; ring
            have := hr0 m
            unfold gr; linarith
          constructor
          · rintro ⟨s, -, hs⟩; exact ⟨s, hs⟩
          · rintro ⟨s, h4, h5⟩
            refine ⟨s, ?_, h4, h5⟩
            by_contra hle'
            push Not at hle'
            have h6 : t / 2 ≤ s := (half_le_self zero_le).trans hle'
            exact hxt ((h4.of_le (h.pth ω).wc hle s.coe_nonneg).mono (NNReal.coe_le_coe.2 h6))
        rw [mem_limsup_iff_frequently_mem, mem_limsup_iff_frequently_mem]
        refine frequently_congr ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        exact Gd_congr (h2 N hN)
      rw [mem_limsup_iff_frequently_mem, hE, mem_limsup_iff_frequently_mem]
      exact frequently_congr hev
    have h3 : ω ∈ E' ↔ ∃ᶠ _k : ℕ in atTop, ω ∈ E := by
      rw [hE', mem_limsup_iff_frequently_mem]
      exact frequently_congr (Eventually.of_forall fun k => key (τ k) (hτ0 k))
    rw [h3, frequently_const]
  have hE'p : P E = P E' := measure_congr (by filter_upwards [hEE] with ω hω using propext hω)
  have hE'm : ∀ t : ℝ≥0, 0 < t → MeasurableSet[𝓕 t] E' := fun t ht => by
    obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 / ((K : ℝ≥0) + 1) ≤ t := by
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt (K := ℝ) (NNReal.coe_pos.2 ht)
      exact ⟨K, by rw [← NNReal.coe_le_coe]; push_cast; exact hK.le⟩
    have e : E' = limsup (fun k => limsup (At (τ (k + K))) atTop) atTop :=
      (limsup_nat_add (fun k => limsup (At (τ k)) atTop) K).symm
    rw [e]
    refine ms_limsup (𝓕 t) fun k => ms_limsup (𝓕 t) fun m => ms_limsup (𝓕 t) fun N => ?_
    have hle : τ (k + K) ≤ t := le_trans (by
      show 1 / (((k + K : ℕ) : ℝ≥0) + 1) ≤ 1 / ((K : ℝ≥0) + 1)
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast; gcongr; exact le_add_self) hK
    exact @measurableSet_Gd Ω (𝓕 t) _ _ _ _ _ (fun i hi => 𝓕.mono hle _
      (h.meas_Hvt (gr_pred (hr0 m) N hi) (gr_pos (hr0 m) N (Nat.cast_nonneg i)) _)) N
  have hone : P E = 1 := by
    rw [hE'p]
    refine (h01 E' hE'm).resolve_left fun h0 => ?_
    rw [hE'p, h0] at hEp
    exact absurd hEp (not_le.2 (ENNReal.ofReal_pos.2 hp))
  have hEm : MeasurableSet E := MeasurableSet.measurableSet_limsup hAm
  filter_upwards [(prob_compl_eq_zero_iff hEm).2 hone |> measure_eq_zero_iff_ae_notMem.1] with ω hω e he
  have hωE : ω ∈ E := not_not.1 hω
  have hsm : ∀ᶠ m in atTop, 2 * r m < e := by
    have := hr1.const_mul 2
    rw [mul_zero] at this
    exact this.eventually (Iio_mem_nhds he)
  obtain ⟨m, hm, hme⟩ := ((mem_limsup_iff_frequently_mem.1 hωE).and_eventually hsm).exists
  refine ⟨r m, hr0 m, hme, fun N₀ => ?_⟩
  obtain ⟨N, hN1, hN2⟩ := ((mem_limsup_iff_frequently_mem.1 hm).and_eventually
    (eventually_ge_atTop (max N₀ 1))).exists
  exact ⟨N, (le_max_left _ _).trans hN2, (le_max_right _ _).trans hN2, hN1⟩

/-- **Lower bound for the dimension near `0`.** -/
theorem ae_dim_ge_small (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) (hn2 : ρ + 4 - κ / 2 < 2)
    (hfin : ∀ᵐ ω ∂P, ∀ x : ℝ, 0 < x → ∃ t : ℝ≥0, ¬ Alive (dr T V ω) x t)
    (hgerm : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ∃ x : ℝ, 0 < x ∧ ¬ Alive (dr T V ω) x t)
    (h01 : ∀ E : Set Ω, (∀ t : ℝ≥0, 0 < t → MeasurableSet[𝓕 t] E) → P E = 0 ∨ P E = 1) :
    ∀ᵐ ω ∂P, ∀ A : Set ℝ, (∀ a b : ℝ, 0 < a → IsCompact (A ∩ Icc a b)) →
      (∀ x y : ℝ, 0 < x → x < y → ω ∈ Hv T V x y → (A ∩ Icc x y).Nonempty) → ∀ e : ℝ, 0 < e →
      ENNReal.ofReal (1 - al κ ρ) ≤ dimH (A ∩ Ioo 0 e) := by
  rcases le_or_gt (1 - al κ ρ) 0 with hneg | hpos
  · refine ae_of_all _ fun ω A _ _ e _ => ?_
    rw [ENNReal.ofReal_of_nonpos hneg]; exact zero_le
  have hev : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ A : Set ℝ, (∀ a b : ℝ, 0 < a → IsCompact (A ∩ Icc a b)) →
      (∀ x y : ℝ, 0 < x → x < y → ω ∈ Hv T V x y → (A ∩ Icc x y).Nonempty) → ∀ e : ℝ, 0 < e →
      ENNReal.ofReal ((1 - al κ ρ) * (1 - 1 / ((k : ℝ) + 2))) ≤ dimH (A ∩ Ioo 0 e) := by
    rw [ae_all_iff]
    intro k
    have hk1 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
      rw [sub_pos, div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
    have hk2 : 0 < 1 / ((k : ℝ) + 2) := by positivity
    set γ := (1 - al κ ρ) * (1 - 1 / ((k : ℝ) + 2)) with hγ
    have hγ0 : 0 < γ := mul_pos hpos hk1
    have hγ1 : γ < 1 - al κ ρ := mul_lt_of_lt_one_right hpos (by linarith)
    obtain ⟨c, L, hc, hL, hae⟩ := ae_good_small h hn hn2 hfin hgerm h01 hγ0 hγ1
    filter_upwards [hae] with ω hω A hAc hAh e he
    obtain ⟨R, hR, hRe, hgood⟩ := hω e he
    refine (dimH_ge_of_grid (hAc R (2 * R) hR) hR hγ0 hc hL fun N₀ => ?_).trans
      (dimH_mono fun a ha => ⟨ha.1, hR.trans_le ha.2.1, ha.2.2.trans_lt hRe⟩)
    obtain ⟨N, hNN, hN1, hG⟩ := hgood N₀
    obtain ⟨X, S, hX, hSN, hhit, hcard, hen⟩ := Gd_spec hL hN1 hG
    refine ⟨N, hNN, hN1, X, S, hX, hSN, fun i hi => ?_, hcard, hen⟩
    have hi1 := (Finset.mem_Icc.1 (hSN hi))
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi1.1
    have h2 : (i : ℝ) ≤ N := by exact_mod_cast hi1.2
    set s := R / (8 * N) with hs
    have hs0 : 0 < s := by positivity
    have hsN : N * s = R / 8 := by rw [hs]; field_simp
    have h3 := mul_le_mul_of_nonneg_right h2 hs0.le
    have h4 := mul_nonneg (sub_nonneg.2 h1) hs0.le
    obtain ⟨a, haA, ha⟩ := hAh _ _ (gr_pred hR N hi1.1) (by unfold gr; rw [← hs]; linarith)
      (hhit i hi)
    exact ⟨a, ⟨haA, by have := ha.1; unfold gr at this; rw [← hs] at this; linarith,
      by have := ha.2; unfold gr at this; rw [← hs] at this; linarith⟩, ha⟩
  filter_upwards [hev] with ω hω A hAc hAh e he
  have ht : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 - al κ ρ) * (1 - 1 / ((k : ℝ) + 2)))) atTop
      (𝓝 (ENNReal.ofReal (1 - al κ ρ))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun k => ?_
      simp only [Function.comp]; push_cast; ring
    have := (h1.const_sub 1).const_mul (1 - al κ ρ)
    simpa using this
  exact le_of_tendsto' ht fun k => hω k A hAc hAh e he

end IGBlueprint.Lib.N38_3Fin
