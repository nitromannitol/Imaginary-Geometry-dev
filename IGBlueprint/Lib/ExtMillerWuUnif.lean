import IGBlueprint.Lib.ExtMillerWuFrost
import IGBlueprint.Lib.ExtMillerWuPairs

/-!
# Miller–Wu, boundary dimension: the good event at every scale, and the zero-one step
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ}

/-- The grid points. -/
def gr (R : ℝ) (N : ℕ) (i : ℝ) : ℝ := R + i * (R / (8 * N))

/-- The hits of the grid intervals. -/
def Hg (T V : ℝ≥0 → Ω → ℝ) (R : ℝ) (N i : ℕ) : Set Ω := Hv T V (gr R N ((i : ℝ) - 1)) (gr R N i)

/-- The hits of the grid intervals before time `t`. -/
def Hgt (T V : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (R : ℝ) (N i : ℕ) : Set Ω :=
  Hvt T V t (gr R N ((i : ℝ) - 1)) (gr R N i)

theorem gr_pos {R : ℝ} (hR : 0 < R) (N : ℕ) {i : ℝ} (hi : 0 ≤ i) : 0 < gr R N i := by
  have : 0 ≤ i * (R / (8 * N)) := by positivity
  unfold gr; linarith

theorem gr_pred {R : ℝ} (hR : 0 < R) (N : ℕ) {i : ℕ} (hi : 1 ≤ i) : 0 < gr R N ((i : ℝ) - 1) :=
  gr_pos hR N (by have : (1 : ℝ) ≤ i := by exact_mod_cast hi
                  linarith)

theorem Sys.meas_Hg (h : Sys κ ρ P 𝓕 B T V) {R : ℝ} (hR : 0 < R) (N i : ℕ) (hi : 1 ≤ i) :
    MeasurableSet (Hg T V R N i) :=
  h.meas_Hv (gr_pred hR N hi) (gr_pos hR N (Nat.cast_nonneg i))

/-- **The good event has probability bounded below at every scale.** -/
theorem Sys.grid_prob (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) (hn2 : ρ + 4 - κ / 2 < 2)
    (hfin : ∀ᵐ ω ∂P, ∀ x : ℝ, 0 < x → ∃ t : ℝ≥0, ¬ Alive (dr T V ω) x t) {γ : ℝ} (hγ : 0 < γ)
    (hγα : γ < 1 - al κ ρ) :
    ∃ c L p : ℝ, 0 < c ∧ 0 < L ∧ 0 < p ∧ ∀ (R : ℝ) (N : ℕ), 0 < R → 1 ≤ N →
      ENNReal.ofReal p ≤ P (Gd (al κ ρ) γ c L (Hg T V R N) N) := by
  have hPp := h.bm.isProbabilityMeasure'
  have hα := al_pos h.hκ h.hρ hn
  set α := al κ ρ with hαd
  obtain ⟨c, hc, hlow⟩ := h.le_prob hn hn2 hfin
  obtain ⟨C, hC, hsh⟩ := h.shell hn (by linarith)
  obtain ⟨L, p, hL, hp, hgm⟩ := grid_moment (P := P) (α := α) (γ := γ) (c := c * (1 / 16) ^ α)
    (C := C + 1) hγ hγα (by positivity) (by linarith)
  refine ⟨c * (1 / 16) ^ α / 2, L, p, by positivity, hL, hp, fun R N hR hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set s := R / (8 * N) with hs
  have hs0 : 0 < s := by positivity
  have hsN : 8 * N * s = R := by rw [hs]; field_simp
  have hNα : (1 / (N : ℝ)) ^ α = (N : ℝ) ^ (-α) := by
    rw [one_div, Real.inv_rpow hN0.le, Real.rpow_neg hN0.le]
  -- sizes of the grid
  have hz : ∀ i ∈ Finset.Icc 1 N, R ≤ gr R N i ∧ gr R N i ≤ 2 * R ∧
      gr R N ((i : ℝ) - 1) = gr R N i - s ∧ 0 < gr R N i - s := fun i hi => by
    have h1 : (1 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.1 hi).1
    have h2 : (i : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hi).2
    have h3 := mul_le_mul_of_nonneg_right h1 hs0.le
    have h4 := mul_le_mul_of_nonneg_right h2 hs0.le
    have e : gr R N ((i : ℝ) - 1) = gr R N i - s := by unfold gr; ring
    refine ⟨?_, ?_, e, ?_⟩ <;> show _ <;> simp only [gr, ← hs] <;> linarith
  have hrat : ∀ i ∈ Finset.Icc 1 N, s ^ α * gr R N i ^ (-α) = (s / gr R N i) ^ α := fun i hi => by
    have h0 : 0 < gr R N i := hR.trans_le (hz i hi).1
    rw [Real.div_rpow hs0.le h0.le, Real.rpow_neg h0.le, div_eq_mul_inv]
  have hup : ∀ i ∈ Finset.Icc 1 N, s ^ α * gr R N i ^ (-α) ≤ (N : ℝ) ^ (-α) := fun i hi => by
    have h0 : 0 < gr R N i := hR.trans_le (hz i hi).1
    rw [hrat i hi, ← hNα]
    refine Real.rpow_le_rpow (by positivity) ?_ hα.le
    rw [div_le_div_iff₀ h0 hN0]
    have := (hz i hi).1
    nlinarith [mul_pos hN0 hs0]
  have hlo : ∀ i ∈ Finset.Icc 1 N, (1 / 16) ^ α * (N : ℝ) ^ (-α) ≤ s ^ α * gr R N i ^ (-α) :=
    fun i hi => by
    have h0 : 0 < gr R N i := hR.trans_le (hz i hi).1
    rw [hrat i hi, ← hNα, ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hα.le
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) h0]
    have := (hz i hi).2.1
    linarith
  refine hgm N (Hg T V R N) hN (fun i hi => h.meas_Hg hR N i hi) (fun i hi => ?_) (fun i hi => ?_)
    fun i hi m hm hmN => ?_
  · obtain ⟨h1, h2, h3, h4⟩ := hz i hi
    have k := hlow (gr R N i - s) (gr R N i) h4 (by linarith) (by
      rw [sub_sub_cancel]; nlinarith [mul_le_mul_of_nonneg_right hN1 hs0.le])
    rw [sub_sub_cancel] at k
    rw [Hg, h3]
    refine (ENNReal.ofReal_le_ofReal ?_).trans k
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlo i hi) hc.le
  · obtain ⟨h1, h2, h3, h4⟩ := hz i hi
    have k := h.prob_le hn h4 (show gr R N i - s < gr R N i by linarith)
    rw [sub_sub_cancel] at k
    rw [Hg, h3]
    refine k.trans (ENNReal.ofReal_le_ofReal ((hup i hi).trans ?_))
    exact le_mul_of_one_le_left (Real.rpow_nonneg hN0.le _) (by linarith)
  · obtain ⟨h1, h2, h3, h4⟩ := hz i hi
    have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
    have k := hsh (gr R N i) s m hs0 (by linarith) hm (by
      have := mul_le_mul_of_nonneg_right hmN' hs0.le
      linarith)
    have e : ∀ k : ℕ, Hg T V R N (i + k) =
        Hv T V (gr R N i + ((k : ℝ) - 1) * s) (gr R N i + k * s) := fun k => by
      rw [Hg]; congr 1 <;> (simp only [gr, ← hs]; push_cast; ring)
    rw [Finset.sum_congr rfl fun k _ => by rw [e k, Hg, h3]]
    refine k.trans (ENNReal.ofReal_le_ofReal ?_)
    have hm0 := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) m) (1 - α)
    have hNn := Real.rpow_nonneg hN0.le (-α)
    calc C * (s ^ α * (m : ℝ) ^ (1 - α) * gr R N i ^ (-α))
        = C * (m : ℝ) ^ (1 - α) * (s ^ α * gr R N i ^ (-α)) := by ring
      _ ≤ C * (m : ℝ) ^ (1 - α) * (N : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_left (hup i hi) (by positivity)
      _ ≤ (C + 1) * (N : ℝ) ^ (-α) * (m : ℝ) ^ (1 - α) := by nlinarith [mul_nonneg hNn hm0]

/-- Events of probability at least `p` happen infinitely often with probability at least `p`. -/
theorem le_limsup_measure [IsFiniteMeasure P] {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) {p : ℝ≥0∞}
    (h : ∀ᶠ n in atTop, p ≤ P (A n)) : p ≤ P (limsup A atTop) := by
  have e : limsup A atTop = ⋂ n, ⋃ i ≥ n, A i := by
    rw [limsup_eq_iInf_iSup_of_nat]; rfl
  rw [e]
  have ht := tendsto_measure_iInter_atTop (μ := P) (s := fun n => ⋃ i ≥ n, A i)
    (fun n => (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hA i).nullMeasurableSet)
    (fun a b hab => biUnion_subset_biUnion_left fun i (hi : b ≤ i) => hab.trans hi)
    ⟨0, measure_ne_top _ _⟩
  refine ge_of_tendsto ht ?_
  filter_upwards [h] with n hn
  exact hn.trans (measure_mono fun ω hω => mem_iUnion₂.2 ⟨n, le_refl n, hω⟩)

omit mΩ in
/-- The good event only sees the hits with index up to `2 N`. -/
theorem Gd_congr {α γ c L : ℝ} {H H' : ℕ → Set Ω} {N : ℕ} {ω : Ω}
    (h : ∀ i, 1 ≤ i → i ≤ 2 * N → (ω ∈ H i ↔ ω ∈ H' i)) :
    ω ∈ Gd α γ c L H N ↔ ω ∈ Gd α γ c L H' N := by
  have h1 : cnt H N ω = cnt H' N ω := Finset.sum_congr rfl fun i hi => by
    have hi := Finset.mem_Icc.1 hi
    have := h i hi.1 (by omega)
    by_cases h2 : ω ∈ H i
    · rw [indicator_of_mem h2, indicator_of_mem (this.1 h2)]
    · rw [indicator_of_notMem h2, indicator_of_notMem fun h3 => h2 (this.2 h3)]
  have h2 : enr γ H N ω = enr γ H' N ω := Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun k hk => by
    have hi := Finset.mem_Icc.1 hi
    have hk := Finset.mem_range.1 hk
    have a1 := h i hi.1 (by omega)
    have a2 := h (i + k) (by omega) (by omega)
    congr 1
    by_cases h2 : ω ∈ H i ∩ H (i + k)
    · rw [indicator_of_mem h2, indicator_of_mem (Set.mem_inter (a1.1 h2.1) (a2.1 h2.2))]
    · rw [indicator_of_notMem h2, indicator_of_notMem fun h3 => h2 ⟨a1.2 h3.1, a2.2 h3.2⟩]
  simp only [Gd, Set.mem_ofPred_eq, h1, h2]

omit mΩ in
theorem ms_limsup (m : MeasurableSpace Ω) {s : ℕ → Set Ω} (hs : ∀ n, MeasurableSet[m] (s n)) :
    MeasurableSet[m] (limsup s atTop) := MeasurableSet.measurableSet_limsup hs

/-- **The zero-one step**: almost surely some scale is good along infinitely many grids. -/
theorem Sys.ae_good (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) (hn2 : ρ + 4 - κ / 2 < 2)
    (hfin : ∀ᵐ ω ∂P, ∀ x : ℝ, 0 < x → ∃ t : ℝ≥0, ¬ Alive (dr T V ω) x t)
    (hgerm : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ∃ x : ℝ, 0 < x ∧ ¬ Alive (dr T V ω) x t)
    (h01 : ∀ E : Set Ω, (∀ t : ℝ≥0, 0 < t → MeasurableSet[𝓕 t] E) → P E = 0 ∨ P E = 1)
    {γ : ℝ} (hγ : 0 < γ) (hγα : γ < 1 - al κ ρ) :
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧ ∀ᵐ ω ∂P, ∃ R : ℝ, 0 < R ∧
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
  filter_upwards [(prob_compl_eq_zero_iff hEm).2 hone |> measure_eq_zero_iff_ae_notMem.1] with ω hω
  have hωE : ω ∈ E := not_not.1 hω
  obtain ⟨m, hm⟩ := (mem_limsup_iff_frequently_mem.1 hωE).exists
  refine ⟨r m, hr0 m, fun N₀ => ?_⟩
  obtain ⟨N, hN1, hN2⟩ := ((mem_limsup_iff_frequently_mem.1 hm).and_eventually
    (eventually_ge_atTop (max N₀ 1))).exists
  exact ⟨N, (le_max_left _ _).trans hN2, (le_max_right _ _).trans hN2, hN1⟩

end IGBlueprint.Lib.ExtMillerWu
