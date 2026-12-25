import MoT.S04C0A

/-!
# The strong law for the jumps of a Poisson process

The labels are in `ℝ≥0`, with Lebesgue measure `Lev.leb` (the label `0` has measure zero), as in `POIH` and `LevRegen`.
The uniform convergence is `TendstoUniformlyOn ... (Iic S)`; the form with the supremum is `strongLaw_iSup`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal

namespace MoT.S04C0

variable {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × X)} {ν : Measure X}
  {K β : ℝ}

/-- **Strong law, for a family of sets.** `N` is Poisson with intensity `dv ⊗ ν`; the sets `A δ`, `δ > 0`, increase as `δ` decreases and
`ν (A δ) = K δ^{-β}`. Almost surely all counts `#{(v,x) : v ≤ s, x ∈ A δ}` are finite and, for all `S`, `K⁻¹ δ^β` times the count tends to
`s` as `δ ↓ 0`, uniformly in `s ≤ S`. -/
theorem strongLaw_sets [SFinite ν] (hN : IsPoisson N (leb.prod ν) P) (hK : 0 < K) (hβ : 0 < β) {A : ℝ → Set X}
    (hA : ∀ δ, 0 < δ → MeasurableSet (A δ)) (hAm : ∀ δ δ', 0 < δ → δ ≤ δ' → A δ' ⊆ A δ)
    (hν : ∀ δ, 0 < δ → ν (A δ) = ENNReal.ofReal (K * δ ^ (-β))) :
    ∀ᵐ ω ∂P, (∀ δ, 0 < δ → ∀ s : ℝ≥0, N ω (Iic s ×ˢ A δ) ≠ ⊤) ∧
      ∀ S : ℝ≥0, TendstoUniformlyOn (fun (δ : ℝ) (s : ℝ≥0) => K⁻¹ * δ ^ β * (N ω (Iic s ×ˢ A δ)).toReal) (fun s => (s : ℝ))
        (𝓝[>] 0) (Iic S) := by
  have hlaw : ∀ δ, 0 < δ → ∀ s : ℝ≥0, HasLaw (fun ω => N ω (Iic s ×ˢ A δ))
      ((poissonMeasure (s * (K * δ ^ (-β)).toNNReal)).map fun k : ℕ => (k : ℝ≥0∞)) P := by
    intro δ hδ s
    have h1 : (leb.prod ν) (Iic s ×ˢ A δ) = ((s * (K * δ ^ (-β)).toNNReal : ℝ≥0) : ℝ≥0∞) := by
      rw [Measure.prod_prod, leb_Iic, hν δ hδ, ENNReal.coe_mul]; rfl
    have h2 := hN.law (Iic s ×ˢ A δ) (measurableSet_Iic.prod (hA δ hδ)) (by rw [h1]; exact ENNReal.coe_ne_top)
    rwa [h1, ENNReal.toNNReal_coe] at h2
  have hfin : ∀ᵐ ω ∂P, ∀ n : ℕ, N ω (Iic (n : ℝ≥0) ×ˢ A (1 / ((n : ℝ) + 1))) ≠ ⊤ :=
    ae_all_iff.2 fun n => ae_count_ne_top (hlaw _ (by positivity) _)
  have hpow : ∀ u : ℝ, 0 < u → (u ^ (-1 / β)) ^ (-β) = u := fun u hu => by
    rw [← Real.rpow_mul hu.le, show -1 / β * -β = 1 by field_simp, Real.rpow_one]
  have hsq : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, Tendsto (fun n : ℕ =>
      (N ω (Iic (q : ℝ≥0) ×ˢ A ((((n : ℝ) + 1) ^ 2) ^ (-1 / β)))).toReal / (K * ((n : ℝ) + 1) ^ 2)) atTop (𝓝 ((q : ℝ≥0) : ℝ)) := by
    refine ae_all_iff.2 fun q => ae_tendsto_sq hK (q : ℝ≥0) fun n => ?_
    have := hlaw ((((n : ℝ) + 1) ^ 2) ^ (-1 / β)) (by positivity) q
    rwa [hpow _ (by positivity)] at this
  filter_upwards [hfin, hsq] with ω h1 h2
  have hf : ∀ δ, 0 < δ → ∀ s : ℝ≥0, N ω (Iic s ×ˢ A δ) ≠ ⊤ := by
    intro δ hδ s
    obtain ⟨a, ha⟩ := exists_nat_ge s
    obtain ⟨b, hb⟩ := exists_nat_one_div_lt hδ
    refine ne_top_of_le_ne_top (h1 (max a b)) (measure_mono (prod_mono (Iic_subset_Iic.2 (ha.trans ?_)) (hAm _ _ (by positivity) ?_)))
    · exact_mod_cast le_max_left a b
    · refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hb.le
      gcongr
      exact le_max_right a b
  refine ⟨hf, fun S => tendstoUniformlyOn_id ?_ (fun q => ?_) S⟩
  · filter_upwards [self_mem_nhdsWithin] with δ hδ s t hst
    have hδ : 0 < δ := hδ
    have : (N ω (Iic s ×ˢ A δ)).toReal ≤ (N ω (Iic t ×ˢ A δ)).toReal :=
      ENNReal.toReal_mono (hf δ hδ t) (measure_mono (prod_mono (Iic_subset_Iic.2 hst) subset_rfl))
    dsimp only
    gcongr
  · have h3 := tendsto_of_sq (G := fun u => (N ω (Iic (q : ℝ≥0) ×ˢ A (u ^ (-1 / β)))).toReal) hK (fun _ _ => ENNReal.toReal_nonneg)
      (fun u v hu huv => ENNReal.toReal_mono (hf _ (Real.rpow_pos_of_pos (hu.trans_le huv) _) _)
        (measure_mono (prod_mono subset_rfl (hAm _ _ (Real.rpow_pos_of_pos (hu.trans_le huv) _)
          (Real.rpow_le_rpow_of_nonpos hu huv (div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ.le)))))) (h2 q)
    have h4 : Tendsto (fun δ : ℝ => δ ^ (-β)) (𝓝[>] 0) atTop := tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hβ)
    refine (h3.comp h4).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ : 0 < δ := hδ
    simp only [Function.comp]
    rw [← Real.rpow_mul hδ.le, show -β * (-1 / β) = 1 by field_simp, Real.rpow_one, Real.rpow_neg hδ.le, div_eq_mul_inv, mul_inv,
      inv_inv, mul_comm]

/-- **Strong law for the jumps of a Poisson process** (LIBC B2 (i)). `N` is Poisson on `(0,∞) × X` with intensity `dv ⊗ ν`, and `D > 0`
has `ν(D > δ) = K δ^{-β}` for all `δ > 0`. Almost surely, for all `S`: `K⁻¹ δ^β #{(v,x) : v ≤ s, D x > δ} → s` as `δ ↓ 0`, uniformly in
`s ≤ S`; the counts are finite. -/
theorem strongLaw (hN : IsPoisson N (leb.prod ν) P) (hK : 0 < K) (hβ : 0 < β) {D : X → ℝ} (hD : Measurable D) (hD0 : ∀ x, 0 < D x)
    (hν : ∀ δ, 0 < δ → ν {x | δ < D x} = ENNReal.ofReal (K * δ ^ (-β))) :
    ∀ᵐ ω ∂P, (∀ δ, 0 < δ → ∀ s : ℝ≥0, N ω (Iic s ×ˢ {x | δ < D x}) ≠ ⊤) ∧
      ∀ S : ℝ≥0, TendstoUniformlyOn (fun (δ : ℝ) (s : ℝ≥0) => K⁻¹ * δ ^ β * (N ω (Iic s ×ˢ {x | δ < D x})).toReal) (fun s => (s : ℝ))
        (𝓝[>] 0) (Iic S) := by
  have : SigmaFinite ν := by
    refine ⟨⟨⟨fun n : ℕ => {x | 1 / ((n : ℝ) + 1) < D x}, fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
    · rw [hν _ (by positivity)]; exact ENNReal.ofReal_lt_top
    · exact eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_one_div_lt (hD0 x))
  exact strongLaw_sets hN hK hβ (A := fun δ => {x | δ < D x}) (fun δ _ => measurableSet_lt measurable_const hD)
    (fun δ δ' _ h x hx => lt_of_le_of_lt h hx) hν

/-- `strongLaw` with the supremum: `sup_{s ≤ S} |K⁻¹ δ^β #{(v,x) : v ≤ s, D x > δ} - s| → 0` as `δ ↓ 0`, for all `S`, almost surely. The
supremum is taken in `[0,∞]`, so nothing is hidden in it. -/
theorem strongLaw_iSup (hN : IsPoisson N (leb.prod ν) P) (hK : 0 < K) (hβ : 0 < β) {D : X → ℝ} (hD : Measurable D)
    (hD0 : ∀ x, 0 < D x) (hν : ∀ δ, 0 < δ → ν {x | δ < D x} = ENNReal.ofReal (K * δ ^ (-β))) :
    ∀ᵐ ω ∂P, ∀ S : ℝ≥0, Tendsto (fun δ : ℝ => ⨆ s ∈ Iic S,
      ENNReal.ofReal |K⁻¹ * δ ^ β * (N ω (Iic s ×ˢ {x | δ < D x})).toReal - s|) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [strongLaw hN hK hβ hD hD0 hν] with ω hω S
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hr1 : 0 < r := ENNReal.ofReal_pos.1 hr.1
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hω.2 S) r hr1] with δ hδ
  refine iSup₂_le fun s hs => (ENNReal.ofReal_le_ofReal ?_).trans hr.2.le
  have := (hδ s hs).le
  rwa [dist_comm, Real.dist_eq] at this

/-- The strong law for a size `D` with values in `[0,∞]` (areas, lengths; `D = 0` and `D = ∞` are allowed on null sets or not at all),
for the counts with `D > δ` and for the counts with `D ≥ δ`. -/
theorem strongLaw_ennreal [SFinite ν] (hN : IsPoisson N (leb.prod ν) P) (hK : 0 < K) (hβ : 0 < β) {D : X → ℝ≥0∞} (hD : Measurable D)
    (hν : ∀ δ : ℝ, 0 < δ → ν {x | ENNReal.ofReal δ < D x} = ENNReal.ofReal (K * δ ^ (-β))) :
    ∀ᵐ ω ∂P, ∀ S : ℝ≥0,
      TendstoUniformlyOn (fun (δ : ℝ) (s : ℝ≥0) => K⁻¹ * δ ^ β * (N ω (Iic s ×ˢ {x | ENNReal.ofReal δ < D x})).toReal)
        (fun s => (s : ℝ)) (𝓝[>] 0) (Iic S) ∧
      TendstoUniformlyOn (fun (δ : ℝ) (s : ℝ≥0) => K⁻¹ * δ ^ β * (N ω (Iic s ×ˢ {x | ENNReal.ofReal δ ≤ D x})).toReal)
        (fun s => (s : ℝ)) (𝓝[>] 0) (Iic S) := by
  have hge : ∀ δ : ℝ, 0 < δ → ν {x | ENNReal.ofReal δ ≤ D x} = ENNReal.ofReal (K * δ ^ (-β)) := by
    intro δ hδ
    refine le_antisymm ?_ ((hν δ hδ).symm.le.trans (measure_mono fun x hx => (show ENNReal.ofReal δ < D x from hx).le))
    have hc : Tendsto (fun a : ℝ => ENNReal.ofReal (K * a ^ (-β))) (𝓝[<] δ) (𝓝 (ENNReal.ofReal (K * δ ^ (-β)))) :=
      ((ENNReal.continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_rpow_const δ (-β) (Or.inl hδ.ne')).const_mul K)).tendsto).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsLT hδ] with a ha
    rw [← hν a ha.1]
    exact measure_mono fun x hx => lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hδ).2 ha.2) hx
  filter_upwards [strongLaw_sets hN hK hβ (A := fun δ => {x | ENNReal.ofReal δ < D x}) (fun δ _ => measurableSet_lt measurable_const hD)
      (fun δ δ' _ h x hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hx) hν,
    strongLaw_sets hN hK hβ (A := fun δ => {x | ENNReal.ofReal δ ≤ D x}) (fun δ _ => measurableSet_le measurable_const hD)
      (fun δ δ' _ h x hx => le_trans (ENNReal.ofReal_le_ofReal h) hx) hge] with ω h1 h2 S
  exact ⟨h1.2 S, h2.2 S⟩

end MoT.S04C0
