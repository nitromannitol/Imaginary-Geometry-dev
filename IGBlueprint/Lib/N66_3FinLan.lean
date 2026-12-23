import IGBlueprint.Lib.N29_8FinDrv
import IGBlueprint.Lib.N29_8FibKnown
import IGBlueprint.Lib.N44_2FinWme
import IGBlueprint.Lib.N44_2FinCor
import IGBlueprint.Lib.N66_3FinLab

/-!
# Node 66.3: the driver and the mass at the edges are known at the observed times

`driver_meas'`: the driver of an adapted path with a strictly increasing capacity is adapted. `left_meas`: a continuous adapted process is known at the
observed times. `mass_meas`: the mass at the edges is read from the force means.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex InteractingSLE InteractingSLE.Ito
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N29_8Fib (dn dn_lt)
open IGBlueprint.Lib.N44_2Fin (Lab labF lab_rc past Go Yc Yc_eq glue hk)
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}

/-- **The driver is adapted.** -/
theorem driver_meas' (hF : F.IsRightContinuous) {X : Ω → HalfPath} (hX : ∀ ω, (X ω).valid)
    (hi : ∀ ω, StrictMono (X ω).cap) (hA : ∀ t, Measurable[F t] fun ω => (X ω).η t)
    {W : Ω → ℝ≥0 → ℝ} (hW : ∀ ω T, ∃ u, Drv (X ω) u (W ω) T) (t : ℝ≥0) : Measurable[F t] fun ω => W ω t := by
  classical
  refine meas_rc hF fun s₀ hs₀ => ?_
  have hη : ∀ s ≤ s₀, ∀ r ≤ s, Measurable[F s₀] fun ω => (X ω).η r := fun s hs r hr =>
    (hA r).mono (F.mono (hr.trans hs)) le_rfl
  have hGm : ∀ s ≤ s₀, ∀ z : ℂ, Measurable[F s₀] fun ω =>
      if z ∈ QH \ Kf (X ω) s then Gf (X ω) s z else 0 := fun s hs z =>
    by
    have h1 := @measurable_Gf Ω (F s₀) X univ s (@MeasurableSet.univ Ω (F s₀)) (fun ω _ => hX ω) (hη s hs) z
    have e : (fun ω => if z ∈ QH \ Kf (X ω) s then Gf (X ω) s z else 0) =
        fun ω => if ω ∈ (univ : Set Ω) ∧ z ∈ QH \ Kf (X ω) s then Gf (X ω) s z else 0 := by
      funext ω; simp only [mem_univ, true_and]
    rw [e]; convert h1
  have hcm : ∀ s ≤ s₀, Measurable[F s₀] fun ω => ((X ω).cap s : ℝ) := fun s hs => by
    have := @measurable_cap Ω (F s₀) X univ s (@MeasurableSet.univ Ω (F s₀)) (fun ω _ => hX ω) (hη s hs)
    simpa using this
  set sn : ℕ → ℝ≥0 := fun n => t + (s₀ - t) / (n + 1) with hsn
  have hsn1 : ∀ n, sn n ≤ s₀ := fun n => by
    have h1 : (s₀ - t) / ((n : ℝ≥0) + 1) ≤ s₀ - t := div_le_self zero_le (by simp)
    calc sn n ≤ t + (s₀ - t) := by simp only [hsn]; gcongr
      _ = s₀ := add_tsub_cancel_of_le hs₀.le
  have hsn2 : ∀ n, t < sn n := fun n => lt_add_of_pos_right t (div_pos (tsub_pos_of_lt hs₀) (by positivity))
  have hsn3 : Tendsto sn atTop (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hsn2⟩
    have h1 : Tendsto (fun n : ℕ => (s₀ - t) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      simpa [div_eq_mul_inv] using this.const_mul (s₀ - t)
    simpa [hsn] using h1.const_add t
  set f : ℕ → ℕ → Ω → ℝ := fun k n ω =>
    ((if ((k : ℝ) : ℂ) * I ∈ QH \ Kf (X ω) t then Gf (X ω) t (((k : ℝ) : ℂ) * I) else 0) -
      2 * (((X ω).cap (sn n) : ℝ) - ((X ω).cap t : ℝ) : ℂ) /
      ((if ((k : ℝ) : ℂ) * I ∈ QH \ Kf (X ω) (sn n) then Gf (X ω) (sn n) (((k : ℝ) : ℂ) * I) else 0) -
        (if ((k : ℝ) : ℂ) * I ∈ QH \ Kf (X ω) t then Gf (X ω) t (((k : ℝ) : ℂ) * I) else 0))).re with hf
  have hfm : ∀ k n, Measurable[F s₀] (f k n) := fun k n => by
    have c1 := Complex.measurable_ofReal.comp (hcm _ (hsn1 n))
    have c2 := Complex.measurable_ofReal.comp (hcm t hs₀.le)
    exact Complex.measurable_re.comp ((hGm t hs₀.le _).sub (((c1.sub c2).const_mul 2).div
      ((hGm _ (hsn1 n) _).sub (hGm t hs₀.le _))))
  have hlim : ∀ ω, ∀ᶠ k : ℕ in atTop, Tendsto (fun n => f k n ω) atTop (𝓝 (W ω t)) := fun ω => by
    obtain ⟨u, hD⟩ := hW ω s₀
    obtain ⟨M, hM⟩ := (isCompact_Icc.image ((hX ω).1.norm)).isBounded.bddAbove (s := (fun s => ‖(X ω).η s‖) '' Icc 0 s₀)
    obtain ⟨K, hK⟩ := exists_nat_gt (max M 0)
    filter_upwards [eventually_ge_atTop (K + 1)] with k hk
    have hk1 : max M 0 < (k : ℝ) := hK.trans_le (by exact_mod_cast (Nat.le_succ K).trans hk)
    have hk0 : 0 < (k : ℝ) := (le_max_right _ _).trans_lt hk1
    have him : (((k : ℝ) : ℂ) * I).im = k := by simp
    have hz : ∀ s ≤ s₀, ((k : ℝ) : ℂ) * I ∈ QH \ Kf (X ω) s := fun s hs =>
      mem_ext (le_max_right M 0) (fun r hr => (hM ⟨r, ⟨zero_le, hr.trans hs⟩, rfl⟩).trans (le_max_left _ _))
        (by rw [him]; exact hk0) (by simpa using hk1)
    have h1 := ((Complex.continuous_re.tendsto _).comp
      (driver_lim hD (hi ω) hs₀ (hz s₀ le_rfl))).comp hsn3
    rw [Complex.ofReal_re] at h1
    refine h1.congr fun n => ?_
    simp only [hf, Function.comp_apply]
    rw [ite_eq_left (hz _ (hsn1 n)), ite_eq_left (hz t hs₀.le)]
  have h1 : ∀ k, Measurable[F s₀] fun ω => limUnder atTop fun n => f k n ω := fun k =>
    @meas_lim Ω (F s₀) _ (hfm k)
  have h2 : (fun ω => W ω t) = fun ω => limUnder atTop fun k => limUnder atTop fun n => f k n ω := by
    funext ω
    refine (Tendsto.limUnder_eq ?_).symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim ω] with k hk using hk.limUnder_eq.symm
  rw [h2]
  exact @meas_lim Ω (F s₀) _ h1

variable {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}

theorem lab_adapted (h : Lab P 𝒢 B τ X) (t : ℝ≥0) : Measurable[labF h t] fun ω => (X ω).η t := fun C hC i => by
  have h1 := @MeasurableSet.inter _ (𝒢 i) _ _ (h.path i t hC) (h.const t i)
  convert h1 using 1
  ext ω
  simp only [mem_inter_iff, mem_preimage]
  refine and_congr_left fun hω => ?_
  rw [indicator_of_mem hω.1, min_eq_left (le_of_lt hω.2)]

/-- **A continuous adapted process is known at the observed times.** -/
theorem left_meas (h : Lab P 𝒢 B τ X) {R : Ω → ℝ≥0 → ℝ} (hR : ∀ t, Measurable[labF h t] fun ω => R ω t) (hc : ∀ ω, Continuous (R ω)) {r₀ : ℝ}
    (h0 : ∀ ω, R ω 0 = r₀) (i : ℕ) : Measurable[𝒢 i] ((B i).indicator fun ω => R ω (τ i ω)) := by
  -- the values at the dyadic times before the observed time
  have hv : ∀ n k : ℕ, Measurable[𝒢 i] ((past B τ (fun _ => (k : ℝ≥0) / 2 ^ n) i).indicator fun ω => R ω ((k : ℝ≥0) / 2 ^ n)) := fun n k => by
    refine ind_rdb fun C hC => ?_
    rw [inter_comm]
    exact hR _ hC i
  have hE : ∀ n k : ℕ, MeasurableSet[𝒢 i] {ω | dn n (τ i ω) = k} := fun n k => by
    have h1 : Measurable fun c : ℝ≥0 => dn n (c : ℝ) := by
      unfold dn
      exact (measurable_from_top (f := fun m : ℕ => m - 1)).comp (Nat.measurable_ceil.comp (measurable_subtype_coe.mul_const _))
    exact (h1.comp (h.time i)) (measurableSet_singleton k)
  have hn : ∀ n : ℕ, Measurable[𝒢 i] ((Go B τ i).indicator fun ω => R ω ((dn n (τ i ω) : ℝ≥0) / 2 ^ n)) := fun n => by
    refine @glue Ω (𝒢 i) (Go B τ i) (h.go i) (fun k => {ω | dn n (τ i ω) = k}) (hE n) _ _ (hv n) (fun k ω hω hk => ?_) fun ω _ => ⟨_, rfl⟩
    have hk : dn n (τ i ω) = k := hk
    have h2 : 0 < (τ i ω : ℝ) := NNReal.coe_pos.2 hω.2
    rw [hk, indicator_of_mem]
    refine ⟨hω.1, ?_⟩
    have h3 := (dn_lt (n := n) h2).1
    rw [hk] at h3
    show (k : ℝ≥0) / 2 ^ n < τ i ω
    rw [← NNReal.coe_lt_coe]; push_cast; exact h3
  have hl : Measurable[𝒢 i] ((Go B τ i).indicator fun ω => R ω (τ i ω)) := by
    refine @measurable_of_tendsto_metrizable _ _ (𝒢 i) _ _ _ _ _ _ hn (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ Go B τ i
    swap
    · simp only [indicator_of_notMem hω]; exact tendsto_const_nhds
    simp only [indicator_of_mem hω]
    have h2 : 0 < (τ i ω : ℝ) := NNReal.coe_pos.2 hω.2
    refine ((hc ω).tendsto _).comp (NNReal.tendsto_coe.1 ?_)
    have h3 : Tendsto (fun n : ℕ => (τ i ω : ℝ) - 1 / 2 ^ n) atTop (𝓝 ((τ i ω : ℝ) - 0)) := by
      refine tendsto_const_nhds.sub ?_
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
    rw [sub_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds (fun n => ?_) fun n => ?_
    · have := (dn_lt (n := n) h2).2
      push_cast; linarith
    · have := (dn_lt (n := n) h2).1
      push_cast; exact this.le
  have e : ((B i).indicator fun ω => R ω (τ i ω)) = fun ω => (Go B τ i).indicator (fun ω => R ω (τ i ω)) ω + (B i ∩ (Go B τ i)ᶜ).indicator (fun _ => r₀) ω := by
    funext ω
    by_cases hB : ω ∈ B i
    · by_cases hG : ω ∈ Go B τ i
      · rw [indicator_of_mem hB, indicator_of_mem hG, indicator_of_notMem (fun h => h.2 hG : ω ∉ B i ∩ (Go B τ i)ᶜ), add_zero]
      · have h2 : τ i ω = 0 := le_antisymm (not_lt.1 fun h' => hG ⟨hB, h'⟩) bot_le
        rw [indicator_of_mem hB, indicator_of_notMem hG, indicator_of_mem (show ω ∈ B i ∩ (Go B τ i)ᶜ from ⟨hB, hG⟩), zero_add, h2, h0]
    · rw [indicator_of_notMem hB, indicator_of_notMem (fun h => hB h.1 : ω ∉ Go B τ i), indicator_of_notMem (fun h => hB h.1 : ω ∉ B i ∩ (Go B τ i)ᶜ), add_zero]
  rw [e]
  refine hl.add (ind_rdb fun C _ => ?_)
  exact @MeasurableSet.inter _ (𝒢 i) _ _ (@MeasurableSet.inter _ (𝒢 i) _ _ (h.here i) (@MeasurableSet.compl _ _ (𝒢 i) (h.go i))) (@MeasurableSet.const _ (𝒢 i) (r₀ ∈ C))

/-- **The driver is known at the observed times.** -/
theorem drv_lab (h : Lab P 𝒢 B τ X) (hs : ∀ ω, StrictMono (X ω).cap) {W : Ω → ℝ≥0 → ℝ} (hW : ∀ ω T, ∃ u, Drv (X ω) u (W ω) T)
    (hc : ∀ ω, Continuous (W ω)) (h0 : ∀ ω, W ω 0 = 0) (i : ℕ) : Measurable[𝒢 i] ((B i).indicator fun ω => W ω (τ i ω)) :=
  left_meas h (driver_meas' (lab_rc h) h.val hs (lab_adapted h) hW) hc h0 i

end IGBlueprint.Lib.N66_3Fin
