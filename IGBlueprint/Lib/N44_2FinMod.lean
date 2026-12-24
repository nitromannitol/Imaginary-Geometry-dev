import IGBlueprint.Lib.N44_2FinClk
import IGBlueprint.Lib.N44_2FinKol

/-!
# Node 44.2, step `EdgeStep`: the tested means are continuous along the path

`label_cont`: before the path leaves a disc far below `z`, the conditional means of the bump at `z` at the observed times are the values of
one continuous function of the capacity.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin InteractingSLE

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω}
  {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}

theorem Kn.mono {𝓜 : MeasurableSpace Ω} {E E' : Set Ω} {f m v : Ω → ℝ} (h : @Kn Ω mΩ P 𝓜 E f m v) (hE : E' ⊆ E) :
    @Kn Ω mΩ P 𝓜 E' f m v := fun l => (h l).mono fun _ h1 h2 => h1 (hE h2)

theorem Kn.congr {𝓜 : MeasurableSpace Ω} {E : Set Ω} {f m m' v : Ω → ℝ} (h : @Kn Ω mΩ P 𝓜 E f m v) (hm : ∀ᵐ ω ∂P, ω ∈ E → m' ω = m ω) :
    @Kn Ω mΩ P 𝓜 E f m' v := fun l => (h l).mp (hm.mono fun _ h1 h2 h3 => by rw [h1 h3]; exact h2 h3)

theorem fourth_lim {C c0 : ℝ} (hc0 : 0 ≤ c0) :
    Tendsto (fun n : ℕ => ((⌈((n : ℝ) + 1) * c0⌉₊ : ℝ≥0∞) + 1) * ENNReal.ofReal (6 * (C / ((n : ℝ) + 1)) ^ 2)) atTop (𝓝 0) := by
  have h1 : ∀ n : ℕ, ((⌈((n : ℝ) + 1) * c0⌉₊ : ℝ≥0∞) + 1) * ENNReal.ofReal (6 * (C / ((n : ℝ) + 1)) ^ 2) ≤
      ENNReal.ofReal (6 * C ^ 2 * (c0 + 2) * (1 / ((n : ℝ) + 1))) := fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e : ((⌈((n : ℝ) + 1) * c0⌉₊ : ℝ≥0∞) + 1) = ENNReal.ofReal ((⌈((n : ℝ) + 1) * c0⌉₊ : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [e, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (⌈((n : ℝ) + 1) * c0⌉₊ : ℝ) + 1 ≤ ((n : ℝ) + 1) * (c0 + 2) := by
      have := (Nat.ceil_lt_add_one (mul_nonneg hn.le hc0)).le
      nlinarith
    calc _ ≤ ((n : ℝ) + 1) * (c0 + 2) * (6 * (C / ((n : ℝ) + 1)) ^ 2) := by gcongr
      _ = _ := by field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) h1
  have h3 := ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (6 * C ^ 2 * (c0 + 2)))
  simpa using h3

/-- A bounded clock reading: the ceiling at the scale `1 / (n + 1)`. -/
def cl (n : ℕ) (c : ℝ) : ℝ≥0 := (⌈((n : ℝ) + 1) * c⌉₊ : ℝ≥0) / ((n : ℝ≥0) + 1)

theorem cl_meas (n : ℕ) : Measurable (cl n) := by
  unfold cl
  have h1 : Measurable fun c : ℝ => ⌈((n : ℝ) + 1) * c⌉₊ := Nat.measurable_ceil.comp (measurable_const_mul _)
  exact ((measurable_from_nat (f := fun m : ℕ => (m : ℝ≥0))).comp h1).div_const _

theorem cl_le {n : ℕ} {c : ℝ} (hc : 0 ≤ c) : c ≤ cl n c ∧ (cl n c : ℝ) ≤ c + 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : (cl n c : ℝ) = (⌈((n : ℝ) + 1) * c⌉₊ : ℝ) / ((n : ℝ) + 1) := by unfold cl; push_cast; rfl
  rw [e]
  constructor
  · rw [le_div_iff₀ hn]; linarith [Nat.le_ceil (((n : ℝ) + 1) * c)]
  · have e2 : (c + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * c + 1 := by field_simp
    rw [div_le_iff₀ hn, e2]
    linarith [(Nat.ceil_lt_add_one (mul_nonneg hn.le hc)).le]

theorem cl_lim {c : ℝ≥0} : Tendsto (fun n => cl n c) atTop (𝓝 c) := by
  rw [← NNReal.tendsto_coe]
  have h1 : Tendsto (fun n : ℕ => (c : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (c + 0)) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => (cl_le c.2).1) fun n => (cl_le c.2).2

theorem label_cont [IsProbabilityMeasure P] (h : Lab P 𝒢 B τ X) {z : ℂ} (hz : 50 ≤ z.im) {f0 : Ω → ℝ} (hf : MemLp f0 2 P) {M : ℕ → Ω → ℝ}
    {L : ℝ} (hL0 : 0 ≤ L) (hK : ∀ i, Kn P (𝒢 i) (B i ∩ {ω | ∀ s ≤ τ i ω, ‖(X ω).η s‖ < z.im / 49}) f0 (M i) fun ω => bv (X ω) z (τ i ω))
    (hL : ∀ i ω, ω ∈ B i → (∀ s ≤ τ i ω, ‖(X ω).η s‖ < z.im / 49) → |M i ω| ≤ L) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun r => Y r ω) ∧
      ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → (∀ s ≤ τ i ω, ‖(X ω).η s‖ ≤ z.im / 50) → Y ((X ω).cap (τ i ω)) ω = M i ω := by
  classical
  set A : Ω → ℝ≥0 → Prop := fun ω t => ∀ s ≤ t, ‖(X ω).η s‖ < z.im / 49 with hAd
  have hA : Live 𝒢 B τ A := h.live_disc _
  set V : Ω → ℝ≥0 → ℝ := fun ω t => bv (X ω) z t with hV
  have hρ : 0 ≤ z.im / 50 := by linarith
  have h49 : 1 ≤ z.im / 49 := by linarith
  have hbw := ball_win (z := z) (by linarith)
  set C : ℝ := 2 * N29_4Fin.mass ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  -- the energies
  have hinc : ∀ ω (s t : ℝ≥0), s ≤ t → A ω t → 0 ≤ V ω s - V ω t ∧ V ω s - V ω t ≤ C * (((X ω).cap t : ℝ) - (X ω).cap s) := fun ω s t hst ht =>
    var_inc (z := z) (h.val ω) h49 (fun u hu => (ht u hu).le) hst (by linarith)
  have hV0 : ∀ ω t, 0 ≤ V ω t := fun ω t =>
    LocalSets.zeroGFFTestCov_self_nonneg (isOpen_ext (h.val ω) t) (ext_sub (h.val ω) t) (tst z hbw)
  set K0 : ℝ := greenCov QuantumZipper.H (GFF.bumpFun z 1) (GFF.bumpFun z 1) with hK0
  have hVK : ∀ ω t, |V ω t| ≤ K0 := fun ω t => by
    rw [abs_of_nonneg (hV0 ω t)]
    exact LocalSets.zeroGFFTestCov_mono (isOpen_ext (h.val ω) t) QuantumZipper.isOpen_H (ext_sub (h.val ω) t) subset_rfl (tst z hbw)
  have hVr : ∀ ω t, A ω t → Tendsto (V ω) (𝓝[>] t) (𝓝 (V ω t)) := fun ω t ht => by
    have h1 : Tendsto (fun s => V ω t - C * (((X ω).cap s : ℝ) - (X ω).cap t)) (𝓝[>] t) (𝓝 (V ω t)) := by
      have h2 : Continuous fun s => V ω t - C * (((X ω).cap s : ℝ) - (X ω).cap t) :=
        continuous_const.sub (continuous_const.mul ((NNReal.continuous_coe.comp (cap_cont (h.val ω))).sub continuous_const))
      have h3 := h2.tendsto t
      rw [sub_self, mul_zero, sub_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [hA.right ω t ht, self_mem_nhdsWithin] with s hs hs'
      linarith [(hinc ω t s (le_of_lt hs') hs).2]
    · filter_upwards [hA.right ω t ht, self_mem_nhdsWithin] with s hs hs'
      linarith [(hinc ω t s (le_of_lt hs') hs).1]
  -- the clock
  set S : ℝ≥0 → Ω → ℝ≥0 := fun r ω => Sr (X ω) (z.im / 50) r with hSd
  have hS : ∀ r, Stp 𝒢 B τ (S r) := fun r => h.stpSr hρ r
  have hAS : ∀ r ω, A ω (S r ω) := fun r ω s hs => ((Sr_mem (h.val ω) hρ).1 s hs).trans_lt (by linarith)
  have hlim := fun r => Kn.lim h (hS r) hA hf (fun ω t _ => hV0 ω t) hVr hK
  set ξ : ℝ≥0 → Ω → ℝ := fun r ω => max (-L) (min L (condExp (gs (hS r)) P f0 ω)) with hξ
  have hξb : ∀ r ω, |ξ r ω| ≤ L := fun r ω => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hξe : ∀ r, ∀ᵐ ω ∂P, ξ r ω = condExp (gs (hS r)) P f0 ω := fun r => by
    obtain ⟨-, ns, hns, h1⟩ := hlim r
    filter_upwards [h1] with ω h2
    have h3 : |condExp (gs (hS r)) P f0 ω| ≤ L := by
      refine le_of_tendsto (h2 (hAS r ω)).abs ?_
      have h4 := (tendsto_comap_iff.1 ((fst_tendsto h (S := S r) ω).mono_right inf_le_left)).eventually (hA.right ω _ (hAS r ω))
      filter_upwards [hns.tendsto_atTop.eventually h4, hns.tendsto_atTop.eventually (fst_ev h (S := S r) ω)] with n h5 h6
      exact hL _ ω h6.2.1.1 h5
    simp only [hξ]
    rw [min_eq_right (abs_le.1 h3).2, max_eq_right (abs_le.1 h3).1]
  have hkn : ∀ r, Kn P (gs (hS r)) univ f0 (ξ r) fun ω => V ω (S r ω) := fun r =>
    ((hlim r).1.congr ((hξe r).mono fun _ h1 _ => h1)).mono fun ω _ => hAS r ω
  have hξm : ∀ r, AEMeasurable (ξ r) P := fun r => by
    have h1 : Measurable (condExp (gs (hS r)) P f0) := (stronglyMeasurable_condExp.mono (h.gs_le (hS r))).measurable
    exact (measurable_const.max (measurable_const.min h1)).aemeasurable
  obtain ⟨Y, hYm, hYe, hYc⟩ := exists_cont_mod (P := P) (ξ := ξ) (L := L) (κ := 6 * C ^ 2) hξm hξb (by positivity) (by
    intro r r' hrr
    have h1 := Kn.fourth hf.1 (hkn r) (hkn r') (h.gs_le _) (h.gs_le _) (@MeasurableSet.univ _ (gs (hS r)))
      (fun D hD _ => Seen.later (hS r') (fun ω => Sr_mono (h.val ω) hρ hrr) hD) (K := max (2 * L) K0) (c := C * ((r' : ℝ) - r))
      (mul_nonneg hC0 (sub_nonneg.2 (NNReal.coe_le_coe.2 hrr)))
      (fun ω _ => ⟨((abs_sub _ _).trans (by linarith [hξb r ω, hξb r' ω])).trans (le_max_left _ _), (hVK ω _).trans (le_max_right _ _)⟩)
      (fun ω _ => by
        obtain ⟨h2, h3⟩ := hinc ω _ _ (Sr_mono (h.val ω) hρ hrr) (hAS r' ω)
        exact ⟨h2, h3.trans (mul_le_mul_of_nonneg_left (Sr_cap (h.val ω) hρ hrr) hC0)⟩)
    simp only [Measure.restrict_univ, probReal_univ, mul_one] at h1
    linarith)
  refine ⟨Y, hYc, ae_all_iff.2 fun i => ?_⟩
  -- comparison with the mean at the `i`-th time
  set E : Set Ω := B i ∩ {ω | ∀ s ≤ τ i ω, ‖(X ω).η s‖ ≤ z.im / 50} with hE
  have hEg : MeasurableSet[𝒢 i] E := h.cdisc i _
  have hEm := h.le i _ hEg
  have hEA : E ⊆ B i ∩ {ω | A ω (τ i ω)} := fun ω hω => ⟨hω.1, fun s hs => (hω.2 s hs).trans_lt (by linarith)⟩
  have hKE : Kn P (𝒢 i) E f0 (M i) fun ω => V ω (τ i ω) := (hK i).mono hEA
  set c : Ω → ℝ≥0 := fun ω => (X ω).cap (τ i ω) with hcd
  set N : ℕ → Ω → ℕ := fun n ω => ⌈((n : ℝ) + 1) * c ω⌉₊ with hN
  have hcm : AEMeasurable (fun ω => (c ω : ℝ)) (P.restrict E) := by
    refine ⟨_, (h.cap i).mono (h.le i) le_rfl, (ae_restrict_iff' hEm).2 (ae_of_all _ fun ω hω => ?_)⟩
    rw [indicator_of_mem hω.1]
  have hMm : AEMeasurable (M i) (P.restrict E) := by
    obtain ⟨g, hg, hg'⟩ := (hKE.meas hEg).1
    refine ⟨g, hg.measurable.mono (h.le i) le_rfl, (ae_restrict_iff' hEm).2 (hg'.mono fun ω h1 h2 => ?_)⟩
    rw [← h1, indicator_of_mem h2]
  -- one cell of the partition of the capacities
  have cell : ∀ n m : ℕ, ∫⁻ ω in E ∩ {ω | N n ω = m}, ENNReal.ofReal ((Y (cl n (c ω)) ω - M i ω) ^ 4) ∂P ≤
      ENNReal.ofReal (6 * (C / ((n : ℝ) + 1)) ^ 2) := fun n m => by
    set D : Set Ω := E ∩ {ω | N n ω = m} with hD
    have hDg : MeasurableSet[𝒢 i] D := by
      have h1 := h.capLe i {x : ℝ | ⌈((n : ℝ) + 1) * x⌉₊ = m} (Nat.measurable_ceil.comp (measurable_const_mul _) (measurableSet_singleton m))
      have e : D = E ∩ (B i ∩ {ω | ((X ω).cap (τ i ω) : ℝ) ∈ {x : ℝ | ⌈((n : ℝ) + 1) * x⌉₊ = m}}) := by
        ext ω; simp only [hD, hE, mem_inter_iff, mem_ofPred_eq]; tauto
      rw [e]; exact @MeasurableSet.inter _ (𝒢 i) _ _ hEg h1
    have hDm := h.le i _ hDg
    set r : ℝ≥0 := (m : ℝ≥0) / ((n : ℝ≥0) + 1) with hr
    have hcl : ∀ ω ∈ D, cl n (c ω) = r := fun ω hω => by
      have : ⌈((n : ℝ) + 1) * c ω⌉₊ = m := hω.2
      unfold cl; rw [this]
    have hle : ∀ ω ∈ D, τ i ω ≤ S r ω ∧ (r : ℝ) - c ω ≤ 1 / ((n : ℝ) + 1) := fun ω hω => by
      have h1 := cl_le (n := n) (c ω).2
      rw [NNReal.val_eq_coe, hcl ω hω] at h1
      exact ⟨(le_Sr (h.val ω) hρ).2 ⟨hω.1.2, NNReal.coe_le_coe.1 h1.1⟩, by linarith [h1.2]⟩
    have h4 := Kn.fourth hf.1 (hKE.mono (inter_subset_left : D ⊆ E)) ((hkn r).mono (subset_univ D)) (h.le i) (h.gs_le _) hDg
      (fun D' hD' hsub j => by
        have e : D' ∩ past B τ (S r) j = (D' ∩ B i ∩ (B j ∩ {ω | τ i ω < τ j ω})) ∩ past B τ (S r) j := by
          ext ω
          simp only [past, mem_inter_iff, mem_ofPred_eq]
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨⟨⟨h1, (hsub h1).1.1⟩, h2, (hle ω (hsub h1)).1.trans_lt h3⟩, h2, h3⟩
          · rintro ⟨⟨⟨h1, -⟩, -⟩, h2⟩; exact ⟨h1, h2⟩
        rw [e]
        exact @MeasurableSet.inter _ (𝒢 j) _ _ (h.nest i j _ hD') (hS r j))
      (K := max (2 * L) K0) (c := C / ((n : ℝ) + 1)) (by positivity)
      (fun ω hω => ⟨((abs_sub _ _).trans (by linarith [hξb r ω, hL i ω hω.1.1 (hEA hω.1).2])).trans (le_max_left _ _),
        (hVK ω _).trans (le_max_right _ _)⟩)
      (fun ω hω => by
        obtain ⟨h2, h3⟩ := hinc ω _ _ (hle ω hω).1 (hAS r ω)
        refine ⟨h2, h3.trans ?_⟩
        have h5 : ((X ω).cap (S r ω) : ℝ) ≤ r := NNReal.coe_le_coe.2 (Sr_mem (h.val ω) hρ).2
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (by linarith [(hle ω hω).2]) hC0)
    have hint : Integrable (fun ω => (ξ r ω - M i ω) ^ 4) (P.restrict D) := by
      refine Integrable.of_bound (((hξm r).mono_measure Measure.restrict_le_self).sub
        (hMm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)) |>.pow_const 4).aestronglyMeasurable ((2 * L) ^ 4)
        ((ae_restrict_iff' hDm).2 (ae_of_all _ fun ω hω => ?_))
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 4
      linarith [hξb r ω, hL i ω hω.1.1 (hEA hω.1).2]
    have h5 : ∫⁻ ω in D, ENNReal.ofReal ((Y (cl n (c ω)) ω - M i ω) ^ 4) ∂P = ∫⁻ ω in D, ENNReal.ofReal ((ξ r ω - M i ω) ^ 4) ∂P := by
      refine lintegral_congr_ae ((ae_restrict_iff' hDm).2 ((hYe r).mono fun ω h1 h2 => ?_))
      show ENNReal.ofReal _ = _
      rw [hcl ω h2, h1]
    rw [h5, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => by positivity)]
    refine ENNReal.ofReal_le_ofReal (h4.trans ?_)
    exact mul_le_of_le_one_right (by positivity) measureReal_le_one
  set c0 : ℝ := (z.im / 50) ^ 2 / 2 with hc0
  have hcb : ∀ ω ∈ E, (c ω : ℝ) ≤ c0 := fun ω hω => by
    have := two_cap_le (h.val ω) (M := z.im / 50) (by linarith) hω.2
    rw [hc0]; show ((X ω).cap (τ i ω) : ℝ) ≤ _; linarith
  have tot : ∀ n : ℕ, ∫⁻ ω in E, ENNReal.ofReal ((Y (cl n (c ω)) ω - M i ω) ^ 4) ∂P ≤
      ((⌈((n : ℝ) + 1) * c0⌉₊ : ℝ≥0∞) + 1) * ENNReal.ofReal (6 * (C / ((n : ℝ) + 1)) ^ 2) := fun n => by
    have e : E ⊆ ⋃ m : Fin (⌈((n : ℝ) + 1) * c0⌉₊ + 1), E ∩ {ω | N n ω = m} := fun ω hω => by
      refine mem_iUnion.2 ⟨⟨N n ω, Nat.lt_succ_of_le (Nat.ceil_le_ceil ?_)⟩, hω, rfl⟩
      exact mul_le_mul_of_nonneg_left (hcb ω hω) (by positivity)
    refine (lintegral_mono_set e).trans ((lintegral_iUnion_le _ _).trans ?_)
    rw [tsum_fintype]
    refine (Finset.sum_le_sum (s := Finset.univ) fun (m : Fin (⌈((n : ℝ) + 1) * c0⌉₊ + 1)) _ => cell n (m : ℕ)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; exact le_rfl
  have hYj : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal ((Y (cl n (c ω)) ω - M i ω) ^ 4)) (P.restrict E) := fun n => by
    refine (((?_ : AEMeasurable (fun ω => Y (cl n (c ω)) ω) (P.restrict E)).sub hMm).pow_const 4).ennreal_ofReal
    obtain ⟨g, hg, hg'⟩ := hcm
    refine ⟨fun ω => Y (cl n (g ω)) ω, eval_meas hYc hYm ((cl_meas n).comp hg), hg'.mono fun ω h1 => ?_⟩
    exact congrArg (fun x : ℝ => Y (cl n x) ω) h1
  have fat := lintegral_liminf_le' hYj (u := atTop)
  have h0 : liminf (fun n => ∫⁻ ω in E, ENNReal.ofReal ((Y (cl n (c ω)) ω - M i ω) ^ 4) ∂P) atTop = 0 := by
    refine (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (fourth_lim (C := C) (c0 := c0) (by positivity))
      (fun _ => zero_le) tot).liminf_eq
  have h5 : ∀ ω, Tendsto (fun n => ENNReal.ofReal ((Y (cl n (c ω)) ω - M i ω) ^ 4)) atTop (𝓝 (ENNReal.ofReal ((Y (c ω) ω - M i ω) ^ 4))) := fun ω =>
    ENNReal.tendsto_ofReal (((((hYc ω).tendsto _).comp cl_lim).sub_const _).pow 4)
  have h9 : AEMeasurable (fun ω => ENNReal.ofReal ((Y (c ω) ω - M i ω) ^ 4)) (P.restrict E) :=
    aemeasurable_of_tendsto_metrizable_ae atTop hYj (ae_of_all _ h5)
  rw [h0, lintegral_congr fun ω => (h5 ω).liminf_eq, nonpos_iff_eq_zero, lintegral_eq_zero_iff' h9] at fat
  filter_upwards [(ae_restrict_iff' hEm).1 fat] with ω h1 h2 h3
  have h4 := h1 ⟨h2, h3⟩
  have h6 : (Y (c ω) ω - M i ω) ^ 4 ≤ 0 := ENNReal.ofReal_eq_zero.1 h4
  have h7 : Y (c ω) ω - M i ω = 0 := by
    have h8 : (Y (c ω) ω - M i ω) ^ 4 = 0 := le_antisymm h6 (by positivity)
    exact pow_eq_zero_iff (by norm_num) |>.1 h8
  exact sub_eq_zero.1 h7

end IGBlueprint.Lib.N44_2Fin
