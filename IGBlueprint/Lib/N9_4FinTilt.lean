import Mathlib

/-!
# Node 9.4: limits of tilted laws

`Fam3`: the data `T`, `W n`, `B n` on a probability space with densities `T * W n * B n`, where `W n` is
asymptotically independent of every bounded function and `B n` tends to one uniformly.
`Fam3.integrable`: then `T` is integrable. `Fam3.tendsto`: the means under the tilted laws converge to
the means under the tilt by `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N9_4Fin

variable {Ω : Type} [MeasurableSpace Ω]

/-- A family of densities `T * W n * B n`. The condition `up` is tightness under the tilted laws. -/
structure Fam3 (P : Measure Ω) (T : Ω → ℝ) (W B : ℕ → Ω → ℝ) : Prop where
  mT : AEMeasurable T P
  mW : ∀ n, AEMeasurable (W n) P
  mB : ∀ n, AEMeasurable (B n) P
  pT : ∀ᵐ ω ∂P, 0 < T ω
  pW : ∀ n, ∀ᵐ ω ∂P, 0 < W n ω
  one : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᵐ ω ∂P, |B n ω - 1| < ε
  int : ∀ n, Integrable (fun ω => T ω * W n ω * B n ω) P
  pos : ∀ n, 0 < ∫ ω, T ω * W n ω * B n ω ∂P
  low : ∀ ε > 0, ∃ M > 0, ∀ n, P.real {ω | W n ω < 1 / M} ≤ ε
  up : ∀ ε > 0, ∃ M > 0, ∀ᶠ n in atTop, ∃ E, MeasurableSet E ∧ (∀ᵐ ω ∂P, ω ∈ E → T ω ≤ M ∧ W n ω ≤ M) ∧
    ∫ ω in Eᶜ, T ω * W n ω * B n ω ∂P ≤ ε * ∫ ω, T ω * W n ω * B n ω ∂P
  mix : ∀ g : Ω → ℝ, AEMeasurable g P → ∀ D : ℝ, (∀ᵐ ω ∂P, |g ω| ≤ D) → ∀ M : ℝ, 0 < M →
    Tendsto (fun n => ∫ ω, g ω * min (W n ω) M ∂P - (∫ ω, g ω ∂P) * ∫ ω, min (W n ω) M ∂P) atTop (𝓝 0)

namespace Fam3

variable {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℝ} {W B : ℕ → Ω → ℝ}

/-- The total mass. -/
def m (P : Measure Ω) (T : Ω → ℝ) (W B : ℕ → Ω → ℝ) (n : ℕ) : ℝ := ∫ ω, T ω * W n ω * B n ω ∂P

omit [IsProbabilityMeasure P] in
theorem cutW (h : Fam3 P T W B) (n : ℕ) {M : ℝ} (hM : 0 < M) :
    AEMeasurable (fun ω => min (W n ω) M) P ∧ ∀ᵐ ω ∂P, 0 < min (W n ω) M ∧ min (W n ω) M ≤ M :=
  ⟨(h.mW n).min aemeasurable_const, (h.pW n).mono fun _ hω => ⟨lt_min hω hM, min_le_right _ _⟩⟩

omit [IsProbabilityMeasure P] in
theorem cutT (h : Fam3 P T W B) {M : ℝ} (hM : 0 < M) :
    AEMeasurable (fun ω => min (T ω) M) P ∧ ∀ᵐ ω ∂P, 0 < min (T ω) M ∧ min (T ω) M ≤ M :=
  ⟨h.mT.min aemeasurable_const, h.pT.mono fun _ hω => ⟨lt_min hω hM, min_le_right _ _⟩⟩

theorem int_bdd {f : Ω → ℝ} (hf : AEMeasurable f P) {C : ℝ} (hC : ∀ᵐ ω ∂P, 0 < f ω ∧ f ω ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (hC.mono fun ω h => by rw [Real.norm_of_nonneg h.1.le]; exact h.2)

omit [IsProbabilityMeasure P] in
theorem half (h : Fam3 P T W B) : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, 1 / 2 ≤ B n ω ∧ B n ω ≤ 2 := by
  filter_upwards [h.one (1 / 2) (by norm_num)] with n hn
  filter_upwards [hn] with ω hω
  rw [abs_lt] at hω
  constructor <;> linarith

/-- The masses are bounded. -/
theorem mass_le (h : Fam3 P T W B) : ∃ K > 0, ∀ᶠ n in atTop, m P T W B n ≤ K := by
  obtain ⟨M, hM, hu⟩ := h.up (1 / 2) (by norm_num)
  refine ⟨4 * M * M, by positivity, ?_⟩
  filter_upwards [hu, h.half] with n ⟨E, hE, h1, h2⟩ h3
  have h4 := integral_add_compl hE (h.int n)
  have h5 : ∫ ω in E, T ω * W n ω * B n ω ∂P ≤ M * M * 2 := by
    calc ∫ ω in E, T ω * W n ω * B n ω ∂P ≤ ∫ ω in E, M * M * 2 ∂P := by
          refine integral_mono_ae (h.int n).integrableOn (integrable_const _) ((ae_restrict_iff' hE).2 ?_)
          filter_upwards [h1, h3, h.pT, h.pW n] with ω a1 a2 a3 a4 hω
          have b1 := a1 hω
          exact mul_le_mul (mul_le_mul b1.1 b1.2 a4.le hM.le) a2.2 (by linarith [a2.1]) (by positivity)
      _ ≤ M * M * 2 := by
          rw [setIntegral_const, smul_eq_mul]
          exact mul_le_of_le_one_left (by positivity) measureReal_le_one
  unfold m
  linarith

/-- The means of the cut weights are bounded below. -/
theorem low_mean (h : Fam3 P T W B) : ∃ c > 0, ∀ n, c ≤ ∫ ω, min (W n ω) 1 ∂P := by
  obtain ⟨M, hM, hl⟩ := h.low (1 / 2) (by norm_num)
  refine ⟨min (1 / M) 1 * (1 / 2), by positivity, fun n => ?_⟩
  set A := {ω | W n ω < 1 / M} with hA
  have hAn : NullMeasurableSet A P := nullMeasurableSet_lt (h.mW n) aemeasurable_const
  have h1 : 1 / 2 ≤ P.real Aᶜ := by
    rw [probReal_compl_eq_one_sub₀ hAn]; linarith [hl n]
  have h2 : ∫ ω, Aᶜ.indicator (fun _ => min (1 / M) 1) ω ∂P = P.real Aᶜ * min (1 / M) 1 := by
    rw [integral_indicator₀ hAn.compl, setIntegral_const, smul_eq_mul]
  calc min (1 / M) 1 * (1 / 2) ≤ P.real Aᶜ * min (1 / M) 1 := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := h2.symm
    _ ≤ _ := by
      refine integral_mono_ae ((integrable_const _).indicator₀ hAn.compl)
        (int_bdd (h.cutW n one_pos).1 (h.cutW n one_pos).2) ?_
      filter_upwards [(h.cutW n one_pos).2] with ω h3
      by_cases hω : ω ∈ Aᶜ
      · rw [indicator_of_mem hω]
        exact min_le_min_right _ (not_lt.1 hω)
      · rw [indicator_of_notMem hω]; exact h3.1.le

/-- **The density `T` is integrable.** -/
theorem integrable (h : Fam3 P T W B) : Integrable T P := by
  obtain ⟨K, hK, hm⟩ := h.mass_le
  obtain ⟨c, hc, hl⟩ := h.low_mean
  have key : ∀ N : ℕ, 0 < N → ∫ ω, min (T ω) N ∂P ≤ (2 * K + 1) / c := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨m1, m2⟩ := h.cutT hN'
    have hmx := h.mix _ m1 N (m2.mono fun ω hω => by rw [abs_of_pos hω.1]; exact hω.2) 1 one_pos
    obtain ⟨n, h1, h2, h3⟩ := (hm.and (h.half.and (hmx.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))))).exists
    have h4 : ∫ ω, min (T ω) N * min (W n ω) 1 ∂P ≤ 2 * m P T W B n := by
      unfold m
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg ?_ ((h.int n).const_mul 2) ?_
      · filter_upwards [m2, (h.cutW n one_pos).2] with ω a1 a2 using (mul_pos a1.1 a2.1).le
      · filter_upwards [m2, (h.cutW n one_pos).2, h2, h.pT, h.pW n] with ω a1 a2 a3 a4 a5
        have a6 : min (T ω) N * min (W n ω) 1 ≤ T ω * W n ω :=
          mul_le_mul (min_le_left _ _) (min_le_left _ _) a2.1.le a4.le
        have a7 := mul_pos a4 a5
        nlinarith [a3.1]
    have h5 : 0 ≤ ∫ ω, min (T ω) N ∂P := integral_nonneg_of_ae (m2.mono fun ω hω => hω.1.le)
    rw [le_div_iff₀ hc]
    have h6 := mul_le_mul_of_nonneg_left (hl n) h5
    linarith
  -- monotone convergence
  refine ⟨h.mT.aestronglyMeasurable, ?_⟩
  have h1 : ∫⁻ ω, ‖T ω‖ₑ ∂P = ⨆ N : ℕ, ∫⁻ ω, ENNReal.ofReal (min (T ω) (N + 1 : ℕ)) ∂P := by
    rw [← lintegral_iSup' (fun N => (h.mT.min aemeasurable_const).ennreal_ofReal)
      (.of_forall fun ω => fun N N' hNN => ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast Nat.succ_le_succ hNN)))]
    refine lintegral_congr_ae (h.pT.mono fun ω hω => ?_)
    show ‖T ω‖ₑ = _
    rw [Real.enorm_of_nonneg hω.le]
    refine le_antisymm ?_ (iSup_le fun N => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨N, hN⟩ := exists_nat_ge (T ω)
    refine le_iSup_of_le N (ENNReal.ofReal_le_ofReal (le_min le_rfl (hN.trans (by push_cast; linarith))))
  show ∫⁻ ω, ‖T ω‖ₑ ∂P < ⊤
  rw [h1]
  refine lt_of_le_of_lt (iSup_le fun N => ?_) (ENNReal.ofReal_lt_top (r := (2 * K + 1) / c))
  obtain ⟨m1, m2⟩ := h.cutT (M := ((N + 1 : ℕ) : ℝ)) (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal (int_bdd m1 m2) (m2.mono fun ω hω => hω.1.le)]
  exact ENNReal.ofReal_le_ofReal (key _ N.succ_pos)

/-- The cut density approximates `T`. -/
theorem cut_tendsto (h : Fam3 P T W B) : Tendsto (fun N : ℕ => ∫ ω, (T ω - min (T ω) N) ∂P) atTop (𝓝 0) := by
  rw [← integral_zero Ω ℝ (μ := P)]
  refine tendsto_integral_of_dominated_convergence (fun ω => |T ω|)
    (fun N => (h.mT.sub (h.mT.min aemeasurable_const)).aestronglyMeasurable) h.integrable.abs
    (fun N => h.pT.mono fun ω hω => ?_) (h.pT.mono fun ω hω => ?_)
  · have h1 : 0 ≤ min (T ω) N := le_min hω.le (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (min_le_left _ _)), abs_of_pos hω]; linarith
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (T ω)
    filter_upwards [eventually_ge_atTop N] with N' hN'
    rw [min_eq_left (hN.trans (by exact_mod_cast hN')), sub_self]

end Fam3

end IGBlueprint.Lib.N9_4Fin
