import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N29_1W
import Mathlib

/-! Measurable reading of a random proper line at random times: its value, the time at which it
passes a measured point, and the lifted secant between two measured times. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_8

open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ → ℂ}

/-- A continuous process measurable at rational times can be read at a measurable time. -/
theorem aemeasurable_at (hc : ∀ᵐ x ∂P, Continuous (f x))
    (hq : ∀ q : ℚ, AEMeasurable (fun x => f x q) P) {u : Ω → ℝ} (hu : AEMeasurable u P) :
    AEMeasurable (fun x => f x (u x)) P := by
  have hall : ∀ᵐ x ∂P, ∀ q : ℚ, f x q = (hq q).mk _ x :=
    ae_all_iff.2 fun q => (hq q).ae_eq_mk
  set u' := hu.mk u with hu'
  let r : ℕ → ℤ → ℚ := fun n k => (k : ℚ) / (n+1)
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun (n : ℕ) x => (hq (r n ⌊((n:ℝ)+1) * u' x⌋)).mk _ x) (fun n => ?_) ?_
  · have h1 : Measurable fun p : Ω × ℤ => (hq (r n p.2)).mk _ p.1 :=
      measurable_from_prod_countable_left fun k => (hq (r n k)).measurable_mk
    have h2 : Measurable fun x => ⌊((n:ℝ)+1) * u' x⌋ :=
      Int.measurable_floor.comp (hu.measurable_mk.const_mul _)
    exact (h1.comp (measurable_id.prodMk h2)).aemeasurable
  · filter_upwards [hc, hall, hu.ae_eq_mk] with x h1 h2 h3
    have ht : Tendsto (fun n : ℕ => ((r n ⌊((n:ℝ)+1) * u' x⌋ : ℚ) : ℝ)) atTop (𝓝 (u x)) := by
      have hlow : Tendsto (fun n : ℕ => u x - 1/((n:ℝ)+1)) atTop (𝓝 (u x)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (u x)
      have key : ∀ n : ℕ, ((r n ⌊((n:ℝ)+1) * u' x⌋ : ℚ) : ℝ)
          = (⌊((n:ℝ)+1) * u x⌋ : ℝ) / ((n:ℝ)+1) := by
        intro n
        rw [h3]
        simp [r, u']
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow (tendsto_const_nhds (x := u x))
        (fun n => ?_) (fun n => ?_)
      · have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
        rw [key, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]
        nlinarith [Int.lt_floor_add_one (((n:ℝ)+1) * u x)]
      · have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
        rw [key, div_le_iff₀ hn]
        nlinarith [Int.floor_le (((n:ℝ)+1) * u x)]
    exact ((h1.tendsto (u x)).comp ht).congr fun n => h2 _

/-- A proper line is a closed embedding. -/
theorem isClosedEmbedding_line {g : ℝ → ℂ} (hg : N29_1.ProperLine g) : IsClosedEmbedding g := by
  have hcc : Tendsto g (cocompact ℝ) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded,
      cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · refine tendsto_atTop_mono (fun t => ?_) (tendsto_neg_atBot_atTop.comp hg.lo)
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    · exact tendsto_atTop_mono (fun t => Complex.re_le_norm _) hg.hi
  have hp : IsProperMap g := isProperMap_iff_tendsto_cocompact.2 ⟨hg.cont, hcc⟩
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap hg.cont hg.inj hp.isClosedMap

/-- The time at which a random proper line passes through a measured point. -/
theorem exists_time (hl : ∀ᵐ x ∂P, N29_1.ProperLine (f x))
    (hq : ∀ q : ℚ, AEMeasurable (fun x => f x q) P) {w : Ω → ℂ} (hw : AEMeasurable w P) :
    ∃ T : Ω → ℝ, AEMeasurable T P ∧ ∀ᵐ x ∂P, ∀ t, f x t = w x → T x = t := by
  classical
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let g : ℕ → Ω → ℂ := fun k => (hq (e k)).mk _
  have hg : ∀ k, Measurable (g k) := fun k => (hq (e k)).measurable_mk
  have hall : ∀ᵐ x ∂P, ∀ k, f x (e k) = g k x := ae_all_iff.2 fun k => (hq (e k)).ae_eq_mk
  set w' := hw.mk w with hw'
  let Q : ℕ → Ω → ℕ → Prop := fun n x k => ‖g k x - w' x‖ < 1/((n:ℝ)+1)
  let R : ℕ → Ω → ℕ → Prop := fun n x k => Q n x k ∨ ∀ j, ¬ Q n x j
  have hQ : ∀ n k, MeasurableSet {x | Q n x k} := fun n k =>
    measurableSet_lt ((hg k).sub hw.measurable_mk).norm measurable_const
  have hR : ∀ n k, MeasurableSet {x | R n x k} := by
    intro n k
    have : {x | R n x k} = {x | Q n x k} ∪ ⋂ j, {x | Q n x j}ᶜ := by
      ext x
      simp [R]
    rw [this]
    exact (hQ n k).union (MeasurableSet.iInter fun j => (hQ n j).compl)
  have hex : ∀ n x, ∃ k, R n x k := by
    intro n x
    by_cases h : ∃ k, Q n x k
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  let K : ℕ → Ω → ℕ := fun n x => Nat.find (hex n x)
  have hK : ∀ n, Measurable (K n) := fun n => measurable_find (hex n) (hR n)
  let τ : ℕ → Ω → ℝ := fun n x => (e (K n x) : ℝ)
  have hτ : ∀ n, Measurable (τ n) := fun n =>
    (measurable_from_nat (f := fun k => (e k : ℝ))).comp (hK n)
  refine ⟨fun x => limsup (fun n => τ n x) atTop, (Measurable.limsup hτ).aemeasurable, ?_⟩
  filter_upwards [hl, hall, hw.ae_eq_mk] with x h1 h2 h3 t ht
  have hfind : ∀ n, Q n x (K n x) := by
    intro n
    have hn : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    have hex' : ∃ k, Q n x k := by
      have hopen : IsOpen {s : ℝ | ‖f x s - f x t‖ < 1/((n:ℝ)+1)} :=
        isOpen_lt (h1.cont.sub continuous_const).norm continuous_const
      obtain ⟨q, hq'⟩ := Rat.denseRange_cast.exists_mem_open hopen
        ⟨t, by
          show ‖f x t - f x t‖ < 1/((n:ℝ)+1)
          rw [sub_self, norm_zero]
          exact hn⟩
      refine ⟨e.symm q, ?_⟩
      show ‖g (e.symm q) x - w' x‖ < 1/((n:ℝ)+1)
      have h3' : w' x = w x := h3.symm
      rw [← h2, e.apply_symm_apply, h3', ← ht]
      exact hq'
    rcases Nat.find_spec (hex n x) with h | h
    · exact h
    · obtain ⟨k, hk⟩ := hex'
      exact absurd hk (h k)
  have hlim : Tendsto (fun n => τ n x) atTop (𝓝 t) := by
    rw [(isClosedEmbedding_line h1).isInducing.tendsto_nhds_iff, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have := hfind n
    change ‖g (K n x) x - w' x‖ < 1/((n:ℝ)+1) at this
    have h3' : w' x = w x := h3.symm
    rw [← h2, h3', ← ht] at this
    exact this.le
  exact hlim.limsup_eq

/-- One step of the argument along a short partition. -/
private theorem arg_step {z0 z1 : ℂ} {a0 a1 : ℝ} (h0 : ArgOf a0 z0) (h1 : ArgOf a1 z1)
    (h : |a1 - a0| < π) : (z1 / z0).arg = a1 - a0 := by
  have hn0 : (0:ℝ) < ‖z0‖ := norm_pos_iff.2 h0.1
  have hn1 : (0:ℝ) < ‖z1‖ := norm_pos_iff.2 h1.1
  have e : z1 / z0 = ((‖z1‖ / ‖z0‖ : ℝ) : ℂ) *
      (Complex.cos ((a1 - a0 : ℝ) : ℂ) + Complex.sin ((a1 - a0 : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [h0.2, h1.2]
    rw [← Complex.exp_mul_I]
    have : Complex.exp (((a1 - a0 : ℝ) : ℂ) * Complex.I) = cis a1 / cis a0 := by
      unfold cis
      rw [← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [this]
    push_cast
    rw [div_mul_div_comm]
  rw [e, Complex.arg_mul_cos_add_sin_mul_I (div_pos hn1 hn0)]
  exact ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩

/-- The lifted secant of a random proper line between two measured times. -/
theorem aemeasurable_logSecants (hl : ∀ᵐ x ∂P, N29_1.ProperLine (f x))
    (hq : ∀ q : ℚ, AEMeasurable (fun x => f x q) P) {s t : Ω → ℝ} (hs : AEMeasurable s P)
    (ht : AEMeasurable t P) (hst : ∀ x, s x < t x) :
    AEMeasurable (fun x => logSecants univ (f x) (s x) (t x)) P := by
  have hc : ∀ᵐ x ∂P, Continuous (f x) := hl.mono fun x hx => hx.cont
  let M : ℕ → Ω → ℝ := fun m x => s x - ((m:ℝ)+1)
  let u : ℕ → ℕ → ℕ → Ω → ℝ := fun m N j x => M m x + (j:ℝ) * (((m:ℝ)+1)/((N:ℝ)+1))
  let S : ℕ → ℕ → Ω → ℝ := fun m N x =>
    (f x (t x) - f x (M m x)).arg +
      ∑ j ∈ Finset.range (N+1),
        ((f x (t x) - f x (u m N (j+1) x)) / (f x (t x) - f x (u m N j x))).arg
  let L : ℕ → Ω → ℝ := fun m x =>
    (f x (t x) - f x (M m x)).arg +
      (logSecants univ (f x) (s x) (t x) - logSecants univ (f x) (M m x) (t x))
  have hM : ∀ m, AEMeasurable (M m) P := fun m => hs.sub_const _
  have hu : ∀ m N j, AEMeasurable (u m N j) P := fun m N j => (hM m).add_const _
  have hft : AEMeasurable (fun x => f x (t x)) P := aemeasurable_at hc hq ht
  have hfu : ∀ m N j, AEMeasurable (fun x => f x (t x) - f x (u m N j x)) P := fun m N j =>
    hft.sub (aemeasurable_at hc hq (hu m N j))
  have hfirst : ∀ m, AEMeasurable (fun x => (f x (t x) - f x (M m x)).arg) P := fun m =>
    Complex.measurable_arg.comp_aemeasurable (hft.sub (aemeasurable_at hc hq (hM m)))
  have hS : ∀ m N, AEMeasurable (S m N) P := by
    intro m N
    refine (hfirst m).add ?_
    exact Finset.aemeasurable_fun_sum _ fun j _ =>
      Complex.measurable_arg.comp_aemeasurable ((hfu m N (j+1)).div (hfu m N j))
  have hSL : ∀ᵐ x ∂P, ∀ m, ∀ᶠ N in atTop, S m N x = L m x := by
    filter_upwards [hl] with x hx m
    obtain ⟨hlift, -⟩ := N29_1.logSecants_spec hx
    set a := logSecants univ (f x) with ha
    have hcont : ContinuousOn (fun r => a r (t x)) (Icc (M m x) (s x)) := by
      refine hlift.1.comp (f := fun r : ℝ => (r, t x))
        (continuous_id.prodMk continuous_const).continuousOn (fun r hr => ?_)
      exact ⟨mem_univ _, mem_univ _, hr.2.trans_lt (hst x)⟩
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc π Real.pi_pos
    have hstep : Tendsto (fun N : ℕ => ((m:ℝ)+1) * (1/((N:ℝ)+1))) atTop (𝓝 (((m:ℝ)+1) * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul _
    rw [mul_zero] at hstep
    filter_upwards [hstep.eventually_lt_const hδ] with N hN
    have hw : ((m:ℝ)+1)/((N:ℝ)+1) < δ := by
      rwa [mul_one_div] at hN
    have hwpos : 0 < ((m:ℝ)+1)/((N:ℝ)+1) := by positivity
    have hlast : u m N (N+1) x = s x := by
      have h0 : ((N:ℝ)+1) ≠ 0 := by positivity
      simp only [u, M, Nat.cast_add, Nat.cast_one]
      rw [mul_div_cancel₀ _ h0]
      ring
    have hzero : u m N 0 x = M m x := by simp [u]
    have hmem : ∀ j ≤ N+1, u m N j x ∈ Icc (M m x) (s x) := by
      intro j hj
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hwpos.le)
      · rw [← hlast]
        have : (j:ℝ) ≤ ((N+1 : ℕ):ℝ) := by exact_mod_cast hj
        exact add_le_add_right (mul_le_mul_of_nonneg_right this hwpos.le) _
    have hterm : ∀ j ∈ Finset.range (N+1),
        ((f x (t x) - f x (u m N (j+1) x)) / (f x (t x) - f x (u m N j x))).arg
          = a (u m N (j+1) x) (t x) - a (u m N j x) (t x) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have h0 := hmem j (by omega)
      have h1 := hmem (j+1) (by omega)
      have hA : ∀ r ∈ Icc (M m x) (s x), ArgOf (a r (t x)) (f x (t x) - f x r) := fun r hr =>
        hlift.2 (r, t x) ⟨mem_univ _, mem_univ _, hr.2.trans_lt (hst x)⟩
      refine arg_step (hA _ h0) (hA _ h1) ?_
      have hd : dist (u m N (j+1) x) (u m N j x) < δ := by
        have : u m N (j+1) x - u m N j x = ((m:ℝ)+1)/((N:ℝ)+1) := by
          simp only [u, Nat.cast_add, Nat.cast_one]
          ring
        rw [Real.dist_eq, this, abs_of_pos hwpos]
        exact hw
      simpa [Real.dist_eq] using hδ' _ h1 _ h0 hd
    show (f x (t x) - f x (M m x)).arg + _ = _
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j => a (u m N j x) (t x)),
      hlast, hzero]
  have hL : ∀ m, AEMeasurable (L m) P := by
    intro m
    refine aemeasurable_of_tendsto_metrizable_ae atTop (hS m) ?_
    filter_upwards [hSL] with x hx
    exact tendsto_nhds_of_eventually_eq (hx m)
  refine aemeasurable_of_tendsto_metrizable_ae atTop hL ?_
  filter_upwards [hl] with x hx
  obtain ⟨-, hspec⟩ := N29_1.logSecants_spec hx
  have hMbot : Tendsto (fun m => M m x) atTop atBot := by
    refine tendsto_atBot_add_const_left atTop (s x) ?_
    exact tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [hMbot.eventually (hspec (t x))] with m hm
  show (f x (t x) - f x (M m x)).arg + _ = _
  rw [hm]
  ring

end IGBlueprint.Lib.N29_8
