import IGBlueprint.Lib.N27_4FinBank
import IGBlueprint.Lib.N27_4FinArg

/-!
# Node 27.4: boundary lines of the nested charts

`back`: a path run backwards to its real root and then along the real line. `ahead`: a path from a
given time on. `glue`: two rays with one common origin give a proper simple line.
`Banked.clock`: the boundary values of a banked map, as an increasing change of parameter.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint
open QuantumZipper (Hbar)

/-- A proper simple ray. -/
structure Ray (R : ℝ → ℂ) : Prop where
  cont : ContinuousOn R (Ici 0)
  inj : InjOn R (Ici 0)
  far : Tendsto (fun t => ‖R t‖) atTop atTop

def back (Δ : ℝ≥0 → ℂ) (T : ℝ≥0) (x c u : ℝ) : ℂ :=
  if u ≤ T then Δ (T - u).toNNReal else ((x + c * (u - T) : ℝ) : ℂ)

def ahead (Γ : ℝ≥0 → ℂ) (S : ℝ≥0) (u : ℝ) : ℂ := Γ (S + u).toNNReal

def glue (R L : ℝ → ℂ) (t : ℝ) : ℂ := if t ≤ 0 then L (-t) else R t

theorem back_le {Δ : ℝ≥0 → ℂ} {T : ℝ≥0} {x c u : ℝ} (h : u ≤ T) :
    back Δ T x c u = Δ (T - u).toNNReal := ite_eq_left h

theorem back_gt {Δ : ℝ≥0 → ℂ} {T : ℝ≥0} {x c u : ℝ} (h : ¬ u ≤ T) :
    back Δ T x c u = ((x + c * (u - T) : ℝ) : ℂ) := ite_eq_right h

theorem back_ge {Δ : ℝ≥0 → ℂ} {T : ℝ≥0} {x c u : ℝ} (h0 : Δ 0 = x) (h : (T : ℝ) ≤ u) :
    back Δ T x c u = ((x + c * (u - T) : ℝ) : ℂ) := by
  rcases h.eq_or_lt with h1 | h1
  · rw [back_le h1.symm.le, ← h1, sub_self, Real.toNNReal_zero, h0]; simp
  · exact back_gt (not_le.2 h1)

theorem back_time {Δ : ℝ≥0 → ℂ} {T t : ℝ≥0} {x c : ℝ} : back Δ T x c (T - t) = Δ t := by
  rw [back_le (by linarith [t.2]), sub_sub_cancel, Real.toNNReal_coe]

theorem back_zero {Δ : ℝ≥0 → ℂ} {T : ℝ≥0} {x c : ℝ} : back Δ T x c 0 = Δ T := by
  have := back_time (Δ := Δ) (T := T) (t := T) (x := x) (c := c)
  rwa [sub_self] at this

theorem ahead_zero {Γ : ℝ≥0 → ℂ} {S : ℝ≥0} : ahead Γ S 0 = Γ S := by
  unfold ahead; rw [add_zero, Real.toNNReal_coe]

theorem ahead_time {Γ : ℝ≥0 → ℂ} {S s : ℝ≥0} : ahead Γ S (s - S) = Γ s := by
  unfold ahead; rw [add_sub_cancel, Real.toNNReal_coe]

theorem glue_pos {R L : ℝ → ℂ} {t : ℝ} (h : 0 < t) : glue R L t = R t := ite_eq_right (not_le.2 h)
theorem glue_neg {R L : ℝ → ℂ} {t : ℝ} (h : t ≤ 0) : glue R L t = L (-t) := ite_eq_left h
theorem glue_nonneg {R L : ℝ → ℂ} (h0 : R 0 = L 0) {t : ℝ} (h : 0 ≤ t) : glue R L t = R t := by
  rcases h.eq_or_lt with h1 | h1
  · rw [← h1, glue_neg le_rfl, neg_zero, h0]
  · exact glue_pos h1

theorem ray_back {Δ : ℝ≥0 → ℂ} {T : ℝ≥0} {x c : ℝ} (hc : c ≠ 0) (h0 : Δ 0 = x)
    (hd : ContinuousOn Δ (Icc 0 T)) (hi : InjOn Δ (Icc 0 T)) (hpos : ∀ t ∈ Ioc 0 T, 0 < (Δ t).im) :
    Ray (back Δ T x c) := by
  have hreal : ∀ {u : ℝ}, (T : ℝ) < u → (back Δ T x c u).im = 0 := fun h => by
    rw [back_ge h0 h.le, Complex.ofReal_im]
  have hmem : ∀ {u : ℝ}, 0 ≤ u → (T - u).toNNReal ∈ Icc 0 T := fun h =>
    ⟨bot_le, by rw [Real.toNNReal_le_iff_le_coe]; linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · have e : Ici (0 : ℝ) = Icc 0 (T : ℝ) ∪ Ici (T : ℝ) := (Icc_union_Ici_eq_Ici T.2).symm
    rw [e]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
    · refine ContinuousOn.congr (f := fun u : ℝ => Δ ((T : ℝ) - u).toNNReal) ?_ fun u hu => back_le hu.2
      exact hd.comp (by fun_prop) fun u hu => hmem hu.1
    · refine ContinuousOn.congr (f := fun u : ℝ => ((x + c * (u - T) : ℝ) : ℂ)) (by fun_prop)
        fun u hu => back_ge h0 hu
  · intro u hu v hv he
    rcases le_or_gt u T with h1 | h1 <;> rcases le_or_gt v T with h2 | h2
    · rw [back_le h1, back_le h2] at he
      have h3 := hi (hmem hu) (hmem hv) he
      rw [Real.toNNReal_eq_toNNReal_iff (by linarith) (by linarith)] at h3
      linarith
    · have h4 := hreal h2
      rw [← he, back_le h1] at h4
      rcases h1.eq_or_lt with h5 | h5
      · rw [back_le h1, back_ge h0 h2.le, ← h5, sub_self, Real.toNNReal_zero, h0] at he
        have h6 := Complex.ofReal_injective he
        have : c * (v - T) = 0 := by rw [← h5]; linarith
        rcases mul_eq_zero.1 this with h7 | h7
        · exact absurd h7 hc
        · linarith
      · exact absurd h4 (hpos _ ⟨Real.toNNReal_pos.2 (by linarith), (hmem hu).2⟩).ne'
    · have h4 := hreal h1
      rw [he, back_le h2] at h4
      rcases h2.eq_or_lt with h5 | h5
      · rw [back_le h2, back_ge h0 h1.le, ← h5, sub_self, Real.toNNReal_zero, h0] at he
        have h6 := Complex.ofReal_injective he
        have : c * (u - T) = 0 := by rw [← h5]; linarith
        rcases mul_eq_zero.1 this with h7 | h7
        · exact absurd h7 hc
        · linarith
      · exact absurd h4 (hpos _ ⟨Real.toNNReal_pos.2 (by linarith), (hmem hv).2⟩).ne'
    · rw [back_ge h0 h1.le, back_ge h0 h2.le] at he
      have h6 := Complex.ofReal_injective he
      have := mul_left_cancel₀ hc (add_left_cancel h6)
      linarith
  · have h1 : Tendsto (fun u : ℝ => |c| * u - (|x| + |c| * T)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (abs_pos.2 hc))
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_ge_atTop (T : ℝ)] with u hu
    rw [back_ge h0 hu, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |c * (u - T)| = |c| * (u - T) := by rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hu)]
    have h3 := abs_sub_abs_le_abs_sub (c * (u - T)) (-x)
    rw [h2, abs_neg, sub_neg_eq_add, add_comm (c * (u - T))] at h3
    linarith

theorem ray_ahead {Γ : ℝ≥0 → ℂ} {S : ℝ≥0} (hc : Continuous Γ) (hi : Function.Injective Γ)
    (hf : Tendsto (fun t => ‖Γ t‖) atTop atTop) : Ray (ahead Γ S) := by
  refine ⟨(hc.comp (by fun_prop)).continuousOn, fun u hu v hv he => ?_, ?_⟩
  · have hu' : (0 : ℝ) ≤ S + u := add_nonneg S.2 hu
    have hv' : (0 : ℝ) ≤ S + v := add_nonneg S.2 hv
    have := (Real.toNNReal_eq_toNNReal_iff hu' hv').1 (hi he)
    linarith
  · exact hf.comp (tendsto_real_toNNReal_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id))

/-- Two rays with only their origin in common. -/
theorem glue_line {R L : ℝ → ℂ} (hR : Ray R) (hL : Ray L) (h0 : R 0 = L 0)
    (hd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → R s = L t → s = 0 ∧ t = 0) :
    Continuous (glue R L) ∧ Function.Injective (glue R L) ∧
      Tendsto (fun t => ‖glue R L t‖) (cocompact ℝ) atTop := by
  refine ⟨?_, ?_, ?_⟩
  · have hu : (univ : Set ℝ) = Iic 0 ∪ Ici 0 := by rw [Iic_union_Ici]
    rw [← continuousOn_univ, hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
    · refine ContinuousOn.congr (f := fun t => L (-t)) ?_ fun t ht => glue_neg ht
      exact hL.cont.comp continuous_neg.continuousOn fun t ht => neg_nonneg.2 (mem_Iic.1 ht)
    · exact hR.cont.congr fun t ht => glue_nonneg h0 ht
  · intro s t he
    rcases le_or_gt s 0 with h1 | h1 <;> rcases le_or_gt t 0 with h2 | h2
    · rw [glue_neg h1, glue_neg h2] at he
      exact neg_injective (hL.inj (neg_nonneg.2 h1) (neg_nonneg.2 h2) he)
    · rw [glue_neg h1, glue_pos h2] at he
      have := hd t (-s) h2.le (neg_nonneg.2 h1) he.symm
      exact absurd this.1 h2.ne'
    · rw [glue_pos h1, glue_neg h2] at he
      have := hd s (-t) h1.le (neg_nonneg.2 h2) he
      exact absurd this.1 h1.ne'
    · rw [glue_pos h1, glue_pos h2] at he
      exact hR.inj h1.le h2.le he
  · rw [cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · refine (hL.far.comp tendsto_neg_atBot_atTop).congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      show ‖L (-t)‖ = _
      rw [glue_neg ht]
    · refine hR.far.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [glue_nonneg h0 ht]

/-- **The clock of the boundary values.** -/
theorem Banked.clock {W : ℂ → ℂ} {σ : ℝ → ℂ} (h : Banked W σ) (h0 : W 0 = σ 0) {e : Side}
    (hs : ∃ t > 0, ∃ u > 0, W ((e.sign * t : ℝ) : ℂ) = σ u) :
    ∃ V : ℝ ≃o ℝ, V 0 = 0 ∧ ∀ t : ℝ, W ((e.sign * t : ℝ) : ℂ) = σ (V t) := by
  obtain ⟨u, huc, hum, hu⟩ := bank_param h
  have he : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
  have hu0 : u 0 = 0 := h.simple (by rw [← hu 0, ← h0]; simp)
  let v : ℝ → ℝ := fun t => u (e.sign * t)
  have hvc : Continuous v := huc.comp (continuous_const.mul continuous_id)
  have hv0 : v 0 = 0 := by show u (e.sign * 0) = 0; rw [mul_zero, hu0]
  have hvi : Function.Injective v := by
    have h1 : Function.Injective u := hum.elim (·.injective) (·.injective)
    exact fun s t hst => mul_left_cancel₀ he (h1 hst)
  obtain ⟨t₀, ht₀, u₀, hu₀, h1⟩ := hs
  have hv1 : v t₀ = u₀ := h.simple (by rw [← h1]; exact (hu _).symm)
  have hvm : StrictMono v := by
    rcases hvc.strictMono_of_inj hvi with h2 | h2
    · exact h2
    · have := h2 (show (0 : ℝ) < t₀ from ht₀)
      rw [hv0, hv1] at this
      exact absurd this (not_lt.2 (le_of_lt hu₀))
  have hnorm : ∀ {l : Filter ℝ} , l ≤ cocompact ℝ →
      Tendsto (fun t => ‖σ (v t)‖) l atTop := by
    intro l hl
    have h2 : Tendsto (fun t : ℝ => ((e.sign * t : ℝ) : ℂ)) l (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun t => real_mem_Hbar _)⟩
      rw [← tendsto_norm_atTop_iff_cobounded]
      have h3 : Tendsto (fun t : ℝ => |e.sign| * ‖t‖) l atTop :=
        ((tendsto_norm_cocompact_atTop).mono_left hl).const_mul_atTop (abs_pos.2 he)
      refine h3.congr fun t => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    refine (h.far.comp h2).congr fun t => ?_
    show ‖W _‖ = _
    rw [hu]
  have hbdd : ∀ {a b : ℝ}, ∃ C, ∀ t, v t ∈ Icc a b → ‖σ (v t)‖ ≤ C := by
    intro a b
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn h.line.continuousOn
    exact ⟨C, fun t ht => hC _ ht⟩
  have htop : Tendsto v atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hvm.monotone fun b => ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨C, hC⟩ := hbdd (a := 0) (b := b)
    obtain ⟨t, h3, h4⟩ := (((hnorm atTop_le_cocompact).eventually (eventually_gt_atTop C)).and
      (eventually_ge_atTop (0 : ℝ))).exists
    exact absurd (hC t ⟨by rw [← hv0]; exact hvm.monotone h4, (hcon t).le⟩) (not_le.2 h3)
  have hbot : Tendsto v atBot atBot := by
    refine tendsto_atBot_atBot_of_monotone hvm.monotone fun b => ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨C, hC⟩ := hbdd (a := b) (b := 0)
    obtain ⟨t, h3, h4⟩ := (((hnorm atBot_le_cocompact).eventually (eventually_gt_atTop C)).and
      (eventually_le_atBot (0 : ℝ))).exists
    exact absurd (hC t ⟨(hcon t).le, by rw [← hv0]; exact hvm.monotone h4⟩) (not_le.2 h3)
  exact ⟨hvm.orderIsoOfSurjective v (hvc.surjective htop hbot), hv0, fun t => hu _⟩

end IGBlueprint.Lib.N27_4Fin
