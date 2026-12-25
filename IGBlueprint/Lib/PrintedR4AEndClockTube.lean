import IGBlueprint.Lib.PrintedR4AEndClockLaw

/-!
# Tubes infinitely often

If the clock of `PrintedR4AEndClock` is unbounded, then for infinitely many integers `k` the
process stays close to a straight line while the clock runs from `k` to `k + 1`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open InteractingSLE.Sec6.Prop65

namespace IGBlueprint.PrintedIV.EndClock

universe u

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {σ : ℕ → Ω → ℝ≥0} {M s : ℝ≥0 → Ω → ℝ}

namespace Data

variable (h : Data 𝓕 P σ M s)
include h

/-! ### The times at which the clock reads `k` -/

/-- The time at which the clock reads `k`; `⊤` or the end of the times if it never does. -/
def T (k : ℕ) (ω : Ω) : WithTop ℝ≥0 := ⨆ n, (h.tau n k ω : WithTop ℝ≥0)

theorem isStoppingTime_T (k : ℕ) : IsStoppingTime 𝓕 (h.T k) := by
  intro t
  have e : {ω | h.T k ω ≤ t} = ⋂ n, {ω | (h.tau n k ω : WithTop ℝ≥0) ≤ t} := by
    ext ω
    rw [mem_iInter]
    exact ciSup_le_iff (f := fun n => (h.tau n k ω : WithTop ℝ≥0)) ⟨⊤, fun _ _ => le_top⟩
  rw [e]
  exact MeasurableSet.iInter fun n => h.isStoppingTime_tau n k t

/-- The σ-algebra at the time the clock reads `k`. -/
def G : Filtration ℕ mΩ where
  seq k := (h.isStoppingTime_T k).measurableSpace
  mono' a b hab := IsStoppingTime.measurableSpace_mono _ _ fun ω =>
    iSup_mono fun n => WithTop.coe_le_coe.2 (h.tau_mono n ω (by exact_mod_cast hab))
  le' k := IsStoppingTime.measurableSpace_le _

theorem T_eq {n k : ℕ} {ω : Ω} (hk : (k : ℝ) ≤ h.S n ω) :
    h.T k ω = (h.tau n k ω : WithTop ℝ≥0) := by
  refine le_antisymm (iSup_le fun m => WithTop.coe_le_coe.2 ?_)
    (le_iSup (fun m => (h.tau m k ω : WithTop ℝ≥0)) n)
  refine (h.tau_le_iff m k ω _).2 ?_
  rcases le_total (σ m ω) (h.tau n k ω) with hm | hm
  · exact Or.inr hm
  · refine Or.inl ?_
    rw [min_eq_left hm, h.s_tau, min_eq_left (by exact_mod_cast hk), NNReal.coe_natCast]

theorem le_S_iff {n k : ℕ} {ω : Ω} {t : ℝ≥0} (ht : h.tau n k ω ≤ t) :
    (k : ℝ) ≤ h.S n ω ↔ (k : ℝ) ≤ s (min t (σ n ω)) ω := by
  constructor
  · intro hk
    have h1 := h.smono n ω ht
    dsimp only at h1
    rwa [min_eq_left (h.tau_le n k ω), h.s_tau, NNReal.coe_natCast, min_eq_left hk] at h1
  · exact fun hk => hk.trans
      ((h.strict n ω).monotoneOn (mem_Iic.2 (min_le_right _ (σ n ω))) self_mem_Iic
        (min_le_right _ _))

theorem measurableSet_le_S (n k : ℕ) : MeasurableSet {ω | (k : ℝ) ≤ h.S n ω} := by
  have e : {ω | (k : ℝ) ≤ h.S n ω} = {ω | (k : ℝ) ≤ s (min (n : ℝ≥0) (σ n ω)) ω} := by
    ext ω
    rw [mem_setOf_eq, mem_setOf_eq, min_eq_right (h.le n ω)]
    rfl
  rw [e]
  exact measurableSet_le measurable_const ((h.ads n _).mono (𝓕.le _) le_rfl)

/-- A set known at the time `tau n k` is known at the time `T k` where the clock reaches `k`. -/
theorem toG {n k : ℕ} {E : Set Ω}
    (hE : MeasurableSet[(h.isStoppingTime_tau n k).measurableSpace] E) :
    MeasurableSet[h.G k] (E ∩ {ω | (k : ℝ) ≤ h.S n ω}) := by
  refine ⟨?_, fun t => ?_⟩
  · have htop : (⨆ t, 𝓕 t) ≤ mΩ := iSup_le 𝓕.le
    have key : E ∩ {ω | (k : ℝ) ≤ h.S n ω} = ⋃ t : ℕ, (E ∩ {ω | (h.tau n k ω : WithTop ℝ≥0)
        ≤ (t : ℝ≥0)}) ∩ {ω | (k : ℝ) ≤ s (min (t : ℝ≥0) (σ n ω)) ω} := by
      ext ω
      simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion, WithTop.coe_le_coe]
      constructor
      · rintro ⟨h1, h2⟩
        have hb : h.tau n k ω ≤ (n : ℝ≥0) := (h.tau_le n k ω).trans (h.le n ω)
        exact ⟨n, ⟨h1, hb⟩, (h.le_S_iff hb).1 h2⟩
      · rintro ⟨t, ⟨h1, h2⟩, h3⟩
        exact ⟨h1, (h.le_S_iff h2).2 h3⟩
    rw [key]
    refine MeasurableSet.iUnion fun t => ?_
    exact le_iSup (fun t => 𝓕 t) (t : ℝ≥0) _ ((hE.2 _).inter
      (measurableSet_le measurable_const (h.ads n _)))
  · have key : E ∩ {ω | (k : ℝ) ≤ h.S n ω} ∩ {ω | h.T k ω ≤ t}
        = ((E ∩ {ω | (h.tau n k ω : WithTop ℝ≥0) ≤ t}) ∩ {ω | (k : ℝ) ≤ s (min t (σ n ω)) ω})
          ∩ {ω | h.T k ω ≤ t} := by
      ext ω
      simp only [mem_inter_iff, mem_setOf_eq, WithTop.coe_le_coe]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have hb : h.tau n k ω ≤ t := by
          rw [h.T_eq h2, WithTop.coe_le_coe] at h3; exact h3
        exact ⟨⟨⟨h1, hb⟩, (h.le_S_iff hb).1 h2⟩, h3⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨⟨h1, (h.le_S_iff h2).2 h3⟩, h4⟩
    rw [key]
    exact ((hE.2 t).inter (measurableSet_le measurable_const (h.ads n t))).inter
      (h.isStoppingTime_T k t)

/-- A set known at the time `T k` is known at the time `tau n k` where the clock reaches `k`. -/
theorem ofG {n k : ℕ} {E : Set Ω} (hE : MeasurableSet[h.G k] E) :
    MeasurableSet[(h.isStoppingTime_tau n k).measurableSpace]
      (E ∩ {ω | (k : ℝ) ≤ h.S n ω}) := by
  refine ⟨?_, fun t => ?_⟩
  · have htop : (⨆ t, 𝓕 t) ≤ mΩ := iSup_le 𝓕.le
    have hS : MeasurableSet[⨆ t, 𝓕 t] {ω | (k : ℝ) ≤ h.S n ω} := by
      have e : {ω | (k : ℝ) ≤ h.S n ω} = {ω | (k : ℝ) ≤ s (min (n : ℝ≥0) (σ n ω)) ω} := by
        ext ω
        rw [mem_setOf_eq, mem_setOf_eq, min_eq_right (h.le n ω)]
        rfl
      rw [e]
      exact le_iSup (fun t => 𝓕 t) (n : ℝ≥0) _ (measurableSet_le measurable_const (h.ads n _))
    exact hE.1.inter hS
  · have key : E ∩ {ω | (k : ℝ) ≤ h.S n ω} ∩ {ω | (h.tau n k ω : WithTop ℝ≥0) ≤ t}
        = (E ∩ {ω | h.T k ω ≤ t}) ∩ ({ω | (k : ℝ) ≤ s (min t (σ n ω)) ω}
          ∩ {ω | (h.tau n k ω : WithTop ℝ≥0) ≤ t}) := by
      ext ω
      simp only [mem_inter_iff, mem_setOf_eq, WithTop.coe_le_coe]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, ?_⟩, (h.le_S_iff h3).1 h2, h3⟩
        rw [h.T_eq h2, WithTop.coe_le_coe]; exact h3
      · rintro ⟨⟨h1, -⟩, h2, h3⟩
        exact ⟨⟨h1, (h.le_S_iff h3).2 h2⟩, h3⟩
    rw [key]
    exact (hE.2 t).inter ((measurableSet_le measurable_const (h.ads n t)).inter
      (h.isStoppingTime_tau n k t))

/-! ### The process after clock time `k` -/

theorem isTC_shift [IsProbabilityMeasure P] {n k : ℕ} {E : Set Ω}
    (hE : MeasurableSet[(h.isStoppingTime_tau n k).measurableSpace] E)
    (hk : ∀ ω ∈ E, (k : ℝ) ≤ h.S n ω) :
    ∃ 𝓗 : Filtration ℝ≥0 mΩ, IsTCExpMartingale (P[|E]) 𝓗
      (fun u ω => h.N n (k + u) ω - h.N n k ω) (fun u ω => h.ell n (k + u) ω - h.ell n k ω) := by
  set 𝓗 : Filtration ℝ≥0 mΩ :=
    { seq := fun u => h.clockF n (k + u)
      mono' := fun _ _ huv => (h.clockF n).mono (add_le_add le_rfl huv)
      le' := fun u => (h.clockF n).le _ } with h𝓗
  have htc := h.isTC (P := P) n
  have hm0 : ∀ u : ℝ≥0, h.clockF n k ≤ h.clockF n (k + u) := fun u =>
    (h.clockF n).mono le_self_add
  have hEm : MeasurableSet E := (h.clockF n).le _ _ hE
  have hell : ∀ u ω, h.ell n k ω ≤ h.ell n (k + u) ω := fun u ω => by
    rw [htc.min_eq k (k + u) ω le_self_add]; exact min_le_right _ _
  refine ⟨𝓗, ?_⟩
  refine
    { measurable_N := fun u => (htc.measurable_N _).sub ((htc.measurable_N _).mono (hm0 u) le_rfl)
      measurable_ℓ := fun u => (htc.measurable_ℓ _).sub ((htc.measurable_ℓ _).mono (hm0 u) le_rfl)
      le := fun u ω => ?_
      min_eq := fun a b ω hab => ?_
      cont := fun ω => ((htc.cont ω).comp (continuous_const.add continuous_id)).sub
        continuous_const
      zero := fun ω => by simp
      exp := fun a v w hvw W hW => ?_ }
  · rw [← NNReal.coe_le_coe, NNReal.coe_sub (hell u ω), h.coe_ell, h.coe_ell]
    push_cast
    have h1 := min_le_left ((k : ℝ) + u) (h.S n ω)
    have h2 := h.S_nonneg n ω
    rcases le_total (k : ℝ) (h.S n ω) with hc | hc
    · rw [min_eq_left hc]; linarith
    · rw [min_eq_right hc]
      linarith [min_le_right ((k : ℝ) + u) (h.S n ω), u.coe_nonneg]
  · rw [← NNReal.coe_inj, NNReal.coe_min, NNReal.coe_sub (hell a ω), NNReal.coe_sub (hell b ω),
      h.coe_ell, h.coe_ell, h.coe_ell]
    push_cast
    have hab' : (a : ℝ) ≤ b := NNReal.coe_le_coe.2 hab
    rcases le_total (k : ℝ) (h.S n ω) with hc | hc
    · rw [min_eq_left hc, ← min_sub_sub_right, ← min_sub_sub_right, add_sub_cancel_left,
        add_sub_cancel_left, ← min_assoc, min_eq_left hab']
    · have e : ∀ x : ℝ≥0, min ((k : ℝ) + x) (h.S n ω) = h.S n ω := fun x =>
        min_eq_right (hc.trans (le_add_of_nonneg_right x.coe_nonneg))
      rw [e, e, min_eq_right hc, sub_self, min_eq_right a.coe_nonneg]
  · set f : ℝ≥0 → Ω → ℝ≥0∞ := fun x ω =>
      ENNReal.ofReal (Real.exp (a * h.N n x ω - a ^ 2 * (h.ell n x ω : ℝ) / 2)) with hf
    set c : Ω → ℝ≥0∞ := fun ω =>
      ENNReal.ofReal (Real.exp (-(a * h.N n k ω - a ^ 2 * (h.ell n k ω : ℝ) / 2))) with hc
    set W' : Ω → ℝ≥0∞ := E.indicator fun ω => W ω * c ω with hW'
    have hW'm : Measurable[(h.isStoppingTime_tau n (k + v)).measurableSpace] W' := by
      refine Measurable.indicator (hW.mul ?_) (hm0 v _ hE)
      have h1 : Measurable[h.clockF n (k + v)] (h.N n k) := (htc.measurable_N _).mono (hm0 v) le_rfl
      have h2 : Measurable[h.clockF n (k + v)] (h.ell n k) :=
        (htc.measurable_ℓ _).mono (hm0 v) le_rfl
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((h1.const_mul a).sub ((h2.coe_nnreal_real.const_mul (a ^ 2)).div_const 2)).neg)
    have hpt : ∀ x : ℝ≥0, E.indicator (fun ω => W ω * ENNReal.ofReal (Real.exp
        (a * (h.N n (k + x) ω - h.N n k ω)
          - a ^ 2 * ((h.ell n (k + x) ω - h.ell n k ω : ℝ≥0) : ℝ) / 2)))
        = fun ω => W' ω * f (k + x) ω := by
      intro x
      funext ω
      by_cases hω : ω ∈ E
      · simp only [hW', hf, hc, indicator_of_mem hω]
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          NNReal.coe_sub (hell x ω)]
        congr 3
        ring
      · simp only [hW', indicator_of_notMem hω, zero_mul]
    have hcond : ∀ g : Ω → ℝ≥0∞, ∫⁻ ω, g ω ∂(P[|E]) = (P E)⁻¹ * ∫⁻ ω, E.indicator g ω ∂P := by
      intro g
      rw [ProbabilityTheory.cond, lintegral_smul_measure, lintegral_indicator hEm, smul_eq_mul]
    rw [hcond, hcond, hpt, hpt]
    congr 1
    exact htc.exp a (k + v) (k + w) (add_le_add le_rfl hvw) W' hW'm

/-- The chance of the tube, or of the clock stopping before `k + 1`, on a set known at clock time
`k`. -/
theorem measure_tube {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {B : ℝ≥0 → Ω₀ → ℝ} (hBm : ∀ t, Measurable (B t)) (hB : IsBrownianReal B P₀)
    [IsProbabilityMeasure P] {n k : ℕ} {E : Set Ω}
    (hE : MeasurableSet[(h.isStoppingTime_tau n k).measurableSpace] E)
    (hk : ∀ ω ∈ E, (k : ℝ) ≤ h.S n ω) (v ε : ℝ) {A : Set Ω}
    (hA : ∀ ω ∈ E, (k : ℝ) + 1 ≤ h.S n ω →
      (∀ q : ℚ≥0, (q : ℝ≥0) ≤ 1 → |h.N n (k + q) ω - h.N n k ω + v * ((q : ℝ≥0) : ℝ)| < ε) →
      ω ∈ A) :
    P₀ ((fun ω t => B t ω) ⁻¹' Tube v ε) * P E ≤ P (E ∩ (A ∪ {ω | h.S n ω < k + 1})) := by
  have hEm : MeasurableSet E := (h.clockF n).le _ _ hE
  rcases eq_or_ne (P E) 0 with h0 | h0
  · rw [h0, mul_zero]; exact zero_le
  have hQ : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure h0
  obtain ⟨𝓗, htc⟩ := h.isTC_shift hE hk
  obtain ⟨Ω', m', P', π, β, hP', hπ, hmap, hβ, hβc, hval⟩ :=
    htc.exists_isBrownianReal_completion
  obtain ⟨β', hm, -, -, hB', hae⟩ := QuantumZipper.RS.exists_good_version0 hβ
  have hlaw := map_path_eq hB'.toIsPreBrownianReal hB.toIsPreBrownianReal hm hBm
  have hEae : ∀ᵐ ω' ∂P', π ω' ∈ E := by
    have h1 : ∀ᵐ ω ∂(P'.map π), ω ∈ E := by rw [hmap]; exact ae_cond_mem hEm
    exact (ae_map_iff hπ.aemeasurable hEm).1 h1
  have hincl : P' ((fun ω t => β' t ω) ⁻¹' Tube v ε)
      ≤ (P[|E]) (A ∪ {ω | h.S n ω < k + 1}) := by
    refine le_trans (measure_mono_ae ?_) (le_trans (Measure.le_map_apply hπ.aemeasurable (A ∪ {ω | h.S n ω < k + 1}))
      (le_of_eq (by rw [hmap])))
    filter_upwards [hae, hEae] with ω' h1 h2 htube
    rcases lt_or_ge (h.S n (π ω')) (k + 1) with hS | hS
    · exact Or.inr hS
    refine Or.inl (hA _ h2 hS fun q hq => ?_)
    have h3 := htube q hq
    have hq' : (((q : ℝ≥0)) : ℝ) ≤ 1 := by exact_mod_cast hq
    have hell : h.ell n (k + q) (π ω') - h.ell n k (π ω') = (q : ℝ≥0) := by
      have hle : h.ell n k (π ω') ≤ h.ell n (k + q) (π ω') := by
        rw [(h.isTC (P := P) n).min_eq k (k + q) _ le_self_add]; exact min_le_right _ _
      rw [← NNReal.coe_inj, NNReal.coe_sub hle, h.coe_ell, h.coe_ell]
      push_cast at hq' ⊢
      rw [min_eq_left (by linarith), min_eq_left (by linarith [(hk _ h2)])]
      ring
    have h4 := hval ω' q hell
    dsimp only at h1 h3 h4
    rw [h1, h4] at h3
    exact h3
  have hfin : P E ≠ ∞ := measure_ne_top _ _
  have hres : P' ((fun ω t => β' t ω) ⁻¹' Tube v ε)
      = P₀ ((fun ω t => B t ω) ⁻¹' Tube v ε) := by
    rw [← Measure.map_apply (Measurable.of_eval hm) (measurableSet_Tube _ _), hlaw,
      Measure.map_apply (Measurable.of_eval hBm) (measurableSet_Tube _ _)]
  rw [← hres]
  refine le_trans (mul_le_mul' hincl le_rfl) ?_
  exact (cond_mul_eq_inter hEm _ P).le

/-! ### Infinitely many tubes -/

/-- The tube between clock times `k` and `k + 1`, seen up to `σ n`. -/
def Good (θ : ℝ≥0 → Ω → ℝ) (c v₁ v₂ ε : ℝ) (n k : ℕ) : Set Ω :=
  {ω | (k : ℝ) + 1 ≤ h.S n ω ∧ ∀ q : ℚ≥0, (q : ℝ≥0) ≤ 1 →
    |h.N n (k + q) ω - h.N n k ω
      + (if θ (h.tau n k ω) ω ≤ c then v₁ else v₂) * ((q : ℝ≥0) : ℝ)| < ε}

theorem measurableSet_Good [IsProbabilityMeasure P] {θ : ℝ≥0 → Ω → ℝ}
    (hθa : ∀ n t, Measurable[𝓕 t] fun ω => θ (min t (σ n ω)) ω)
    (hθc : ∀ n ω, ContinuousOn (θ · ω) (Iic (σ n ω))) (c v₁ v₂ ε : ℝ) (n k : ℕ) :
    MeasurableSet[h.G (k + 1)] (h.Good θ c v₁ v₂ ε n k) := by
  have htc := h.isTC (P := P) n
  have hN0 := fun u => htc.measurable_N u
  set m1 := (h.isStoppingTime_tau n ((k + 1 : ℕ) : ℝ≥0)).measurableSpace with hm1
  have hmono : ∀ u : ℝ≥0, u ≤ ((k + 1 : ℕ) : ℝ≥0) → h.clockF n u ≤ m1 := fun u hu =>
    (h.clockF n).mono hu
  have hθk : Measurable[m1] fun ω => θ (h.tau n k ω) ω := by
    refine (h.measurable_stopped (hθa n)
      (fun ω => (hθc n ω).comp_continuous (continuous_id.min continuous_const)
        fun t => mem_Iic.2 (min_le_right t (σ n ω))) k).mono (hmono _ (by push_cast; exact le_self_add)) le_rfl
  have hN : ∀ u : ℝ≥0, u ≤ ((k + 1 : ℕ) : ℝ≥0) → Measurable[m1] (h.N n u) := fun u hu =>
    (hN0 u).mono (hmono u hu) le_rfl
  have e : h.Good θ c v₁ v₂ ε n k
      = {ω | ∀ q : ℚ≥0, (q : ℝ≥0) ≤ 1 → |h.N n (k + q) ω - h.N n k ω
          + (if θ (h.tau n k ω) ω ≤ c then v₁ else v₂) * ((q : ℝ≥0) : ℝ)| < ε}
        ∩ {ω | ((k + 1 : ℕ) : ℝ) ≤ h.S n ω} := by
    ext ω
    simp only [Good, mem_setOf_eq, mem_inter_iff, Nat.cast_add, Nat.cast_one, and_comm]
  rw [e]
  refine h.toG ?_
  have e2 : {ω | ∀ q : ℚ≥0, (q : ℝ≥0) ≤ 1 → |h.N n (k + q) ω - h.N n k ω
        + (if θ (h.tau n k ω) ω ≤ c then v₁ else v₂) * ((q : ℝ≥0) : ℝ)| < ε}
      = ⋂ q : ℚ≥0, ⋂ _ : (q : ℝ≥0) ≤ 1, {ω | |h.N n (k + q) ω - h.N n k ω
        + (if θ (h.tau n k ω) ω ≤ c then v₁ else v₂) * ((q : ℝ≥0) : ℝ)| < ε} := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter]
  rw [e2]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun hq => ?_
  refine measurableSet_lt (continuous_abs.measurable.comp (((hN _ ?_).sub (hN _ ?_)).add
    ((Measurable.ite (measurableSet_le hθk measurable_const) measurable_const
      measurable_const).mul_const _))) measurable_const
  · push_cast; exact add_le_add le_rfl hq
  · push_cast; exact le_self_add

/-- **An unbounded clock**: infinitely often the process follows the chosen line for a unit of
clock time. -/
theorem ae_tube [IsProbabilityMeasure P] {θ : ℝ≥0 → Ω → ℝ}
    (hθa : ∀ n t, Measurable[𝓕 t] fun ω => θ (min t (σ n ω)) ω)
    (hθc : ∀ n ω, ContinuousOn (θ · ω) (Iic (σ n ω))) (c v₁ v₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, (∀ R : ℝ, ∃ n, R ≤ s (σ n ω) ω) → ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ n, ∃ a b : ℝ≥0,
      a ≤ b ∧ b ≤ σ n ω ∧ s a ω = k ∧ s b ω = k + 1 ∧ ∀ t ∈ Icc a b,
        |M t ω - M a ω + (if θ a ω ≤ c then v₁ else v₂) * (s t ω - k)| ≤ ε := by
  obtain ⟨Ω₀, m₀, P₀, B, hP₀, hBm, hBc, hB⟩ := exists_brownian
  set p₁ := P₀ ((fun ω t => B t ω) ⁻¹' Tube v₁ ε) with hp₁
  set p₂ := P₀ ((fun ω t => B t ω) ⁻¹' Tube v₂ ε) with hp₂
  have hpos : ∀ v : ℝ, 0 < P₀ ((fun ω t => B t ω) ⁻¹' Tube v ε) := by
    intro v
    have := InteractingSLE.BrownianSupport.measure_ratTube_pos hB hBm
      (f := fun t : ℝ≥0 => -(v * (t : ℝ))) (continuous_const.mul NNReal.continuous_coe).neg
      (by simp) 1 hε
    refine this.trans_le (measure_mono fun ω hω q hq => ?_)
    have := hω q hq
    rwa [sub_neg_eq_add] at this
  set p := min p₁ p₂ with hp
  have hp0 : 0 < p := lt_min (hpos v₁) (hpos v₂)
  have hp1 : p ≤ 1 := (min_le_left _ _).trans prob_le_one
  have hpfin : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  set A : ℕ → Set Ω := fun k => ⋃ n, h.Good θ c v₁ v₂ ε n k with hA
  set C : ℕ → Set Ω := fun k => ⋂ n, {ω | h.S n ω < k + 1} with hC
  have hSm : ∀ ω, Monotone fun n => h.S n ω := fun ω a b hab =>
    (h.strict b ω).monotoneOn (h.mono ω hab) self_mem_Iic (h.mono ω hab)
  have hAG : ∀ k, MeasurableSet[h.G (k + 1)] (A k) := fun k =>
    MeasurableSet.iUnion fun n => h.measurableSet_Good hθa hθc c v₁ v₂ ε n k
  have hCG : ∀ k, MeasurableSet[h.G (k + 1)] (C k) := by
    intro k
    refine MeasurableSet.iInter fun n => ?_
    have := (h.toG (n := n) (k := k + 1) (E := univ) MeasurableSet.univ).compl
    rw [univ_inter] at this
    convert this using 1
    ext ω
    simp [not_le]
  have hbound : ∀ k, ∀ E, MeasurableSet[h.G k] E → p * P E ≤ P (E ∩ (A k ∪ C k)) := by
    intro k
    have main : ∀ E, MeasurableSet[h.G k] E → ∀ v : ℝ,
        p ≤ P₀ ((fun ω t => B t ω) ⁻¹' Tube v ε) →
        (∀ ω ∈ E, ∀ n, (k : ℝ) ≤ h.S n ω → (if θ (h.tau n k ω) ω ≤ c then v₁ else v₂) = v) →
        p * P E ≤ P (E ∩ (A k ∪ C k)) := by
      intro E hE v hpv hslope
      set R : Set Ω := ⋃ n, {ω | (k : ℝ) ≤ h.S n ω} with hR
      have hRm : MeasurableSet R := MeasurableSet.iUnion fun n => h.measurableSet_le_S n k
      have hEm : MeasurableSet E := (h.G).le k _ hE
      have hSk : ∀ n, MeasurableSet {ω | h.S n ω < k + 1} := fun n => by
        have := (h.measurableSet_le_S n (k + 1)).compl
        convert this using 1
        ext ω
        simp [not_le]
      have hCm : MeasurableSet (C k) := MeasurableSet.iInter hSk
      have hAm : MeasurableSet (A k) := (h.G).le (k + 1) _ (hAG k)
      have hn : ∀ n, p * P (E ∩ {ω | (k : ℝ) ≤ h.S n ω})
          ≤ P (E ∩ R ∩ A k) + P (E ∩ R ∩ {ω | h.S n ω < k + 1}) := by
        intro n
        have := h.measure_tube (P := P) hBm hB (n := n) (k := k) (h.ofG hE) (fun ω hω => hω.2) v ε
          (A := A k) (fun ω hω h1 h2 => mem_iUnion.2 ⟨n, h1, fun q hq => by
            rw [hslope ω hω.1 n hω.2]; exact h2 q hq⟩)
        refine ((mul_le_mul' hpv le_rfl).trans this).trans ?_
        refine le_trans (measure_mono ?_) (measure_union_le _ _)
        rintro ω ⟨⟨h1, h2⟩, h3 | h3⟩
        · exact Or.inl ⟨⟨h1, mem_iUnion.2 ⟨n, h2⟩⟩, h3⟩
        · exact Or.inr ⟨⟨h1, mem_iUnion.2 ⟨n, h2⟩⟩, h3⟩
      have hlim1 : Tendsto (fun n => p * P (E ∩ {ω | (k : ℝ) ≤ h.S n ω})) atTop
          (𝓝 (p * P (E ∩ R))) := by
        refine ENNReal.Tendsto.const_mul ?_ (Or.inr hpfin)
        have hm : Monotone fun n => E ∩ {ω | (k : ℝ) ≤ h.S n ω} := fun a b hab ω hω =>
          ⟨hω.1, le_trans hω.2 (hSm ω hab)⟩
        have := tendsto_measure_iUnion_atTop (μ := P) hm
        rwa [← inter_iUnion] at this
      have hlim2 : Tendsto (fun n => P (E ∩ R ∩ A k) + P (E ∩ R ∩ {ω | h.S n ω < k + 1})) atTop
          (𝓝 (P (E ∩ R ∩ A k) + P (E ∩ R ∩ C k))) := by
        refine tendsto_const_nhds.add ?_
        have hm : Antitone fun n => E ∩ R ∩ {ω | h.S n ω < k + 1} := fun a b hab ω hω =>
          ⟨hω.1, lt_of_le_of_lt (hSm ω hab) hω.2⟩
        have := tendsto_measure_iInter_atTop (μ := P)
          (fun n => ((hEm.inter hRm).inter (hSk n)).nullMeasurableSet) hm
          ⟨0, measure_ne_top _ _⟩
        rwa [← inter_iInter] at this
      have h3 : p * P (E ∩ R) ≤ P (E ∩ R ∩ A k) + P (E ∩ R ∩ C k) :=
        le_of_tendsto_of_tendsto' hlim1 hlim2 hn
      have hdisj : Disjoint (E ∩ R ∩ A k) (E ∩ R ∩ C k) := by
        refine disjoint_left.2 fun ω h1 h2 => ?_
        obtain ⟨n, hn1, -⟩ := mem_iUnion.1 h1.2
        exact absurd (mem_iInter.1 h2.2 n) (not_lt.2 hn1)
      rw [← measure_union hdisj ((hEm.inter hRm).inter hCm), ← inter_union_distrib_left] at h3
      have hRc : E \ R ⊆ (E ∩ (A k ∪ C k)) \ R := by
        rintro ω ⟨h1, h2⟩
        refine ⟨⟨h1, Or.inr (mem_iInter.2 fun n => ?_)⟩, h2⟩
        have : h.S n ω < k := not_le.1 fun hc => h2 (mem_iUnion.2 ⟨n, hc⟩)
        exact this.trans (lt_add_one _)
      calc p * P E = p * P (E ∩ R) + p * P (E \ R) := by
            rw [← mul_add, measure_inter_add_sdiff E hRm]
        _ ≤ P (E ∩ (A k ∪ C k) ∩ R) + P ((E ∩ (A k ∪ C k)) \ R) := by
            refine add_le_add ?_ ?_
            · rwa [inter_right_comm]
            · refine le_trans ?_ (measure_mono hRc)
              exact le_trans (mul_le_mul' hp1 le_rfl) (one_mul _).le
        _ = P (E ∩ (A k ∪ C k)) := measure_inter_add_sdiff _ hRm
    intro E hE
    set D : Set Ω := ⋃ n, ({ω | θ (h.tau n k ω) ω ≤ c} ∩ {ω | (k : ℝ) ≤ h.S n ω}) with hD
    have hDG : MeasurableSet[h.G k] D := by
      refine MeasurableSet.iUnion fun n => h.toG ?_
      exact measurableSet_le (h.measurable_stopped (hθa n)
        (fun ω => (hθc n ω).comp_continuous (continuous_id.min continuous_const)
          fun t => mem_Iic.2 (min_le_right t (σ n ω))) k) measurable_const
    have htau : ∀ ω n m, (k : ℝ) ≤ h.S n ω → (k : ℝ) ≤ h.S m ω → h.tau n k ω = h.tau m k ω := by
      intro ω n m h1 h2
      exact WithTop.coe_inj.1 ((h.T_eq h1).symm.trans (h.T_eq h2))
    have h1 := main (E ∩ D) (hE.inter hDG) v₁ (min_le_left _ _) (by
      rintro ω ⟨-, hω⟩ n hn
      obtain ⟨m, hm1, hm2⟩ := mem_iUnion.1 hω
      rw [htau ω n m hn hm2]
      exact if_pos hm1)
    have h2 := main (E \ D) (hE.diff hDG) v₂ (min_le_right _ _) (by
      rintro ω ⟨-, hω⟩ n hn
      exact if_neg fun hc => hω (mem_iUnion.2 ⟨n, hc, hn⟩))
    have hDm : MeasurableSet D := (h.G).le k _ hDG
    calc p * P E = p * P (E ∩ D) + p * P (E \ D) := by
          rw [← mul_add, measure_inter_add_sdiff E hDm]
      _ ≤ P (E ∩ D ∩ (A k ∪ C k)) + P ((E \ D) ∩ (A k ∪ C k)) := add_le_add h1 h2
      _ = P (E ∩ (A k ∪ C k)) := by
          rw [← measure_inter_add_sdiff (E ∩ (A k ∪ C k)) hDm, inter_right_comm,
            ← inter_sdiff_right_comm]
  have hce : ∀ k, ∀ᵐ ω ∂P, p.toReal ≤ (P[(A k ∪ C k).indicator (1 : Ω → ℝ) | h.G k]) ω := by
    intro k
    have hm := (h.G).le k
    have hUm : MeasurableSet (A k ∪ C k) := (h.G).le (k + 1) _ ((hAG k).union (hCG k))
    have hint : Integrable ((A k ∪ C k).indicator (1 : Ω → ℝ)) P :=
      (integrable_const 1).indicator hUm
    have htrim : (fun _ => p.toReal) ≤ᵐ[P.trim hm]
        P[(A k ∪ C k).indicator (1 : Ω → ℝ) | h.G k] := by
      refine ae_le_of_forall_setIntegral_le (integrable_const _)
        (integrable_condExp.trim hm stronglyMeasurable_condExp) fun E hE _ => ?_
      rw [← setIntegral_trim hm stronglyMeasurable_const hE,
        ← setIntegral_trim hm stronglyMeasurable_condExp hE, setIntegral_condExp hm hint hE,
        setIntegral_indicator hUm, setIntegral_const]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      rw [mul_comm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hbound k E hE)
    exact ae_le_of_ae_le_trim htrim
  set Y : ℕ → Set Ω := fun n => if n = 0 then ∅ else A (n - 1) ∪ C (n - 1) with hY
  have hYm : ∀ n, MeasurableSet[h.G n] (Y n) := by
    intro n
    rcases n with _ | n
    · simp [hY]
    · simp only [hY, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact (hAG n).union (hCG n)
  have hlevy := ae_mem_limsup_atTop_iff (ℱ := h.G) P hYm
  filter_upwards [hlevy, ae_all_iff.2 hce] with ω h1 h2 hunb k₀
  have hdiv : Tendsto (fun n => ∑ k ∈ Finset.range n,
      (P[(Y (k + 1)).indicator (1 : Ω → ℝ) | h.G k]) ω) atTop atTop := by
    have hb : ∀ n : ℕ, p.toReal * n ≤ ∑ k ∈ Finset.range n,
        (P[(Y (k + 1)).indicator (1 : Ω → ℝ) | h.G k]) ω := by
      intro n
      have : ∀ k ∈ Finset.range n, p.toReal
          ≤ (P[(Y (k + 1)).indicator (1 : Ω → ℝ) | h.G k]) ω := by
        intro k _
        have e : Y (k + 1) = A k ∪ C k := by
          simp only [hY, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        rw [e]; exact h2 k
      have := Finset.card_nsmul_le_sum _ _ _ this
      rwa [Finset.card_range, nsmul_eq_mul, mul_comm] at this
    refine tendsto_atTop_mono hb ?_
    exact Tendsto.const_mul_atTop (ENNReal.toReal_pos hp0.ne' hpfin) tendsto_natCast_atTop_atTop
  have hio := (mem_limsup_iff_frequently_mem.1 (h1.2 hdiv))
  obtain ⟨m, hm, hmem⟩ := frequently_atTop.1 hio (k₀ + 1)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hmem' : ω ∈ A k ∪ C k := by
    simpa only [hY, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] using hmem
  have hkA : ω ∈ A k := by
    refine hmem'.resolve_right fun hc => ?_
    obtain ⟨n, hn⟩ := hunb (k + 1)
    exact absurd (mem_iInter.1 hc n) (not_lt.2 hn)
  obtain ⟨n, hS, htube⟩ := mem_iUnion.1 hkA
  set a := h.tau n k ω with ha
  set b := h.tau n ((k : ℝ≥0) + 1) ω with hb
  have hsa : s a ω = k := by
    rw [ha, h.s_tau, NNReal.coe_natCast, min_eq_left (le_trans (by linarith) hS)]
  have hsb : s b ω = k + 1 := by
    rw [hb, h.s_tau]
    push_cast
    exact min_eq_left hS
  have hbσ : b ≤ σ n ω := h.tau_le n _ ω
  have hab : a ≤ b := h.tau_mono n ω le_self_add
  refine ⟨k, by omega, n, a, b, hab, hbσ, hsa, hsb, fun t ht => ?_⟩
  have htσ : t ≤ σ n ω := ht.2.trans hbσ
  have haσ : a ≤ σ n ω := hab.trans hbσ
  have h1t : (k : ℝ) ≤ s t ω := hsa ▸ (h.strict n ω).monotoneOn haσ htσ ht.1
  have h2t : s t ω ≤ k + 1 := hsb ▸ (h.strict n ω).monotoneOn htσ hbσ ht.2
  set x : ℝ≥0 := (s t ω - k).toNNReal with hx
  have hxe : (x : ℝ) = s t ω - k := Real.coe_toNNReal _ (by linarith)
  have hx1 : x ≤ 1 := by
    rw [← NNReal.coe_le_coe, hxe, NNReal.coe_one]; linarith
  have htau : h.tau n ((k : ℝ≥0) + x) ω = t := h.tau_s htσ (by push_cast; rw [hxe]; ring)
  set v := (if θ a ω ≤ c then v₁ else v₂) with hv
  have hg : Continuous fun y : ℝ≥0 => |h.N n (k + y) ω - h.N n k ω + v * (y : ℝ)| :=
    (((((h.isTC (P := P) n).cont ω).comp (continuous_const.add continuous_id)).sub
      continuous_const).add (continuous_const.mul NNReal.continuous_coe)).abs
  have := le_of_rat hg (fun q hq => (htube q hq).le) hx1
  simpa only [N, htau, hxe, ← ha] using this

end Data

end IGBlueprint.PrintedIV.EndClock
