import MoTWeld.BesselKernel
import MoTWeld.LateralLaw

/-!
# The motion with positive drift, conditioned to stay positive, exists and has one law

`driftLaw`: the law which Section 76 describes by its finite-dimensional kernels is the law of the conditioned motion of `MoT`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.StripLaw

open MoT.S04L1

variable {v m : ℝ}

/-- The path up to the time `s`. -/
def stp (s : ℝ≥0) (X : Path) : Path := ⟨fun u => X (min s u), by fun_prop⟩

theorem stp_apply (s u : ℝ≥0) (X : Path) : stp s X u = X (min s u) := rfl

theorem stp_self (s : ℝ≥0) (X : Path) : stp s X s = X s := by rw [stp_apply, min_self]

theorem measurable_stp (s : ℝ≥0) : Measurable (stp s) :=
  ContinuousMap.measurable_iff_eval.2 fun u => measurable_eval (min s u)

theorem measurable_evs {n : ℕ} (t : Fin n → ℝ≥0) : Measurable fun (w : Path) (i : Fin n) => w (t i) :=
  measurable_pi_iff.2 fun i => measurable_eval (t i)

/-- `ext_of_fdd` for finite measures. -/
theorem ext_fin {μ ν : Measure Path} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h0 : μ univ = ν univ)
    (h : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), StrictMono t → 0 < t 0 →
      μ.map (fun w i => w (t i)) = ν.map (fun w i => w (t i))) : μ = ν := by
  by_cases hz : μ univ = 0
  · have hz' : ν univ = 0 := h0 ▸ hz
    rw [Measure.measure_univ_eq_zero.1 hz, Measure.measure_univ_eq_zero.1 hz']
  · have ht : μ univ ≠ ∞ := measure_ne_top _ _
    have p1 : IsProbabilityMeasure ((μ univ)⁻¹ • μ) := ⟨by
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hz ht]⟩
    have p2 : IsProbabilityMeasure ((μ univ)⁻¹ • ν) := ⟨by
      rw [Measure.smul_apply, smul_eq_mul, ← h0, ENNReal.inv_mul_cancel hz ht]⟩
    have e : (μ univ)⁻¹ • μ = (μ univ)⁻¹ • ν := ext_of_fdd fun n t h1 h2 => by
      have a : ∀ ρ : Measure Path, AEMeasurable (fun (w : Path) (i : Fin (n + 1)) => w (t i)) ρ := fun _ => (measurable_evs t).aemeasurable
      rw [Measure.map_smul, Measure.map_smul, h n t h1 h2] <;> exact a _
    have e2 := congrArg (fun ρ => μ univ • ρ) e
    simpa only [smul_smul, ENNReal.mul_inv_cancel hz ht, one_smul] using e2

/-! ## Existence -/

/-- The motion after the time `s`, given its past. -/
theorem past_rect (hv : 0 < v) (s : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) {A : Set Path} {B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    condPosFrom v m 0 {w | stp s w ∈ A ∧ w (s + t) ∈ B} = ∫⁻ w in stp s ⁻¹' A, nxt v m t (w s) B ∂condPosFrom v m 0 := by
  have hp := isProbabilityMeasure_condPosFrom v m 0
  set P := condPosFrom v m 0
  have hS : MeasurableSet {w : Path | w (s + t) ∈ B} := measurable_eval _ hB
  have hg : Measurable (B.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hB
  have hk : Measurable fun w : Path => nxt v m t (w s) B :=
    ((Measure.measurable_coe hB).comp (measurable_nxt v m t)).comp (measurable_eval s)
  have ek : ∀ y, ∫⁻ z, B.indicator (1 : ℝ → ℝ≥0∞) z ∂nxt v m t y = nxt v m t y B := fun y => lintegral_indicator_one hB
  have e1 : ∀ f : Path → ℝ≥0∞, ∫⁻ w, f w ∂P.restrict {w | w (s + t) ∈ B} = ∫⁻ w, f w * B.indicator 1 (w (s + t)) ∂P := by
    intro f
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun w => ?_
    by_cases hw : w (s + t) ∈ B
    · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ {w : Path | w (s + t) ∈ B} from hw), Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hw, indicator_of_notMem (show w ∉ {w : Path | w (s + t) ∈ B} from hw), mul_zero]
  have e2 : ∀ f : Path → ℝ≥0∞, Measurable f →
      ∫⁻ w, f w ∂P.withDensity (fun w => nxt v m t (w s) B) = ∫⁻ w, f w * nxt v m t (w s) B ∂P := by
    intro f hf
    rw [lintegral_withDensity_eq_lintegral_mul _ hk hf]
    exact lintegral_congr fun w => mul_comm _ _
  have tot : (P.restrict {w | w (s + t) ∈ B}) univ = (P.withDensity fun w => nxt v m t (w s) B) univ := by
    have h := past_one (v := v) (m := m) hv le_rfl s ht (φ := fun _ => 1) measurable_const hg
    simp only [ek] at h
    rw [← lintegral_one, ← lintegral_one, e1, e2 _ measurable_const]
    exact h
  have f1 : IsFiniteMeasure (P.withDensity fun w => nxt v m t (w s) B) := ⟨by rw [← tot]; exact measure_lt_top _ _⟩
  have key : (P.restrict {w | w (s + t) ∈ B}).map (stp s) = (P.withDensity fun w => nxt v m t (w s) B).map (stp s) := by
    refine ext_fin ?_ fun n τ hτ hτ0 => ?_
    · rw [Measure.map_apply (measurable_stp s) .univ, Measure.map_apply (measurable_stp s) .univ, preimage_univ, tot]
    · rw [Measure.map_map (measurable_evs τ) (measurable_stp s), Measure.map_map (measurable_evs τ) (measurable_stp s)]
      have hm : Measurable ((fun (w : Path) (i : Fin (n + 1)) => w (τ i)) ∘ stp s) := (measurable_evs τ).comp (measurable_stp s)
      refine Measure.ext_of_lintegral _ fun Φ hΦ => ?_
      rw [lintegral_map hΦ hm, lintegral_map hΦ hm, e1]
      refine Eq.trans ?_ (e2 _ (hΦ.comp hm)).symm
      have h := past_fin (v := v) (m := m) hv ht hg (n + 1) le_rfl s τ hτ
        (fun i => hτ0.trans_le (hτ.monotone (Fin.zero_le i))) Φ hΦ
      simp only [ek] at h
      exact h
  have h := congrArg (fun ρ => ρ A) key
  simp only [Measure.map_apply (measurable_stp s) hA, Measure.restrict_apply (measurable_stp s hA),
    withDensity_apply _ (measurable_stp s hA)] at h
  exact h

theorem positiveDrift_from (hv : 0 < v) (hm : 0 < m) : PositiveDrift v m (condPosFrom v m 0) := by
  have hp := isProbabilityMeasure_condPosFrom v m 0
  have h0 := ae_condPosFrom_zero v m le_rfl
  have h1 := ae_pos hv hm.le le_rfl
  have hn : ∀ s : ℝ≥0, ∀ᵐ w ∂condPosFrom v m 0, 0 ≤ w s := fun s => by
    filter_upwards [h0, h1] with w a b
    rcases eq_zero_or_pos s with rfl | hs
    · exact a.ge
    · exact (b s hs).le
  refine ⟨hp, ?_, fun s t ht => ?_⟩
  · filter_upwards [h0, h1] with w a b
    exact ⟨w.continuous, a, b⟩
  · have ht' : (0 : ℝ) < t := ht
    have hs : ∀ᵐ x ∂(condPosFrom v m 0).map (stp s), 0 ≤ x s := by
      refine (ae_map_iff (measurable_stp s).aemeasurable (measurableSet_le measurable_const (measurable_eval s))).2 ?_
      filter_upwards [hn s] with w hw
      rwa [stp_self]
    refine ⟨(measurable_stp s).aemeasurable, (measurable_eval _).aemeasurable,
      ⟨fun x => nxt v m t (x s), (measurable_nxt v m t).comp (measurable_eval s), ?_⟩, ?_, fun A B hA hB => ?_⟩
    · filter_upwards [hs] with x hx using nxt_eq hv hm ht' hx
    · filter_upwards [hs] with x hx
      rw [nxt_eq hv hm ht' hx]; exact isProb_nxt hv hx ht
    · refine (past_rect hv s ht hA hB).trans ?_
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hn s] with w hw
      show _ = weight (volume.restrict (Ioi 0)) (positiveDriftDensity v m t (stp s w s)) B
      rw [stp_self, nxt_eq hv hm ht' hw]

/-! ## Uniqueness -/

theorem drift_rect (hv : 0 < v) (hm : 0 < m) {X : Measure Path} (H : PositiveDrift v m X) (s : ℝ≥0) {t : ℝ≥0} (ht : 0 < t)
    {A : Set Path} {B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    X {w | stp s w ∈ A ∧ w (s + t) ∈ B} = ∫⁻ w in stp s ⁻¹' A, nxt v m t (w s) B ∂X := by
  have ht' : (0 : ℝ) < t := ht
  refine ((H.2.2 s t ht).2.2.2.2 A B hA hB).trans ?_
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [H.2.1] with w hw
  have h0 : 0 ≤ w s := by
    rcases eq_zero_or_pos s with rfl | hs
    · exact hw.2.1.ge
    · exact (hw.2.2 s hs).le
  show weight (volume.restrict (Ioi 0)) (positiveDriftDensity v m t (stp s w s)) B = _
  rw [stp_self, nxt_eq hv hm ht' h0]

theorem measurable_snoc (n : ℕ) : Measurable fun p : (Fin n → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (n + 1) → ℝ) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using measurable_snd
  · have h : Measurable fun p : (Fin n → ℝ) × ℝ => p.1 j := (measurable_pi_apply j).comp measurable_fst
    simpa using h

/-- The values at finitely many times, the first one zero. -/
theorem fdd_unique (hv : 0 < v) (hm : 0 < m) {X Y : Measure Path} (HX : PositiveDrift v m X) (HY : PositiveDrift v m Y) (n : ℕ) :
    ∀ t : Fin (n + 1) → ℝ≥0, StrictMono t → t 0 = 0 → X.map (fun w i => w (t i)) = Y.map (fun w i => w (t i)) := by
  have pX := HX.1
  have pY := HY.1
  induction n with
  | zero =>
    intro t _ h0
    have e : ∀ {Z : Measure Path}, PositiveDrift v m Z → Z.map (fun w i => w (t i)) = Measure.dirac 0 := fun {Z} HZ => by
      have := HZ.1
      have h : (fun (w : Path) (i : Fin 1) => w (t i)) =ᵐ[Z] fun _ => 0 := by
        filter_upwards [HZ.2.1] with w hw
        funext i
        rw [Subsingleton.elim i 0, h0, hw.2.1]; rfl
      rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]
    rw [e HX, e HY]
  | succ n ih =>
    intro t ht h0
    let t' : Fin (n + 1) → ℝ≥0 := fun i => t i.castSucc
    have ht' : StrictMono t' := fun i j h => ht (Fin.castSucc_lt_castSucc_iff.2 h)
    have hE := ih t' ht' h0
    let s := t' (Fin.last n)
    have hlt : s < t (Fin.last (n + 1)) := ht (Fin.castSucc_lt_last _)
    let u := t (Fin.last (n + 1)) - s
    have hu : 0 < u := tsub_pos_of_lt hlt
    have hsu : s + u = t (Fin.last (n + 1)) := add_tsub_cancel_of_le hlt.le
    let J : Path → (Fin (n + 1) → ℝ) × ℝ := fun w => (fun i => w (t' i), w (t (Fin.last (n + 1))))
    have hJ : Measurable J := (measurable_evs t').prodMk (measurable_eval _)
    have rect : ∀ {Z : Measure Path}, PositiveDrift v m Z → ∀ {A : Set (Fin (n + 1) → ℝ)} {B : Set ℝ}, MeasurableSet A →
        MeasurableSet B → Z.map J (A ×ˢ B) = ∫⁻ y in A, nxt v m u (y (Fin.last n)) B ∂Z.map (fun w i => w (t' i)) := by
      intro Z HZ A B hA hB
      have hk : Measurable fun y : Fin (n + 1) → ℝ => nxt v m u (y (Fin.last n)) B :=
        ((Measure.measurable_coe hB).comp (measurable_nxt v m u)).comp (measurable_pi_apply _)
      have est : ∀ w : Path, (fun i => stp s w (t' i)) = fun i => w (t' i) := fun w => by
        funext i
        rw [stp_apply, min_eq_right (ht'.monotone (Fin.le_last i))]
      have h := drift_rect hv hm HZ s hu (measurable_evs t' hA) hB
      have a1 : stp s ⁻¹' ((fun (w : Path) i => w (t' i)) ⁻¹' A) = (fun (w : Path) i => w (t' i)) ⁻¹' A := by
        ext w; simp only [mem_preimage, est]
      have a2 : {w : Path | stp s w ∈ (fun (w : Path) i => w (t' i)) ⁻¹' A ∧ w (s + u) ∈ B} = J ⁻¹' (A ×ˢ B) := by
        ext w; simp only [mem_preimage, est, hsu, mem_ofPred_eq, mem_prod, J]
      rw [a1, a2] at h
      rw [Measure.map_apply hJ (hA.prod hB), h, setLIntegral_map hA hk (measurable_evs t')]
    have hJJ : X.map J = Y.map J := by
      refine Measure.ext_prod fun {A B} hA hB => ?_
      rw [rect HX hA hB, rect HY hA hB, hE]
    have hc : (fun (w : Path) i => w (t i)) = (fun p : (Fin (n + 1) → ℝ) × ℝ => (Fin.snoc p.1 p.2 : Fin (n + 2) → ℝ)) ∘ J := by
      funext w i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [J]
      · simp [J, t']
    rw [hc, ← Measure.map_map (measurable_snoc _) hJ, ← Measure.map_map (measurable_snoc _) hJ, hJJ]

theorem drift_unique (hv : 0 < v) (hm : 0 < m) {X Y : Measure Path} (HX : PositiveDrift v m X) (HY : PositiveDrift v m Y) :
    X = Y := by
  have := HX.1
  have := HY.1
  refine ext_of_fdd fun n t ht h0 => ?_
  have h := fdd_unique hv hm HX HY (n + 1) (Fin.cons 0 t) (by
    intro i j hij
    refine Fin.cases (fun hij => ?_) (fun i hij => ?_) i hij
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 hij)
      simpa using h0.trans_le (ht.monotone (Fin.zero_le j))
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 ((Fin.succ_pos i).trans hij))
      simpa using ht (Fin.succ_lt_succ_iff.1 hij)) rfl
  have hr : Measurable fun (y : Fin (n + 2) → ℝ) (i : Fin (n + 1)) => y i.succ :=
    measurable_pi_iff.2 fun i => measurable_pi_apply i.succ
  have h2 := congrArg (Measure.map fun (y : Fin (n + 2) → ℝ) (i : Fin (n + 1)) => y i.succ) h
  rw [Measure.map_map hr (measurable_evs _), Measure.map_map hr (measurable_evs _)] at h2
  exact h2

section

open MoT.S04L1

/-- **The motion with drift `m` and variance `v`, conditioned to stay positive**, is the conditioned motion of `MoT`. -/
theorem driftLaw :
    ∀ v m : ℝ, 0 < v → 0 < m → ∀ X : Measure C(ℝ≥0, ℝ), PositiveDrift v m X ↔ X = Lev.condPosLaw v m := by
  intro v m hv hm X
  rw [← condPosFrom_zero hv.le m]
  exact ⟨fun H => drift_unique hv hm H (positiveDrift_from hv hm), fun e => e ▸ positiveDrift_from hv hm⟩

end

end MoT.Weld.StripLaw
