import MoT.S10Cg

/-!
# S10, comparison, part h: one scale, integrated
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open QuantumZipper (IsAdmissibleH Hbar neumannH kernelCov foldedCircle radius)
open QuantumZipper.TwoRadius (TRLHyp trlD tiltY)
open QuantumZipper.BdryExist (bU bDens)
open MoT.S03F1 (kerH IsFree)
open scoped NNReal ENNReal Real

namespace MoT.S10

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField}

theorem ed_law (hG : IsFree hWin kerH P G) (hm : Measurable G) {s t r R : ℝ}
    (N : Near (eta s t) t r (3 / 4 * Real.exp (-s)) R) :
    0 ≤ 2 * s + K0 + 2 * Real.log R ∧
      HasLaw (fun ω => G ω (edT s t) - smp (G ω) (pn R)) (gaussianReal 0 (2 * s + K0 + 2 * Real.log R).toNNReal) P := by
  have := N.prob
  have h := df_law hG hm N.adm N.admP (by simp)
  rw [N.kd_pin N.adm N.prob N.suppM, eta_energy] at h
  refine ⟨h.1, h.2.congr ?_⟩
  filter_upwards [smp_dens hG (edT_nonneg s t)] with ω h1
  rw [df, eta, h1]

theorem incr_nonneg (hG : IsFree hWin kerH P G) (hm : Measurable G) {s r R : ℝ}
    (N : Near (eta s 0) 0 r (3 / 4 * Real.exp (-s)) R) : 0 ≤ 2 * s + K0 - Eb s r := by
  have := N.prob; have hb := N.probB
  have h := (df_law hG hm N.adm N.admB (by rw [measure_univ, hb.measure_univ])).1
  rw [N.kd_self, eta_energy] at h
  exact h

/-- Joint integrability of `f · edD`. -/
theorem int_edD (hG : IsFree hWin kerH P G) (hm : Measurable G) {S : Set ℝ} (hS : MeasurableSet S)
    (hSf : volume S < ⊤) {s r R : ℝ} (N : ∀ t ∈ S, Near (eta s t) t r (3 / 4 * Real.exp (-s)) R)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ t, |f t| ≤ M) (γ : ℝ) :
    Integrable (fun p : Ω × ℝ => f p.2 * edD γ G R s p.2 p.1) (P.prod (volume.restrict S)) := by
  have := hG.prob
  rcases S.eq_empty_or_nonempty with h | ⟨t₀, h0⟩
  · subst h; simp
  exact int_exp hS hSf (Z := fun t ω => G ω (edT s t) - smp (G ω) (pn R))
    ((meas_ed hm s).sub (((measurable_smp _).comp hm).comp measurable_snd)) (ed_law hG hm (N t₀ h0)).1
    (fun t ht => (ed_law hG hm (N t ht)).2) hf hM _ _

/-- **One scale.** -/
theorem step (hG : IsFree hWin kerH P G) (hm : Measurable G) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {S : Set ℝ} (hS : MeasurableSet S) (hSf : volume S < ⊤) {R : ℝ} (hSR : ∀ t ∈ S, |t| + 1 ≤ R)
    (hR1 : 1 ≤ R) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ t, |f t| ≤ M) {s K W B : ℝ} {k : ℕ}
    (hr : 3 / 4 * Real.exp (-s) < radius k) (hK : vD s (radius k) + 2 * Real.log R ≤ K) (hK0 : 0 ≤ K)
    (hW : 2 * s + K0 - Eb s (radius k) ≤ W) (hB : 0 < B)
    (hv : Real.exp (γ ^ 2 / 4 * vD s (radius k)) - 1 ≤ B ^ 2) :
    ∫ ω, |∫ t in S, (f t * edD γ G R s t ω - f t * bDens γ (fun ω => smp (G ω)) R k t ω)| ∂P ≤
      (√(M ^ 2 * ((1 + Real.exp (γ ^ 2 / 4 * W)) *
            (Real.exp ((γ - max 0 ((3 * γ - 2) / 4)) ^ 2 * K / 2) *
            Real.exp ((γ ^ 2 / 2 - (max 0 ((3 * γ - 2) / 4)) ^ 2) * Real.log (1 / radius k)))) *
            (2 * (2 * radius k) * volume.real S))
        + M * (2 * (Real.exp ((γ / 2 + (2 - γ) / 4) ^ 2 * K / 2) *
            Real.exp (-((2 - γ) ^ 2 / 16) * Real.log (1 / radius k)))) * volume.real S) +
      M * (Real.exp (γ ^ 2 / 4 * Real.log R) * B) * volume.real S := by
  have := hG.prob
  set r := radius k with hrk
  have hr0 : 0 < r := QuantumZipper.radius_pos k
  have hr1 : r ≤ 1 := QuantumZipper.BdryExist.radius_le_one k
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have N0 : Near (eta s 0) 0 r (3 / 4 * Real.exp (-s)) R := near hr (by simpa using hr1.trans hR1)
  have N : ∀ t ∈ S, Near (eta s t) t r (3 / 4 * Real.exp (-s)) R := fun t ht =>
    near hr (by linarith [hSR t ht])
  have hbp : IsProbabilityMeasure (bet s r 0) := N0.probB
  have hw := incr_nonneg hG hm N0
  have hvD : 0 ≤ vD s r := Eb_ge hG hm N0
  have hL0 : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr0).2 hr1)
  have hlR : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hT := trl_hyp (S := S) (K := K) (W := W) hG hm hr (hr1.trans hR1) (fun t ht => by linarith [hSR t ht])
    hK (by linarith) hW (hw.trans hW)
  have hcore := QuantumZipper.TwoRadius.trl_bound hγ hγ2 (δ := 2 * r) (by positivity) hS hSf hf hM hT
    (fun t _ => le_rfl) (fun t _ => le_rfl)
  -- integrability
  have i1 := int_edD hG hm hS hSf N hf hM γ
  have i2 := QuantumZipper.BdryExist.integrable_fDens (smp_free hG hm) hS hSf hSR γ hf hM k
  have hEv : 0 ≤ Eb s r + 2 * Real.log R := by
    have : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
    have h := hvD; unfold vD at h; linarith
  have i3 : Integrable (fun p : Ω × ℝ => f p.2 * cA γ G s r R p.2 p.1) (P.prod (volume.restrict S)) :=
    int_exp hS hSf (Z := cU G s r R) (meas_cU hm s r R) hEv hT.lawU hf hM _ _
  set a := Real.exp (-(γ ^ 2 / 8) * vD s r) with ha
  have ha1 : a ≤ 1 := by
    rw [ha, Real.exp_le_one_iff]; have : 0 ≤ γ ^ 2 / 8 * vD s r := by positivity
    linarith
  set T : Ω → ℝ := fun ω => ∫ t in S, trlD γ f (fun _ => Real.log (1 / r))
      (fun _ => (2 * s + K0 - Eb s r).toNNReal) (cU G s r R) (cD G s r R) t ω with hTd
  set H : Ω × ℝ → ℝ := fun p => f p.2 * cA γ G s r R p.2 p.1 -
    f p.2 * bDens γ (fun ω => smp (G ω)) R k p.2 p.1 with hH
  have iH : Integrable H (P.prod (volume.restrict S)) := i3.sub i2
  have hsplit : ∀ᵐ ω ∂P, ∫ t in S, (f t * edD γ G R s t ω - f t * bDens γ (fun ω => smp (G ω)) R k t ω) =
      (∫ t in S, H (ω, t)) - a * T ω := by
    filter_upwards [i1.prod_right_ae, i2.prod_right_ae, i3.prod_right_ae] with ω j1 j2 j3
    have e : a * T ω = ∫ t in S, (f t * cA γ G s r R t ω - f t * edD γ G R s t ω) := by
      rw [hTd, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t => trlD_eq hw f t ω)
    have j4 : Integrable (fun t => H (ω, t)) (volume.restrict S) := j3.sub j2
    have j5 : Integrable (fun t => f t * cA γ G s r R t ω - f t * edD γ G R s t ω) (volume.restrict S) := j3.sub j1
    rw [e, ← integral_sub j4 j5]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hH]; ring
  have iaT : Integrable (fun ω => a * T ω) P := by
    have h := (i3.sub i1).integral_prod_left
    refine h.congr (ae_of_all _ fun ω => ?_)
    show ∫ t in S, (f t * cA γ G s r R t ω - f t * edD γ G R s t ω) = a * T ω
    rw [hTd, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => (trlD_eq hw f t ω).symm)
  have hHb : ∫ ω, |∫ t in S, H (ω, t)| ∂P ≤ M * (Real.exp (γ ^ 2 / 4 * Real.log R) * B) * volume.real S := by
    refine mean_int_le hS hSf iH fun t ht => ?_
    have h := cA_close hG hm (γ := γ) (N t ht) hB hv
    have e : ∀ ω, |H (ω, t)| = |f t| * |cA γ G s r R t ω - bDens γ (fun ω => smp (G ω)) R k t ω| := fun ω => by
      rw [← abs_mul, mul_sub]
    simp_rw [e]
    rw [integral_const_mul]
    exact mul_le_mul (hM t) h (integral_nonneg fun _ => abs_nonneg _) hM0
  have iHω : Integrable (fun ω => ∫ t in S, H (ω, t)) P := iH.integral_prod_left
  calc _ = ∫ ω, |(∫ t in S, H (ω, t)) - a * T ω| ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hsplit] with ω h using by rw [h]
    _ ≤ ∫ ω, (|a * T ω| + |∫ t in S, H (ω, t)|) ∂P := by
        refine integral_mono (iHω.sub iaT).abs (iaT.abs.add iHω.abs) fun ω => ?_
        have := abs_sub (∫ t in S, H (ω, t)) (a * T ω)
        show |(∫ t in S, H (ω, t)) - a * T ω| ≤ |a * T ω| + |∫ t in S, H (ω, t)|
        linarith
    _ = a * ∫ ω, |T ω| ∂P + ∫ ω, |∫ t in S, H (ω, t)| ∂P := by
        rw [integral_add iaT.abs iHω.abs, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        show |a * T ω| = a * |T ω|
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ 1 * ∫ ω, |T ω| ∂P + M * (Real.exp (γ ^ 2 / 4 * Real.log R) * B) * volume.real S :=
        add_le_add (mul_le_mul_of_nonneg_right ha1 (integral_nonneg fun _ => abs_nonneg _)) hHb
    _ ≤ _ := by
        rw [one_mul]
        exact add_le_add hcore le_rfl

end MoT.S10
