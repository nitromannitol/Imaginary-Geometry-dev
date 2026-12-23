import IGBlueprint.Lib.ExtZhanShift
import IGBlueprint.Lib.SemimartExit
import InteractingSLE.Spec.Sec2.RestartMarkov

/-! # The Markov property: `exp (-acc t) f(X t)` is a martingale -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped NNReal ENNReal
open QuantumZipper QuantumZipper.RS QuantumZipper.StrongMarkov InteractingSLE

namespace IGBlueprint.Lib.ExtZhan

variable {κ : ℝ} {ι : Type} [Fintype ι]

open Classical in
/-- The functional `exp (-Λ)` on path space, set to `1` off the good set. -/
def Psi (κ : ℝ) (G : Set CPath) (m : ι → ι → ℝ) (c : CPath) (x : ι → ℝ) : ℝ :=
  if c ∈ G then Real.exp (-Lam (drive κ canonBM c) m x) else 1

/-- Everything about the canonical space used below. -/
structure Canon (κ : ℝ) (μ : Measure CPath) (G : Set CPath) : Prop where
  bm : IsBrownianReal canonBM μ
  meas : MeasurableSet G
  full : μ Gᶜ = 0
  good : ∀ c ∈ G, Alive (drive κ canonBM c) ∧ Tame (drive κ canonBM c)
  frame : ∃ 𝓕, TFrame κ (μ.comap (Subtype.val : G → CPath)) 𝓕 (fun t (ω : G) => canonBM t ω)

variable {μ : Measure CPath} {G : Set CPath}

theorem Canon.measurable_Psi (h : Canon κ μ G) (m : ι → ι → ℝ) (a b : ι) :
    Measurable (Function.uncurry fun (x : Cfg a b) (c : CPath) => Psi κ G m c x) := by
  classical
  refine measurable_uncurry_of_continuous_of_measurable (fun c => ?_) fun x => ?_
  · by_cases hc : c ∈ G
    · simp only [Psi, hc, ite_true]
      exact Real.continuous_exp.comp (continuousOn_iff_continuous_domRestrict.1
        (contDiffOn_Lam (h.good c hc).1 (h.good c hc).2 m a b 0).continuousOn).neg
    · simp only [Psi, hc, ite_false]; exact continuous_const
  · obtain ⟨𝓕, tf⟩ := h.frame
    refine measurable_of_restrict_of_restrict_compl h.meas ?_ ?_
    · have h1 := Real.measurable_exp.comp (measurable_Lam tf m x.2).neg
      have e : G.domRestrict (fun c => Psi κ G m c x) =
          fun c : G => Real.exp (-Lam (drive κ (fun t (ω : G) => canonBM t ω) c) m x) := by
        funext c
        simp only [domRestrict_apply, Psi, c.2, ite_true]; rfl
      rw [e]; exact h1
    · have e : (Gᶜ).domRestrict (fun c => Psi κ G m c x) = fun _ => (1 : ℝ) := by
        funext c
        have : (c : CPath) ∉ G := c.2
        simp [domRestrict_apply, Psi, this]
      rw [e]; exact measurable_const

theorem Psi_nonneg (m : ι → ι → ℝ) (c : CPath) (x : ι → ℝ) : 0 ≤ Psi κ G m c x := by
  unfold Psi; split_ifs <;> positivity

theorem Psi_le_one {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) (c : CPath) (x : ι → ℝ) :
    Psi κ G m c x ≤ 1 := by
  unfold Psi; split_ifs
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (Lam_nonneg hm x))
  · exact le_rfl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ}

theorem ae_mem_good (h : Canon κ μ G) {Y : Ω → CPath} (hY : Measurable Y) (hl : P.map Y = μ) :
    ∀ᵐ ω ∂P, Y ω ∈ G := by
  have h1 : P (Y ⁻¹' Gᶜ) = 0 := by rw [← Measure.map_apply hY h.meas.compl, hl, h.full]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with ω hω
  by_contra hc; exact hω hc

/-- The law of the driving motion on path space. -/
theorem exists_canon (hκ : 0 < κ) (hκ4 : κ < 4) (tf : Frame κ P 𝓕 B) :
    ∃ G, Canon κ (P.map (toCPath B tf.cont)) G := by
  have hP := tf.bm.isProbabilityMeasure'
  have hBm : ∀ t, Measurable (B t) := fun t => (tf.bm.2.1 t).mono (𝓕.le t) le_rfl
  have hm := measurable_toCPath hBm tf.cont
  have : IsProbabilityMeasure (P.map (toCPath B tf.cont)) := inferInstance
  have hμ := isBrownianReal_canonBM tf.bm.1.toIsPreBrownianReal hBm tf.cont
  obtain ⟨G, h1, h2, h3, h4⟩ := exists_goodset hκ hκ4 hμ
  exact ⟨G, hμ, h1, h2, h3, h4⟩

theorem FF_eq_Psi (tf : TFrame κ P 𝓕 B) (h : Canon κ (P.map (toCPath B tf.cont)) G) (m : ι → ι → ℝ)
    {a b : ι} {x : ι → ℝ} (hx : x ∈ Cfg a b) :
    FF κ P B m x = ∫ c, Psi κ G m c x ∂(P.map (toCPath B tf.cont)) := by
  have hBm : ∀ t, Measurable (B t) := fun t => (tf.bm.2.1 t).mono (𝓕.le t) le_rfl
  have hm := measurable_toCPath hBm tf.cont
  have hΨ : Measurable fun c => Psi κ G m c x := (h.measurable_Psi m a b).of_uncurry_left (x := ⟨x, hx⟩)
  rw [integral_map hm.aemeasurable hΨ.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_good h hm rfl] with ω hω
  simp only [Psi, hω, ite_true]; rfl

/-- **The restart identity.** -/
theorem markov (hκ : 0 < κ) (hκ4 : κ < 4) (tf : TFrame κ P 𝓕 B) {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j)
    {a b : ι} {x : ι → ℝ} (hx : x ∈ Cfg a b) (t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕 t] A) :
    ∫ ω in A, Real.exp (-Lam (drive κ B ω) m x) ∂P =
      ∫ ω in A, disc (drive κ B ω) x (lamR m) (FF κ P B m) t ∂P := by
  have hP := tf.bm.isProbabilityMeasure'
  have hBm : ∀ t, Measurable (B t) := fun t => (tf.bm.2.1 t).mono (𝓕.le t) le_rfl
  obtain ⟨G, hG⟩ := exists_canon hκ hκ4 tf.toFrame
  set μ := P.map (toCPath B tf.cont) with hμ
  have hμP : IsProbabilityMeasure μ := inferInstance
  -- the restarted path
  have hsc : ∀ ω, Continuous (smShift B (fun _ => t) · ω) := fun ω =>
    ((tf.cont ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hsm : ∀ s, Measurable (smShift B (fun _ => t) s) := fun s => (hBm _).sub (hBm _)
  set Y := toCPath (smShift B (fun _ => t)) hsc with hY
  have hYm : Measurable Y := measurable_toCPath hsm hsc
  have hind := Sec2.Restart.indep_future tf.bm t
  have hYl : P.map Y = μ := map_toCPath_eq
    (isBrownianReal_smShift tf.bm.1.toIsPreBrownianReal tf.cont hBm (Sec2.Restart.indep_future tf.bm)
      (isStoppingTime_const 𝓕 t)).toIsPreBrownianReal tf.bm.1.toIsPreBrownianReal hsm hBm hsc tf.cont
  have hAm : MeasurableSet A := 𝓕.le t _ hA
  -- the state at time `t`
  let z : Ω → ℝ := A.indicator fun ω => Real.exp (-acc (drive κ B ω) x (lamR m) t)
  have hzm : Measurable[𝓕 t] z := Measurable.indicator
    (Real.measurable_exp.comp (tf.toFrame.measurable_acc (Cfg.pos hx) (contOn_lamR m) t).neg) hA
  let st : Ω → Cfg a b := fun ω => ⟨Xv (drive κ B ω) x t, (tf.alive ω).Xv_mem_Cfg hx t.coe_nonneg⟩
  have hstm : Measurable[𝓕 t] st :=
    @Measurable.subtype_mk _ _ (𝓕 t) _ _ _ (tf.toFrame.measurable_Xv (Cfg.pos hx) t) _
  have hz01 : ∀ ω, 0 ≤ z ω ∧ z ω ≤ 1 := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [z, indicator_of_mem hω]
      refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)⟩
      exact intervalIntegral.integral_nonneg t.coe_nonneg fun s _ => lamR_nonneg hm _
    · simp [z, indicator_of_notMem hω]
  set S : Ω → ℝ × Cfg a b := fun ω => (z ω, st ω) with hS
  have hSm' : Measurable[𝓕 t] S := hzm.prodMk hstm
  have hSm : Measurable S := hSm'.mono (𝓕.le t) le_rfl
  have hI : IndepFun S Y P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) hSm'.comap_le
    rw [hY]
    change MeasurableSpace.comap _ (MeasurableSpace.comap Subtype.val MeasurableSpace.pi) ≤ _
    rw [MeasurableSpace.comap_comp]; exact le_rfl
  have hjoint : P.map (fun ω => (S ω, Y ω)) = (P.map S).prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hSm.aemeasurable hYm.aemeasurable).1 hI, hYl]
  have hSP : IsProbabilityMeasure (P.map S) := inferInstance
  let Φ : (ℝ × Cfg a b) × CPath → ℝ := fun p => p.1.1 * Psi κ G m p.2 p.1.2
  have hΦ : Measurable Φ := measurable_fst.fst.mul
    ((hG.measurable_Psi m a b).comp (measurable_fst.snd.prodMk measurable_snd))
  have hz01' : ∀ᵐ p ∂(P.map S).prod μ, 0 ≤ p.1.1 ∧ p.1.1 ≤ 1 := by
    rw [← hjoint, ae_map_iff (hSm.prodMk hYm).aemeasurable]
    · exact ae_of_all _ fun ω => hz01 ω
    · exact (measurableSet_le measurable_const measurable_fst.fst).inter
        (measurableSet_le measurable_fst.fst measurable_const)
  have hΦi : Integrable Φ ((P.map S).prod μ) := by
    refine Integrable.of_bound hΦ.aestronglyMeasurable 1 ?_
    filter_upwards [hz01'] with p hp
    have h1 := Psi_nonneg (κ := κ) (G := G) m p.2 p.1.2
    have h2 := Psi_le_one (κ := κ) (G := G) hm p.2 p.1.2
    rw [Real.norm_of_nonneg (mul_nonneg hp.1 h1)]
    nlinarith [mul_le_mul hp.2 h2 h1 zero_le_one]
  have e1 : ∫ ω in A, Real.exp (-Lam (drive κ B ω) m x) ∂P = ∫ ω, Φ (S ω, Y ω) ∂P := by
    rw [← integral_indicator hAm]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_good hG hYm hYl] with ω hω
    by_cases hωA : ω ∈ A
    · have hgood := hG.good _ hω
      have hdr : ∀ s : ℝ, 0 ≤ s → drive κ canonBM (Y ω) s = drive κ B ω (t + s) - drive κ B ω t := by
        intro s hs
        simp only [drive, hY, canonBM_toCPath, smShift, Real.toNNReal_add t.coe_nonneg hs,
          Real.toNNReal_coe]
        ring
      have h3 := Lam_shift (tf.alive ω) (tf.tame ω) hgood.1 hgood.2 t.coe_nonneg hdr m hx
      simp only [indicator_of_mem hωA, Φ, hS, z, Psi, hω, ite_true, st]
      rw [h3, neg_add, Real.exp_add]
    · simp [indicator_of_notMem hωA, Φ, hS, z]
  have e2 : ∫ ω in A, disc (drive κ B ω) x (lamR m) (FF κ P B m) t ∂P =
      ∫ p, ∫ c, Φ (p, c) ∂μ ∂(P.map S) := by
    rw [integral_map hSm.aemeasurable hΦi.integral_prod_left.aestronglyMeasurable, ← integral_indicator hAm]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Φ, integral_const_mul]
    rw [← FF_eq_Psi tf hG m (st ω).2]
    by_cases hωA : ω ∈ A
    · simp only [indicator_of_mem hωA, hS, z, st, disc]
    · simp [indicator_of_notMem hωA, hS, z]
  rw [e1, e2, ← integral_prod _ hΦi, ← hjoint,
    integral_map (hSm.prodMk hYm).aemeasurable (hjoint ▸ hΦi).aestronglyMeasurable]

end IGBlueprint.Lib.ExtZhan
