import MoT.S07HG
import MoT.S07HK
import MoT.S07G

/-!
# S07H, file O: the reversed marked driver of the ray is a `Drive`

The filtration is `s ↦ 𝒟_{t₀+s}` with the null sets added. Outside a null set the driving angle and the force angle are lifts of `U`, `V`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S07H

open InteractingSLE.Ito (nullAugmented le_nullAugmented measurableSet_nullAugmented_of_null)

section Known

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {a : Ω → PlaneRay}

theorem meas_drivenBy {T r : ℝ} (h : -r ≤ T) : Measurable[(Anc7.drivenBy T).comap a] fun ω => (cis ((a ω).w r), (a ω).X r) := by
  have h1 : Measurable[Anc7.drivenBy T] fun b : PlaneRay => fun s : Ici (-T) => (cis (b.w s), b.X s) := comap_measurable _
  have h2 : Measurable[Anc7.drivenBy T] fun b : PlaneRay => (cis (b.w r), b.X r) :=
    (measurable_pi_apply (⟨r, by rw [mem_Ici]; linarith⟩ : Ici (-T))).comp h1
  exact h2.comp (comap_measurable a)

theorem meas_tip {T t : ℝ} (h : t ≤ T) : Measurable[(Anc7.drivenBy T).comap a] fun ω => Anc7.rayTip (a ω) t :=
  measurable_fst.comp (meas_drivenBy (by linarith))

theorem meas_gap {T t : ℝ} (h : t ≤ T) : Measurable[(Anc7.drivenBy T).comap a] fun ω => S07G.gapAngle (a ω) t :=
  measurable_const.sub (measurable_snd.comp (meas_drivenBy (by linarith)))

end Known

theorem cis_ne_one {x : ℝ} (hx : x ∈ Icc 0 (2 * π)) (h0 : x ≠ 0) (h1 : x ≠ 2 * π) : cis x ≠ 1 := by
  intro h
  rw [cis, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h2 : (x : ℂ) = ((n * (2 * π) : ℝ) : ℂ) := by
    have := mul_right_cancel₀ Complex.I_ne_zero (hn.trans (by ring : _ = (n * (2 * (π : ℂ))) * Complex.I))
    rw [this]; push_cast; ring
  have h3 : x = n * (2 * π) := Complex.ofReal_injective h2
  have hp := Real.two_pi_pos
  have a0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h0)
  have a1 : x < 2 * π := lt_of_le_of_ne hx.2 h1
  rw [h3] at a0 a1
  have b0 : (0 : ℝ) < n := pos_of_mul_pos_left a0 hp.le
  have b1 : (n : ℝ) < 1 := by nlinarith
  have c0 : 0 < n := by exact_mod_cast b0
  have c1 : n < 1 := by exact_mod_cast b1
  omega

variable {γ w : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {a : Ω → PlaneRay}

/-- Lebesgue almost no time is a collision, read from `t₀` on. -/
theorem ae_gap_ne {b : PlaneRay} (h : volume {t | b.X t = 0 ∨ b.X t = 2 * π} = 0) (t₀ : ℝ) :
    ∀ᵐ s : ℝ, S07G.gapAngle b (t₀ + s) ≠ 0 ∧ S07G.gapAngle b (t₀ + s) ≠ 2 * π := by
  have h1 : ∀ᵐ t : ℝ, ¬ (b.X t = 0 ∨ b.X t = 2 * π) := by rw [ae_iff]; simpa only [not_not] using h
  have h2 : ∀ᵐ s : ℝ, ¬ (b.X (-s) = 0 ∨ b.X (-s) = 2 * π) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h1
  have h3 := (measurePreserving_add_left (volume : Measure ℝ) t₀).quasiMeasurePreserving.ae h2
  filter_upwards [h3] with s hs
  unfold S07G.gapAngle
  exact ⟨fun h => hs (Or.inr (by linarith)), fun h => hs (Or.inl (by linarith))⟩

/-- **The driver of the ray.** -/
theorem exists_drive (hγ : 0 < γ) (hw : 0 < w) (ha : Measurable a) (hP : P.map a = wpLaw (γ ^ 2) (w - 2) 0) (t₀ : ℝ) :
    ∃ (B : ℝ≥0 → Ω → ℝ) (u₀ v₀ : Ω → ℝ) (c : ℝ → Ω → ℝ), Drive γ (w + 2) (nullAugmented (S07G.drivenFrom ha t₀) P) P B u₀ v₀ c ∧
      ∀ᵐ ω ∂P, Continuous (a ω).U ∧ ∀ s : ℝ≥0, cis (dri γ (w + 2) B u₀ c s ω) = Anc7.rayTip (a ω) (t₀ + s) ∧
        cis (bet v₀ c s ω) = Anc7.rayForce (a ω) (t₀ + s) := by
  have hk : 0 < γ ^ 2 := by positivity
  obtain ⟨B, hBc, hB0, hB, hBe⟩ := (S07G.reversed_driver hk hw ha hP).2 t₀
  rw [Real.sqrt_sq hγ.le] at hBe
  have hgood : ∀ᵐ ω ∂P, S07G.Good (a ω) := ae_of_ae_map ha.aemeasurable (hP.symm ▸ S07G.ae_good hk hw)
  have hnull : ∀ᵐ ω ∂P, volume {t | (a ω).X t = 0 ∨ (a ω).X t = 2 * π} = 0 :=
    ae_of_ae_map ha.aemeasurable (hP.symm ▸ S07F.ae_null hk hw)
  let gp (s : ℝ) (ω : Ω) : ℝ := S07G.gapAngle (a ω) (t₀ + s)
  let R (ω : Ω) : Prop := S07G.Good (a ω) ∧ ∀ s : ℝ≥0,
    gp s ω = gp 0 ω - γ * B s ω + w / 2 * (∫ q in (0 : ℝ)..s, Real.cot (gp q ω / 2)) ∧
    S07G.tipAngle (a ω) (t₀ + s) = S07G.tipAngle (a ω) t₀ + γ * B s ω - (w + 2) / 2 * ∫ q in (0 : ℝ)..s, Real.cot (gp q ω / 2)
  have hR : ∀ᵐ ω ∂P, R ω := by
    filter_upwards [hgood, hBe] with ω h1 h2
    refine ⟨h1, fun s => ?_⟩
    obtain ⟨e1, -, e3, -⟩ := h2 s
    have e : ∫ q in t₀..t₀ + s, Real.cot (S07G.gapAngle (a ω) q / 2) = ∫ q in (0 : ℝ)..s, Real.cot (gp q ω / 2) := by
      have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := s) (fun q => Real.cot (S07G.gapAngle (a ω) q / 2)) t₀
      rw [add_zero] at this
      exact this.symm
    rw [e] at e1 e3
    exact ⟨by simpa only [gp, add_zero] using e1, e3⟩
  let G := (toMeasurable P {ω | ¬ R ω})ᶜ
  have hG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGc : P Gᶜ = 0 := by simp only [G, compl_compl, measure_toMeasurable]; exact ae_iff.1 hR
  have hGR : ∀ ω ∈ G, R ω := fun ω hω => by
    by_contra h; exact hω (subset_toMeasurable _ _ h)
  have hGa : ∀ᵐ ω ∂P, ω ∈ G := ae_iff.2 hGc
  have hGm (t : ℝ≥0) : MeasurableSet[nullAugmented (S07G.drivenFrom ha t₀) P t] G := by
    have := measurableSet_nullAugmented_of_null (𝓕 := S07G.drivenFrom ha t₀) hG.compl hGc t
    simpa using this.compl
  have hgm {t : ℝ≥0} {s : ℝ} (h : s ≤ t) : Measurable[nullAugmented (S07G.drivenFrom ha t₀) P t] (gp s) :=
    (meas_gap (a := a) (T := t₀ + t) (by linarith)).mono (le_nullAugmented (S07G.drivenFrom ha t₀) P t) le_rfl
  have hgc (ω : Ω) (h : ω ∈ G) : Continuous fun s => gp s ω := by
    have := (hGR ω h).1.contX
    show Continuous fun s => 2 * π - (a ω).X (-(t₀ + s))
    fun_prop
  have hgI (ω : Ω) (h : ω ∈ G) (s : ℝ) : gp s ω ∈ Icc 0 (2 * π) := by
    have hm := (hGR ω h).1.mem (-(t₀ + s))
    exact ⟨by simp only [gp, S07G.gapAngle]; linarith [hm.2], by simp only [gp, S07G.gapAngle]; linarith [hm.1]⟩
  let u₀ (ω : Ω) : ℝ := (Anc7.rayTip (a ω) t₀).arg
  let v₀ (ω : Ω) : ℝ := if ω ∈ G then u₀ ω + gp 0 ω else 0
  let c (s : ℝ) (ω : Ω) : ℝ := if ω ∈ G then Real.cot (gp s ω / 2) else 0
  have hu₀ : Measurable[nullAugmented (S07G.drivenFrom ha t₀) P 0] u₀ :=
    (Complex.measurable_arg.comp (meas_tip (a := a) (T := t₀ + (0 : ℝ≥0)) (by simp))).mono (le_nullAugmented (S07G.drivenFrom ha t₀) P 0) le_rfl
  have hcu (ω : Ω) : cis (u₀ ω) = Anc7.rayTip (a ω) t₀ := by
    have h := Complex.norm_mul_exp_arg_mul_I (Anc7.rayTip (a ω) t₀)
    rw [Anc7.rayTip, Lib.norm_cis, Complex.ofReal_one, one_mul] at h
    exact h
  have hIc (ω : Ω) (h : ω ∈ G) (s : ℝ≥0) : Ic c (max s 0) ω = ∫ q in (0 : ℝ)..s, Real.cot (gp q ω / 2) := by
    rw [Ic, max_eq_left s.coe_nonneg]; simp only [c, h, ite_true]
  have hdiff (ω : Ω) (h : ω ∈ G) (s : ℝ≥0) : bet v₀ c s ω - dri γ (w + 2) B u₀ c s ω = gp s ω := by
    rw [bet, dri, alp, hIc ω h, ((hGR ω h).2 s).1, Real.toNNReal_coe]
    simp only [v₀, h, ite_true]; ring
  have habs {t : ℝ≥0} : Measurable[nullAugmented (S07G.drivenFrom ha t₀) P t] fun ω => ∫ s in (0 : ℝ)..t, |c s ω| := by
    let g (s : ℝ) (ω : Ω) : ℝ := if ω ∈ G then gp (min s t) ω else 0
    have hg1 (ω : Ω) : Continuous fun s => g s ω := by
      by_cases h : ω ∈ G
      · simp only [g, h, ite_true]; exact (hgc ω h).comp (continuous_id.min continuous_const)
      · simp only [g, h, ite_false]; exact continuous_const
    have hg2 (s : ℝ) : Measurable[nullAugmented (S07G.drivenFrom ha t₀) P t] (g s) :=
      Measurable.ite (hGm t) (hgm (min_le_right _ _)) measurable_const
    have hg := @measurable_joint Ω (nullAugmented (S07G.drivenFrom ha t₀) P t) ℝ _ _ _ _ _ g hg1 hg2
    let F (s : ℝ) (ω : Ω) : ℝ := G.indicator (fun _ => (1 : ℝ)) ω * |Real.cot (g s ω / 2)|
    have hF : Measurable[(inferInstance : MeasurableSpace ℝ).prod (nullAugmented (S07G.drivenFrom ha t₀) P t)] (Function.uncurry F) :=
      ((measurable_const.indicator (hGm t)).comp measurable_snd).mul (continuous_abs.measurable.comp (S07F.measurable_cot_half.comp hg))
    have hI := @sm_integral ℝ _ Ω (nullAugmented (S07G.drivenFrom ha t₀) P t) (volume.restrict (Ioc 0 (t : ℝ))) _ (fun _ => 1)
      measurable_const F hF
    have e : (fun ω => ∫ s in (0 : ℝ)..t, |c s ω|) = fun ω => ∫ s in Ioc 0 (t : ℝ), 1 * F s ω := by
      funext ω
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      by_cases h : ω ∈ G
      · simp only [F, c, g, h, ite_true, indicator_of_mem, one_mul, min_eq_left hs.2]
      · simp only [F, c, h, ite_false, indicator_of_notMem, not_false_eq_true, abs_zero, zero_mul, mul_zero]
    rw [e]; exact hI.measurable
  have hmA (t : ℝ≥0) : Measurable[nullAugmented (S07G.drivenFrom ha t₀) P t] fun ω => ∫ s in (0 : ℝ)..t, c s ω := by
    have e : (fun ω => ∫ s in (0 : ℝ)..t, c s ω) = fun ω => if ω ∈ G then (gp t ω - gp 0 ω + γ * B t ω) * (2 / w) else 0 := by
      funext ω
      by_cases h : ω ∈ G
      · simp only [c, h, ite_true]
        rw [((hGR ω h).2 t).1]; field_simp; ring
      · simp only [c, h, ite_false, intervalIntegral.integral_zero]
    rw [e]
    exact Measurable.ite (hGm t) ((((hgm le_rfl).sub (hgm t.coe_nonneg)).add ((hB.2.1 t).const_mul γ)).mul_const _) measurable_const
  have hub (ω : Ω) : |u₀ ω| ≤ π := Complex.abs_arg_le_pi _
  have hpi := Real.pi_lt_d2
  refine ⟨B, u₀, v₀, c, ⟨hB, hBc, hB0, hu₀, Measurable.ite (hGm 0) (hu₀.add (hgm le_rfl)) measurable_const,
    fun ω => (hub ω).trans (by linarith), fun ω => ?_, fun ω s t => ?_, hmA, fun t => habs, ?_⟩, ?_⟩
  · by_cases h : ω ∈ G
    · simp only [v₀, h, ite_true]
      have h1 := hgI ω h 0
      have h2 := abs_le.1 (hub ω)
      exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    · simp only [v₀, h, ite_false, abs_zero]; norm_num
  · by_cases h : ω ∈ G
    · simp only [c, h, ite_true]
      have h1 := (hGR ω h).1.int (-(t₀ + s)) (-(t₀ + t))
      have h2 := (IntervalIntegrable.comp_sub_left (f := fun q => Real.cot ((a ω).X q / 2)) h1 (-t₀)).neg
      have e1 (x : ℝ) : -t₀ - -(t₀ + x) = x := by ring
      rw [e1, e1] at h2
      refine h2.congr fun q _ => ?_
      simp only [Pi.neg_apply, gp, S07G.cot_gap, S07G.revX]
      rw [show -t₀ - q = -(t₀ + q) by ring]
    · simp only [c, h, ite_false]; exact intervalIntegrable_const
  · filter_upwards [hGa, hnull] with ω h h2
    filter_upwards [ae_gap_ne h2 t₀] with s hs h0
    lift s to ℝ≥0 using h0.le
    rw [hdiff ω h]
    refine ⟨cis_ne_one (hgI ω h s) hs.1 hs.2, ?_⟩
    rw [S07G.radQ_cis (hgI ω h s)]; simp only [c, h, ite_true]
  · filter_upwards [hGa] with ω h
    refine ⟨(hGR ω h).1.contU, fun s => ?_⟩
    have e : cis (dri γ (w + 2) B u₀ c s ω) = Anc7.rayTip (a ω) (t₀ + s) := by
      have e2 := ((hGR ω h).2 s).2
      have e1 : dri γ (w + 2) B u₀ c s ω = u₀ ω + (S07G.tipAngle (a ω) (t₀ + s) + -S07G.tipAngle (a ω) t₀) := by
        rw [dri, alp, hIc ω h, e2, Real.toNNReal_coe]; ring
      rw [e1, ← Lib.cis_mul_cis, ← Lib.cis_mul_cis, S07G.cis_neg', S07G.cis_tip, S07G.cis_tip, hcu, mul_comm, mul_assoc,
        inv_mul_cancel₀ (show Anc7.rayTip (a ω) t₀ ≠ 0 from Complex.exp_ne_zero _), mul_one]
    refine ⟨e, ?_⟩
    rw [show bet v₀ c s ω = dri γ (w + 2) B u₀ c s ω + gp s ω by rw [← hdiff ω h]; ring, ← Lib.cis_mul_cis, e, ← S07G.cis_tip,
      Lib.cis_mul_cis, ← S07G.cis_force]
    rfl

end MoT.S07H
