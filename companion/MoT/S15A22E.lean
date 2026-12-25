import MoT.S15A22D
import MoT.S15A22B

/-!
# 15.A22, part E: the tilted run

`run`: a sample space of the forward law with a continuous adapted driver. `splice`: if under a law `Q` the driver, up to a stopping time `T`, solves the equation of
the word with the additional force `-4` at `x`, then there is a sample of the law of that word which agrees with the driver up to `T` and lives longer than `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A22

open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib IGBlueprint.Lib.StageLaw IGBlueprint.Lib.N61_1 IGBlueprint.Lib.N6_1

variable {k r x δ : ℝ}

/-- **A sample space of the forward law.** -/
theorem run (hk : 0 < k) (hr : -2 < r) : ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (𝓕 : Filtration ℝ≥0 mΩ) (_ : 𝓕.IsRightContinuous)
    (B : ℝ≥0 → Ω → ℝ) (Y : Ω → Stage) (D : Ω → Dr), IsFilteredBrownianReal 𝓕 B P ∧ (∀ ω, Continuous (B · ω)) ∧ Measurable Y ∧
      P.map Y = stageLaw k (fw r) ∧ (∀ t, Measurable[𝓕 t] fun ω => D ω t) ∧ (∀ ω, D ω 0 = 0) ∧
      ∀ᵐ ω ∂P, (Y ω).generated ∧ Continuous (Y ω).W ∧ (Y ω).W 0 = 0 ∧ (Y ω).life = ⊤ ∧ D ω = drv (Y ω) ∧ Smp k r (D ω) (B · ω) := by
  have hwo : (fw r).ordered := fw_ordered r
  obtain ⟨Ω, mΩ, P, hP, 𝓕0, W0, VL0, VR0, B0, ζ0, hE0⟩ := exists_isIntegratedSLEEvolution hk (fw r).xL (fw r).xR (fw r).ρL (fw r).ρR hwo
  obtain ⟨𝓖, h𝓖, W, VL, VR, B, ζ, hE, -, -, -, hBc, -⟩ := Assembly3.exists_good_modification (not_thr_fw hr _ _ _) hE0
  obtain ⟨hEv, hfrz⟩ := evolves_driveOf hk hE
  set X := driveOf (fw r) W VL VR ζ with hXdef
  set 𝓗 := usualAugmentation 𝓖 P with h𝓗
  have hXm : Measurable X := measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  have hXc : ∀ ω, Continuous (X ω).W := fun ω => (continuous_driveOf ω).1
  have hXV : ∀ ω, ∀ s i, Continuous ((X ω).V s i) := fun ω => (continuous_driveOf ω).2
  obtain ⟨η, hηm, hηc, hgen⟩ := traceStep hk hwo Ω mΩ P 𝓗 X B hXm hEv hfrz
  have hgood : ∀ᵐ ω ∂P, Stage.generated ⟨X ω, η ω⟩ ∧ (X ω).W 0 = 0 ∧ (X ω).life = ⊤ ∧ ∀ w : Dr, (∀ t, w t = (X ω).W t) → Smp k r w (B · ω) := by
    filter_upwards [hgen, hEv.2.2.2.2.2, ae_seedR hk hwo hEv.2, ae_seedL hk hwo hEv.2] with ω hg hp hsR hsL
    have hgc : Continuous (X ω).realDriver := continuous_realDriver (a := ⟨X ω, η ω⟩) (hXc ω)
    have hl : (X ω).life = ⊤ := life_top hr (hXc ω) (hXV ω) hp
    refine ⟨hg, hp.1, hl, fun w hw => ?_⟩
    have e1 : (hatD w).W = (X ω).W := funext hw
    have e2 : (hatD w).realDriver = (X ω).realDriver := funext fun s => hw _
    have h2 := hp.isSLEPathUpTo le_rfl
    have hl' : (Drive.life ∘ X) ω = ⊤ := hl
    rw [hl'] at h2
    refine ⟨by rw [hw]; exact hp.1, ?_, ?_, ?_⟩
    · rw [e1, e2]; exact geom_path h2 (hXc ω) (by simp)
    · rw [e2]; exact fun t => hsR _ hgc (fun t _ => realDriver_coe _ t) t (by rw [hl']; exact ENNReal.coe_lt_top)
    · rw [e2]; exact fun t => hsL _ hgc (fun t _ => realDriver_coe _ t) t (by rw [hl']; exact ENNReal.coe_lt_top)
  set Nl := toMeasurable P {ω | ¬ (Stage.generated ⟨X ω, η ω⟩ ∧ (X ω).W 0 = 0 ∧ (X ω).life = ⊤ ∧ ∀ w : Dr, (∀ t, w t = (X ω).W t) → Smp k r w (B · ω))}
    with hNl
  have hN0 : P Nl = 0 := by rw [hNl, measure_toMeasurable]; exact ae_iff.1 hgood
  have hNm : MeasurableSet Nl := measurableSet_toMeasurable _ _
  have hNg : ∀ ω ∉ Nl, Stage.generated ⟨X ω, η ω⟩ ∧ (X ω).W 0 = 0 ∧ (X ω).life = ⊤ ∧ ∀ w : Dr, (∀ t, w t = (X ω).W t) → Smp k r w (B · ω) := fun ω h => by
    by_contra h1; exact h (subset_toMeasurable _ _ h1)
  have hNH : ∀ t, MeasurableSet[𝓗 t] Nl := fun t => Ito.measurableSet_usualAugmentation_of_null hNm hN0 t
  refine ⟨Ω, mΩ, P, hP, 𝓗, inferInstance, B, fun ω => ⟨X ω, η ω⟩, fun ω => if ω ∈ Nl then 0 else ⟨(X ω).W, hXc ω⟩, hEv.2.1, hBc,
    N8_2FarSetup.measurable_stageMk hXm hηm hηc, N8_2FarTilt.map_eq_stageLaw hk hwo hXm hEv hfrz hηm hηc hgen, fun t A hA => ?_, fun ω => ?_, ?_⟩
  · have hXa : AdaptedBefore 𝓗 (fun ω => (X ω).life) (fun t ω => (X ω).W t) := hEv.2.2.1
    have e : (fun ω => (if ω ∈ Nl then 0 else ⟨(X ω).W, hXc ω⟩ : Dr) t) ⁻¹' A =
        (Nlᶜ ∩ {ω | (t : ℝ≥0∞) < (X ω).life ∧ (X ω).W t ∈ A}) ∪ (Nl ∩ {_ω | (0 : ℝ) ∈ A}) := by
      ext ω
      by_cases h : ω ∈ Nl
      · simp [h]
      · simp [h, (hNg ω h).2.2.1]
    rw [e]
    exact ((hNH t).compl.inter (hXa t A hA)).union ((hNH t).inter (MeasurableSet.const _))
  · by_cases h : ω ∈ Nl
    · simp [h]
    · simp only [h, ↓reduceIte]; exact (hNg ω h).2.1
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω h
    obtain ⟨h1, h2, h3, h4⟩ := hNg ω h
    simp only [h, ↓reduceIte]
    refine ⟨h1, hXc ω, h2, h3, ?_, h4 _ fun t => rfl⟩
    ext t
    exact (drv_eq (a := ⟨X ω, η ω⟩) (hXc ω) t).symm

/-- **The splice.** -/
theorem splice (hk : 0 < k) (hr : -2 < r) (hx : 0 < x) {Ω : Type} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal 𝓕 B Q) (hBc : ∀ ω, Continuous (B · ω)) {D : Ω → Dr} (hD : ∀ t, Measurable[𝓕 t] fun ω => D ω t)
    {T : Ω → ℝ≥0} (hT : ∀ t, MeasurableSet[𝓕 t] {ω | T ω ≤ t}) (hT0 : ∀ ω, 0 < T ω)
    (hg : ∀ ω, ∀ s ≤ T ω, rightImg (rl (D ω)) x s ≠ rl (D ω) s)
    (hp : ∀ᵐ ω ∂Q, ∃ (b : ℝ≥0 → ℝ) (σ : ℝ≥0∞), (T ω : ℝ≥0∞) < σ ∧
      IsSLEPathUpTo k (pw r x).xL (pw r x).xR (pw r x).ρL (pw r x).ρR (D ω) (imgL (pw r x) (rl (D ω))) (imgR (pw r x) (rl (D ω)))
        (btil k (fw r) (pw r x) (rl (D ω)) b) σ ∧ ∀ t : ℝ≥0, t < T ω → B t ω = btil k (fw r) (pw r x) (rl (D ω)) b t) :
    ∃ Y : Ω → Stage, Measurable Y ∧ Q.map Y = stageLaw k (pw r x) ∧
      ∀ᵐ ω ∂Q, (Y ω).generated ∧ Continuous (Y ω).W ∧ (Y ω).W 0 = 0 ∧ (T ω : ℝ≥0∞) < (Y ω).life ∧ ∀ u ≤ T ω, (Y ω).W u = D ω u := by
  set X : Ω → Drive := fun ω => hatD (D ω) with hXdef
  have hvo := pw_ordered r hx
  have hXa : AdaptedBefore 𝓕 (fun ω => (X ω).life) (fun t ω => (X ω).W t) := fun t A hA => by
    have : {ω | (t : ℝ≥0∞) < (X ω).life ∧ (X ω).W t ∈ A} = (fun ω => D ω t) ⁻¹' A := by
      ext ω; exact ⟨fun h => h.2, fun h => ⟨ENNReal.coe_lt_top, h⟩⟩
    rw [this]; exact hD t hA
  have hXc : ∀ ω, Continuous (X ω).W := fun ω => (D ω).continuous
  have hTst : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0) := fun t => by
    have : {ω | (T ω : WithTop ℝ≥0) ≤ t} = {ω | T ω ≤ t} := by ext ω; exact WithTop.coe_le_coe
    rw [this]; exact hT t
  have hGT : ∀ ω ∈ (univ : Set Ω), (T ω : ℝ≥0∞) < (X ω).life := fun ω _ => ENNReal.coe_lt_top
  have hsample : ∀ᵐ ω ∂Q, IsSLEPathUpTo k (pw r x).xL (pw r x).xR (pw r x).ρL (pw r x).ρR (fun t => Win X T univ t ω)
      (fun i t => VLin (pw r x) X T univ i t ω) (fun j t => VRin (pw r x) X T univ j t ω) (fun t => B t ω) (T ω) := by
    filter_upwards [hp] with ω ⟨b, σ, h1, h2, h3⟩
    have := path_in (a := ⟨X ω, fun _ => 0⟩) h1 h2 h3
    simpa only [Win, VLin, VRin, mem_univ, ↓reduceIte] using this
  have hgw : ∀ ω, Assembly2.GoodWord (pw r x).ρL (pw r x).ρR (Assembly2.contWord (Win X T univ) (VLin (pw r x) X T univ) (VRin (pw r x) X T univ) T ω) :=
    fun ω => by
      have := good_pw hr hx (continuous_rl (D ω)) (hg ω _ le_rfl)
      simp only [Assembly2.contWord, Win, VLin, VRin, mem_univ, ↓reduceIte, min_self]
      rw [rl_coe] at this
      exact this
  have hEvv := Assembly3.isIntegratedSLEEvolution_contClosed (P := Q) (𝓕 := 𝓕) (xL := (pw r x).xL) (xR := (pw r x).xR) (ρL := (pw r x).ρL)
    (ρR := (pw r x).ρR) hk hB hBc (measurable_Win hXa hXc hTst MeasurableSet.univ hGT) (fun i => measurable_VLin hXa hXc hTst MeasurableSet.univ hGT i)
    (fun j => measurable_VRin hXa hXc hTst MeasurableSet.univ hGT j) (continuous_Win hXc) (fun i => continuous_VLin hXc i)
    (fun j => continuous_VRin hXc j) hsample hTst hT0 (ae_of_all _ hgw)
  obtain ⟨hEvV, hfrzV⟩ := evolves_driveOf hk hEvv
  have hXvm := measurable_driveOf hEvv.2.1 hEvv.2.2.1 hEvv.2.2.2.1
  obtain ⟨ηv, hηvm, hηvc, hgenv⟩ := traceStep hk hvo Ω mΩ Q _ _ _ hXvm hEvV hfrzV
  refine ⟨_, N8_2FarSetup.measurable_stageMk hXvm hηvm hηvc, N8_2FarTilt.map_eq_stageLaw hk hvo hXvm hEvV hfrzV hηvm hηvc hgenv, ?_⟩
  filter_upwards [hgenv, hEvV.2.2.2.2.2, ae_driveOf_eq hk hEvv] with ω hg' hp' hag
  set Xv := driveOf (pw r x) _ _ _ _ with hXvdef
  have hXvC : Continuous (Xv ω).W ∧ ∀ s i, Continuous ((Xv ω).V s i) := by rw [hXvdef]; exact continuous_driveOf ω
  have hW : ∀ t < T ω, (t : ℝ≥0∞) < (Xv ω).life → (Xv ω).W t = D ω t ∧ (∀ j, (Xv ω).right (pw r x) j t = imgR (pw r x) (rl (D ω)) j t) := fun t htT ht => by
    obtain ⟨e1, -, e3⟩ := hag t ht
    refine ⟨?_, fun j => ?_⟩
    · rw [e1]
      show concatAt (T ω) (fun t => Win X T univ t ω) _ _ t = _
      rw [concatAt_of_lt htT]
      simp only [Win, mem_univ, ↓reduceIte, min_eq_left htT.le]
      rfl
    · rw [e3 j]
      show concatAt (T ω) (fun t => VRin (pw r x) X T univ j t ω) _ _ t = _
      rw [concatAt_of_lt htT]
      simp only [VRin, mem_univ, ↓reduceIte, min_eq_left htT.le]
      rfl
  have hlife : (T ω : ℝ≥0∞) < (Xv ω).life := by
    by_contra hle
    have hle' := not_lt.1 hle
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ≥0, (σ : ℝ≥0∞) = (Xv ω).life := ⟨_, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hle')⟩
    have hσT : σ ≤ T ω := by rw [← hσ] at hle'; exact_mod_cast hle'
    rcases eq_or_lt_of_le (show 0 ≤ σ from bot_le) with h0 | h0
    · have h1 := hg ω 0 bot_le
      have h2 := hp'.isForcePath.threshold_of_eq_zero (by show (Xv ω).life = 0; rw [← hσ, ← h0, ENNReal.coe_zero])
      refine not_thr_pw hr 0 (pw r x).xL (pw r x).xR ?_ h2
      show x ≠ 0
      exact hx.ne'
    · have hc : ContinuousAt (fun t : ℝ≥0 => (D ω t, fun i => (Xv ω).left (pw r x) i t, fun j => imgR (pw r x) (rl (D ω)) j t)) σ :=
        (D ω).continuous.continuousAt.prodMk ((continuousAt_pi.2 fun i => (hXvC.2 _ _).continuousAt).prodMk
          (continuousAt_pi.2 fun j => (Lib.N6_1.continuous_rightImg_nn (continuous_rl (D ω)) _).continuousAt))
      have hc2 : Tendsto (fun t => ((Xv ω).W t, fun i => (Xv ω).left (pw r x) i t, fun j => (Xv ω).right (pw r x) j t)) (𝓝[<] σ)
          (𝓝 (D ω σ, fun i => (Xv ω).left (pw r x) i σ, fun j => imgR (pw r x) (rl (D ω)) j σ)) := by
        refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        obtain ⟨e1, e3⟩ := hW t (lt_of_lt_of_le ht hσT) (by rw [← hσ]; exact_mod_cast ht)
        rw [e1]; refine Prod.ext rfl (Prod.ext rfl (funext fun j => (e3 j).symm))
      refine not_thr_pw hr _ _ _ ?_ (hp'.isForcePath.threshold_of_tendsto h0 hσ hc2)
      have := hg ω σ hσT
      rw [rl_coe] at this
      exact this
  refine ⟨hg', hXvC.1, hp'.1, hlife, fun u hu => ?_⟩
  rcases hu.eq_or_lt with rfl | hu
  · exact N8_2FarAgree.eq_at_of_before hXvC.1 (D ω).continuous (hT0 ω) fun s hs => (hW s hs (lt_trans (by exact_mod_cast hs) hlife)).1
  · exact (hW u hu (lt_trans (by exact_mod_cast hu) hlife)).1

/-- One sample: the driver solves the equation with the additional force somewhat beyond `T`. -/
theorem sample (hk : 0 < k) (hr : -2 < r) (hx : 0 < x) {w : Dr} {b : ℝ≥0 → ℝ} (h : Smp k r w b) {T : ℝ≥0} (hg : gp x w T ≠ 0) :
    ∃ σ : ℝ≥0∞, (T : ℝ≥0∞) < σ ∧ IsSLEPathUpTo k (pw r x).xL (pw r x).xR (pw r x).ρL (pw r x).ρR w (imgL (pw r x) (rl w)) (imgR (pw r x) (rl w))
      (btil k (fw r) (pw r x) (rl w) b) σ := by
  obtain ⟨T', hT, h1⟩ : ∃ T' : ℝ≥0, T < T' ∧ gp x w T' ≠ 0 := by
    have h1 : ∀ᶠ t in 𝓝[>] T, gp x w t ≠ 0 := nhdsWithin_le_nhds ((gp x w).continuous.continuousAt.eventually_ne hg)
    obtain ⟨t, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨t, h3, h2⟩
  refine ⟨T', by exact_mod_cast hT, ?_⟩
  refine path_pw (a := ⟨hatD w, fun _ => 0⟩) hk hr hx w.continuous h.zero (h.path.mono le_top) (fun t _ => h.sR t) (fun t _ => h.sL t) fun t ht e => ?_
  have ht' : t < T' := by exact_mod_cast ht
  have h2 : gp x w t ≠ 0 := fun h0 => h1 (gp_absorb hx.le ht'.le h0)
  have h3 : im x w t = w t := e.trans (rl_coe _ _)
  have h4 := gp_le x w t
  rw [h3, sub_self] at h4
  exact h2 (le_antisymm h4 (gp_nonneg hx.le w t))

/-- Before the stop the path of the change of measure is the driving path of the word with the additional force. -/
theorem girsanov_eq {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {D : Ω → Dr} {T : Ω → ℝ≥0} (hδ : 0 < δ) {ω : Ω} (hg : ∀ t ≤ T ω, δ ≤ gp x (D ω) t) {t : ℝ≥0} (ht : t < T ω) :
    girsanovProcess B (thD k x δ D T) t ω = btil k (fw r) (pw r x) (rl (D ω)) (B · ω) t := by
  show B t ω + _ = B t ω + _
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le t.coe_nonneg] at hu
  have h1 : u.toNNReal < T ω := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans_lt ht
  show thD k x δ D T u.toNNReal ω = thetaRaw k (fw r) (pw r x) (rl (D ω)) u
  rw [theta_fw_pw]
  refine (ite_eq_left h1).trans ?_
  have h2 := (hg _ h1.le).trans (gp_le x (D ω) _)
  rw [recipCut_of_le hδ (by rw [abs_sub_comm]; exact h2.trans (le_abs_self _)), im_apply, Real.coe_toNNReal u hu.1]
  rfl

theorem meas_dr {Ω : Type} (m : MeasurableSpace Ω) {f : Ω → Dr} (h : ∀ u, Measurable fun ω => f ω u) : Measurable f :=
  ContinuousMap.measurable_iff_eval.2 h

/-- **The change of measure.** `S` sees only the path up to itself, is bounded, and the gap of `x` is at least `δ` up to `S`. -/
theorem tilt (hk : 0 < k) (hr : -2 < r) (hx : 0 < x) {S : Dr → ℝ≥0} (hSm : Measurable S) (hSl : Loc S) {N : ℝ≥0} (hSN : ∀ w, S w ≤ N) (hδ : 0 < δ)
    (hSδ : ∀ w : Dr, w 0 = 0 → ∀ t ≤ S w, δ ≤ gp x w t) (hS0 : ∀ w : Dr, w 0 = 0 → 0 < S w) {Φ : Stage → ℝ≥0∞} (hΦm : Measurable Φ)
    (hΦ : ∀ a b : Stage, a.generated → Continuous a.W → a.W 0 = 0 → a.life = ⊤ → b.generated → Continuous b.W → b.W 0 = 0 →
      (S (drv a) : ℝ≥0∞) < b.life → (∀ u ≤ S (drv a), b.W u = a.W u) → Φ a ≤ Φ b) :
    ∫⁻ a, Φ a * martE k r x (drv a) (S (drv a)) ∂stageLaw k (fw r) ≤
      ENNReal.ofReal (x ^ (-(4 / k) - 2 * r / k)) * ∫⁻ b, Φ b ∂stageLaw k (pw r x) := by
  obtain ⟨Ω, mΩ, P, hP, 𝓕, hrc, B, Y, D, hBF, hBc, hYm, hYl, hD, hD0, hae⟩ := run hk hr
  set T : Ω → ℝ≥0 := fun ω => S (D ω) with hTdef
  have hT : ∀ t, MeasurableSet[𝓕 t] {ω | T ω ≤ t} := fun t => by
    have e : {ω | T ω ≤ t} = (fun ω => stopD (D ω) t) ⁻¹' (S ⁻¹' Iic t) := by ext ω; exact hSl.le_iff (D ω) t
    have hm : Measurable[𝓕 t] fun ω => stopD (D ω) t := meas_dr (𝓕 t) fun u =>
      (hD (min t u)).mono (𝓕.mono (min_le_left _ _)) le_rfl
    rw [e]; exact hm (hSm measurableSet_Iic)
  have hg : ∀ ω, ∀ t ≤ T ω, δ ≤ gp x (D ω) t := fun ω => hSδ _ (hD0 ω)
  have hTN : ∀ ω, T ω ≤ N := fun ω => hSN _
  have hBpre : IsFilteredPreBrownian B 𝓕 P := isFilteredPreBrownian_of_isFilteredBrownianReal hBF
  set θ := thD k x δ D T with hθ
  have hprog : IsStronglyProgressive 𝓕 θ := prog_thD hδ hD hT
  have hreg : IsRiemannRegular P θ := reg_thD hδ P
  set Z := doleansDensity P 𝓕 B θ N with hZ
  have hZm : Measurable Z := ((stronglyMeasurable_doleansDensity (B := B) hprog (abs_thD_le hδ) hreg N).mono (𝓕.le _)).measurable
  have hdens := density hBpre hBc hk hr hx hδ hD hTN hT hg (hae.mono fun ω h => h.2.2.2.2.2)
  have hQB : IsFilteredBrownianReal 𝓕 (girsanovProcess B θ) (girsanovMeasure P 𝓕 B θ N) :=
    isFilteredBrownianReal_girsanov hBF hprog (abs_thD_le hδ) hreg fun t ω h => ite_eq_right (not_lt.2 ((hTN ω).trans h))
  set Q := girsanovMeasure P 𝓕 B θ N with hQ
  have hQp : IsProbabilityMeasure Q := hQB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  obtain ⟨Yv, hYvm, hYvl, hYv⟩ := splice hk hr hx hQB (fun ω => (hBc ω).add (continuous_drift hprog (abs_thD_le hδ) ω)) hD hT (fun ω => hS0 _ (hD0 ω))
    (fun ω s hs e => by
      have h1 := hg ω s hs
      have h2 := gp_le x (D ω) s
      rw [show im x (D ω) s = D ω s from e.trans (rl_coe _ _), sub_self] at h2
      linarith) (hQP.ae_le (hae.mono fun ω h => by
      obtain ⟨σ, h1, h2⟩ := sample hk hr hx h.2.2.2.2.2 (hδ.trans_le (hg ω _ le_rfl)).ne'
      exact ⟨_, σ, h1, h2, fun t ht => girsanov_eq hδ (hg ω) ht⟩))
  have hc : 0 < x ^ (-(4 / k) - 2 * r / k) := Real.rpow_pos_of_pos hx _
  have hmE : Measurable fun a : Stage => martE k r x (drv a) (S (drv a)) := measurable_martE measurable_const measurable_drv (hSm.comp measurable_drv)
  rw [← hYl, lintegral_map (f := fun a => Φ a * martE k r x (drv a) (S (drv a))) (hΦm.mul hmE) hYm, ← hYvl, lintegral_map hΦm hYvm]
  calc ∫⁻ ω, Φ (Y ω) * martE k r x (drv (Y ω)) (S (drv (Y ω))) ∂P
      = ∫⁻ ω, ENNReal.ofReal (x ^ (-(4 / k) - 2 * r / k)) * (ENNReal.ofReal (Z ω) * Φ (Y ω)) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae, hdens] with ω h h1
        rw [← h.2.2.2.2.1, martE_eq hx (hδ.trans_le (hg ω _ le_rfl)).ne', ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_comm]
        congr 2
        show mart k r x (D ω) (T ω) = _
        exact ((div_eq_iff hc.ne').1 h1).trans (mul_comm _ _)
    _ = ENNReal.ofReal (x ^ (-(4 / k) - 2 * r / k)) * ∫⁻ ω, Φ (Y ω) ∂Q := by
        rw [lintegral_const_mul (f := fun ω => ENNReal.ofReal (Z ω) * Φ (Y ω)) _ (hZm.ennreal_ofReal.mul (hΦm.comp hYm)), hQ]
        congr 1
        exact (lintegral_withDensity_eq_lintegral_mul P hZm.ennreal_ofReal (hΦm.comp hYm)).symm
    _ ≤ _ := by
        refine mul_le_mul_right (lintegral_mono_ae ?_) _
        filter_upwards [hQP.ae_le hae, hYv] with ω h h'
        obtain ⟨a1, a2, a3, a4, a5, -⟩ := h
        obtain ⟨b1, b2, b3, b4, b5⟩ := h'
        refine hΦ _ _ a1 a2 a3 a4 b1 b2 b3 (by rw [← a5]; exact b4) fun u hu => ?_
        rw [← a5] at hu
        rw [b5 u hu, a5, drv_eq a2]

end MoT.S15A22
