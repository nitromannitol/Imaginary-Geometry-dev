import IGBlueprint.Lib.N4_1ImageClock
import IGBlueprint.Lib.N4_1ImageBpath
import IGBlueprint.Lib.N6_1Setup

/-!
# Node 4.1, the law of the image: the continuation

* `Fam.clock`: the image clock of a family is an adapted clock of positive speed;
* `Fam.V`: the driver of `B` read on the image clock, adapted to the time-changed filtration;
* `Fam.continue_`: from a stop before the end on, the driver of `B` continues to an evolution of the
  word of `B` for the time-changed filtration, with a trace.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N6_1
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov InteractingSLE.MartChar
  InteractingSLE.MartChar.RealFlow InteractingSLE.ZhanGT4 InteractingSLE.Zhan.Retarget

variable {q : ℝ} {N : Nest} {A B : Launch} {l r K : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {𝓗 : Filtration ℝ≥0 mΩ} {X Y : Ω → Stage} {σ : Ω → ℝ≥0} {s : Ω → ℝ≥0 → ℝ≥0}
  {f : Ω → ℝ≥0 → ℂ → ℂ} {β : ℝ≥0 → Ω → ℝ} {E : Set Ω}

theorem Smp.clock_ge {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0} {f : ℝ≥0 → ℂ → ℂ} {β : ℝ≥0 → ℝ}
    (H : Smp q N A B l r K a b S s f β) {t : ℝ≥0} (ht : t ≤ S) :
    (K ^ 2)⁻¹ * t ≤ (s t : ℝ) := by
  have h := H.two.setup.clock_eq (coe_mem ht)
  rw [clock_coe ht] at h
  rw [h]
  have hsub : uIcc (0 : ℝ) t ⊆ Icc (0 : ℝ) S := by
    rw [uIcc_of_le t.coe_nonneg]; exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)
  have hi : IntervalIntegrable (fun u => Dt a f u ^ 2) volume 0 t :=
    ((H.Dt_cont.mono hsub).pow 2).intervalIntegrable
  have h2 := intervalIntegral.integral_mono_on t.coe_nonneg
    (intervalIntegrable_const (c := (K ^ 2)⁻¹)) hi fun u hu => by
      have := (H.Dt_bd (hsub (by rwa [uIcc_of_le t.coe_nonneg]))).1
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_pos.2 H.K_pos).le this 2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at h2
  exact h2

variable (H : Fam q N A B l r K P 𝓗 X Y σ s f β E)
include H

theorem Fam.clock : Clock 𝓗 (clk s σ) (K ^ 2)⁻¹ where
  rc := H.rc
  cont ω := (NNReal.continuous_coe.comp (H.cc ω)).add
    (NNReal.continuous_coe.sub (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))
  mono ω u v huv := by
    have h1 : (s ω (min u (σ ω)) : ℝ) ≤ s ω (min v (σ ω)) := NNReal.coe_le_coe.2 (H.cm ω huv.le)
    have huv' : (u : ℝ) < v := huv
    unfold clk
    rcases le_or_gt v (σ ω) with h | h
    · have hω : ω ∈ E := by
        by_contra hn
        rw [(H.triv ω hn).S0] at h
        exact not_lt_bot (lt_of_lt_of_le huv h)
      rw [min_eq_left h, min_eq_left (huv.le.trans h), sub_self, sub_self, add_zero, add_zero]
      exact NNReal.coe_lt_coe.2 ((H.smp ω hω).two.chart.mono (mem_Iic.2 (huv.le.trans h))
        (mem_Iic.2 h) huv)
    · rcases le_or_gt u (σ ω) with h' | h'
      · rw [min_eq_left h', sub_self] at *
        have : ((min v (σ ω) : ℝ≥0) : ℝ) < v := by
          rw [min_eq_right h.le]; exact h
        linarith
      · rw [min_eq_right h.le, min_eq_right h'.le]
        linarith
  zero ω := by
    unfold clk
    rw [H.c0, min_eq_left (zero_le (a := σ ω))]; simp
  pos := by have := H.oneK; positivity
  speed ω t := by
    have hK := H.oneK
    have hK1 : (K ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK)
    have hK0 : 0 ≤ (K ^ 2)⁻¹ := by positivity
    have h2 : ((min t (σ ω) : ℝ≥0) : ℝ) ≤ t := NNReal.coe_le_coe.2 (min_le_left _ _)
    have h1 : (K ^ 2)⁻¹ * ((min t (σ ω) : ℝ≥0) : ℝ) ≤ s ω (min t (σ ω)) := by
      by_cases hω : ω ∈ E
      · exact (H.smp ω hω).clock_ge (min_le_right _ _)
      · rw [(H.triv ω hω).S0, min_eq_right (zero_le (a := t))]; simp
    unfold clk
    nlinarith
  meas t := (measurable_coe_nnreal_real.comp (H.ms t)).add
    (measurable_const.sub (measurable_coe_nnreal_real.comp (H.mσ t)))

omit H in
/-- The driver of `B` read on the image clock. -/
def Vd (s : Ω → ℝ≥0 → ℝ≥0) (σ : Ω → ℝ≥0) (Y : Ω → Stage) (u : ℝ≥0) (ω : Ω) : ℝ :=
  (Y ω).W (s ω (min (invClockT (clk s σ) u ω) (σ ω)))

theorem Fam.Vd_cont (ω : Ω) : Continuous (Vd s σ Y · ω) := by
  have hC := H.clock
  exact ((H.cB ω).comp (H.cc ω)).comp
    (continuous_invClockT hC.cont hC.mono hC.zero hC.pos hC.speed ω)

theorem Fam.Vd_eq {ω : Ω} (hω : ω ∈ E) (u : ℝ≥0) :
    Vd s σ Y u ω = (Y ω).W (min u (s ω (σ ω))) := by
  have hC := H.clock
  have h := (invClock_eq_coe hC.cont hC.zero hC.pos hC.speed u ω).2.1
  unfold Vd
  set τ := invClockT (clk s σ) u ω
  unfold clk at h
  rcases le_or_gt τ (σ ω) with h1 | h1
  · rw [min_eq_left h1, sub_self, add_zero] at h
    have h' : s ω τ = u := NNReal.coe_injective h
    rw [min_eq_left h1, h', min_eq_left]
    rw [← h']; exact (H.smp ω hω).clock_mono h1
  · rw [min_eq_right h1.le] at h
    rw [min_eq_right h1.le, min_eq_right]
    have h1' : (σ ω : ℝ) < τ := h1
    rw [← NNReal.coe_le_coe]; linarith

theorem Fam.Vd_adapted (hτ : ∀ u, IsStoppingTime 𝓗 (invClock (clk s σ) u))
    (hmono : ∀ u v, u ≤ v → ∀ ω, invClock (clk s σ) u ω ≤ invClock (clk s σ) v ω) (u : ℝ≥0) :
    Measurable[timeChangeFilt 𝓗 hτ hmono u] (Vd s σ Y u) :=
  measurable_comp_invClockT (hτ u) (Y := fun t ω => (Y ω).W (s ω (min t (σ ω)))) H.mB
    fun ω => (H.cB ω).comp (H.cc ω)

/-- The path of the word of `B` read on the image clock, and the good word at an inner time. -/
theorem Fam.Vd_path {ω : Ω} (hω : ω ∈ E) {γ : ℝ≥0 → ℝ} (hγ : ∀ u ≤ s ω (σ ω), √q * γ u =
      (Y ω).toDrive.realDriver u -
        ∫ v in (0 : ℝ)..u, wdrift B.word (Y ω).toDrive.realDriver v) :
    IsSLEPathUpTo q B.word.xL B.word.xR B.word.ρL B.word.ρR (Vd s σ Y · ω)
      (imgL B.word (Bessel.realPath (Vd s σ Y) ω)) (imgR B.word (Bessel.realPath (Vd s σ Y) ω)) γ
      (s ω (σ ω)) := by
  have HS := H.smp ω hω
  have hp := HS.pathB (H.pos ω hω) hγ
  have hs0 : 0 < s ω (σ ω) := by
    have := HS.two.chart.mono (mem_Iic.2 (zero_le (a := σ ω))) (mem_Iic.2 le_rfl) (H.pos ω hω)
    rwa [HS.two.chart.zero] at this
  have hag : ∀ t : ℝ≥0, t ≤ s ω (σ ω) → ∀ u ∈ Icc (0 : ℝ) t,
      Bessel.realPath (Vd s σ Y) ω u = (Y ω).toDrive.realDriver u := fun t ht u hu => by
    show Vd s σ Y u.toNNReal ω = (Y ω).W u.toNNReal
    rw [H.Vd_eq hω, min_eq_left]
    exact (Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht
  refine Restart.StoppedK2.isSLEPathUpTo_congr (by exact_mod_cast hs0) (fun t ht => ?_)
    (fun t ht i => ?_) (fun t ht j => ?_) hp
  · have ht' : t < s ω (σ ω) := by exact_mod_cast ht
    show Vd s σ Y t ω = _
    rw [H.Vd_eq hω, min_eq_left ht'.le]
  · have ht' : t < s ω (σ ω) := by exact_mod_cast ht
    show -rightImg _ _ _ = -rightImg _ _ _
    congr 1
    exact Supp8.GB6.rightImg_congr HS.two.wb.neg t.coe_nonneg
      fun u hu => congrArg Neg.neg (hag t ht'.le u hu)
  · have ht' : t < s ω (σ ω) := by exact_mod_cast ht
    exact Supp8.GB6.rightImg_congr HS.two.wb t.coe_nonneg (hag t ht'.le)

theorem Fam.Vd_good {ω : Ω} (hω : ω ∈ E) {γ : ℝ≥0 → ℝ} (hγ : ∀ u ≤ s ω (σ ω), √q * γ u =
      (Y ω).toDrive.realDriver u -
        ∫ v in (0 : ℝ)..u, wdrift B.word (Y ω).toDrive.realDriver v) {T : ℝ≥0} (h0 : 0 < T)
    (hT : T < s ω (σ ω)) : Assembly2.GoodWord B.word.ρL B.word.ρR
      ((fun i => imgL B.word (Bessel.realPath (Vd s σ Y) ω) i T - Vd s σ Y T ω),
        (fun j => imgR B.word (Bessel.realPath (Vd s σ Y) ω) j T - Vd s σ Y T ω)) := by
  have hp := H.Vd_path hω hγ
  have hT' : (T : ℝ≥0∞) < (s ω (σ ω) : ℝ≥0∞) := by exact_mod_cast hT
  have hc1 := Bessel.continuous_realPath (B := Vd s σ Y) H.Vd_cont ω
  refine ⟨fun i j => ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have := imgL_lt_imgR hc1 (H.smp ω hω).two.hB.1.1 h0 i j
    simp only; linarith
  · intro i j hij
    have := hp.antitone_vL hT' hij
    simp only at this ⊢; linarith
  · intro i; have := hp.vL_le_w hT' i; simp only; linarith
  · intro i j hij
    have := hp.monotone_vR hT' hij
    simp only at this ⊢; linarith
  · intro j; have := hp.w_le_vR hT' j; simp only; linarith
  · exact fun h => hp.not_threshold hT' (A2P1.thresholdCondition_sub_iff.1 h)

/-- **The continuation.** -/
theorem Fam.continue_ (hB : B.word.ordered) {Q : Measure Ω} (hQ : MathFin.IsEquivProbMeasure P Q)
    {hτ : ∀ u, IsStoppingTime 𝓗 (invClock (clk s σ) u)}
    {hmono : ∀ u v, u ≤ v → ∀ ω, invClock (clk s σ) u ω ≤ invClock (clk s σ) v ω}
    {γ : ℝ≥0 → Ω → ℝ} (hγ : IsFilteredBrownianReal (timeChangeFilt 𝓗 hτ hmono) γ Q)
    (hγc : ∀ ω, Continuous (γ · ω)) (hγe : ∀ ω ∈ E, ∀ u ≤ s ω (σ ω), √q * γ u ω =
      (Y ω).toDrive.realDriver u -
        ∫ v in (0 : ℝ)..u, wdrift B.word (Y ω).toDrive.realDriver v)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime 𝓗 fun ω => (T ω : WithTop ℝ≥0)) (hT0 : ∀ ω, 0 < T ω)
    (hTσ : ∀ᵐ ω ∂P, T ω < σ ω) :
    ∃ Z : Ω → Stage, N4_1Parts.Good q B.word Q (timeChangeFilt 𝓗 hτ hmono) Z γ ∧
      (∀ ω, Continuous (Z ω).W) ∧ (∀ ω, Continuous (Z ω).η) ∧
      ∀ᵐ ω ∂Q, ∃ T₀ : ℝ≥0, 0 < T₀ ∧ T₀ < s ω (σ ω) ∧
        ∀ t < T₀, (t : ℝ≥0∞) < (Z ω).life → (Z ω).W t = (Y ω).W t ∧
          (∀ i, (Z ω).toDrive.left B.word i t = imgL B.word (Y ω).toDrive.realDriver i t) ∧
          ∀ j, (Z ω).toDrive.right B.word j t = imgR B.word (Y ω).toDrive.realDriver j t := by
  have hC := H.clock
  have hqQ := hQ.isProb
  have hrc := hC.rc_tc hτ hmono
  have hq := H.q0
  have hEQ : ∀ᵐ ω ∂Q, ω ∈ E := hQ.ac.ae_le (ae_iff.2 H.Ep)
  have hTσ' : ∀ᵐ ω ∂Q, T ω < σ ω := hQ.ac.ae_le hTσ
  set T₀ : Ω → ℝ≥0 := fun ω => (clk s σ ω (T ω)).toNNReal with hT₀
  have hT₀0 : ∀ ω, 0 < T₀ ω := fun ω => by
    rw [hT₀, Real.toNNReal_pos, ← hC.zero ω]; exact hC.mono ω (hT0 ω)
  have hT₀e : ∀ ω, T ω < σ ω → T₀ ω = s ω (T ω) := fun ω h => by
    simp only [hT₀, clk, min_eq_left h.le, sub_self, add_zero, Real.toNNReal_coe]
  have hT₀l : ∀ ω ∈ E, T ω < σ ω → T₀ ω < s ω (σ ω) := fun ω hω h => by
    rw [hT₀e ω h]
    exact (H.smp ω hω).two.chart.mono (mem_Iic.2 h.le) (mem_Iic.2 le_rfl) h
  have hVa := H.Vd_adapted hτ hmono
  have hVc := H.Vd_cont
  have hev := Assembly3.isIntegratedSLEEvolution_contClosed (P := Q)
    (𝓕 := timeChangeFilt 𝓗 hτ hmono) (xL := B.word.xL) (xR := B.word.xR) (ρL := B.word.ρL)
    (ρR := B.word.ρR) (T := T₀) (W := Vd s σ Y)
    (VL := fun i t ω => imgL B.word (Bessel.realPath (Vd s σ Y) ω) i t)
    (VR := fun j t ω => imgR B.word (Bessel.realPath (Vd s σ Y) ω) j t) hq hγ hγc hVa
    (fun i t => (MartChar.measurable_rightImg_realPath (W := fun u ω => -Vd s σ Y u ω)
      (fun u => (hVa u).neg) (fun ω => (hVc ω).neg) (-B.word.xL i) t).neg)
    (fun j t => MartChar.measurable_rightImg_realPath hVa hVc (B.word.xR j) t) hVc
    (fun i ω => continuous_imgL (Bessel.continuous_realPath hVc ω) B.word i)
    (fun j ω => continuous_imgR (Bessel.continuous_realPath hVc ω) B.word j)
    (by
      filter_upwards [hEQ, hTσ'] with ω hω hlt
      exact (H.Vd_path hω (hγe ω hω)).mono (by exact_mod_cast (hT₀l ω hω hlt).le))
    ((hC.stop_tc hτ hmono).1 hT) hT₀0
    (by
      filter_upwards [hEQ, hTσ'] with ω hω hlt
      exact H.Vd_good hω (hγe ω hω) (hT₀0 ω) (hT₀l ω hω hlt))
  obtain ⟨hEv, hfrz⟩ := StageLaw.evolves_driveOf hq hev
  rw [hC.aug_tc hτ hmono fun D hD h0 => H.null D hD (hQ.ac' h0)] at hEv
  have hXm := StageLaw.measurable_driveOf hev.2.1 hev.2.2.1 hev.2.2.2.1
  obtain ⟨η, hηm, hηc, hgen⟩ := StageLaw.traceStep hq hB Ω mΩ Q _ _ _ hXm hEv hfrz
  refine ⟨fun ω => { toDrive := StageLaw.driveOf B.word _ _ _ _ ω, η := η ω }, ⟨?_, hEv, ?_⟩,
    fun ω => (StageLaw.continuous_driveOf ω).1, hηc, ?_⟩
  · refine StageLaw.measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hXm.prodMk (hηm.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext ω
    simp only [hηc ω, decide_true]
  · filter_upwards [hfrz, hgen] with ω h1 h2
    exact ⟨h1, h2⟩
  · filter_upwards [hEQ, hTσ', ae_driveOf_eq hq hev] with ω hω hlt hag
    refine ⟨T₀ ω, hT₀0 ω, hT₀l ω hω hlt, fun t ht htl => ?_⟩
    obtain ⟨e1, e2, e3⟩ := hag t htl
    have hts : t ≤ s ω (σ ω) := ht.le.trans (hT₀l ω hω hlt).le
    have hV : ∀ u ∈ Icc (0 : ℝ) t,
        Bessel.realPath (Vd s σ Y) ω u = (Y ω).toDrive.realDriver u := fun u hu => by
      show Vd s σ Y u.toNNReal ω = (Y ω).W u.toNNReal
      rw [H.Vd_eq hω, min_eq_left]
      exact (Real.toNNReal_le_iff_le_coe.2 hu.2).trans hts
    have hc2 := (H.smp ω hω).two.wb
    refine ⟨?_, fun i => ?_, fun j => ?_⟩
    · refine e1.trans ?_
      show concatAt (T₀ ω) (fun t => Vd s σ Y t ω) _ _ t = _
      rw [concatAt_of_lt ht, H.Vd_eq hω, min_eq_left hts]
    · refine (e2 i).trans ?_
      show concatAt (T₀ ω) (fun t => imgL B.word (Bessel.realPath (Vd s σ Y) ω) i t) _ _ t = _
      rw [concatAt_of_lt ht]
      show -rightImg _ _ _ = -rightImg _ _ _
      congr 1
      exact Supp8.GB6.rightImg_congr hc2.neg t.coe_nonneg
        fun u hu => congrArg Neg.neg (hV u hu)
    · refine (e3 j).trans ?_
      show concatAt (T₀ ω) (fun t => imgR B.word (Bessel.realPath (Vd s σ Y) ω) j t) _ _ t = _
      rw [concatAt_of_lt ht]
      exact Supp8.GB6.rightImg_congr hc2 t.coe_nonneg hV

end IGBlueprint.Lib.N4_1Image
