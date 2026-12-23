import IGBlueprint.Lib.ExtYuOneFwd

/-!
# A mark moving to the start: the comparison after a small time

`near_step`: under the word `(a, b, a)` at `0, ε, 1`, the curve after a small time `t` is close to the curve of the word
`(b, a)` at `0, 1` driven by the increments after `t`; the side derivative at `ε` is already determined at time `t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE.Sec2.Assembly2 (futC measurable_futC)
open QuantumZipper (drive)
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM)
open IGBlueprint.Lib.N7_2Fin
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYuOne

open IGBlueprint IGBlueprint.Lib

/-- The step `early`. -/
def EarlyS (κ : ℝ) (μ : Measure CPath) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∀ η : ℝ, 0 < η →
    ∃ (E : Set CPath) (t : ℝ), MeasurableSet E ∧ μ.real Eᶜ ≤ η ∧ 0 < t ∧
      ∀ c ∈ E, ∀ (f W U : ℝ → ℝ), Pushed (drive κ canonBM c) f W → Tk W 0 U → (∀ s, 0 < s → f s ≤ C / U s) →
        ∀ s, 0 ≤ s → s ≤ t → U s ≤ η ∧ ∀ (x : ℝ) (Y : ℝ → ℝ), 0 ≤ x → Tk W x Y → |Y s - x| ≤ η

/-- The step `late`. -/
def LateS (κ : ℝ) (μ : Measure CPath) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ η : ℝ, 0 < η →
    ∃ (E : Set CPath) (δ : ℝ), MeasurableSet E ∧ μ.real Eᶜ ≤ η ∧ 0 < δ ∧
      ∀ c ∈ E, ∀ (f W U Y : ℝ → ℝ) (ε : ℝ), Pushed (drive κ canonBM c) f W → Tk W 0 U → 0 < ε → ε ≤ δ →
        Tk W ε Y → ∀ s, t ≤ s → |dq U Y s - dq U Y t| ≤ η

theorem int_shift {g : ℝ → ℝ} {t T : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T)
    (h : ∀ s, 0 ≤ s → IntervalIntegrable g volume 0 s) :
    IntervalIntegrable (fun s => g (t + s)) volume 0 T ∧
      ∫ s in (0 : ℝ)..T, g (t + s) = (∫ s in (0 : ℝ)..t + T, g s) - ∫ s in (0 : ℝ)..t, g s := by
  have h1 : IntervalIntegrable g volume t (t + T) := (h t ht).symm.trans (h (t + T) (by linarith))
  refine ⟨?_, ?_⟩
  · have := h1.comp_add_left t
    simpa using this
  · rw [intervalIntegral.integral_comp_add_left (fun s => g s) t, add_zero,
      intervalIntegral.integral_interval_sub_left (h _ (by linarith)) (h t ht)]

theorem Tk.shift {W Y : ℝ → ℝ} {x t : ℝ} (h : Tk W x Y) (ht : 0 < t) :
    Tk (fun s => W (t + s) - W t) (Y t) fun s => Y (t + s) := by
  refine ⟨h.cont.comp (continuous_const.add continuous_id), by simp, fun s hs => h.pos _ (by linarith),
    fun s hs => (int_shift (g := fun s => 1 / Y s) ht.le hs h.int).1, fun s hs => ?_⟩
  rw [(int_shift (g := fun s => 1 / Y s) ht.le hs h.int).2]
  have h1 := h.eq (t + s) (by linarith)
  have h2 := h.eq t ht.le
  show Y (t + s) = _
  linarith

theorem drive_fut (κ : ℝ) (t : ℝ≥0) (f : CPath) {s : ℝ} (hs : 0 ≤ s) :
    drive κ canonBM (futC t f) s = drive κ canonBM f (t + s) - drive κ canonBM f t := by
  show √κ * (f.1 (t + s.toNNReal) - f.1 t) = √κ * f.1 ((t : ℝ) + s).toNNReal - √κ * f.1 (t : ℝ).toNNReal
  rw [Real.toNNReal_add t.coe_nonneg hs, Real.toNNReal_coe]; ring

theorem Pushed.shift {κ : ℝ} {t : ℝ≥0} {f : CPath} {g W : ℝ → ℝ} (h : Pushed (drive κ canonBM f) g W)
    (ht : 0 < t) : Pushed (drive κ canonBM (futC t f)) (fun s => g (t + s)) fun s => W (t + s) - W t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨fun s hs => (int_shift ht'.le hs h.int).1, fun s hs => h.nn _ (by linarith), fun s hs => ?_⟩
  rw [(int_shift ht'.le hs h.int).2, drive_fut κ t f hs]
  have h1 := h.eq (t + s) (by linarith)
  have h2 := h.eq t ht'.le
  linarith

/-- The positions of the near word. -/
def nearP (m : ℕ) : Fin 2 → ℝ := ![((m : ℝ) + 2)⁻¹, 1]

theorem nearP_pos (m : ℕ) : Pos (nearP m) := by
  have h0 : (0 : ℝ) ≤ m := m.cast_nonneg
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · show (0 : ℝ) < ((m : ℝ) + 2)⁻¹; positivity
    · exact one_pos
  · fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · show ((m : ℝ) + 2)⁻¹ < 1
      exact inv_lt_one_of_one_lt₀ (by linarith)
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)

variable {μ : Measure CPath} {k a b : ℝ}

theorem fut_real (hμ : IsBrownianReal canonBM μ) (t : ℝ≥0) {E : Set CPath} (hE : MeasurableSet E) :
    μ.real (futC t ⁻¹' E)ᶜ = μ.real Eᶜ := by
  rw [← preimage_compl]
  conv_rhs => rw [← map_futC hμ t]
  rw [Measure.real, Measure.real, Measure.map_apply (measurable_futC t) hE.compl]

theorem near_step (hcl : CloseS k μ) (hea : EarlyS k μ) (hla : LateS k μ) (hμ : IsBrownianReal canonBM μ)
    (ha : 0 ≤ a) (hab : a ≤ b)
    {Y : CPath → Stage} {G : Set CPath} (hY : Run μ k ![1] ![b, a] Y G)
    {Z : ℕ → CPath → Stage} {H : ℕ → Set CPath} (hZ : ∀ m, Run μ k (nearP m) ![a, b, a] (Z m) (H m))
    {u v : ℝ} (hu : 0 < u) (huv : u < v) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), ∀ᶠ m in atTop, ∃ E : Set CPath, MeasurableSet E ∧ μ.real Eᶜ ≤ η ∧
      ∀ f ∈ E, futC t f ∈ G ∧ f ∈ H m ∧
        |sideRatio (Z m f).path u v - sideRatio (Y (futC t f)).path u v| ≤ η ∧
        |(sideD (Z m f).path ((m : ℝ) + 2)⁻¹)⁻¹ - dq (vj (Z m f) 0) (vj (Z m f) 1) t| ≤ η := by
  have := bm_prob hμ
  have hv := hu.trans huv
  have hb : 0 ≤ b := ha.trans hab
  obtain ⟨E, T, δ, hE, hE1, hT, hδ, key⟩ := hcl b (a - b) hb u v hu huv (η / 3) (by linarith)
  obtain ⟨E2, t0, hE2, hE21, ht0, key2⟩ := hea b hb (min δ (η / 3)) (lt_min hδ (by linarith))
  have h0 : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), t < t0.toNNReal :=
    nhdsWithin_le_nhds (Iio_mem_nhds (Real.toNNReal_pos.2 ht0))
  filter_upwards [h0, self_mem_nhdsWithin] with t ht1 ht2
  have ht : (0 : ℝ) < t := by exact_mod_cast (show (0 : ℝ≥0) < t from ht2)
  have htt : (t : ℝ) ≤ t0 := (Real.lt_toNNReal_iff_coe_lt.1 ht1).le
  obtain ⟨E3, δ3, hE3, hE31, hδ3, key3⟩ := hla t ht (η / 3) (by linarith)
  have hlim : Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hδ4 : 0 < min δ3 (δ / (b - a + 1)) := lt_min hδ3 (div_pos hδ (by linarith))
  filter_upwards [hlim.eventually (gt_mem_nhds hδ4)] with m hm
  set ε : ℝ := ((m : ℝ) + 2)⁻¹ with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  refine ⟨futC t ⁻¹' (E ∩ G) ∩ E2 ∩ E3 ∩ H m, (((measurable_futC t (hE.inter hY.setG)).inter hE2).inter
    hE3).inter (hZ m).setG, ?_, fun f hf => ?_⟩
  · have h1 : μ.real (futC t ⁻¹' (E ∩ G))ᶜ ≤ η / 3 := by
      rw [fut_real hμ t (hE.inter hY.setG)]; exact null_inter hE1 hY.null
    have h2 := union_le (μ := μ) h1 (hE21.trans (min_le_right _ _))
    exact (null_inter (union_le (μ := μ) h2 hE31) (hZ m).null).trans (by linarith)
  obtain ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩ := hf
  refine ⟨f2, f5, ?_⟩
  have A := hY.at_ _ f2
  have B := (hZ m).at_ f f5
  have PA := A.pushed
  have PB := B.pushed
  rw [force_one] at PA
  rw [force_two] at PB
  set U := vj (Z m f) 0 with hU
  set V := vj (Z m f) 1 with hV
  set V2 := vj (Z m f) 2 with hV2
  have tU : Tk (drR (Z m f)) 0 U := B.tk 0
  have tV : Tk (drR (Z m f)) ε V := B.tk 1
  have t2 : Tk (drR (Z m f)) 1 V2 := B.tk 2
  have hUV : ∀ s, U s ≤ V s := fun s => B.mono s (show (0 : Fin 3) ≤ 1 by decide)
  have hUV2 : ∀ s, U s ≤ V2 s := fun s => B.mono s (show (0 : Fin 3) ≤ 2 by decide)
  have hfor : ∀ s, 0 < s → a / U s + (b - a) / V s + (a - b) / V2 s ≤ b / U s := fun s hs => by
    have h1 : (b - a) / V s ≤ (b - a) / U s :=
      div_le_div_of_nonneg_left (by linarith) (tU.pos s hs) (hUV s)
    have h2 : (a - b) / V2 s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (t2.pos s hs).le
    have h3 : b / U s = a / U s + (b - a) / U s := by rw [← add_div]; ring_nf
    linarith
  obtain ⟨hUt, hall⟩ := key2 f f3 _ _ _ PB tU hfor t ht.le htt
  -- the shifted system
  have hP : Pushed (drive k canonBM (futC t f))
      (fun s => b / U (t + s) + (a - b) / V2 (t + s) + (b - a) * (1 / V (t + s) - 1 / U (t + s)))
      fun s => drR (Z m f) (t + s) - drR (Z m f) t := by
    have h1 := PB.shift (t := t) (by exact_mod_cast ht)
    have e : (fun s => b / U (t + s) + (a - b) / V2 (t + s) + (b - a) * (1 / V (t + s) - 1 / U (t + s))) =
        fun s => a / U (t + s) + (b - a) / V (t + s) + (a - b) / V2 (t + s) := funext fun s => by ring
    rw [e]; exact h1
  have iU := (tU.shift ht).int T hT.le
  have iV := (tV.shift ht).int T hT.le
  have ip : IntervalIntegrable (fun s => (b - a) * (1 / V (t + s) - 1 / U (t + s))) volume 0 T :=
    (iV.sub iU).const_mul _
  have hgap : ∫ s in (0 : ℝ)..T, (1 / U (t + s) - 1 / V (t + s)) ≤ ε := by
    rw [intervalIntegral.integral_sub iU iV]
    have h1 := (tU.shift ht).eq T hT.le
    have h2 := (tV.shift ht).eq T hT.le
    have h3 := Tk.gap tU hε0 tV ht.le
    have h4 : Real.exp (-(2 * ∫ s in (0 : ℝ)..t, 1 / (V s * U s))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      refine mul_nonneg zero_le_two (intervalIntegral.integral_nonneg_of_ae_restrict ht.le ?_)
      refine (ae_restrict_iff' measurableSet_Icc).2 ?_
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with r hr hrs
      have hr0 := lt_of_le_of_ne hrs.1 (Ne.symm hr)
      exact (one_div_pos.2 (mul_pos (tV.pos r hr0) (tU.pos r hr0))).le
    have h5 := mul_le_mul_of_nonneg_left h4 hε0.le
    have h6 := hUV (t + T)
    beta_reduce at h1 h2
    linarith
  have hp : ∫ s in (0 : ℝ)..T, |(b - a) * (1 / V (t + s) - 1 / U (t + s))| ≤ δ := by
    have h1 : ∫ s in (0 : ℝ)..T, |(b - a) * (1 / V (t + s) - 1 / U (t + s))| =
        (b - a) * ∫ s in (0 : ℝ)..T, (1 / U (t + s) - 1 / V (t + s)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hT.le] at hs
      have h2 : 0 < t + s := by linarith [hs.1]
      have h3 := one_div_le_one_div_of_le (tU.pos _ h2) (hUV (t + s))
      show |(b - a) * (1 / V (t + s) - 1 / U (t + s))| = _
      rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
    rw [h1]
    have h2 : ε ≤ δ / (b - a + 1) := hm.le.trans (min_le_right _ _)
    have h3 := mul_le_mul_of_nonneg_left (hgap.trans h2) (show 0 ≤ b - a by linarith)
    refine h3.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have hUt0 : 0 ≤ U t := (tU.pos t ht).le
  have K := key _ f1 _ _ _ _ _ _ _ _ _ _ _ (U t) (V2 t) (fx (Z m f) u t) (fx (Z m f) v t) hP (tU.shift ht)
    (t2.shift ht) ((tk_fx B.shore hu).shift ht) ((tk_fx B.shore hv).shift ht)
    PA A.tk0 (A.tk 1) (tk_fx A.shore hu) (tk_fx A.shore hv) ip hp hUt0 (hUt.trans (min_le_left _ _))
    ((hall 1 V2 zero_le_one t2).trans (min_le_left _ _))
    ((hall u _ hu.le (tk_fx B.shore hu)).trans (min_le_left _ _))
    ((hall v _ hv.le (tk_fx B.shore hv)).trans (min_le_left _ _))
  constructor
  · have hs : Tendsto (fun s : ℝ≥0 => rq (fun s => U (t + s)) (fun s => fx (Z m f) u (t + s))
        (fun s => fx (Z m f) v (t + s)) s) atTop (𝓝 (sideRatio (Z m f).path u v)) := by
      have h1 := (rq_lim B.shore B.nrm B.mk0 hu hv).comp (tendsto_atTop_mono (f := id) (g := fun s : ℝ≥0 => t + s)
        (fun s => le_add_self) tendsto_id)
      refine h1.congr fun s => ?_
      show rq _ _ _ ((t + s : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_add]; rfl
    have := limit_le hs (rq_lim A.shore A.nrm A.mk0 hu hv) fun s hs => (K s hs).1
    linarith
  · have e : V = fx (Z m f) ε := funext fun s => B.eq 0 s
    have h1 := dq_lim B.shore B.nrm B.mk0 B.tk0 hε0
    rw [← e] at h1
    have h2 := limit_le (T := t) h1 (tendsto_const_nhds (x := dq U V t))
      fun s hs => key3 f f4 _ _ _ _ ε PB tU hε0 (hm.le.trans (min_le_left _ _)) tV s hs
    linarith

end IGBlueprint.Lib.ExtYuOne
