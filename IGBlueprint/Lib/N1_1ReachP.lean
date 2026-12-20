import IGBlueprint.Lib.N1_1ReachAS

/-!
# Node 1.1, item 4a: `Reach` holds almost surely (IG.tex 306-311)

"Successive unit moves take independent identically distributed positive times until a possible
infinite one, so cannot accumulate." With the stops `P k` at the levels `4^(k+1)` of the running
size of the gap and the s-clock `S k` at their cuts:
* on `P (k+1)` live, `P k` is live and `S (k+1) ≥ S k + (move after the cut of P k)`;
* by restart the move after the cut is independent of the cut, with the law of the move from `0`,
  which is positive; so `∫_{live (k+1)} e^{-S (k+1)} ≤ r ∫_{live k} e^{-S k}` with `r < 1`;
* a curve that does not reach the level `σ` is live at every stop with `S k ≤ σ` (if the size
  stays below a level the gap is bounded away from `0` and `∞` and the clock grows linearly);
  so the set of such curves is null (`reach_ae`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

local notation "I" => unitInterval

/-! ### The weight `e^{-z}` -/

/-- `e^{-z}`, `0` at `⊤`. -/
def wexp (z : ℝ≥0∞) : ℝ≥0∞ := if z = ⊤ then 0 else ENNReal.ofReal (Real.exp (-z.toReal))

theorem measurable_wexp : Measurable wexp :=
  Measurable.ite (measurableSet_singleton ⊤) measurable_const
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ENNReal.measurable_toReal.neg))

theorem wexp_anti {z z' : ℝ≥0∞} (h : z ≤ z') : wexp z' ≤ wexp z := by
  unfold wexp
  by_cases h' : z' = ⊤
  · rw [if_pos h']
    exact zero_le
  · have hz : z ≠ ⊤ := ne_top_of_le_ne_top h' h
    rw [if_neg h', if_neg hz]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (neg_le_neg ((ENNReal.toReal_le_toReal hz h').2 h)))

theorem wexp_le_one (z : ℝ≥0∞) : wexp z ≤ 1 := by
  have h := wexp_anti (zero_le : (0 : ℝ≥0∞) ≤ z)
  unfold wexp at h ⊢
  rw [if_neg ENNReal.zero_ne_top, ENNReal.toReal_zero, neg_zero, Real.exp_zero,
    ENNReal.ofReal_one] at h
  exact h

theorem wexp_add (z : ℝ≥0∞) {d : ℝ} (hd : 0 ≤ d) :
    wexp (z + ENNReal.ofReal d) = wexp z * ENNReal.ofReal (Real.exp (-d)) := by
  unfold wexp
  by_cases hz : z = ⊤
  · simp [hz]
  · rw [if_neg (ENNReal.add_ne_top.2 ⟨hz, ENNReal.ofReal_ne_top⟩), if_neg hz,
      ENNReal.toReal_add hz ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hd,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add]

theorem wexp_ge {z σ : ℝ≥0∞} (hσ : σ ≠ ⊤) (h : z ≤ σ) :
    ENNReal.ofReal (Real.exp (-σ.toReal)) ≤ wexp z := by
  have h' := wexp_anti h
  unfold wexp at h'
  rwa [if_neg hσ] at h'

/-! ### Stops with measurable functionals -/

theorem exists_gmax_stop_m {E : Set Curve} (hE : MeasurableSet E) (hg : ∀ c ∈ E, GoodD c)
    (x : ℝ) :
    ∃ Ψ : ℚ → Curve → ℝ≥0∞, (∀ r, Measurable (Ψ r)) ∧
      (∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ gmax E x c u})) ∧
      ∀ c ∈ E, ∀ v ∈ I, envL Ψ (c.part 0 v) = gmax E x c v := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_prefix_clock_on hE
    (measurable_gmax_cut hE (fun c hc => (hg c hc).2.1) x)
    (fun r hr c hc c' hc' hrc hrc' h => gmax_of_part hc hc' (hg c hc) (hg c' hc')
      ⟨div_nonneg hr (Lc_nonneg c), (div_le_one (hg c hc).1.Lc_pos).2 hrc⟩
      ⟨div_nonneg hr (Lc_nonneg c'), (div_le_one (hg c' hc').1.Lc_pos).2 hrc'⟩ h)
  refine ⟨Ψ, hΨm, fun c hc ℓ => ?_, fun c hc v hv => ?_⟩
  · exact passT_envL_eq (hg c hc).1.Lc_pos (hΨ c hc) (gmax_mono (hg c hc).2.1)
      (fun u hu hu0 => gmax_leftCont (hg c hc) hu hu0) ℓ
  · exact envL_part_of (hg c hc).1.Lc_pos (hΨ c hc) (gmax_mono (hg c hc).2.1)
      (fun u hu hu0 => gmax_leftCont (hg c hc) hu hu0) hv

theorem exists_sclk_stop_m {E : Set Curve} (hE : MeasurableSet E) (hg : ∀ c ∈ E, GoodD c)
    (x : ℝ) :
    ∃ Ψ : ℚ → Curve → ℝ≥0∞, (∀ r, Measurable (Ψ r)) ∧
      ∀ c ∈ E, ∀ v ∈ I, envL Ψ (c.part 0 v) = sclk E x c v := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_prefix_clock_on hE
    (measurable_sclk_cut hE (fun c hc => (hg c hc).2.1) x)
    (fun r hr c hc c' hc' hrc hrc' h => sclk_of_part hc hc' (hg c hc) (hg c' hc')
      ⟨div_nonneg hr (Lc_nonneg c), (div_le_one (hg c hc).1.Lc_pos).2 hrc⟩
      ⟨div_nonneg hr (Lc_nonneg c'), (div_le_one (hg c' hc').1.Lc_pos).2 hrc'⟩ h)
  exact ⟨Ψ, hΨm, fun c hc v hv => envL_part_of (hg c hc).1.Lc_pos (hΨ c hc)
    (sclk_mono (hg c hc).2.1) (fun u hu hu0 => sclk_leftCont (hg c hc) hu hu0) hv⟩

/-! ### The product formula for functions of the cut -/

/-- If an event `D` has the mass `p` on every event of the cut, every function of the cut has
`p` times its integral on `D`. -/
theorem lintegral_cut_mul {μ : Measure Curve} {L D : Set Curve} {cut : Curve → Curve}
    {p : ℝ≥0∞} (hcut : Measurable cut)
    (h : ∀ B, MeasurableSet B → μ (L ∩ cut ⁻¹' B ∩ D) = μ (L ∩ cut ⁻¹' B) * p)
    {g : Curve → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ c in L ∩ D, g (cut c) ∂μ = p * ∫⁻ c in L, g (cut c) ∂μ := by
  have hm : (μ.restrict (L ∩ D)).map cut = p • (μ.restrict L).map cut := by
    ext B hB
    rw [Measure.map_apply hcut hB, Measure.smul_apply, Measure.map_apply hcut hB,
      Measure.restrict_apply (hcut hB), Measure.restrict_apply (hcut hB), smul_eq_mul, mul_comm,
      inter_comm (cut ⁻¹' B) L, ← h B hB]
    congr 1
    ext c
    simp only [mem_inter_iff, mem_preimage]
    tauto
  rw [← lintegral_map hg hcut, hm, lintegral_smul_measure, lintegral_map hg hcut, smul_eq_mul]

/-! ### The levels and the stops -/

/-- The levels `4^(k+1)`. -/
def lvl4 (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((4 : ℝ) ^ (k + 1))

theorem one_lt_lvlR (k : ℕ) : (1 : ℝ) < (4 : ℝ) ^ (k + 1) :=
  one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)

theorem one_lt_lvl (k : ℕ) : 1 < lvl4 k := ENNReal.one_lt_ofReal.2 (one_lt_lvlR k)

theorem two_mul_lvl (k : ℕ) : 2 * lvl4 k < lvl4 (k + 1) := by
  unfold lvl4
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
  rw [pow_succ (4 : ℝ) (k + 1)]
  have := pow_pos (show (0 : ℝ) < 4 by norm_num) (k + 1)
  nlinarith

/-- A size at most a finite level bounds the gap above and away from `0`. -/
theorem gsz_bound {x g L : ℝ} (hx : 0 < x) (hL : 0 ≤ L) (h : gsz x g ≤ ENNReal.ofReal L) :
    |g| ≤ x * L ∧ g ≠ 0 := by
  refine ⟨?_, fun h0 => ?_⟩
  · have h1 := (le_max_left _ _).trans h
    rw [ENNReal.ofReal_le_ofReal_iff hL, div_le_iff₀ hx] at h1
    linarith
  · rw [h0, gsz_zero] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h)

section Stops

variable {E : Set Curve} {x : ℝ} {Ψ : ℚ → Curve → ℝ≥0∞}

theorem moveT_zero_pos {c : Curve} (hx : 0 < x) (hc : c ∈ E) (hg : GoodD c) :
    0 < moveT E x c 0 := by
  have h0 := gapR_zero hx hc hg
  have hO : IsOpen {r | |gapR E x c r| < 2 * |gapR E x c 0| ∧
      |gapR E x c 0| < 2 * |gapR E x c r|} :=
    (isOpen_lt (continuous_abs.comp (continuous_gapR E x c)) continuous_const).inter
      (isOpen_lt continuous_const
        (continuous_const.mul (continuous_abs.comp (continuous_gapR E x c))))
  have hmem : (0 : ℝ) ∈ {r | |gapR E x c r| < 2 * |gapR E x c 0| ∧
      |gapR E x c 0| < 2 * |gapR E x c r|} := by
    simp only [mem_setOf_eq, h0, abs_of_pos hx]
    constructor <;> linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO 0 hmem
  have hs : ε / 2 ∈ goodI E x c 0 := by
    refine ⟨by positivity, fun r hr => ?_⟩
    have h := hball (show r ∈ Metric.ball 0 ε by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      linarith [hr.2])
    exact ⟨h.1.le, h.2.le⟩
  have hlt := sT_lt (E := E) (x := x) (c := c) le_rfl (show (0 : ℝ) < ε / 2 by positivity)
    (by rw [sT_nonpos le_rfl]; exact ENNReal.zero_ne_top)
  rw [sT_nonpos le_rfl] at hlt
  exact hlt.trans_le (le_iSup₂ (f := fun t (_ : t ∈ goodI E x c 0) =>
    ∫⁻ u in Ico 0 t, sDen E x c u) (ε / 2) hs)

variable (hx : 0 < x) (hEg : ∀ c ∈ E, GoodD c)
  (hΨ : ∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ gmax E x c u}))
  (henv : ∀ c ∈ E, ∀ v ∈ I, envL Ψ (c.part 0 v) = gmax E x c v)
include hx hEg hΨ henv

/-- At a level above `1` a curve of `E` is live exactly when the passage is before the end. -/
theorem live_iff {ℓ : ℝ≥0∞} (hℓ : 1 < ℓ) {c : Curve} (hc : c ∈ E) :
    c ∈ (passStop (envL Ψ) ℓ).live ↔ passT (envL Ψ) ℓ c < 1 := by
  have hτI : passT (envL Ψ) ℓ c ∈ I := passT_mem c
  constructor
  · rintro ⟨-, hne⟩
    refine lt_of_le_of_ne hτI.2 fun h => hne ?_
    show c.part 0 (passT (envL Ψ) ℓ c) = c
    rw [h, part_zero_one]
  · intro h1
    obtain ⟨-, hhit, -, -⟩ := stop_level hx hc (hEg c hc) hℓ (hΨ c hc ℓ) h1
    refine ⟨?_, fun h => ?_⟩
    · show ℓ ≤ envL Ψ (c.part 0 (passT (envL Ψ) ℓ c))
      rw [henv c hc _ hτI]
      exact hhit
    · have h' : c.part 0 (passT (envL Ψ) ℓ c) = c := h
      exact not_part_one_eq (hEg c hc).1 (hEg c hc).1 hτI h1 (by rw [part_zero_one]; exact h'.symm)

theorem cutAt_lvl (k : ℕ) : CutAt (passStop (envL Ψ) (lvl4 k)) E := by
  intro c hc hl
  have h1 := (live_iff hx hEg hΨ henv (one_lt_lvl k) hc).1 hl
  obtain ⟨hτ0, -, -, -⟩ := stop_level hx hc (hEg c hc) (one_lt_lvl k) (hΨ c hc (lvl4 k)) h1
  obtain ⟨⟨hch, -, hfirst⟩, -, -⟩ := hEg c hc
  have hL : 0 < Lc c := Lc_pos_of_ne (by
    rw [show c.start = pt 0 from hch.1, show c.finish = pole from hch.2.1]
    exact OnePoint.coe_ne_infty 0)
  refine ⟨_, ⟨hτ0, h1⟩, passStop_cut c, hL, ?_⟩
  rw [show c.run 1 = pole from hch.2.1]
  exact run_ne_pole_of hfirst ⟨hτ0.le, h1⟩

theorem gapR_cut_ne (k : ℕ) : ∀ c ∈ E, c ∈ (passStop (envL Ψ) (lvl4 k)).live →
    gapR E x c (capCut (envL Ψ) (lvl4 k) c) ≠ 0 := by
  intro c hc hl
  have h1 := (live_iff hx hEg hΨ henv (one_lt_lvl k) hc).1 hl
  obtain ⟨hτ0, -, -, hsz⟩ := stop_level hx hc (hEg c hc) (one_lt_lvl k) (hΨ c hc (lvl4 k)) h1
  have hC0 : 0 ≤ capCut (envL Ψ) (lvl4 k) c :=
    (hEg c hc).2.1.capClock_nonneg (div_nonneg hτ0.le (by linarith))
  exact (gsz_bound hx (by positivity) (hsz _ ⟨hC0, le_rfl⟩)).2

/-- **A curve that does not reach the level `σ` is live at every stop, with clock at most `σ`.** -/
theorem bad_live {c : Curve} (hc : c ∈ E) {σ : ℝ≥0∞} (hσ : σ ≠ ⊤)
    (hbad : ¬ ∃ T : ℝ, 0 ≤ T ∧ (∀ t ∈ Icc 0 T, gapR E x c t ≠ 0) ∧ σ ≤ sT E x c T) (k : ℕ) :
    c ∈ (passStop (envL Ψ) (lvl4 k)).live ∧ sT E x c (capCut (envL Ψ) (lvl4 k) c) ≤ σ := by
  have hg := hEg c hc
  set L : ℝ := (4 : ℝ) ^ (k + 1) with hLdef
  have hL : 1 < L := one_lt_lvlR k
  have hℓ : 1 < lvl4 k := one_lt_lvl k
  have hτI : passT (envL Ψ) (lvl4 k) c ∈ I := passT_mem c
  have h1 : passT (envL Ψ) (lvl4 k) c < 1 := by
    by_contra hge
    push Not at hge
    have hu : ∀ u ∈ I, u < 1 → gmax E x c u < lvl4 k := fun u hu hu1 => by
      by_contra h
      push Not at h
      have : passT (envL Ψ) (lvl4 k) c ≤ u := by
        rw [hΨ c hc (lvl4 k)]
        exact csInf_le ⟨0, fun u hu => by rcases hu with rfl | hu; exacts [zero_le_one, hu.1.1]⟩
          (mem_insert_of_mem _ ⟨hu, h⟩)
      linarith
    have hsz : ∀ t, 0 ≤ t → |gapR E x c t| ≤ x * L ∧ gapR E x c t ≠ 0 := fun t ht => by
      obtain ⟨n, hn⟩ := lt_iSup_iff.1 (show ENNReal.ofReal t < capLife (cf c) by
        rw [hg.2.2]; exact ENNReal.ofReal_lt_top)
      have hu1 : (n : ℝ) / (n + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hu0 : 0 ≤ (n : ℝ) / (n + 1) := by positivity
      have e : (n : ℝ) / (n + 1) / (1 - (n : ℝ) / (n + 1)) = n := by
        field_simp
        ring
      have htS : t ∈ capSet c ((n : ℝ) / (n + 1)) := ⟨ht, by rw [capU, if_pos hu1, e]; exact hn⟩
      have hle : gsz x (gapR E x c t) ≤ lvl4 k :=
        (le_iSup₂ (f := fun t (_ : t ∈ capSet c ((n : ℝ) / (n + 1))) => gsz x (gapR E x c t))
          t htS).trans (hu _ ⟨hu0, hu1.le⟩ hu1).le
      exact gsz_bound hx (by linarith) hle
    apply hbad
    set K : ℝ := (x * L) ^ 2 with hK
    have hK0 : 0 < K := by positivity
    refine ⟨σ.toReal * K, by positivity, fun t ht => (hsz t ht.1).2, ?_⟩
    have hKne : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.2 hK0).ne'
    calc σ = (ENNReal.ofReal K)⁻¹ * ENNReal.ofReal (σ.toReal * K) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hσ, mul_comm,
            mul_assoc, ENNReal.mul_inv_cancel hKne ENNReal.ofReal_ne_top, mul_one]
      _ = ∫⁻ _ in Ico 0 (σ.toReal * K), (ENNReal.ofReal K)⁻¹ := by
          rw [setLIntegral_const, Real.volume_Ico, sub_zero]
      _ ≤ sT E x c (σ.toReal * K) := by
          refine setLIntegral_mono (measurable_sDen E x c) fun t ht => ?_
          refine ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal ?_)
          rw [hK, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hsz t ht.1).1 2
  refine ⟨(live_iff hx hEg hΨ henv hℓ hc).2 h1, ?_⟩
  obtain ⟨hτ0, -, -, hsz⟩ := stop_level hx hc hg hℓ (hΨ c hc (lvl4 k)) h1
  have hC0 : 0 ≤ capCut (envL Ψ) (lvl4 k) c :=
    hg.2.1.capClock_nonneg (div_nonneg hτ0.le (by linarith))
  by_contra hlt
  push Not at hlt
  exact hbad ⟨_, hC0, fun t ht => (gsz_bound hx (by linarith) (hsz t ht)).2, hlt.le⟩

end Stops

/-! ### One step of the geometric decay -/

/-- **The step.** If on the live set `L'` of the later stop the weight of its cut is at most the
weight of the earlier cut times `e^{-Δ}`, where `Δ ≥ 0` is independent of the earlier cut with
`P(Δ < δ) = p₁`, `P(Δ ≥ δ) = p₂`, then the integrals of the weights decay by `p₁ + e^{-δ} p₂`. -/
theorem step_int {μ : Measure Curve} {L L' : Set Curve} {cut cut' : Curve → Curve}
    {Δ : Curve → ℝ} {w : Curve → ℝ≥0∞} {δ : ℝ} {p₁ p₂ : ℝ≥0∞} (hL : MeasurableSet L)
    (hL' : MeasurableSet L') (hcut : Measurable cut) (hΔ : Measurable Δ) (hw : Measurable w)
    (h₁ : ∀ B, MeasurableSet B → μ (L ∩ cut ⁻¹' B ∩ Δ ⁻¹' Iio δ) = μ (L ∩ cut ⁻¹' B) * p₁)
    (h₂ : ∀ B, MeasurableSet B → μ (L ∩ cut ⁻¹' B ∩ Δ ⁻¹' Ici δ) = μ (L ∩ cut ⁻¹' B) * p₂)
    (hpt : ∀ᵐ c ∂μ, c ∈ L' → c ∈ L ∧ 0 ≤ Δ c ∧
      w (cut' c) ≤ w (cut c) * ENNReal.ofReal (Real.exp (-Δ c))) :
    ∫⁻ c in L', w (cut' c) ∂μ ≤
      (p₁ + ENNReal.ofReal (Real.exp (-δ)) * p₂) * ∫⁻ c in L, w (cut c) ∂μ := by
  have hD₁ : MeasurableSet (L ∩ Δ ⁻¹' Iio δ) := hL.inter (hΔ measurableSet_Iio)
  have hD₂ : MeasurableSet (L ∩ Δ ⁻¹' Ici δ) := hL.inter (hΔ measurableSet_Ici)
  have hg : Measurable fun c => w (cut c) := hw.comp hcut
  calc ∫⁻ c in L', w (cut' c) ∂μ = ∫⁻ c, L'.indicator (fun c => w (cut' c)) c ∂μ :=
        (lintegral_indicator hL' _).symm
    _ ≤ ∫⁻ c, ((L ∩ Δ ⁻¹' Iio δ).indicator (fun c => w (cut c)) c +
          ENNReal.ofReal (Real.exp (-δ)) *
            (L ∩ Δ ⁻¹' Ici δ).indicator (fun c => w (cut c)) c) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpt] with c hc
        by_cases hl : c ∈ L'
        swap
        · rw [indicator_of_notMem hl]
          exact zero_le
        obtain ⟨hl0, -, hle⟩ := hc hl
        rw [indicator_of_mem hl]
        rcases lt_or_ge (Δ c) δ with hlt | hge
        · rw [indicator_of_mem (show c ∈ L ∩ Δ ⁻¹' Iio δ from ⟨hl0, hlt⟩)]
          refine le_add_right (hle.trans ?_)
          calc w (cut c) * ENNReal.ofReal (Real.exp (-Δ c)) ≤ w (cut c) * 1 :=
                mul_le_mul' le_rfl (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2
                  (by linarith [(hc hl).2.1])))
            _ = w (cut c) := mul_one _
        · rw [indicator_of_mem (show c ∈ L ∩ Δ ⁻¹' Ici δ from ⟨hl0, hge⟩)]
          refine le_add_left (hle.trans ?_)
          rw [mul_comm]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))) le_rfl
    _ = ∫⁻ c in L ∩ Δ ⁻¹' Iio δ, w (cut c) ∂μ +
          ENNReal.ofReal (Real.exp (-δ)) * ∫⁻ c in L ∩ Δ ⁻¹' Ici δ, w (cut c) ∂μ := by
        rw [lintegral_add_left (hg.indicator hD₁), lintegral_const_mul _ (hg.indicator hD₂),
          lintegral_indicator hD₁, lintegral_indicator hD₂]
    _ = _ := by
        rw [lintegral_cut_mul hcut h₁ hw, lintegral_cut_mul hcut h₂ hw]
        ring

/-! ### `Reach` almost surely -/

/-- The cap `min z 1` of a move, as a real number. -/
def fmin (z : ℝ≥0∞) : ℝ := (min z 1).toReal

theorem measurable_fmin : Measurable fmin :=
  ENNReal.measurable_toReal.comp (measurable_id.min measurable_const)

/-- The capped move after the cut of the stop at the level `lvl4 k` (`0` off `E`). -/
def dMove (E : Set Curve) (x : ℝ) (Ψ : ℚ → Curve → ℝ≥0∞) (k : ℕ) : Curve → ℝ :=
  E.indicator fun c => fmin (moveT E x c (capCut (envL Ψ) (lvl4 k) c))

/-- **Every finite level of the s-clock is reached almost surely** (IG.tex 306-311). -/
theorem reach_ae {G : ℝ → Measure Curve} {E : Set Curve} {x : ℝ} (hx : 0 < x)
    (hprob : ∀ y, 0 ≤ y → IsProbabilityMeasure (G y))
    (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hgood : ∀ y, 0 ≤ y → ∀ᵐ c ∂G y, GoodD c) (hR : RestartU (G x) (MarkQ G x))
    (hEm : MeasurableSet E) (hEg : ∀ c ∈ E, GoodD c) (hEx : ∀ᵐ c ∂G x, c ∈ E) :
    ∀ᵐ c ∂G x, Reach E x c := by
  have := hprob x hx.le
  obtain ⟨Ψ, hΨm, hΨ, henv⟩ := exists_gmax_stop_m hEm hEg x
  obtain ⟨Ψs, hΨsm, henvs⟩ := exists_sclk_stop_m hEm hEg x
  have hd : ∀ c ∈ E, IsDrivenCurve (cf c) := fun c hc => (hEg c hc).2.1
  have hPv : ∀ k, (passStop (envL Ψ) (lvl4 k)).Valid := fun k => passStop_envL_valid hΨm _
  have hlive : ∀ k, MeasurableSet (passStop (envL Ψ) (lvl4 k)).live :=
    fun k => measurableSet_liveR (hPv k)
  have hw : Measurable fun a => wexp (envL Ψs a) := measurable_wexp.comp (measurable_envL hΨsm)
  have hwS : ∀ k, ∀ c ∈ E, c ∈ (passStop (envL Ψ) (lvl4 k)).live →
      wexp (envL Ψs ((passStop (envL Ψ) (lvl4 k)).cut c)) =
        wexp (sT E x c (capCut (envL Ψ) (lvl4 k) c)) := by
    intro k c hc hl
    have h1 := (live_iff hx hEg hΨ henv (one_lt_lvl k) hc).1 hl
    rw [passStop_cut, henvs c hc _ (passT_mem c), sclk_eq_sT E x c h1]
    rfl
  have hΔ : ∀ k, Measurable (dMove E x Ψ k) := by
    intro k
    refine measurable_of_restrict_of_restrict_compl hEm ?_ ?_
    · have ha := (measurable_passT (ℓ := lvl4 k) (measurable_envL hΨm) (monotoneOn_envL Ψ)).comp
        (measurable_subtype_coe : Measurable (Subtype.val : E → Curve))
      have hT : Measurable fun c : E => capCut (envL Ψ) (lvl4 k) c.1 :=
        measurable_capClock_at hd (ha.div (measurable_const.sub ha))
      have h := measurable_fmin.comp (measurable_moveT_sub hEm hd x hT)
      convert h using 1
      funext c
      show E.indicator (fun c => fmin (moveT E x c (capCut (envL Ψ) (lvl4 k) c))) c.1 = _
      exact indicator_of_mem c.2 _
    · have he : (Eᶜ).domRestrict (dMove E x Ψ k) = fun _ => 0 := by
        funext c
        show E.indicator (fun c => fmin (moveT E x c (capCut (envL Ψ) (lvl4 k) c))) c.1 = 0
        exact indicator_of_notMem c.2 _
      rw [he]
      exact measurable_const
  have hm0 : Measurable fun c => fmin (E.indicator (fun c => moveT E x c 0) c) :=
    measurable_fmin.comp (measurable_moveT_zero hEm hd x)
  -- restart: the capped move after the cut is independent of the cut
  have hmul : ∀ k (A : Set ℝ), MeasurableSet A → ∀ B, MeasurableSet B →
      G x ((passStop (envL Ψ) (lvl4 k)).live ∩ (passStop (envL Ψ) (lvl4 k)).cut ⁻¹' B ∩
        dMove E x Ψ k ⁻¹' A) =
        G x ((passStop (envL Ψ) (lvl4 k)).live ∩ (passStop (envL Ψ) (lvl4 k)).cut ⁻¹' B) *
          G x ((fun c => fmin (E.indicator (fun c => moveT E x c 0) c)) ⁻¹' A) := by
    intro k A hA B hB
    have hp : G x {c | fmin (moveT E x c 0) ∈ A} =
        G x ((fun c => fmin (E.indicator (fun c => moveT E x c 0) c)) ⁻¹' A) := by
      refine measure_congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [hEx] with c hc
      show fmin (moveT E x c 0) ∈ A ↔ fmin (E.indicator (fun c => moveT E x c 0) c) ∈ A
      rw [indicator_of_mem hc]
    rw [← hp]
    refine restart_mul hR (hPv k) hEm hEx (cutAt_lvl hx hEg hΨ henv k) (hΔ k) hA
      (fun a U f ν' hU hf hq hgp => ?_) hB
    rw [← key_move hx hprob hdil hgood hEm hEg hEx subset_rfl (gapR_cut_ne hx hEg hΨ henv k)
      (cutAt_lvl hx hEg hΨ henv k) measurable_fmin hA hU hf hq hgp]
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hgp] with d hd
    have hJ : N1_1J.joinC (a, d.map f) ∈ E := hd.2.1
    show dMove E x Ψ k (N1_1J.joinC (a, d.map f)) ∈ A ↔ _
    unfold dMove
    rw [indicator_of_mem hJ]
  -- a level `δ` that the move from `0` passes with positive probability
  have hpos0 : ∀ c ∈ E, 0 < fmin (E.indicator (fun c => moveT E x c 0) c) := fun c hc => by
    rw [indicator_of_mem hc]
    exact ENNReal.toReal_pos (lt_min (moveT_zero_pos hx hc (hEg c hc)) one_pos).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, G x ((fun c => fmin (E.indicator (fun c => moveT E x c 0) c)) ⁻¹'
      Ici (1 / ((n : ℝ) + 1))) ≠ 0 := by
    by_contra h
    push Not at h
    have hae := measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null h)
    obtain ⟨c, h1, h2⟩ := (hae.and hEx).exists
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (hpos0 c h2)
    exact h1 (mem_iUnion.2 ⟨m, hm.le⟩)
  have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hp12 : G x ((fun c => fmin (E.indicator (fun c => moveT E x c 0) c)) ⁻¹'
      Ici (1 / ((n : ℝ) + 1))) + G x ((fun c => fmin (E.indicator (fun c => moveT E x c 0) c)) ⁻¹'
      Iio (1 / ((n : ℝ) + 1))) = 1 := by
    have h := measure_add_measure_compl (μ := G x)
      (hm0 (measurableSet_Ici (a := 1 / ((n : ℝ) + 1))))
    rwa [← preimage_compl, compl_Ici, measure_univ] at h
  have he : ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)))) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ((Real.exp_lt_exp.2
      (by linarith : -(1 / ((n : ℝ) + 1)) < 0)).trans_eq Real.exp_zero)
  have hr : G x ((fun c => fmin (E.indicator (fun c => moveT E x c 0) c)) ⁻¹'
      Iio (1 / ((n : ℝ) + 1))) + ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)))) *
      G x ((fun c => fmin (E.indicator (fun c => moveT E x c 0) c)) ⁻¹'
      Ici (1 / ((n : ℝ) + 1))) < 1 := by
    rw [← hp12, add_comm (G x _) (G x _)]
    refine ENNReal.add_lt_add_left (measure_ne_top _ _) ?_
    calc _ < 1 * G x ((fun c => fmin (E.indicator (fun c => moveT E x c 0) c)) ⁻¹'
          Ici (1 / ((n : ℝ) + 1))) := ENNReal.mul_lt_mul_left hn (measure_ne_top _ _) he
      _ = _ := one_mul _
  set r := G x ((fun c => fmin (E.indicator (fun c => moveT E x c 0) c)) ⁻¹'
      Iio (1 / ((n : ℝ) + 1))) + ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)))) *
      G x ((fun c => fmin (E.indicator (fun c => moveT E x c 0) c)) ⁻¹'
      Ici (1 / ((n : ℝ) + 1))) with hrdef
  -- the step and the geometric decay
  have hpt : ∀ k, ∀ᵐ c ∂G x, c ∈ (passStop (envL Ψ) (lvl4 (k + 1))).live →
      c ∈ (passStop (envL Ψ) (lvl4 k)).live ∧ 0 ≤ dMove E x Ψ k c ∧
      wexp (envL Ψs ((passStop (envL Ψ) (lvl4 (k + 1))).cut c)) ≤
        wexp (envL Ψs ((passStop (envL Ψ) (lvl4 k)).cut c)) *
          ENNReal.ofReal (Real.exp (-dMove E x Ψ k c)) := by
    intro k
    filter_upwards [hEx] with c hc hl
    have h1' := (live_iff hx hEg hΨ henv (one_lt_lvl (k + 1)) hc).1 hl
    obtain ⟨hττ, hmv⟩ := step_move hx hc (hEg c hc) (one_lt_lvl k) (two_mul_lvl k)
      (hΨ c hc (lvl4 k)) (hΨ c hc (lvl4 (k + 1))) h1'
    have hl0 := (live_iff hx hEg hΨ henv (one_lt_lvl k) hc).2 (hττ.trans_lt h1')
    have hΔc : dMove E x Ψ k c = fmin (moveT E x c (capCut (envL Ψ) (lvl4 k) c)) :=
      indicator_of_mem hc _
    have hΔ0 : 0 ≤ dMove E x Ψ k c := by rw [hΔc]; exact ENNReal.toReal_nonneg
    refine ⟨hl0, hΔ0, ?_⟩
    rw [hwS (k + 1) c hc hl, hwS k c hc hl0, ← wexp_add _ hΔ0]
    refine wexp_anti ((add_le_add le_rfl ?_).trans hmv)
    rw [hΔc]
    unfold fmin
    rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
    exact min_le_left _ _
  have hQ : ∀ k, ∫⁻ c in (passStop (envL Ψ) (lvl4 k)).live,
      wexp (envL Ψs ((passStop (envL Ψ) (lvl4 k)).cut c)) ∂G x ≤ r ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      refine (setLIntegral_mono measurable_const fun c _ => wexp_le_one _).trans ?_
      rw [setLIntegral_const, one_mul]
      exact prob_le_one
    | succ k ih =>
      refine (step_int (hlive k) (hlive (k + 1)) (hPv k).2.1 (hΔ k) hw
        (hmul k _ (measurableSet_Iio (a := 1 / ((n : ℝ) + 1))))
        (hmul k _ (measurableSet_Ici (a := 1 / ((n : ℝ) + 1)))) (hpt k)).trans ?_
      rw [pow_succ']
      exact mul_le_mul' le_rfl ih
  -- the curves that do not reach a level are null
  have hbad : ∀ N : ℕ, G x {c | c ∈ E ∧ ¬ ∃ T : ℝ, 0 ≤ T ∧ (∀ t ∈ Icc 0 T, gapR E x c t ≠ 0) ∧
      (N : ℝ≥0∞) ≤ sT E x c T} = 0 := by
    intro N
    have hε : ENNReal.ofReal (Real.exp (-(N : ℝ≥0∞).toReal)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have hle : ∀ k, ENNReal.ofReal (Real.exp (-(N : ℝ≥0∞).toReal)) *
        G x {c | c ∈ E ∧ ¬ ∃ T : ℝ, 0 ≤ T ∧ (∀ t ∈ Icc 0 T, gapR E x c t ≠ 0) ∧
          (N : ℝ≥0∞) ≤ sT E x c T} ≤ r ^ k := by
      intro k
      have hf : Measurable ((passStop (envL Ψ) (lvl4 k)).live.indicator
          fun c => wexp (envL Ψs ((passStop (envL Ψ) (lvl4 k)).cut c))) :=
        (hw.comp (hPv k).2.1).indicator (hlive k)
      refine le_trans (mul_le_mul' le_rfl (measure_mono fun c hc => ?_))
        ((mul_meas_ge_le_lintegral₀ hf.aemeasurable _).trans ?_)
      · obtain ⟨hl, hS⟩ := bad_live hx hEg hΨ henv hc.1 (ENNReal.natCast_ne_top N) hc.2 k
        rw [mem_setOf_eq, indicator_of_mem hl, hwS k c hc.1 hl]
        exact wexp_ge (ENNReal.natCast_ne_top N) hS
      · rw [lintegral_indicator (hlive k)]
        exact hQ k
    have h0 := ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) hle
    exact (mul_eq_zero.1 (le_zero_iff.1 h0)).resolve_left hε
  have hall := ae_all_iff.2 fun N => measure_eq_zero_iff_ae_notMem.1 (hbad N)
  filter_upwards [hall, hEx] with c h1 hc σ hσ
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hσ
  have h := h1 N
  simp only [not_and, not_not] at h
  obtain ⟨T, hT0, hT, hT'⟩ := h hc
  exact ⟨T, hT0, hT, hN.le.trans hT'⟩

/-- **Item 4a: the good set of `levy_logGap`.** A conull measurable subset of `E` on which the
s-clock is good (`ClockOK`). -/
theorem exists_clockSet_ae {G : ℝ → Measure Curve} {E : Set Curve} {x : ℝ} (hx : 0 < x)
    (hprob : ∀ y, 0 ≤ y → IsProbabilityMeasure (G y))
    (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hgood : ∀ y, 0 ≤ y → ∀ᵐ c ∂G y, GoodD c) (hR : RestartU (G x) (MarkQ G x))
    (hEm : MeasurableSet E) (hEg : ∀ c ∈ E, GoodD c) (hEx : ∀ᵐ c ∂G x, c ∈ E) :
    ∃ E' : Set Curve, MeasurableSet E' ∧ (∀ᵐ c ∂G x, c ∈ E') ∧ E' ⊆ E ∧
      ∀ c ∈ E', ClockOK E x c :=
  exists_clockSet hx hEm hEg hEx (reach_ae hx hprob hdil hgood hR hEm hEg hEx)


end IGBlueprint.Lib.N1_1
