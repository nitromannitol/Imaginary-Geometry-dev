import IGBlueprint.Lib.N10_5Iter

/-!
# Node 10.5, case (d): the phases of the group test

On the localized path, stopped at `ssig`, the gauge `Q = D/Y` alternates between the good phases
`[σ_k, τ_{k+1}]` (from `Q ≤ q₀` to `Q ≥ q₁`) and the stretches `[τ_k, σ_k]` in between.

* `PhD`: the data of the phases; `PhD.tau`, `PhD.sig`: the phase times.
* `PhD.Ok.isStoppingTime_tau`, `PhD.Ok.isStoppingTime_sig`: they are stopping times.
* `PhD.Ok.lintegral_V_succ_le`: **the weighted mean of `G^ε` at the end of a good phase is at most
  half the one at its start**, with the weights `V` that divide out the growth between phases.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_5

open N2_6

variable {nL nR : ℕ} {Ω : Type*}

/-- The data of the phases at the localization level `n`. -/
structure PhD (nL nR : ℕ) (Ω : Type*) where
  A : SData nL nR
  S : Proc Ω nL nR
  G : Set Ω
  T : ℕ → Ω → ℝ≥0
  Lv : ℝ
  n : ℕ
  q0 : ℝ
  q1 : ℝ
  τ0 : Ω → ℝ≥0

namespace PhD

variable (D : PhD nL nR Ω)

/-- The localizing time. -/
def s (ω : Ω) : ℝ≥0 := ssig D.A D.S D.G D.T D.Lv D.n ω

/-- The coordinates, stopped at the localizing time. -/
def z (t : ℝ≥0) (ω : Ω) : Co nL nR × ℝ :=
  (D.S.Lam D.G (D.T D.n) (min t (D.s ω)) ω, D.S.Bg D.G (min t (D.s ω)) ω)

/-- The gauge `D/Y` along the stopped path. -/
def Q (t : ℝ≥0) (ω : Ω) : ℝ := sQ D.A (D.z t ω)

/-- The group width `G` along the stopped path. -/
def g (t : ℝ≥0) (ω : Ω) : ℝ := sG D.A (D.z t ω)

/-- The start of the next good phase after `τ`. -/
def sigOf (τ : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 := min (hitAfter D.Q (Iic D.q0) τ D.n ω) (D.s ω)

/-- The end of the good phase started at `σ`. -/
def tauOf (σ : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 := min (hitAfter D.Q (Ici D.q1) σ D.n ω) (D.s ω)

/-- The ends of the good phases (`τ_0` is the start). -/
def tau : ℕ → Ω → ℝ≥0
  | 0 => fun ω => min (D.τ0 ω) (D.s ω)
  | k + 1 => D.tauOf (D.sigOf (tau k))

/-- The starts of the good phases. -/
def sig (k : ℕ) : Ω → ℝ≥0 := D.sigOf (D.tau k)

/-- The weighted `G^ε` at the end of the phases: the growth between the phases is divided out. -/
def V (ε : ℝ) : ℕ → Ω → ℝ≥0∞
  | 0 => fun ω => ENNReal.ofReal (D.g (D.tau 0 ω) ω ^ ε)
  | k + 1 => fun ω => V ε k ω / ENNReal.ofReal (D.g (D.sig k ω) ω ^ ε) *
      ENNReal.ofReal (D.g (D.tau (k + 1) ω) ω ^ ε)

/-- The weight at the start of a good phase. -/
def wt (ε : ℝ) (k : ℕ) (ω : Ω) : ℝ≥0∞ := D.V ε k ω / ENNReal.ofReal (D.g (D.sig k ω) ω ^ ε)

theorem s_le_n (ω : Ω) : D.s ω ≤ D.n := ssig_le_n ω

theorem tau_le_s (k : ℕ) (ω : Ω) : D.tau k ω ≤ D.s ω := by
  cases k with
  | zero => exact min_le_right _ _
  | succ k => exact min_le_right _ _

theorem sig_le_s (k : ℕ) (ω : Ω) : D.sig k ω ≤ D.s ω := min_le_right _ _

theorem le_sigOf {τ : Ω → ℝ≥0} {ω : Ω} (h : τ ω ≤ D.s ω) : τ ω ≤ D.sigOf τ ω :=
  le_min (le_hitAfter (h.trans (D.s_le_n ω))) h

theorem le_tauOf {σ : Ω → ℝ≥0} {ω : Ω} (h : σ ω ≤ D.s ω) : σ ω ≤ D.tauOf σ ω :=
  le_min (le_hitAfter (h.trans (D.s_le_n ω))) h

theorem tau_le_sig (k : ℕ) (ω : Ω) : D.tau k ω ≤ D.sig k ω := D.le_sigOf (D.tau_le_s k ω)

theorem sig_le_tau (k : ℕ) (ω : Ω) : D.sig k ω ≤ D.tau (k + 1) ω := D.le_tauOf (D.sig_le_s k ω)

theorem z_of_le {t : ℝ≥0} {ω : Ω} (h : t ≤ D.s ω) :
    D.z t ω = (D.S.Lam D.G (D.T D.n) t ω, D.S.Bg D.G t ω) := by
  simp only [z, min_eq_left h]

/-- The hypotheses under which the phases are studied. -/
structure Ok {mΩ : MeasurableSpace Ω} (P : Measure Ω) (𝓖 : Filtration ℝ≥0 mΩ) (m : ℝ) : Prop
    where
  hok : SOk D.A D.S.ρL D.S.ρR D.q1 m
  hq : 0 < D.S.q
  hG : ∀ ω ∈ D.G, D.S.Good D.T ω
  hGm : MeasurableSet[𝓖 0] D.G
  hW : InteractingSLE.AdaptedBefore 𝓖 D.S.ζ D.S.W
  hVL : ∀ j, InteractingSLE.AdaptedBefore 𝓖 D.S.ζ (D.S.VL j)
  hVR : ∀ i, InteractingSLE.AdaptedBefore 𝓖 D.S.ζ (D.S.VR i)
  hBm : ∀ t, Measurable[𝓖 t] (D.S.B t)
  hBg : InteractingSLE.IsFilteredBrownianReal 𝓖 (D.S.Bg D.G) P
  hT : ∀ m, IsStoppingTime 𝓖 fun ω => (D.T m ω : WithTop ℝ≥0)
  hX0 : D.S.z0 ∉ InteractingSLE.Zhan.exitSet (sRegion D.A) (sQ D.A) D.Lv D.n
  hAq : D.A.q = D.S.q
  hiP : ∀ i, i ≤ D.A.iP
  hi0 : ∀ i, D.A.i0 ≤ i
  hjM : ∀ j, D.A.jM ≤ j
  hτ0 : IsStoppingTime 𝓖 fun ω => (D.τ0 ω : WithTop ℝ≥0)
  hMW : ∀ ω t, sM D.A (D.z t ω) ≤ sW D.A (D.z t ω)
  hq01 : D.q0 ≤ D.q1
  hq0 : 0 ≤ D.q0
  hq1 : 0 < D.q1

namespace Ok

variable {D} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ} {m : ℝ}

theorem hΛm (h : D.Ok P 𝓖 m) : ∀ t, Measurable[𝓖 t] (D.S.Lam D.G (D.T D.n) t) :=
  Proc.measurable_Lam h.hW h.hVL h.hVR h.hBm h.hGm h.hG (h.hT D.n)

theorem isStoppingTime_s (h : D.Ok P 𝓖 m) : IsStoppingTime 𝓖 fun ω => (D.s ω : WithTop ℝ≥0) :=
  isStoppingTime_ssig h.hBg h.hG h.hGm h.hΛm (h.hT D.n)

theorem z_mem (h : D.Ok P 𝓖 m) (t : ℝ≥0) (ω : Ω) :
    D.z t ω ∈ InteractingSLE.Zhan.keepSet (sRegion D.A) (sQ D.A) D.Lv D.n :=
  mem_keepSet_of_le_ssig h.hq h.hG h.hX0 (min_le_right _ _)

theorem z_region (h : D.Ok P 𝓖 m) (t : ℝ≥0) (ω : Ω) : D.z t ω ∈ sRegion D.A :=
  InteractingSLE.Zhan.keepSet_subset (h.z_mem t ω)

theorem continuous_z (h : D.Ok P 𝓖 m) (ω : Ω) : Continuous (D.z · ω) :=
  ((Proc.continuous_Lam h.hG D.n ω).comp (continuous_id.min continuous_const)).prodMk
    ((Proc.continuous_Bg h.hG ω).comp (continuous_id.min continuous_const))

theorem adapted_z (h : D.Ok P 𝓖 m) (t : ℝ≥0) : Measurable[𝓖 t] (D.z t) := by
  have hK : ∀ s, Measurable[𝓖 s] fun ω =>
      ((D.S.Lam D.G (D.T D.n) s ω, D.S.Bg D.G s ω) : Co nL nR × ℝ) :=
    fun s => (h.hΛm s).prodMk (h.hBg.2.1 s)
  have hm := InteractingSLE.Ito.measurable_stopped_of_agree
    (X := fun s ω => ((D.S.Lam D.G (D.T D.n) s ω, D.S.Bg D.G s ω) : Co nL nR × ℝ))
    h.isStoppingTime_s hK MeasurableSet.univ 0 (fun _ _ _ _ => rfl)
    (fun ω _ => ((Proc.continuous_Lam h.hG D.n ω).prodMk
      (Proc.continuous_Bg h.hG ω)).continuousOn) t
  convert hm using 1
  funext ω
  simp only [mem_univ, ↓reduceIte, z]

theorem measurable_sQ (A : SData nL nR) : Measurable (sQ A) :=
  (contDiff_sD A (n := 0)).continuous.measurable.div (contDiff_sY A (n := 0)).continuous.measurable

theorem continuous_sG (A : SData nL nR) : Continuous (sG A) := by
  have h1 : Continuous fun z : Co nL nR × ℝ => z.1.2.2 A.iP :=
    (continuous_apply _).comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have h2 : Continuous fun z : Co nL nR × ℝ => z.1.2.1 A.jM :=
    (continuous_apply _).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  exact h1.sub h2

theorem measurable_sG (A : SData nL nR) : Measurable (sG A) := (continuous_sG A).measurable

theorem continuous_Q (h : D.Ok P 𝓖 m) (ω : Ω) : Continuous (D.Q · ω) :=
  (continuousOn_sQ D.A).comp_continuous (h.continuous_z ω) (fun t => h.z_region t ω)

theorem adapted_Q (h : D.Ok P 𝓖 m) : Adapted 𝓖 D.Q := fun t =>
  (measurable_sQ D.A).comp (h.adapted_z t)

theorem continuous_g (h : D.Ok P 𝓖 m) (ω : Ω) : Continuous (D.g · ω) :=
  (continuous_sG D.A).comp (h.continuous_z ω)

theorem adapted_g (h : D.Ok P 𝓖 m) : Adapted 𝓖 D.g := fun t =>
  (measurable_sG D.A).comp (h.adapted_z t)

theorem coe_min (a b : ℝ≥0) : ((min a b : ℝ≥0) : WithTop ℝ≥0) = min (a : WithTop ℝ≥0) b :=
  WithTop.coe_min a b

theorem isStoppingTime_sigOf (h : D.Ok P 𝓖 m) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓖 fun ω => (τ ω : WithTop ℝ≥0)) :
    IsStoppingTime 𝓖 fun ω => (D.sigOf τ ω : WithTop ℝ≥0) := by
  simp only [sigOf, coe_min]
  exact (isStoppingTime_hitAfter h.adapted_Q h.continuous_Q isClosed_Iic hτ D.n).min
    h.isStoppingTime_s

theorem isStoppingTime_tauOf (h : D.Ok P 𝓖 m) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓖 fun ω => (σ ω : WithTop ℝ≥0)) :
    IsStoppingTime 𝓖 fun ω => (D.tauOf σ ω : WithTop ℝ≥0) := by
  simp only [tauOf, coe_min]
  exact (isStoppingTime_hitAfter h.adapted_Q h.continuous_Q isClosed_Ici hσ D.n).min
    h.isStoppingTime_s

theorem isStoppingTime_tau (h : D.Ok P 𝓖 m) :
    ∀ k, IsStoppingTime 𝓖 fun ω => (D.tau k ω : WithTop ℝ≥0)
  | 0 => by
    simp only [tau, coe_min]
    exact h.hτ0.min h.isStoppingTime_s
  | k + 1 => h.isStoppingTime_tauOf (h.isStoppingTime_sigOf (h.isStoppingTime_tau k))

theorem isStoppingTime_sig (h : D.Ok P 𝓖 m) (k : ℕ) :
    IsStoppingTime 𝓖 fun ω => (D.sig k ω : WithTop ℝ≥0) :=
  h.isStoppingTime_sigOf (h.isStoppingTime_tau k)

/-- At the start of a good phase before the localizing time, `Q ≤ q₀`. -/
theorem Q_sig_le (h : D.Ok P 𝓖 m) {k : ℕ} {ω : Ω} (hs : D.sig k ω < D.s ω) :
    D.Q (D.sig k ω) ω ≤ D.q0 := by
  have hlt : hitAfter D.Q (Iic D.q0) (D.tau k) D.n ω < D.s ω := by
    by_contra hc
    push Not at hc
    exact absurd (min_eq_right hc) (ne_of_lt hs)
  have heq : D.sig k ω = hitAfter D.Q (Iic D.q0) (D.tau k) D.n ω := min_eq_left hlt.le
  rw [heq]
  exact mem_of_hitAfter_lt isClosed_Iic (h.continuous_Q ω) (hlt.trans_le (D.s_le_n ω))

/-- At the end of a good phase before the localizing time, `Q ≥ q₁`. -/
theorem le_Q_tau (h : D.Ok P 𝓖 m) {k : ℕ} {ω : Ω} (hs : D.tau (k + 1) ω < D.s ω) :
    D.q1 ≤ D.Q (D.tau (k + 1) ω) ω := by
  have hlt : hitAfter D.Q (Ici D.q1) (D.sig k) D.n ω < D.s ω := by
    by_contra hc
    push Not at hc
    exact absurd (min_eq_right hc) (ne_of_lt hs)
  have heq : D.tau (k + 1) ω = hitAfter D.Q (Ici D.q1) (D.sig k) D.n ω := min_eq_left hlt.le
  rw [heq]
  exact mem_of_hitAfter_lt isClosed_Ici (h.continuous_Q ω) (hlt.trans_le (D.s_le_n ω))

/-- During a good phase started before the localizing time, `Q ≤ q₁`. -/
theorem Q_le_of_mem (h : D.Ok P 𝓖 m) {k : ℕ} {ω : Ω} (hs : D.sig k ω < D.s ω) {t : ℝ≥0}
    (ht : t ∈ Icc (D.sig k ω) (D.tau (k + 1) ω)) : D.Q t ω ≤ D.q1 := by
  set h1 := hitAfter D.Q (Ici D.q1) (D.sig k) D.n ω with hh1
  have hth : t ≤ h1 := ht.2.trans (min_le_left _ _)
  have hbefore : ∀ u ∈ Ico (D.sig k ω) h1, D.Q u ω ≤ D.q1 := fun u hu => by
    have := notMem_of_lt_hitAfter (U := D.Q) (K := Ici D.q1) hu.1 hu.2
    simp only [mem_Ici, not_le] at this
    exact this.le
  rcases eq_or_lt_of_le ht.1 with he | hlt
  · rw [← he]
    exact (h.Q_sig_le hs).trans h.hq01
  · rcases eq_or_lt_of_le hth with he' | hlt'
    · have hne : D.sig k ω ≠ h1 := (hlt.trans_le hth).ne
      have hcl : IsClosed {u | D.Q u ω ≤ D.q1} := isClosed_le (h.continuous_Q ω) continuous_const
      have hsub : closure (Ico (D.sig k ω) h1) ⊆ {u | D.Q u ω ≤ D.q1} :=
        hcl.closure_subset_iff.2 hbefore
      rw [closure_Ico hne] at hsub
      exact hsub ⟨ht.1, hth⟩
    · exact hbefore t ⟨ht.1, hlt'⟩

/-- The value of a continuous adapted real process at a stopping time is measurable at it. -/
theorem measurable_at {u : ℝ≥0 → Ω → ℝ} (hu : Adapted 𝓖 u) (hc : ∀ ω, Continuous (u · ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓖 fun ω => (τ ω : WithTop ℝ≥0)) :
    Measurable[hτ.measurableSpace] fun ω => u (τ ω) ω := by
  have hp := hu.stronglyAdapted.isStronglyProgressive_of_continuous hc
  have := measurable_stoppedValue hp hτ
  convert this using 1
  funext ω
  simp only [stoppedValue, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

theorem measurable_g_at (h : D.Ok P 𝓖 m) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓖 fun ω => (τ ω : WithTop ℝ≥0)) (ε : ℝ) :
    Measurable[hτ.measurableSpace] fun ω => ENNReal.ofReal (D.g (τ ω) ω ^ ε) :=
  ENNReal.measurable_ofReal.comp ((measurable_at h.adapted_g h.continuous_g hτ).pow_const ε)

theorem measurable_V (h : D.Ok P 𝓖 m) (ε : ℝ) :
    ∀ k, Measurable[(h.isStoppingTime_tau k).measurableSpace] (D.V ε k)
  | 0 => h.measurable_g_at (h.isStoppingTime_tau 0) ε
  | k + 1 => by
    have h1 := (h.isStoppingTime_tau k).measurableSpace_mono (h.isStoppingTime_tau (k + 1))
      fun ω => WithTop.coe_le_coe.2 ((D.tau_le_sig k ω).trans (D.sig_le_tau k ω))
    have h2 := (h.isStoppingTime_sig k).measurableSpace_mono (h.isStoppingTime_tau (k + 1))
      fun ω => WithTop.coe_le_coe.2 (D.sig_le_tau k ω)
    exact (((h.measurable_V ε k).mono h1 le_rfl).div
      ((h.measurable_g_at (h.isStoppingTime_sig k) ε).mono h2 le_rfl)).mul
      (h.measurable_g_at (h.isStoppingTime_tau (k + 1)) ε)

theorem measurable_wt (h : D.Ok P 𝓖 m) (ε : ℝ) (k : ℕ) :
    Measurable[(h.isStoppingTime_sig k).measurableSpace] (D.wt ε k) := by
  have h1 := (h.isStoppingTime_tau k).measurableSpace_mono (h.isStoppingTime_sig k)
    fun ω => WithTop.coe_le_coe.2 (D.tau_le_sig k ω)
  exact ((h.measurable_V ε k).mono h1 le_rfl).div (h.measurable_g_at (h.isStoppingTime_sig k) ε)

/-- The event that a stopping time is before the localizing time is measurable at it. -/
theorem measurableSet_lt_s (h : D.Ok P 𝓖 m) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓖 fun ω => (τ ω : WithTop ℝ≥0)) :
    MeasurableSet[hτ.measurableSpace] {ω | τ ω < D.s ω} := by
  have := (IsStoppingTime.measurableSet_stopping_time_le h.isStoppingTime_s hτ).compl
  convert this using 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, WithTop.coe_le_coe, not_le]

theorem measurableSet_sig_lt (h : D.Ok P 𝓖 m) (k : ℕ) :
    MeasurableSet[(h.isStoppingTime_sig k).measurableSpace] {ω | D.sig k ω < D.s ω} :=
  h.measurableSet_lt_s (h.isStoppingTime_sig k)

/-- **One good phase halves the weighted mean**: the mean of `G^ε` at the end of the phases,
with the growth between phases divided out, decreases by the factor `q₁^{-p} c₀` per phase. -/
theorem lintegral_V_succ_le [IsProbabilityMeasure P] (h : D.Ok P 𝓖 m) (k : ℕ) :
    ∫⁻ ω in {ω | D.tau (k + 1) ω < D.s ω}, D.V D.A.ε (k + 1) ω ∂P ≤
      ENNReal.ofReal (D.q1 ^ (-D.A.p) * ((1 + D.A.x ^ (-D.A.a)) ^ (D.A.p / D.A.a) *
        D.q0 ^ D.A.p)) * ∫⁻ ω in {ω | D.tau k ω < D.s ω}, D.V D.A.ε k ω ∂P := by
  set ε := D.A.ε
  set p := D.A.p
  set c1 := D.q1 ^ (-p) with hc1
  set c0 := (1 + D.A.x ^ (-D.A.a)) ^ (p / D.A.a) * D.q0 ^ p with hc0
  have hp := h.hok.p_pos
  have ha := h.hok.a_pos
  have hx := h.hok.x_pos
  have hc1n : 0 ≤ c1 := Real.rpow_nonneg h.hq1.le _
  have hc0n : 0 ≤ c0 := mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one
    (Real.rpow_nonneg hx.le _)) _) (Real.rpow_nonneg h.hq0 _)
  set F : ℝ≥0 → Ω → ℝ := fun t ω => sobs D.A (D.z t ω) with hF
  -- at the end of the phase
  have hA : ∀ ω ∈ {ω | D.tau (k + 1) ω < D.s ω}, D.V ε (k + 1) ω ≤
      ENNReal.ofReal c1 * (D.wt ε k ω * ENNReal.ofReal (F (D.tau (k + 1) ω) ω)) := by
    intro ω hω
    have hz := h.z_region (D.tau (k + 1) ω) ω
    have hQ := h.le_Q_tau hω
    have hge := sobs_ge D.A hp.le ha hx hz
    have hgn : 0 ≤ sG D.A (D.z (D.tau (k + 1) ω) ω) ^ ε := Real.rpow_nonneg hz.2.2.le _
    have hle : sG D.A (D.z (D.tau (k + 1) ω) ω) ^ ε ≤ c1 * F (D.tau (k + 1) ω) ω := by
      have h1 : D.q1 ^ p ≤ sQ D.A (D.z (D.tau (k + 1) ω) ω) ^ p :=
        Real.rpow_le_rpow h.hq1.le hQ hp.le
      have h2 : D.q1 ^ p * sG D.A (D.z (D.tau (k + 1) ω) ω) ^ ε ≤ F (D.tau (k + 1) ω) ω :=
        (mul_le_mul_of_nonneg_right h1 hgn).trans hge
      have h3 : c1 * D.q1 ^ p = 1 := by
        rw [hc1, ← Real.rpow_add h.hq1, neg_add_cancel, Real.rpow_zero]
      calc sG D.A (D.z (D.tau (k + 1) ω) ω) ^ ε
          = c1 * (D.q1 ^ p * sG D.A (D.z (D.tau (k + 1) ω) ω) ^ ε) := by
            rw [← mul_assoc, h3, one_mul]
        _ ≤ c1 * F (D.tau (k + 1) ω) ω := mul_le_mul_of_nonneg_left h2 hc1n
    show D.wt ε k ω * ENNReal.ofReal (D.g (D.tau (k + 1) ω) ω ^ ε) ≤ _
    rw [mul_left_comm, ← ENNReal.ofReal_mul hc1n]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hle)
  -- at the start of the phase
  have hD : ∀ ω ∈ {ω | D.sig k ω < D.s ω},
      D.wt ε k ω * ENNReal.ofReal (F (D.sig k ω) ω) ≤ ENNReal.ofReal c0 * D.V ε k ω := by
    intro ω hω
    have hz := h.z_region (D.sig k ω) ω
    have hQ := h.Q_sig_le hω
    have hYG : sY D.A (D.z (D.sig k ω) ω) ≤ sG D.A (D.z (D.sig k ω) ω) := by
      have := h.hMW ω (D.sig k ω)
      simp only [sY, sG]
      linarith
    have hle := sobs_le D.A hp.le ha hx hz hYG
    have hQ0 : 0 ≤ sQ D.A (D.z (D.sig k ω) ω) := (div_pos hz.1 hz.2.1).le
    have hgp : 0 < sG D.A (D.z (D.sig k ω) ω) ^ ε := Real.rpow_pos_of_pos hz.2.2 _
    have hle' : F (D.sig k ω) ω ≤ c0 * sG D.A (D.z (D.sig k ω) ω) ^ ε := by
      refine hle.trans ?_
      rw [hc0, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hQ0 hQ hp.le) hgp.le)
        (Real.rpow_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg hx.le _)) _)
    have hne : ENNReal.ofReal (D.g (D.sig k ω) ω ^ ε) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact hgp
    calc D.wt ε k ω * ENNReal.ofReal (F (D.sig k ω) ω)
        ≤ D.wt ε k ω * ENNReal.ofReal (c0 * D.g (D.sig k ω) ω ^ ε) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hle')
      _ = ENNReal.ofReal c0 * (D.wt ε k ω * ENNReal.ofReal (D.g (D.sig k ω) ω ^ ε)) := by
          rw [ENNReal.ofReal_mul hc0n]
          ring
      _ = ENNReal.ofReal c0 * D.V ε k ω := by
          rw [wt, ENNReal.div_mul_cancel hne ENNReal.ofReal_ne_top]
  have hmS : MeasurableSet {ω | D.sig k ω < D.s ω} :=
    (h.isStoppingTime_sig k).measurableSpace_le _ (h.measurableSet_sig_lt k)
  -- the supermartingale step
  have hC := phase_step (P := P) h.hok h.hq h.hG h.hGm h.hW h.hVL h.hVR h.hBm h.hBg h.hT h.hX0
    h.hAq h.hiP h.hi0 h.hjM (h.isStoppingTime_sig k) (h.isStoppingTime_tau (k + 1))
    (D.sig_le_tau k) (D.tau_le_s (k + 1)) (h.measurableSet_sig_lt k)
    (fun ω hω t ht => by
      have := h.Q_le_of_mem hω ht
      rwa [Q, D.z_of_le (ht.2.trans (D.tau_le_s (k + 1) ω))] at this)
    (h.measurable_wt ε k)
  have eτ : ∀ ω, sobs D.A (D.S.Lam D.G (D.T D.n) (D.tau (k + 1) ω) ω,
      D.S.Bg D.G (D.tau (k + 1) ω) ω) = F (D.tau (k + 1) ω) ω := fun ω => by
    show _ = sobs D.A (D.z _ ω)
    rw [D.z_of_le (D.tau_le_s (k + 1) ω)]
  have eσ : ∀ ω, sobs D.A (D.S.Lam D.G (D.T D.n) (D.sig k ω) ω, D.S.Bg D.G (D.sig k ω) ω) =
      F (D.sig k ω) ω := fun ω => by
    show _ = sobs D.A (D.z _ ω)
    rw [D.z_of_le (D.sig_le_s k ω)]
  simp only [eτ, eσ] at hC
  calc ∫⁻ ω in {ω | D.tau (k + 1) ω < D.s ω}, D.V ε (k + 1) ω ∂P
      ≤ ∫⁻ ω in {ω | D.tau (k + 1) ω < D.s ω},
          ENNReal.ofReal c1 * (D.wt ε k ω * ENNReal.ofReal (F (D.tau (k + 1) ω) ω)) ∂P :=
        setLIntegral_mono_ae' ((h.isStoppingTime_tau (k + 1)).measurableSpace_le _
          (h.measurableSet_lt_s (h.isStoppingTime_tau (k + 1)))) (ae_of_all _ hA)
    _ ≤ ∫⁻ ω in {ω | D.sig k ω < D.s ω},
          ENNReal.ofReal c1 * (D.wt ε k ω * ENNReal.ofReal (F (D.tau (k + 1) ω) ω)) ∂P :=
        lintegral_mono_set fun ω hω => lt_of_le_of_lt (D.sig_le_tau k ω) hω
    _ = ENNReal.ofReal c1 * ∫⁻ ω in {ω | D.sig k ω < D.s ω},
          D.wt ε k ω * ENNReal.ofReal (F (D.tau (k + 1) ω) ω) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c1 * ∫⁻ ω in {ω | D.sig k ω < D.s ω},
          D.wt ε k ω * ENNReal.ofReal (F (D.sig k ω) ω) ∂P := mul_le_mul' le_rfl hC
    _ ≤ ENNReal.ofReal c1 * ∫⁻ ω in {ω | D.sig k ω < D.s ω},
          ENNReal.ofReal c0 * D.V ε k ω ∂P :=
        mul_le_mul' le_rfl (setLIntegral_mono_ae' hmS (ae_of_all _ hD))
    _ = ENNReal.ofReal c1 * (ENNReal.ofReal c0 * ∫⁻ ω in {ω | D.sig k ω < D.s ω},
          D.V ε k ω ∂P) := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal c1 * (ENNReal.ofReal c0 * ∫⁻ ω in {ω | D.tau k ω < D.s ω},
          D.V ε k ω ∂P) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (lintegral_mono_set fun ω hω => lt_of_le_of_lt (D.tau_le_sig k ω) hω))
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hc1n]

/-- **The phases decay geometrically.** -/
theorem lintegral_V_le [IsProbabilityMeasure P] (h : D.Ok P 𝓖 m)
    (hc : ENNReal.ofReal (D.q1 ^ (-D.A.p) * ((1 + D.A.x ^ (-D.A.a)) ^ (D.A.p / D.A.a) *
        D.q0 ^ D.A.p)) ≤ 2⁻¹) :
    ∀ k, ∫⁻ ω in {ω | D.tau k ω < D.s ω}, D.V D.A.ε k ω ∂P ≤
      2⁻¹ ^ k * ∫⁻ ω, D.V D.A.ε 0 ω ∂P
  | 0 => by
    rw [pow_zero, one_mul]
    exact setLIntegral_le_lintegral _ _
  | k + 1 => by
    refine (h.lintegral_V_succ_le k).trans ?_
    rw [pow_succ, mul_comm (2⁻¹ ^ k) 2⁻¹, mul_assoc]
    exact mul_le_mul' hc (h.lintegral_V_le hc k)

/-- **The sum over the phases** is at most twice the start. -/
theorem tsum_lintegral_V_le [IsProbabilityMeasure P] (h : D.Ok P 𝓖 m)
    (hc : ENNReal.ofReal (D.q1 ^ (-D.A.p) * ((1 + D.A.x ^ (-D.A.a)) ^ (D.A.p / D.A.a) *
        D.q0 ^ D.A.p)) ≤ 2⁻¹) :
    ∑' k, ∫⁻ ω in {ω | D.tau k ω < D.s ω}, D.V D.A.ε k ω ∂P ≤
      2 * ∫⁻ ω, D.V D.A.ε 0 ω ∂P := by
  calc ∑' k, ∫⁻ ω in {ω | D.tau k ω < D.s ω}, D.V D.A.ε k ω ∂P
      ≤ ∑' k, 2⁻¹ ^ k * ∫⁻ ω, D.V D.A.ε 0 ω ∂P := ENNReal.tsum_le_tsum (h.lintegral_V_le hc)
    _ = 2 * ∫⁻ ω, D.V D.A.ε 0 ω ∂P := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-- **The tail at the end of the phases**, at the localization level. -/
theorem measure_V_le [IsProbabilityMeasure P] (h : D.Ok P 𝓖 m)
    (hc : ENNReal.ofReal (D.q1 ^ (-D.A.p) * ((1 + D.A.x ^ (-D.A.a)) ^ (D.A.p / D.A.a) *
        D.q0 ^ D.A.p)) ≤ 2⁻¹) {L : ℝ≥0∞} (hL : L ≠ 0) (hL' : L ≠ ⊤) :
    P {ω | ∃ k, D.tau k ω < D.s ω ∧ L ≤ D.V D.A.ε k ω} ≤
      2 * (∫⁻ ω, D.V D.A.ε 0 ω ∂P) / L := by
  have hset : {ω | ∃ k, D.tau k ω < D.s ω ∧ L ≤ D.V D.A.ε k ω} =
      ⋃ k, {ω | L ≤ D.V D.A.ε k ω} ∩ {ω | D.tau k ω < D.s ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact exists_congr fun k => and_comm
  rw [hset]
  refine (measure_iUnion_le _).trans ?_
  have hk : ∀ k, P ({ω | L ≤ D.V D.A.ε k ω} ∩ {ω | D.tau k ω < D.s ω}) ≤
      (∫⁻ ω in {ω | D.tau k ω < D.s ω}, D.V D.A.ε k ω ∂P) * L⁻¹ := by
    intro k
    have hms := (h.isStoppingTime_tau k).measurableSpace_le _
      (h.measurableSet_lt_s (h.isStoppingTime_tau k))
    have hV : Measurable (D.V D.A.ε k) :=
      (h.measurable_V D.A.ε k).mono (h.isStoppingTime_tau k).measurableSpace_le le_rfl
    rw [← Measure.restrict_apply' hms, ← div_eq_mul_inv]
    exact meas_ge_le_lintegral_div hV.aemeasurable hL hL'
  refine (ENNReal.tsum_le_tsum hk).trans ?_
  rw [ENNReal.tsum_mul_right, div_eq_mul_inv]
  exact mul_le_mul' (h.tsum_lintegral_V_le hc) le_rfl

/-- **The last phase before a time after which the gauge stays above `q₁`**: the time lies in
the stretch between the end of a good phase and the start of the next one. -/
theorem exists_last (h : D.Ok P 𝓖 m) (hlt01 : D.q0 < D.q1) {ω : Ω} {t : ℝ≥0}
    (ht : t < D.s ω) (h0 : D.τ0 ω ≤ t) (hQ : ∀ u, t ≤ u → u ≤ D.s ω → D.q1 < D.Q u ω) :
    ∃ K, D.tau K ω ≤ t ∧ t < D.sig K ω := by
  classical
  have hex : ∃ k, t < D.tau k ω := by
    by_contra hc
    push Not at hc
    have hσs : ∀ k, D.sig k ω < D.s ω := fun k =>
      lt_of_le_of_lt ((D.sig_le_tau k ω).trans (hc (k + 1))) ht
    have hτs : ∀ k, D.tau (k + 1) ω < D.s ω := fun k => lt_of_le_of_lt (hc (k + 1)) ht
    have hmono : Monotone fun k => D.tau k ω :=
      monotone_nat_of_le_succ fun k => (D.tau_le_sig k ω).trans (D.sig_le_tau k ω)
    have hlim := tendsto_atTop_ciSup hmono ⟨t, by
      rintro _ ⟨k, rfl⟩
      exact hc k⟩
    have hlim1 := hlim.comp (tendsto_add_atTop_nat 1)
    have hσlim : Tendsto (fun k => D.sig k ω) atTop (𝓝 (⨆ k, D.tau k ω)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlim hlim1 (fun k => D.tau_le_sig k ω)
        (fun k => D.sig_le_tau k ω)
    have hQc := h.continuous_Q ω
    have h1 : D.Q (⨆ k, D.tau k ω) ω ≤ D.q0 :=
      le_of_tendsto' ((hQc.tendsto _).comp hσlim) fun k => h.Q_sig_le (hσs k)
    have h2 : D.q1 ≤ D.Q (⨆ k, D.tau k ω) ω :=
      ge_of_tendsto' ((hQc.tendsto _).comp hlim1) fun k => h.le_Q_tau (hτs k)
    linarith
  set k := Nat.find hex with hkdef
  have hk : t < D.tau k ω := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0'
    rw [h0'] at hk
    exact absurd ((min_le_left _ _).trans h0) (not_le.2 hk)
  obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hKle : D.tau K ω ≤ t := by
    have := Nat.find_min hex (show K < k by omega)
    exact not_lt.1 this
  refine ⟨K, hKle, ?_⟩
  by_contra hσ
  push Not at hσ
  have hσs : D.sig K ω < D.s ω := lt_of_le_of_lt hσ ht
  have hmem : t ∈ Icc (D.sig K ω) (D.tau (K + 1) ω) := ⟨hσ, by
    have e : K + 1 = k := hK.symm
    rw [e]
    exact hk.le⟩
  have := h.Q_le_of_mem hσs hmem
  linarith [hQ t le_rfl ht.le]

/-- **The weights in closed form**: `V_k = (G(τ_k)/B_k)^ε` with `B_k` the product of the growth
factors `G(σ_j)/G(τ_j)` between the phases `j < k`. -/
theorem V_eq (h : D.Ok P 𝓖 m) (ω : Ω) :
    ∀ k, D.V D.A.ε k ω = ENNReal.ofReal ((D.g (D.tau k ω) ω /
      ∏ j ∈ Finset.range k, (D.g (D.sig j ω) ω / D.g (D.tau j ω) ω)) ^ D.A.ε)
  | 0 => by simp [V]
  | k + 1 => by
    have hε := h.hok.ε_nn
    have hpos : ∀ t, 0 < D.g t ω := fun t => (h.z_region t ω).2.2
    set B := ∏ j ∈ Finset.range k, (D.g (D.sig j ω) ω / D.g (D.tau j ω) ω) with hB
    have hBp : 0 < B := Finset.prod_pos fun j _ => div_pos (hpos _) (hpos _)
    have a := hpos (D.tau k ω)
    have b := hpos (D.sig k ω)
    have c := hpos (D.tau (k + 1) ω)
    show D.V D.A.ε k ω / _ * _ = _
    rw [h.V_eq ω k, Finset.prod_range_succ, ← hB,
      ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos b _), ← ENNReal.ofReal_mul
        (div_nonneg (Real.rpow_nonneg (div_pos a hBp).le _) (Real.rpow_pos_of_pos b _).le)]
    congr 1
    rw [Real.div_rpow a.le hBp.le, Real.div_rpow c.le (mul_pos hBp (div_pos b a)).le,
      Real.mul_rpow hBp.le (div_pos b a).le, Real.div_rpow b.le a.le]
    have e1 := Real.rpow_pos_of_pos a D.A.ε
    have e2 := Real.rpow_pos_of_pos b D.A.ε
    have e3 := Real.rpow_pos_of_pos hBp D.A.ε
    field_simp

end Ok

end PhD

end IGBlueprint.Lib.N10_5
