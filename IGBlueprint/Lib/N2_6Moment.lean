import IGBlueprint.Lib.N2_6Step
import IGBlueprint.Lib.N2_6Eq
import IGBlueprint.Lib.OnGood
import InteractingSLE.Spec.Coupling.MartMeans2Announce
import InteractingSLE.Spec.Coupling.Assembly11
import InteractingSLE.Spec.Ito.FiltrationBasic

/-!
# Node 2.6: the clock moment at the localizing times (L5)

* `VR_mono`, `VL_anti`: before the lifetime the right force processes are nondecreasing and the
  left ones nonincreasing.
* `clock_bound_pt`: at the localizing time the clock `log G_σ - log G_0` is nonnegative and
  `k · clock ≤ obs(σ) - obs(0) + C₀`.
* `lintegral_clock_le`: optional stopping (`integral_stopped_le_of_drift`) then gives the first
  moment bound `C₀/k`, uniform in `ε` and in the level.
* `exit_moment_seq`: the sequence of clocks at the localizing times, with the domination of the
  clock event (`eventually_exitTime_le_sig`, `clock_le_exit`, `clock_mono`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_6

open IGBlueprint

variable {nL nR : ℕ}

/-- Away from an exit set for all large levels. -/
theorem eventually_notMem_exitSet {E : Type*} [NormedAddCommGroup E] {U : Set (E × ℝ)}
    (hU : IsOpen U) (hUc : Uᶜ.Nonempty) {Φ : E × ℝ → ℝ} {L : ℝ} {z : E × ℝ} (hz : z ∈ U)
    (hΦ : Φ z < L) : ∀ᶠ n in atTop, z ∉ InteractingSLE.Zhan.exitSet U Φ L n := by
  have hpos : 0 < infDist z Uᶜ :=
    (hU.isClosed_compl.notMem_iff_infDist_pos hUc).1 (fun h => h hz)
  obtain ⟨N1, hN1⟩ := exists_nat_one_div_lt hpos
  obtain ⟨N2, hN2⟩ := exists_nat_gt ‖z‖
  filter_upwards [eventually_ge_atTop N1, eventually_ge_atTop N2] with n h1 h2
  rintro (h | h | ⟨-, h⟩)
  · have h6 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N1 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by
        have : (N1 : ℝ) ≤ n := by exact_mod_cast h1
        linarith)
    linarith
  · have : (N2 : ℝ) ≤ n := by exact_mod_cast h2
    linarith
  · linarith

theorem compl_obsRegion_nonempty (D : ObsData nL nR) : (obsRegion D)ᶜ.Nonempty :=
  ⟨0, fun h => by
    have h1 := h.1
    simp [oG, oP, oM] at h1⟩

namespace Proc

variable {Ω : Type*} {S : Proc Ω nL nR} {G : Set Ω} {T : ℕ → Ω → ℝ≥0} {D : ObsData nL nR}
  {ε : ℝ} {n : ℕ}

/-- The start of the coordinates. -/
def z0 (S : Proc Ω nL nR) : Co nL nR × ℝ := (((0 : ℝ), S.xL, S.xR), 0)

/-- The coordinates at the localizing time of level `n`. -/
def Zs (S : Proc Ω nL nR) (D : ObsData nL nR) (G : Set Ω) (T : ℕ → Ω → ℝ≥0) (ε : ℝ) (n : ℕ)
    (ω : Ω) : Co nL nR × ℝ :=
  (S.Lam G (T n) (S.sig D G T ε n n ω) ω, S.Bg G (S.sig D G T ε n n ω) ω)

/-- The levels at which the start is kept. -/
def lev (S : Proc Ω nL nR) (D : ObsData nL nR) (ε : ℝ) (n : ℕ) : Prop :=
  ε ≤ 1 ∧ S.z0 ∉ InteractingSLE.Zhan.exitSet (obsRegion D) (gauge D) (-ε) n

/-- The clock at the localizing time (`0` at the other levels). -/
def fS (S : Proc Ω nL nR) (D : ObsData nL nR) (G : Set Ω) (T : ℕ → Ω → ℝ≥0) (ε : ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  if S.lev D ε n then Real.log (oG D (S.Zs D G T ε n ω)) - Real.log (oG D S.z0) else 0

theorem fS_pos (h : S.lev D ε n) :
    S.fS D G T ε n = fun ω => Real.log (oG D (S.Zs D G T ε n ω)) - Real.log (oG D S.z0) :=
  funext fun _ => if_pos h

theorem fS_neg (h : ¬ S.lev D ε n) : S.fS D G T ε n = fun _ => 0 :=
  funext fun _ => if_neg h

/-- **Right force processes are nondecreasing before the lifetime.** -/
theorem VR_mono {ω : Ω} (h : S.Path ω) (i : Fin nR) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < S.ζ ω) : S.VR i s ω ≤ S.VR i t ω := by
  obtain ⟨-, -, -, -, -, -, -, -, hwR, -, -, hintR, -, -, hvReq, -⟩ := h
  have hs : (s : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hst) ht
  have iR : ∀ u : ℝ≥0, (u : ℝ≥0∞) < S.ζ ω → IntervalIntegrable
      (fun r : ℝ => 2 / (S.VR i r.toNNReal ω - S.W r.toNNReal ω)) volume 0 u := fun u hu => by
    simpa only [two_div_eq] using (hintR u hu i).const_mul (-2)
  have hsub := intervalIntegral.integral_interval_sub_left (iR t ht) (iR s hs)
  have hpos : 0 ≤ ∫ r in (s : ℝ)..t, 2 / (S.VR i r.toNNReal ω - S.W r.toNNReal ω) :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hst) fun r hr => by
      have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
      have hrζ : (r.toNNReal : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hrt) ht
      exact div_nonneg zero_le_two (sub_nonneg.2 (hwR _ hrζ i))
  have e1 : S.VR i s ω = S.xR i +
      ∫ r in (0 : ℝ)..s, 2 / (S.VR i r.toNNReal ω - S.W r.toNNReal ω) := hvReq s hs i
  have e2 : S.VR i t ω = S.xR i +
      ∫ r in (0 : ℝ)..t, 2 / (S.VR i r.toNNReal ω - S.W r.toNNReal ω) := hvReq t ht i
  linarith

/-- **Left force processes are nonincreasing before the lifetime.** -/
theorem VL_anti {ω : Ω} (h : S.Path ω) (j : Fin nL) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < S.ζ ω) : S.VL j t ω ≤ S.VL j s ω := by
  obtain ⟨-, -, -, -, -, -, -, hLw, -, -, hintL, -, -, hvLeq, -⟩ := h
  have hs : (s : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hst) ht
  have iL : ∀ u : ℝ≥0, (u : ℝ≥0∞) < S.ζ ω → IntervalIntegrable
      (fun r : ℝ => 2 / (S.VL j r.toNNReal ω - S.W r.toNNReal ω)) volume 0 u := fun u hu => by
    simpa only [two_div_eq] using (hintL u hu j).const_mul (-2)
  have hsub := intervalIntegral.integral_interval_sub_left (iL t ht) (iL s hs)
  have hpos : 0 ≤ ∫ r in (s : ℝ)..t, -(2 / (S.VL j r.toNNReal ω - S.W r.toNNReal ω)) :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hst) fun r hr => by
      have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
      have hrζ : (r.toNNReal : ℝ≥0∞) < S.ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hrt) ht
      have h1 : S.VL j r.toNNReal ω ≤ S.W r.toNNReal ω := hLw _ hrζ j
      have h2 : 2 / (S.VL j r.toNNReal ω - S.W r.toNNReal ω) ≤ 0 := by
        rw [← neg_sub, div_neg]
        exact neg_nonpos.2 (div_nonneg zero_le_two (sub_nonneg.2 h1))
      linarith
  rw [intervalIntegral.integral_neg] at hpos
  have e1 : S.VL j s ω = S.xL j +
      ∫ r in (0 : ℝ)..s, 2 / (S.VL j r.toNNReal ω - S.W r.toNNReal ω) := hvLeq s hs j
  have e2 : S.VL j t ω = S.xL j +
      ∫ r in (0 : ℝ)..t, 2 / (S.VL j r.toNNReal ω - S.W r.toNNReal ω) := hvLeq t ht j
  linarith

/-- The frozen coordinates stopped at a stopping time are adapted. -/
theorem measurable_Lam_stopped (hG : ∀ ω ∈ G, S.Good T ω) {mΩ : MeasurableSpace Ω}
    {𝓖 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓖 fun ω => (σ ω : WithTop ℝ≥0))
    (m : ℕ) (hΛm : ∀ t, Measurable[𝓖 t] (S.Lam G (T m) t)) (t : ℝ≥0) :
    Measurable[𝓖 t] fun ω => S.Lam G (T m) (min t (σ ω)) ω := by
  have h := InteractingSLE.Ito.measurable_stopped_of_agree
    (X := S.Lam G (T m)) hσ hΛm MeasurableSet.univ (0 : Co nL nR) (fun _ _ _ _ => rfl)
    (fun ω _ => (continuous_Lam hG m ω).continuousOn) t
  simpa only [mem_univ, ↓reduceIte] using h

/-- The coordinates at the localizing time are measurable. -/
theorem measurable_Zs (hG : ∀ ω ∈ G, S.Good T ω) {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓖 : Filtration ℝ≥0 mΩ} (hGm : MeasurableSet[𝓖 0] G)
    (hW : InteractingSLE.AdaptedBefore 𝓖 S.ζ S.W)
    (hVL : ∀ j, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VL j))
    (hVR : ∀ i, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VR i))
    (hBm : ∀ t, Measurable[𝓖 t] (S.B t))
    (hBg : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hT : ∀ m, IsStoppingTime 𝓖 fun ω => (T m ω : WithTop ℝ≥0)) :
    Measurable (S.Zs D G T ε n) := by
  have hΛm : ∀ t, Measurable[𝓖 t] (S.Lam G (T n) t) :=
    measurable_Lam hW hVL hVR hBm hGm hG (hT n)
  have hBgm : ∀ t, Measurable[𝓖 t] (S.Bg G t) := fun t => hBg.2.1 t
  have hσ : IsStoppingTime 𝓖 fun ω => (S.sig D G T ε n n ω : WithTop ℝ≥0) :=
    isStoppingTime_sig D ε n n hBg hG hGm hΛm (hT n)
  have hK : ∀ s, Measurable[𝓖 s] fun ω => ((S.Lam G (T n) s ω, S.Bg G s ω) : Co nL nR × ℝ) :=
    fun s => (hΛm s).prodMk (hBgm s)
  have h := InteractingSLE.Ito.measurable_stopped_of_agree
    (X := fun s ω => ((S.Lam G (T n) s ω, S.Bg G s ω) : Co nL nR × ℝ)) hσ hK MeasurableSet.univ 0
    (fun _ _ _ _ => rfl)
    (fun ω _ => ((continuous_Lam hG n ω).prodMk (continuous_Bg hG ω)).continuousOn) n
  convert h.mono (𝓖.le n) le_rfl using 1
  funext ω
  simp only [Zs, mem_univ, ↓reduceIte, min_eq_right (sig_le_n D ε n n ω)]

/-- **The clock at the localizing time**: nonnegative, and dominated by the increment of the
observable. -/
theorem clock_bound_pt (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω)
    (hX0 : S.z0 ∉ InteractingSLE.Zhan.exitSet (obsRegion D) (gauge D) (-ε) n)
    (hxR : ∀ i, 0 ≤ S.xR i ∧ S.xR i ≤ S.xR D.iP) (hxL : ∀ j, S.xL D.jM ≤ S.xL j ∧ S.xL j ≤ 0)
    (hjM : ∀ j, j ≤ D.jM) (hp : 0 < D.p) (hη0 : 0 ≤ D.η) (hη1 : D.η ≤ 1) (hθ : 0 < D.θ)
    (ω : Ω) :
    0 ≤ Real.log (oG D (S.Zs D G T ε n ω)) - Real.log (oG D S.z0) ∧
    D.k * (Real.log (oG D (S.Zs D G T ε n ω)) - Real.log (oG D S.z0)) ≤
      obs D (S.Zs D G T ε n ω) - obs D S.z0 +
        (1 + ∑ i, |D.ρ i| + ∑ j, |D.l j| / 2 * (1 + D.θ)) := by
  have hz0U : S.z0 ∈ obsRegion D := by
    by_contra h
    have h0 : infDist S.z0 (obsRegion D)ᶜ = 0 := infDist_zero_of_mem h
    have h1 : infDist S.z0 (obsRegion D)ᶜ ≤ 1 / ((n : ℝ) + 1) := by rw [h0]; positivity
    exact hX0 (Or.inl h1)
  have eP : oP D S.z0 = S.xR D.iP := rfl
  have eW : oW D S.z0 = 0 := by simp only [oW, z0, mul_zero, add_zero]
  have eG : oG D S.z0 = S.xR D.iP - S.xL D.jM := rfl
  have eN : oN D S.z0 = S.xR D.iP := by simp only [oN, eP, eW, sub_zero]
  have hG0 : 0 < oG D S.z0 := hz0U.1
  have hP0 := (hxR D.iP).1
  have hM0 := (hxL D.jM).2
  have hN0 : 0 ≤ oN D S.z0 := by rw [eN]; exact hP0
  have hN1 : oN D S.z0 ≤ oG D S.z0 := by rw [eN, eG]; linarith
  have hR0 : ∀ i, 0 ≤ oP D S.z0 - S.z0.1.2.2 i ∧ oP D S.z0 - S.z0.1.2.2 i ≤ oG D S.z0 := by
    intro i
    have e : S.z0.1.2.2 i = S.xR i := rfl
    rw [eP, eG, e]
    constructor <;> linarith [(hxR i).1, (hxR i).2]
  have hL0 : ∀ j, S.z0.1.2.1 j ≤ oP D S.z0 := by
    intro j
    have e : S.z0.1.2.1 j = S.xL j := rfl
    rw [eP, e]
    linarith [(hxL j).2]
  have hkeep := mem_keepSet_of_le_sig D ε n n hq hG hX0 (ω := ω) le_rfl
  have hZU : S.Zs D G T ε n ω ∈ obsRegion D := InteractingSLE.Zhan.keepSet_subset hkeep
  have hσT : S.sig D G T ε n n ω ≤ T n ω := sig_le_T D ε n n ω
  have hout : ω ∉ G → S.Zs D G T ε n ω = S.z0 := fun hω => by
    simp only [Zs, z0, Lam, Bg, hω, ↓reduceIte]
  have hL : ∀ j, oM D (S.Zs D G T ε n ω) ≤ (S.Zs D G T ε n ω).1.2.1 j := by
    intro j
    by_cases hω : ω ∈ G
    · obtain ⟨hpath, -, hTm⟩ := hG ω hω
      have hσζ : ((S.sig D G T ε n n ω : ℝ≥0) : ℝ≥0∞) < S.ζ ω :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 hσT) (hTm n)
      have e : S.Zs D G T ε n ω =
          (S.cof (S.sig D G T ε n n ω) ω, S.B (S.sig D G T ε n n ω) ω) := by
        simp only [Zs, Lam_of_le hω hσT, Bg, hω, ↓reduceIte]
      rw [e]
      obtain ⟨-, -, -, -, -, -, hanti, -⟩ := hpath
      exact hanti _ hσζ (hjM j)
    · rw [hout hω]
      exact (hxL j).1
  have hmono : oG D S.z0 ≤ oG D (S.Zs D G T ε n ω) := by
    by_cases hω : ω ∈ G
    · obtain ⟨hpath, -, hTm⟩ := hG ω hω
      have hσζ : ((S.sig D G T ε n n ω : ℝ≥0) : ℝ≥0∞) < S.ζ ω :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 hσT) (hTm n)
      have e : S.Zs D G T ε n ω =
          (S.cof (S.sig D G T ε n n ω) ω, S.B (S.sig D G T ε n n ω) ω) := by
        simp only [Zs, Lam_of_le hω hσT, Bg, hω, ↓reduceIte]
      rw [e, eG]
      have h1 := VR_mono hpath D.iP (zero_le : (0 : ℝ≥0) ≤ S.sig D G T ε n n ω) hσζ
      have h2 := VL_anti hpath D.jM (zero_le : (0 : ℝ≥0) ≤ S.sig D G T ε n n ω) hσζ
      obtain ⟨-, hvL0, hvR0, -⟩ := hpath
      have e1 : S.VR D.iP 0 ω = S.xR D.iP := hvR0 D.iP
      have e2 : S.VL D.jM 0 ω = S.xL D.jM := hvL0 D.jM
      show S.xR D.iP - S.xL D.jM ≤
        S.VR D.iP (S.sig D G T ε n n ω) ω - S.VL D.jM (S.sig D G T ε n n ω) ω
      linarith
    · rw [hout hω]
  exact ⟨sub_nonneg.2 (Real.log_le_log hG0 hmono),
    clock_le_obs D hp hη0 hη1 hθ hG0 hN0 hN1 hR0 hL0 hZU hL⟩

/-- **(L5, moment) The first moment of the clock at the localizing time.** -/
theorem lintegral_clock_le {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓖 : Filtration ℝ≥0 mΩ}
    (hq : 0 < S.q) (hG : ∀ ω ∈ G, S.Good T ω) (hGm : MeasurableSet[𝓖 0] G)
    (hW : InteractingSLE.AdaptedBefore 𝓖 S.ζ S.W)
    (hVL : ∀ j, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VL j))
    (hVR : ∀ i, InteractingSLE.AdaptedBefore 𝓖 S.ζ (S.VR i))
    (hBm : ∀ t, Measurable[𝓖 t] (S.B t))
    (hBg : InteractingSLE.IsFilteredBrownianReal 𝓖 (S.Bg G) P)
    (hT : ∀ m, IsStoppingTime 𝓖 fun ω => (T m ω : WithTop ℝ≥0))
    (hX0 : S.z0 ∉ InteractingSLE.Zhan.exitSet (obsRegion D) (gauge D) (-ε) n)
    (hxR : ∀ i, 0 ≤ S.xR i ∧ S.xR i ≤ S.xR D.iP) (hxL : ∀ j, S.xL D.jM ≤ S.xL j ∧ S.xL j ≤ 0)
    (hDq : D.q = S.q) (hDl : D.l = S.ρL) (hDρ : D.ρ = S.ρR) (hDη : D.η = ε)
    (hiP : ∀ i, i ≤ D.iP) (hjM : ∀ j, j ≤ D.jM)
    (hp : 0 < D.p) (hp1 : D.p ≤ 1) (hη : 0 < D.η) (hη1 : D.η ≤ 1) (hθ : 0 < D.θ)
    (hpA : D.p < 1 - 2 * (2 + ∑ i, D.ρ i) / D.q) (hB : 0 < 2 * (2 + ∑ j, D.l j) / D.q)
    (hJ : 0 < nL)
    (hθl : ∀ j, 4 * |D.l j| * (nL : ℝ) ≤
      D.θ * (D.q * min (1 - 2 * (2 + ∑ i, D.ρ i) / D.q - D.p) (2 * (2 + ∑ j, D.l j) / D.q)))
    (hk : D.k = D.q * D.p *
      min (1 - 2 * (2 + ∑ i, D.ρ i) / D.q - D.p) (2 * (2 + ∑ j, D.l j) / D.q) / 8)
    (hk0 : 0 < D.k) :
    ∫⁻ ω, ENNReal.ofReal (Real.log (oG D (S.Zs D G T ε n ω)) - Real.log (oG D S.z0)) ∂P ≤
      ENNReal.ofReal ((1 + ∑ i, |D.ρ i| + ∑ j, |D.l j| / 2 * (1 + D.θ)) / D.k) := by
  have hΛm : ∀ t, Measurable[𝓖 t] (S.Lam G (T n) t) :=
    measurable_Lam hW hVL hVR hBm hGm hG (hT n)
  have hσ : IsStoppingTime 𝓖 fun ω => (S.sig D G T ε n n ω : WithTop ℝ≥0) :=
    isStoppingTime_sig D ε n n hBg hG hGm hΛm (hT n)
  have hZm : Measurable (S.Zs D G T ε n) :=
    measurable_Zs hG hGm hW hVL hVR hBm hBg hT
  have hobsm : Measurable fun ω => obs D (S.Zs D G T ε n ω) := (measurable_obs D).comp hZm
  have hOS := integral_stopped_le_of_drift (P := P) (𝓖 := 𝓖) (B := S.Bg G) (U := obsRegion D)
    (Φ := obs D) (Kc := InteractingSLE.Zhan.keepSet (obsRegion D) (gauge D) (-ε) n)
    (σ := fun ω => S.sig D G T ε n n ω) (N := (n : ℝ≥0)) (Λ := S.Lam G (T n)) (lam := S.lamG G)
    (z₀ := S.z0)
    hBg (continuous_Bg hG) (isOpen_obsRegion D) (contDiffOn_obs D hθ)
    (InteractingSLE.Zhan.isCompact_keepSet (continuousOn_gauge D))
    InteractingSLE.Zhan.keepSet_subset hσ (fun ω => sig_le_n D ε n n ω)
    (measurable_Lam_stopped hG hσ n hΛm)
    (fun ω => intervalIntegrable_lamG hG n ω (sig_le_T D ε n n ω))
    (fun ω t ht => Lam_eq hq hG n ω t (ht.trans (sig_le_T D ε n n ω)))
    (integral_norm_lamG_le (m := n) hq hG hX0)
    (fun ω t ht => mem_keepSet_of_le_sig D ε n n hq hG hX0 ht)
    (fun ω => Prod.ext (Lam_zero hq hG n ω) (Bg_zero hq hG ω))
    (ae_itoGen_le (m := n) hq hG hX0 hDq hDl hDρ hDη hiP hjM hp hp1 hη hθ hpA hB hJ hθl hk)
    hobsm
  have hOS' : ∫ ω, obs D (S.Zs D G T ε n ω) ∂P ≤ obs D S.z0 := hOS
  obtain ⟨Cb, hCb⟩ := (InteractingSLE.Zhan.isCompact_keepSet (L := -ε) (n := n)
    (continuousOn_gauge D)).exists_bound_of_continuousOn
    ((contDiffOn_obs D hθ).continuousOn.mono InteractingSLE.Zhan.keepSet_subset)
  have hobsInt : Integrable (fun ω => obs D (S.Zs D G T ε n ω)) P :=
    Integrable.of_bound hobsm.aestronglyMeasurable Cb
      (Eventually.of_forall fun ω => hCb _ (mem_keepSet_of_le_sig D ε n n hq hG hX0 (ω := ω) le_rfl))
  have hpt := clock_bound_pt (G := G) (T := T) hq hG hX0 hxR hxL hjM hp hη.le hη1 hθ
  have hint : Integrable (fun ω => (obs D (S.Zs D G T ε n ω) - obs D S.z0 +
      (1 + ∑ i, |D.ρ i| + ∑ j, |D.l j| / 2 * (1 + D.θ))) / D.k) P :=
    ((hobsInt.sub (integrable_const _)).add (integrable_const _)).div_const _
  have hg0 : ∀ ω, 0 ≤ (obs D (S.Zs D G T ε n ω) - obs D S.z0 +
      (1 + ∑ i, |D.ρ i| + ∑ j, |D.l j| / 2 * (1 + D.θ))) / D.k := fun ω => by
    obtain ⟨h1, h2⟩ := hpt ω
    have h3 := mul_nonneg hk0.le h1
    exact div_nonneg (by linarith) hk0.le
  have hfg : ∀ ω, Real.log (oG D (S.Zs D G T ε n ω)) - Real.log (oG D S.z0) ≤
      (obs D (S.Zs D G T ε n ω) - obs D S.z0 +
        (1 + ∑ i, |D.ρ i| + ∑ j, |D.l j| / 2 * (1 + D.θ))) / D.k := fun ω => by
    obtain ⟨-, h2⟩ := hpt ω
    rw [le_div_iff₀ hk0]
    linarith
  have hle : ∫ ω, (obs D (S.Zs D G T ε n ω) - obs D S.z0 +
      (1 + ∑ i, |D.ρ i| + ∑ j, |D.l j| / 2 * (1 + D.θ))) / D.k ∂P ≤
      (1 + ∑ i, |D.ρ i| + ∑ j, |D.l j| / 2 * (1 + D.θ)) / D.k := by
    have h1 : Integrable (fun ω => obs D (S.Zs D G T ε n ω) - obs D S.z0) P :=
      hobsInt.sub (integrable_const _)
    have h2 : Integrable (fun _ : Ω => obs D S.z0) P := integrable_const _
    have h3 : Integrable (fun _ : Ω => (1 + ∑ i, |D.ρ i| + ∑ j, |D.l j| / 2 * (1 + D.θ))) P :=
      integrable_const _
    rw [integral_div, integral_add h1 h3, integral_sub hobsInt h2, integral_const,
      integral_const]
    simp only [probReal_univ, one_smul]
    exact div_le_div_of_nonneg_right (by linarith) hk0.le
  calc ∫⁻ ω, ENNReal.ofReal (Real.log (oG D (S.Zs D G T ε n ω)) - Real.log (oG D S.z0)) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((obs D (S.Zs D G T ε n ω) - obs D S.z0 +
          (1 + ∑ i, |D.ρ i| + ∑ j, |D.l j| / 2 * (1 + D.θ))) / D.k) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hfg ω)
    _ = ENNReal.ofReal (∫ ω, (obs D (S.Zs D G T ε n ω) - obs D S.z0 +
          (1 + ∑ i, |D.ρ i| + ∑ j, |D.l j| / 2 * (1 + D.θ))) / D.k ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hg0)).symm
    _ ≤ ENNReal.ofReal ((1 + ∑ i, |D.ρ i| + ∑ j, |D.l j| / 2 * (1 + D.θ)) / D.k) :=
        ENNReal.ofReal_le_ofReal hle

end Proc

/-! ### The evolution of a run as a process bundle -/

/-- The processes of a run. -/
def procOf {Ω : Type*} (q : ℝ) (w : Word) (X : Ω → Stage) (B : ℝ≥0 → Ω → ℝ) :
    Proc Ω w.left.length w.right.length where
  q := q
  xL := w.xL
  xR := w.xR
  ρL := w.ρL
  ρR := w.ρR
  W t ω := (X ω).W t
  VL i t ω := (X ω).left w i t
  VR i t ω := (X ω).right w i t
  B := B
  ζ ω := (X ω).life

/-- The exponent. -/
def pP (q : ℝ) (w : Word) : ℝ := min 1 ((1 - 2 * (2 + ∑ i, w.ρR i) / q) / 2)

/-- The margin. -/
def mP (q : ℝ) (w : Word) : ℝ :=
  min (1 - 2 * (2 + ∑ i, w.ρR i) / q - pP q w) (2 * (2 + ∑ j, w.ρL j) / q)

/-- The left inflation. -/
def θP (q : ℝ) (w : Word) : ℝ :=
  (4 * ∑ j, |w.ρL j| * (w.left.length : ℝ) + 1) / (q * mP q w)

/-- The log weight. -/
def kP (q : ℝ) (w : Word) : ℝ := q * pP q w * mP q w / 8

/-- The parameters of the observable at level `ε`. -/
def DP (q : ℝ) (w : Word) (iP : Fin w.right.length) (jM : Fin w.left.length) (ε : ℝ) :
    ObsData w.left.length w.right.length :=
  ⟨q, pP q w, ε, θP q w, kP q w, w.ρR, w.ρL, iP, jM⟩

theorem params {q : ℝ} {w : Word} (hq : 0 < q) (hc : 2 * (2 + ∑ i, w.ρR i) < q)
    (ho : -2 < ∑ j, w.ρL j) :
    0 < pP q w ∧ pP q w ≤ 1 ∧ pP q w < 1 - 2 * (2 + ∑ i, w.ρR i) / q ∧
      0 < 2 * (2 + ∑ j, w.ρL j) / q ∧ 0 < mP q w ∧ 0 < θP q w ∧ 0 < kP q w ∧
      ∀ j, 4 * |w.ρL j| * (w.left.length : ℝ) ≤ θP q w * (q * mP q w) := by
  have ha : 0 < 1 - 2 * (2 + ∑ i, w.ρR i) / q := by
    have : 2 * (2 + ∑ i, w.ρR i) / q < 1 := (div_lt_one hq).2 hc
    linarith
  have hp : 0 < pP q w := lt_min one_pos (half_pos ha)
  have hp2 : pP q w ≤ (1 - 2 * (2 + ∑ i, w.ρR i) / q) / 2 := min_le_right _ _
  have hb : 0 < 2 * (2 + ∑ j, w.ρL j) / q := div_pos (by linarith) hq
  have hm : 0 < mP q w := lt_min (by linarith) hb
  have hqm : 0 < q * mP q w := mul_pos hq hm
  have hθ : 0 < θP q w := div_pos (by positivity) hqm
  have hk : 0 < kP q w := div_pos (mul_pos (mul_pos hq hp) hm) (by norm_num)
  refine ⟨hp, min_le_left _ _, by linarith, hb, hm, hθ, hk, fun j => ?_⟩
  have e : θP q w * (q * mP q w) = 4 * ∑ j, |w.ρL j| * (w.left.length : ℝ) + 1 :=
    div_mul_cancel₀ _ hqm.ne'
  have hs : |w.ρL j| * (w.left.length : ℝ) ≤ ∑ j, |w.ρL j| * (w.left.length : ℝ) :=
    Finset.single_le_sum (f := fun j => |w.ρL j| * (w.left.length : ℝ))
      (fun j _ => by positivity) (Finset.mem_univ j)
  rw [e]
  linarith

/-- **(L5) The clock moments at the localizing times.** -/
theorem exit_moment_seq {q : ℝ} {w : Word} {e : Experiment}
    {X : e.space → Stage} (hR : Runs q w e.law X) (hw : w.ready)
    (hq : 0 < q) (hc : 2 * (2 + ∑ i, w.ρR i) < q) (ho : -2 < ∑ j, w.ρL j)
    (iP : Fin w.right.length) (hiP : ∀ i, i ≤ iP)
    (jM : Fin w.left.length) (hjM : ∀ j, j ≤ jM) :
    ∃ (C : ℝ) (f : ℝ → ℕ → e.space → ℝ),
      (∀ ε : ℝ, 0 < ε → ∀ n, AEMeasurable (f ε n) e.law) ∧
      (∀ ε : ℝ, 0 < ε → ∀ n, ∫⁻ ω, ENNReal.ofReal (f ε n ω) ∂e.law ≤ ENNReal.ofReal C) ∧
      ∀ ε : ℝ, 0 < ε → ∀ (T : NNReal) (M : ℝ), ∀ᵐ ω ∂e.law, (X ω).life = ⊤ →
        clockEvent (X ω).W ((X ω).V .right iP) ((X ω).V .left jM) ε T M →
        ∀ᶠ n in Filter.atTop, M ≤ f ε n ω := by
  obtain ⟨-, ⟨F, B, hEv⟩, -⟩ := hR
  obtain ⟨hPm, hE⟩ := hEv
  haveI := hPm
  obtain ⟨hp, hp1, hpA, hB, -, hθ, hk0, hθl⟩ := params hq hc ho
  have hJ : 0 < w.left.length := Nat.lt_of_le_of_lt (Nat.zero_le _) jM.isLt
  have hX := InteractingSLE.Coupling.isMeasurableKilledDriving_of_adaptedBefore hE.2.1 hE.2.2.1
    hE.2.2.2.1
  obtain ⟨T, ⟨hTs, hTm, hTlt, hTex⟩, -⟩ :=
    hE.exists_isAnnouncingSeq_drivingFiltration hq hw.2 hX
  have hTG : ∀ m, IsStoppingTime (InteractingSLE.usualAugmentation F e.law)
      fun ω => (T m ω : WithTop ℝ≥0) := fun m =>
    InteractingSLE.Ito.isStoppingTime_usualAugmentation_of_drivingFiltration hE hX (hTs m)
  have hgood : ∀ᵐ ω ∂e.law, (procOf q w X B).Good T ω ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → ∃ k, t ≤ T k ω := by
    filter_upwards [hE.2.2.2.2, hE.1.1.cont, ae_all_iff.2 hTlt, hTex] with ω h1 h2 h3 h4
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  obtain ⟨G, hGmeas, hGae, hGgood⟩ := OnGood.exists_good hgood
  have hG : ∀ ω ∈ G, (procOf q w X B).Good T ω := fun ω hω => (hGgood ω hω).1
  have hGc : e.law Gᶜ = 0 := ae_iff.1 hGae
  have hGm0 : MeasurableSet[InteractingSLE.usualAugmentation F e.law 0] G := by
    have h := InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hGmeas.compl
      hGc 0
    simpa only [compl_compl] using h.compl
  have hBA := InteractingSLE.Ito.isFilteredBrownianReal_usualAugmentation hE.1
  have hBg : InteractingSLE.IsFilteredBrownianReal (InteractingSLE.usualAugmentation F e.law)
      ((procOf q w X B).Bg G) e.law := by
    have h := (InteractingSLE.Ito.isFilteredBrownianReal_modify hBA hGmeas hGc
      (fun ω hω => (hG ω hω).2.1)).1
    rw [InteractingSLE.Ito.nullAugmented_usualAugmentation] at h
    exact h
  have hle := InteractingSLE.Ito.le_usualAugmentation F e.law
  have hWA : InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F e.law)
      (procOf q w X B).ζ (procOf q w X B).W :=
    InteractingSLE.Ito.adaptedBefore_mono hle hE.2.1
  have hVLA : ∀ j, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F e.law)
      (procOf q w X B).ζ ((procOf q w X B).VL j) := fun j =>
    InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.1 j)
  have hVRA : ∀ i, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation F e.law)
      (procOf q w X B).ζ ((procOf q w X B).VR i) := fun i =>
    InteractingSLE.Ito.adaptedBefore_mono hle (hE.2.2.2.1 i)
  have hBm : ∀ t, Measurable[InteractingSLE.usualAugmentation F e.law t]
      ((procOf q w X B).B t) := fun t => hBA.2.1 t
  have hxR' : ∀ i, 0 ≤ w.xR i ∧ w.xR i ≤ w.xR iP :=
    fun i => ⟨hw.1.2.2.2 i, hw.1.2.2.1 (hiP i)⟩
  have hxL' : ∀ j, w.xL jM ≤ w.xL j ∧ w.xL j ≤ 0 :=
    fun j => ⟨hw.1.1 (hjM j), hw.1.2.1 j⟩
  have hxR : ∀ i, 0 ≤ (procOf q w X B).xR i ∧ (procOf q w X B).xR i ≤ (procOf q w X B).xR iP :=
    hxR'
  have hxL : ∀ j, (procOf q w X B).xL jM ≤ (procOf q w X B).xL j ∧ (procOf q w X B).xL j ≤ 0 :=
    hxL'
  refine ⟨(1 + ∑ i, |w.ρR i| + ∑ j, |w.ρL j| / 2 * (1 + θP q w)) / kP q w,
    fun ε n => (procOf q w X B).fS (DP q w iP jM ε) G T ε n, ?_, ?_, ?_⟩
  · -- measurability
    intro ε _ n
    show AEMeasurable ((procOf q w X B).fS (DP q w iP jM ε) G T ε n) e.law
    by_cases hl : (procOf q w X B).lev (DP q w iP jM ε) ε n
    · rw [Proc.fS_pos hl]
      have hZm := Proc.measurable_Zs (D := DP q w iP jM ε) (ε := ε) (n := n) hG hGm0 hWA hVLA
        hVRA hBm hBg hTG
      exact ((Real.measurable_log.comp
        ((contDiff_oG (DP q w iP jM ε) (n := 0)).continuous.measurable.comp hZm)).sub_const
          _).aemeasurable
    · rw [Proc.fS_neg hl]
      exact aemeasurable_const
  · -- the moment bound
    intro ε hε n
    show ∫⁻ ω, ENNReal.ofReal ((procOf q w X B).fS (DP q w iP jM ε) G T ε n ω) ∂e.law ≤ _
    by_cases hl : (procOf q w X B).lev (DP q w iP jM ε) ε n
    · rw [Proc.fS_pos hl]
      exact Proc.lintegral_clock_le (D := DP q w iP jM ε) hq hG hGm0 hWA hVLA hVRA hBm hBg hTG
        hl.2 hxR hxL rfl rfl rfl rfl hiP hjM hp hp1 hε hl.1 hθ hpA hB hJ hθl rfl hk0
    · rw [Proc.fS_neg hl]
      simp only [ENNReal.ofReal_zero, lintegral_zero, zero_le]
  · -- domination of the clock event
    intro ε hε T₀ M
    filter_upwards [hGae] with ω hω hl hev
    obtain ⟨hgω, hex⟩ := hGgood ω hω
    have hpath := hgω.1
    have hζ : (procOf q w X B).ζ ω = ⊤ := hl
    have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (procOf q w X B).ζ ω := fun t => by
      rw [hζ]; exact ENNReal.coe_lt_top
    have hP : Monotone ((X ω).V .right iP) := fun s t hst =>
      Proc.VR_mono (S := procOf q w X B) hpath iP hst (hlt t)
    have hM : Antitone ((X ω).V .left jM) := fun s t hst =>
      Proc.VL_anti (S := procOf q w X B) hpath jM hst (hlt t)
    obtain ⟨hw0, hvL0, hvR0, -⟩ := hpath
    have eW0 : (X ω).W 0 = 0 := hw0
    have eP0 : (X ω).V .right iP 0 = w.xR iP := hvR0 iP
    have eM0 : (X ω).V .left jM 0 = w.xL jM := hvL0 jM
    have hP0 := (hxR' iP).1
    have hM0 := (hxL' jM).2
    obtain ⟨t, htT, hr, hcM⟩ := hev
    have hr0 := hr 0 zero_le
    unfold ratio at hr0
    rw [eW0, eP0, eM0, sub_zero] at hr0
    have hGpos : 0 < w.xR iP - w.xL jM := by
      rcases (sub_nonneg.2 (hM0.trans hP0)).lt_or_eq with h | h
      · exact h
      · rw [← h, div_zero] at hr0
        linarith
    have hNpos : 0 < w.xR iP := by
      have h1 := (lt_div_iff₀ hGpos).1 hr0
      have h2 := mul_pos hε hGpos
      linarith
    have hε1 : ε ≤ 1 := by
      have : w.xR iP / (w.xR iP - w.xL jM) ≤ 1 := (div_le_one hGpos).2 (by linarith)
      linarith
    have h0 : (X ω).V .left jM 0 < (X ω).V .right iP 0 := by
      rw [eP0, eM0]; linarith
    -- the start is kept at all large levels
    have hz0U : (procOf q w X B).z0 ∈ obsRegion (DP q w iP jM ε) := by
      refine ⟨?_, ?_, fun i => ?_, fun j => ?_⟩
      · show 0 < w.xR iP - w.xL jM
        exact hGpos
      · show 0 < w.xR iP - (0 + Real.sqrt q * 0)
        simp only [mul_zero, add_zero, sub_zero]
        exact hNpos
      · show 0 < w.xR iP - w.xR i + ε * (w.xR iP - w.xL jM)
        have h1 := (hxR' i).2
        have h2 := mul_pos hε hGpos
        linarith
      · show 0 < w.xR iP - w.xL j
        have h1 := (hxL' j).2
        linarith
    have hgauge : gauge (DP q w iP jM ε) (procOf q w X B).z0 < -ε := by
      show -((w.xR iP - (0 + Real.sqrt q * 0)) / (w.xR iP - w.xL jM)) < -ε
      simp only [mul_zero, add_zero, sub_zero]
      linarith
    have hlev : ∀ᶠ n in atTop, (procOf q w X B).lev (DP q w iP jM ε) ε n :=
      (eventually_notMem_exitSet (isOpen_obsRegion _) (compl_obsRegion_nonempty _) hz0U
        hgauge).mono fun n hn => ⟨hε1, hn⟩
    have hTev : ∀ t : ℝ≥0, ∃ k, t ≤ T k ω := fun t => hex t (hlt t)
    have hL4 := Proc.eventually_exitTime_le_sig (S := procOf q w X B) (D := DP q w iP jM ε)
      hG rfl rfl hε hiP hω hζ hTev (hTm ω) hP hM h0 T₀
    filter_upwards [hlev, hL4] with n hn1 hn2
    show M ≤ (procOf q w X B).fS (DP q w iP jM ε) G T ε n ω
    rw [Proc.fS_pos hn1]
    dsimp only
    have hc1 : M ≤ clock ((X ω).V .right iP) ((X ω).V .left jM)
        (exitTime (X ω).W ((X ω).V .right iP) ((X ω).V .left jM) ε T₀) :=
      clock_le_exit hP hM h0.le ⟨t, htT, hr, hcM⟩
    have hc2 : clock ((X ω).V .right iP) ((X ω).V .left jM)
        (exitTime (X ω).W ((X ω).V .right iP) ((X ω).V .left jM) ε T₀) ≤
        clock ((X ω).V .right iP) ((X ω).V .left jM)
          ((procOf q w X B).sig (DP q w iP jM ε) G T ε n n ω) :=
      clock_mono hP hM h0.le hn2
    have hσT : (procOf q w X B).sig (DP q w iP jM ε) G T ε n n ω ≤ T n ω :=
      Proc.sig_le_T (DP q w iP jM ε) ε n n ω
    have eL : (procOf q w X B).Lam G (T n) ((procOf q w X B).sig (DP q w iP jM ε) G T ε n n ω) ω =
        (procOf q w X B).cof ((procOf q w X B).sig (DP q w iP jM ε) G T ε n n ω) ω :=
      Proc.Lam_of_le hω hσT
    have eZ : oG (DP q w iP jM ε) ((procOf q w X B).Zs (DP q w iP jM ε) G T ε n ω) =
        (X ω).V .right iP ((procOf q w X B).sig (DP q w iP jM ε) G T ε n n ω) -
          (X ω).V .left jM ((procOf q w X B).sig (DP q w iP jM ε) G T ε n n ω) := by
      unfold Proc.Zs
      rw [eL]
      rfl
    have eZ0 : oG (DP q w iP jM ε) (procOf q w X B).z0 =
        (X ω).V .right iP 0 - (X ω).V .left jM 0 := by
      rw [eP0, eM0]
      rfl
    have hpos0 : 0 < (X ω).V .right iP 0 - (X ω).V .left jM 0 := by linarith
    have hmono' : (X ω).V .right iP 0 - (X ω).V .left jM 0 ≤
        (X ω).V .right iP ((procOf q w X B).sig (DP q w iP jM ε) G T ε n n ω) -
          (X ω).V .left jM ((procOf q w X B).sig (DP q w iP jM ε) G T ε n n ω) := by
      linarith [hP (zero_le : (0 : ℝ≥0) ≤ (procOf q w X B).sig (DP q w iP jM ε) G T ε n n ω),
        hM (zero_le : (0 : ℝ≥0) ≤ (procOf q w X B).sig (DP q w iP jM ε) G T ε n n ω)]
    have eclock : clock ((X ω).V .right iP) ((X ω).V .left jM)
        ((procOf q w X B).sig (DP q w iP jM ε) G T ε n n ω) =
        Real.log ((X ω).V .right iP ((procOf q w X B).sig (DP q w iP jM ε) G T ε n n ω) -
          (X ω).V .left jM ((procOf q w X B).sig (DP q w iP jM ε) G T ε n n ω)) -
        Real.log ((X ω).V .right iP 0 - (X ω).V .left jM 0) := by
      unfold clock
      exact Real.log_div (by linarith) hpos0.ne'
    rw [eZ, eZ0, ← eclock]
    linarith
