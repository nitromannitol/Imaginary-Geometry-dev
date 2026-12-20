import IGBlueprint.Lib.N14_3B
import IGBlueprint.Lib.StageLaw
import InteractingSLE.WangWu.SideValues

/-!
# Node 14.3: the two driver laws differ

IG.tex 6933-6937: before either swallowing the right drifts `1/(W - g_t(x))` differ, while the
left drift is the same functional of the driver.

For `x > 0` let `wd x = ⟨[(0, 2)], [(0, 0), (x, 1)]⟩` at `κ = 2`. All weights are nonnegative, so
the lifetime is infinite (`run_facts`). The force coordinates are the geometric images of the
driver (Leo's `WangWu.vR_eq_rightImg`, `vL_eq_neg_rightImg`). The driving equation at time `1`
then reads `fD x W = √2 B_1`, where

`fD x p = p 1 - ∫₀¹ 2/(p - V^L(p)) - ∫₀¹ 1/(p - g(p, x))`

is a functional of the driver alone (`path_facts`). It is measurable after the continuous
regularization `StageLaw.reg` of a path (`measurable_psi`). Since `p ≤ g(p, 1) ≤ g(p, 2)`, with
strict inequalities near time `0` and `p < g(p, 1)` off a null set of times, `fD 2 p < fD 1 p`
along every run of `wd 1` (`fD_lt`). With `ψ = arctan ∘ fD`, both runs give
`E ψ(x, W) = E arctan(√2 B_1)`; equal driver laws would give `E ψ(2, W) = E ψ(1, W)` under the
first law, against the strict inequality (`driversDiffer`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N14_3

open IGBlueprint InteractingSLE InteractingSLE.MartChar.RealFlow

/-- The words of node 14.3. -/
abbrev wd (x : ℝ) : Word := (Word.one .right x 1).more 2 0

/-! ### Functionals of the driver -/

/-- The driver on `ℝ`. -/
def rp (p : ℝ≥0 → ℝ) : ℝ → ℝ := fun s => p s.toNNReal

/-- The left image of `0⁻`. -/
def limg0 (p : ℝ≥0 → ℝ) (s : ℝ) : ℝ := -rightImg (fun r => -rp p r) 0 (s.toNNReal : ℝ)

/-- The right image of `x`. -/
def rimg (p : ℝ≥0 → ℝ) (x s : ℝ) : ℝ := rightImg (rp p) x (s.toNNReal : ℝ)

/-- The Brownian part of the driver at time `1` for the word `wd x`. -/
def fD (x : ℝ) (p : ℝ≥0 → ℝ) : ℝ :=
  p 1 - (∫ s in (0 : ℝ)..1, 2 / (p s.toNNReal - limg0 p s)) -
    ∫ s in (0 : ℝ)..1, 1 / (p s.toNNReal - rimg p x s)

/-- The bounded test functional. -/
def psiD (x : ℝ) (p : ℝ≥0 → ℝ) : ℝ := Real.arctan (fD x (StageLaw.reg p))

/-- The common value of the test functional. -/
def cG : ℝ := ∫ y, Real.arctan (Real.sqrt 2 * y) ∂(gaussianReal 0 1)

theorem rp_coe (p : ℝ≥0 → ℝ) (t : ℝ≥0) : rp p (t : ℝ) = p t := by
  simp only [rp, Real.toNNReal_coe]

theorem continuous_rp {p : ℝ≥0 → ℝ} (hp : Continuous p) : Continuous (rp p) :=
  hp.comp continuous_real_toNNReal

theorem continuous_rimg {p : ℝ≥0 → ℝ} (hp : Continuous p) (x : ℝ) :
    Continuous fun s => rimg p x s :=
  (continuousOn_rightImg (continuous_rp hp) x).comp_continuous
    (NNReal.continuous_coe.comp continuous_real_toNNReal) fun s => NNReal.coe_nonneg _

theorem continuous_limg0 {p : ℝ≥0 → ℝ} (hp : Continuous p) : Continuous fun s => limg0 p s :=
  ((continuousOn_rightImg (continuous_rp hp).neg 0).comp_continuous
    (NNReal.continuous_coe.comp continuous_real_toNNReal) fun s => NNReal.coe_nonneg _).neg

/-! ### Measurability on the path space -/

theorem measurable_reg_at (s : ℝ≥0) : Measurable fun p : ℝ≥0 → ℝ => StageLaw.reg p s :=
  (measurable_pi_apply s).comp
    (StageLaw.measurable_reg (X := fun u (p : ℝ≥0 → ℝ) => p u) fun u => measurable_pi_apply u)

theorem measurable_rimg (x s : ℝ) : Measurable fun p : ℝ≥0 → ℝ => rimg (StageLaw.reg p) x s :=
  MartChar.measurable_rightImg_realPath
    (𝓕 := Filtration.const ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) le_rfl)
    (W := fun u p => StageLaw.reg p u) (fun u => measurable_reg_at u)
    (fun p => StageLaw.continuous_reg p) x s.toNNReal

theorem measurable_limg0 (s : ℝ) : Measurable fun p : ℝ≥0 → ℝ => limg0 (StageLaw.reg p) s :=
  (MartChar.measurable_rightImg_realPath
    (𝓕 := Filtration.const ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) le_rfl)
    (W := fun u p => -StageLaw.reg p u) (fun u => (measurable_reg_at u).neg)
    (fun p => (StageLaw.continuous_reg p).neg) 0 s.toNNReal).neg

/-- A parametric integral of a Carathéodory integrand. -/
theorem measurable_int {u : ℝ → (ℝ≥0 → ℝ) → ℝ} (hc : ∀ p, Continuous fun s => u s p)
    (hm : ∀ s, Measurable (u s)) (c : ℝ) :
    Measurable fun p => ∫ s in (0 : ℝ)..1, c / u s p := by
  have hdiv : Measurable fun y : ℝ => c / y := measurable_const.div measurable_id
  have hj : Measurable (Function.uncurry fun s p => c / u s p) :=
    hdiv.comp (measurable_uncurry_of_continuous_of_measurable hc hm)
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact (hj.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc (0 : ℝ) 1))).measurable

theorem measurable_psi (x : ℝ) : Measurable (psiD x) := by
  have h1 := measurable_reg_at 1
  have h2 := measurable_int
    (u := fun s p => StageLaw.reg p s.toNNReal - limg0 (StageLaw.reg p) s)
    (fun p => (continuous_rp (StageLaw.continuous_reg p)).sub
      (continuous_limg0 (StageLaw.continuous_reg p)))
    (fun s => (measurable_reg_at _).sub (measurable_limg0 s)) 2
  have h3 := measurable_int
    (u := fun s p => StageLaw.reg p s.toNNReal - rimg (StageLaw.reg p) x s)
    (fun p => (continuous_rp (StageLaw.continuous_reg p)).sub
      (continuous_rimg (StageLaw.continuous_reg p) x))
    (fun s => (measurable_reg_at _).sub (measurable_rimg x s)) 1
  exact Real.continuous_arctan.measurable.comp ((h1.sub h2).sub h3)

theorem measurable_stageW : Measurable fun a : Stage => a.W := by
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  have hDr : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  exact measurable_fst.comp (hDr.comp (measurable_fst.comp hS))

/-! ### The word -/

theorem sum_fin_one {n : ℕ} (h : n = 1) (f : Fin n → ℝ) : ∑ i, f i = f ⟨0, by omega⟩ := by
  subst h
  rw [Fin.sum_univ_one]
  rfl

theorem sum_fin_two {n : ℕ} (h : n = 2) (f : Fin n → ℝ) :
    ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst h
  rw [Fin.sum_univ_two]
  rfl

theorem not_thr_of_nonneg {nL nR : ℕ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    (hL : ∀ i, 0 ≤ ρL i) (hR : ∀ i, 0 ≤ ρR i) (w₀ : ℝ) (vL : Fin nL → ℝ) (vR : Fin nR → ℝ) :
    ¬ ForceWord.ThresholdCondition ρL ρR w₀ vL vR := by
  rintro (h | h)
  · refine absurd h (not_le.2 ?_)
    exact lt_of_lt_of_le (by norm_num) (Finset.sum_nonneg fun i _ => hL i)
  · refine absurd h (not_le.2 ?_)
    exact lt_of_lt_of_le (by norm_num) (Finset.sum_nonneg fun i _ => hR i)

theorem wd_ρL_nonneg (x : ℝ) : ∀ i, 0 ≤ (wd x).ρL i := by
  rintro ⟨_ | n, hn⟩
  · show (0 : ℝ) ≤ 2
    norm_num
  · exact absurd hn (by show ¬ (n + 1 < 1); omega)

theorem wd_ρR_nonneg (x : ℝ) : ∀ i, 0 ≤ (wd x).ρR i := by
  rintro ⟨_ | _ | n, hn⟩
  · show (0 : ℝ) ≤ 0
    exact le_rfl
  · show (0 : ℝ) ≤ 1
    norm_num
  · exact absurd hn (by show ¬ (n + 2 < 2); omega)

theorem not_thr_wd {x : ℝ} (w₀ : ℝ) (vL : Fin (wd x).left.length → ℝ)
    (vR : Fin (wd x).right.length → ℝ) :
    ¬ ForceWord.ThresholdCondition (wd x).ρL (wd x).ρR w₀ vL vR :=
  not_thr_of_nonneg (wd_ρL_nonneg x) (wd_ρR_nonneg x) w₀ vL vR

/-! ### The driving equation as a functional of the driver -/

/-- **The pathwise facts** of an integrated path of `wd x` with infinite lifetime. -/
theorem path_facts {x : ℝ} {w : ℝ≥0 → ℝ} {vL : Fin (wd x).left.length → ℝ≥0 → ℝ}
    {vR : Fin (wd x).right.length → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hp : IsIntegratedSLEPath 2 (wd x).xL (wd x).xR (wd x).ρL (wd x).ρR w vL vR b ζ)
    (hζ : ζ = ⊤) (hw : Continuous w) :
    w 0 = 0 ∧ fD x w = Real.sqrt 2 * b 1 ∧
      IntervalIntegrable (fun s => 1 / (w s.toNNReal - rimg w x s)) volume 0 1 ∧
      (∀ᵐ s ∂volume, 0 ≤ s → w s.toNNReal ≠ rimg w x s) := by
  subst hζ
  have i0L : 0 < (wd x).left.length := by show 0 < 1; norm_num
  have i0R : 0 < (wd x).right.length := by show 0 < 2; norm_num
  have i1R : 1 < (wd x).right.length := by show 1 < 2; norm_num
  have hV1 : ∀ s : ℝ, vR ⟨1, i1R⟩ s.toNNReal = rimg w x s := fun s =>
    WangWu.vR_eq_rightImg hp hw ENNReal.coe_lt_top ⟨1, i1R⟩
  have hVL : ∀ s : ℝ, vL ⟨0, i0L⟩ s.toNNReal = limg0 w s := fun s => by
    rw [WangWu.vL_eq_neg_rightImg hp hw ENNReal.coe_lt_top ⟨0, i0L⟩]
    have e : -(wd x).xL ⟨0, i0L⟩ = 0 := by
      show -(0 : ℝ) = 0
      exact neg_zero
    rw [e]
    rfl
  obtain ⟨hw0, -, -, -, -, -, -, -, -, -, -, hgapR, hweq, -, -, -, hnullR, -, -, -⟩ := id hp
  refine ⟨hw0, ?_, ?_, ?_⟩
  · have h := hweq 1 ENNReal.coe_lt_top
    rw [sum_fin_one (n := (wd x).left.length) rfl, sum_fin_two (n := (wd x).right.length) rfl,
      NNReal.coe_one] at h
    have e1 : (∫ s in (0 : ℝ)..1,
        (wd x).ρL ⟨0, i0L⟩ / (w s.toNNReal - vL ⟨0, i0L⟩ s.toNNReal)) =
        ∫ s in (0 : ℝ)..1, 2 / (w s.toNNReal - limg0 w s) := by
      congr 1
      funext s
      rw [hVL s]
      rfl
    have e2 : (∫ s in (0 : ℝ)..1,
        (wd x).ρR ⟨0, i0R⟩ / (w s.toNNReal - vR ⟨0, i0R⟩ s.toNNReal)) = 0 := by
      have : (wd x).ρR ⟨0, i0R⟩ = 0 := rfl
      simp only [this, zero_div, intervalIntegral.integral_zero]
    have e3 : (∫ s in (0 : ℝ)..1,
        (wd x).ρR ⟨1, i1R⟩ / (w s.toNNReal - vR ⟨1, i1R⟩ s.toNNReal)) =
        ∫ s in (0 : ℝ)..1, 1 / (w s.toNNReal - rimg w x s) := by
      congr 1
      funext s
      rw [hV1 s]
      rfl
    rw [e1, e2, e3] at h
    unfold fD
    linarith
  · have h := hgapR 1 ENNReal.coe_lt_top ⟨1, i1R⟩
    rw [NNReal.coe_one] at h
    have e : (fun s : ℝ => 1 / (w s.toNNReal - rimg w x s)) =
        fun s => (w s.toNNReal - vR ⟨1, i1R⟩ s.toNNReal)⁻¹ := by
      funext s
      rw [one_div, hV1 s]
    rw [e]
    exact h
  · rw [ae_iff]
    refine measure_mono_null (fun s hs => ?_) (hnullR ⟨1, i1R⟩)
    have hs' : ¬ (0 ≤ s → w s.toNNReal ≠ rimg w x s) := hs
    by_cases h0 : 0 ≤ s
    · refine ⟨h0, ENNReal.coe_lt_top, ?_⟩
      by_contra hne
      exact hs' fun _ he => hne (he.trans (hV1 s).symm)
    · exact absurd (fun h => absurd h h0) hs'

/-- **Along a run of `wd x`**: continuous driver started at `0`, the driving equation at time `1`
as a functional of the driver, and the right gap of `x` integrable and null only on a null set. -/
theorem run_facts {x : ℝ} {e : Experiment} {X : e.space → Stage} (hR : Runs 2 (wd x) e.law X) :
    IsProbabilityMeasure e.law ∧ ∃ B : ℝ≥0 → e.space → ℝ, IsBrownianReal B e.law ∧
      ∀ᵐ ω ∂e.law, Continuous (X ω).W ∧ (X ω).W 0 = 0 ∧
        fD x (X ω).W = Real.sqrt 2 * B 1 ω ∧
        IntervalIntegrable (fun s => 1 / ((X ω).W s.toNNReal - rimg (X ω).W x s)) volume 0 1 ∧
        (∀ᵐ s ∂volume, 0 ≤ s → (X ω).W s.toNNReal ≠ rimg (X ω).W x s) := by
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  refine ⟨hEv.1, B, hEv.2.1.1, ?_⟩
  filter_upwards [hEv.2.2.2.2.2, hae] with ω hp hfg
  have hW : Continuous (X ω).W := hfg.1.1
  have hlife : (X ω).life = ⊤ := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, hT⟩ := id hp
    obtain ⟨-, hV, -⟩ := hfg.1
    by_contra hne
    have hT' : (((X ω).life.toNNReal : ℝ≥0) : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hne
    rcases (zero_le : (0 : ℝ≥0) ≤ (X ω).life.toNNReal).eq_or_lt with h | h
    · refine not_thr_wd 0 _ _ (h0 ?_)
      show (X ω).life = 0
      rw [← hT', ← h]
      rfl
    · refine not_thr_wd ((X ω).W (X ω).life.toNNReal)
        (fun i => (X ω).toDrive.left (wd x) i (X ω).life.toNNReal)
        (fun i => (X ω).toDrive.right (wd x) i (X ω).life.toNNReal)
        (hT _ h hT' _ _ _ ((Continuous.tendsto ?_ _).mono_left nhdsWithin_le_nhds))
      exact hW.prodMk ((continuous_pi fun (i : Fin (wd x).left.length) => hV .left i.val).prodMk
        (continuous_pi fun (i : Fin (wd x).right.length) => hV .right i.val))
  obtain ⟨h0, h1, h2, h3⟩ := path_facts hp hlife hW
  exact ⟨hW, h0, h1, h2, h3⟩

/-! ### The comparison of the two functionals -/

/-- **`fD 2 < fD 1`** along a continuous driver started at `0` whose right gap of `1` is
integrable and vanishes only on a null set of times. -/
theorem fD_lt {p : ℝ≥0 → ℝ} (hp : Continuous p) (hp0 : p 0 = 0)
    (hI : IntervalIntegrable (fun s => 1 / (p s.toNNReal - rimg p 1 s)) volume 0 1)
    (hN : ∀ᵐ s ∂volume, 0 ≤ s → p s.toNNReal ≠ rimg p 1 s) : fD 2 p < fD 1 p := by
  have hg : Continuous (rp p) := continuous_rp hp
  have hg0 : rp p 0 = 0 := by simp only [rp, Real.toNNReal_zero, hp0]
  have hle1 : ∀ s : ℝ, p s.toNNReal ≤ rimg p 1 s := fun s => by
    have := le_rightImg hg 1 (NNReal.coe_nonneg s.toNNReal)
    rwa [rp_coe] at this
  have hmono : ∀ s : ℝ, rimg p 1 s ≤ rimg p 2 s := fun s =>
    rightImg_mono_index hg (NNReal.coe_nonneg s.toNNReal) (by norm_num)
  have hrz : ∀ y : ℝ, 0 ≤ y → ∀ s : ℝ, s ≤ 0 → rimg p y s = y := fun y hy s hs => by
    show rightImg (rp p) y (s.toNNReal : ℝ) = y
    rw [Real.toNNReal_of_nonpos hs, NNReal.coe_zero]
    exact rightImg_zero hg hg0 hy
  have hN' : ∀ᵐ s ∂volume, p s.toNNReal < rimg p 1 s := by
    filter_upwards [hN] with s hs
    rcases le_or_gt 0 s with h0 | h0
    · exact lt_of_le_of_ne (hle1 s) (hs h0)
    · rw [hrz 1 zero_le_one s h0.le, Real.toNNReal_of_nonpos h0.le, hp0]
      norm_num
  -- strict separation near time `0`
  have hc1 : Continuous fun s => rimg p 1 s - p s.toNNReal :=
    (continuous_rimg hp 1).sub (hp.comp continuous_real_toNNReal)
  have hc2 : Continuous fun s => rimg p 2 s - rimg p 1 s :=
    (continuous_rimg hp 2).sub (continuous_rimg hp 1)
  have v1 : rimg p 1 0 - p (0 : ℝ).toNNReal = 1 := by
    rw [hrz 1 zero_le_one 0 le_rfl, Real.toNNReal_zero, hp0]
    norm_num
  have v2 : rimg p 2 0 - rimg p 1 0 = 1 := by
    rw [hrz 2 zero_le_two 0 le_rfl, hrz 1 zero_le_one 0 le_rfl]
    norm_num
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ),
      0 < rimg p 1 s - p s.toNNReal ∧ 0 < rimg p 2 s - rimg p 1 s := by
    have t1 := (hc1.tendsto 0).eventually
      (lt_mem_nhds (show (0 : ℝ) < rimg p 1 0 - p (0 : ℝ).toNNReal by rw [v1]; norm_num))
    have t2 := (hc2.tendsto 0).eventually
      (lt_mem_nhds (show (0 : ℝ) < rimg p 2 0 - rimg p 1 0 by rw [v2]; norm_num))
    exact t1.and t2
  obtain ⟨ε, hε, hεp⟩ := Metric.eventually_nhds_iff.1 hev
  have hδ0 : 0 < min ε 1 := lt_min hε one_pos
  have hδ1 : min ε 1 ≤ 1 := min_le_right _ _
  -- integrability of the second gap
  have hgm : Measurable fun s : ℝ => 1 / (p s.toNNReal - rimg p 2 s) :=
    measurable_const.div ((hp.comp continuous_real_toNNReal).sub (continuous_rimg hp 2)).measurable
  have hbd : ∀ᵐ s ∂volume,
      ‖1 / (p s.toNNReal - rimg p 2 s)‖ ≤ ‖1 / (p s.toNNReal - rimg p 1 s)‖ ∧
      1 / (p s.toNNReal - rimg p 1 s) ≤ 1 / (p s.toNNReal - rimg p 2 s) := by
    filter_upwards [hN'] with s hs
    have hb : p s.toNNReal - rimg p 1 s < 0 := by linarith
    have hab : p s.toNNReal - rimg p 2 s ≤ p s.toNNReal - rimg p 1 s := by linarith [hmono s]
    have ha : p s.toNNReal - rimg p 2 s < 0 := lt_of_le_of_lt hab hb
    have key := one_div_le_one_div_of_neg_of_le hb hab
    refine ⟨?_, key⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (one_div_neg.2 ha),
      abs_of_neg (one_div_neg.2 hb)]
    linarith
  have hJ : IntervalIntegrable (fun s => 1 / (p s.toNNReal - rimg p 2 s)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hI ⊢
    exact Integrable.mono' (Integrable.norm hI) hgm.aestronglyMeasurable
      (ae_restrict_of_ae (hbd.mono fun s h => h.1))
  have hh : IntervalIntegrable
      (fun s => 1 / (p s.toNNReal - rimg p 2 s) - 1 / (p s.toNNReal - rimg p 1 s)) volume 0 1 :=
    hJ.sub hI
  have hpos : 0 < ∫ s in (0 : ℝ)..min ε 1,
      (1 / (p s.toNNReal - rimg p 2 s) - 1 / (p s.toNNReal - rimg p 1 s)) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hh.mono_set ?_) (fun s hs => ?_) hδ0
    · exact Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hδ0.le hδ1)
    · have hsε : dist s 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        exact lt_of_lt_of_le hs.2 (min_le_left _ _)
      obtain ⟨h1, h2⟩ := hεp hsε
      have hb : p s.toNNReal - rimg p 1 s < 0 := by linarith
      have hab : p s.toNNReal - rimg p 2 s < p s.toNNReal - rimg p 1 s := by linarith
      have := one_div_lt_one_div_of_neg_of_lt hb hab
      linarith
  have hle : (∫ s in (0 : ℝ)..min ε 1,
      (1 / (p s.toNNReal - rimg p 2 s) - 1 / (p s.toNNReal - rimg p 1 s))) ≤
      ∫ s in (0 : ℝ)..1,
      (1 / (p s.toNNReal - rimg p 2 s) - 1 / (p s.toNNReal - rimg p 1 s)) := by
    refine intervalIntegral.integral_mono_interval le_rfl hδ0.le hδ1 ?_ hh
    exact ae_restrict_of_ae (hbd.mono fun s h => sub_nonneg.2 h.2)
  have hsub : (∫ s in (0 : ℝ)..1,
      (1 / (p s.toNNReal - rimg p 2 s) - 1 / (p s.toNNReal - rimg p 1 s))) =
      (∫ s in (0 : ℝ)..1, 1 / (p s.toNNReal - rimg p 2 s)) -
        ∫ s in (0 : ℝ)..1, 1 / (p s.toNNReal - rimg p 1 s) :=
    intervalIntegral.integral_sub hJ hI
  unfold fD
  linarith

/-! ### The two laws -/

theorem exists_run {x : ℝ} (hx : 0 ≤ x) : ∃ (e : Experiment) (X : e.space → Stage),
    Runs 2 (wd x) e.law X ∧ HasLawOn e.law X (stageLaw 2 (wd x)) :=
  Classical.epsilon_spec (StageLaw.exists_isStageLaw two_pos (ordered_more_one hx))

theorem integral_transfer {x : ℝ} {e : Experiment} {X : e.space → Stage}
    (hL : HasLawOn e.law X (stageLaw 2 (wd x))) (y : ℝ) :
    ∫ p, psiD y p ∂((stageLaw 2 (wd x)).map (fun a : Stage => a.W)) =
      ∫ ω, psiD y (X ω).W ∂e.law := by
  rw [← hL.2, integral_map measurable_stageW.aemeasurable (measurable_psi y).aestronglyMeasurable,
    integral_map (f := fun a : Stage => psiD y a.W) hL.1
      ((measurable_psi y).comp measurable_stageW).aestronglyMeasurable]

theorem integral_run {x : ℝ} {e : Experiment} {X : e.space → Stage}
    (hR : Runs 2 (wd x) e.law X) : ∫ ω, psiD x (X ω).W ∂e.law = cG := by
  obtain ⟨-, B, hB, hae⟩ := run_facts hR
  have h1 : ∀ᵐ ω ∂e.law, psiD x (X ω).W = Real.arctan (Real.sqrt 2 * B 1 ω) := by
    filter_upwards [hae] with ω h
    simp only [psiD, StageLaw.reg_eq h.1, h.2.2.1]
  rw [integral_congr_ae h1]
  have hm := hB.toIsPreBrownianReal.hasLaw_eval 1
  have hc : Continuous fun y : ℝ => Real.arctan (Real.sqrt 2 * y) :=
    Real.continuous_arctan.comp (continuous_const.mul continuous_id)
  unfold cG
  rw [← hm.map_eq, integral_map hm.aemeasurable hc.aestronglyMeasurable]

/-- **The two driver laws differ.** -/
theorem driversDiffer : DriversDiffer := by
  intro hEq
  have hEq' : (stageLaw 2 (wd 1)).map (fun a : Stage => a.W) =
      (stageLaw 2 (wd 2)).map (fun a : Stage => a.W) := hEq
  obtain ⟨e, X, hR, hL⟩ := exists_run (x := 1) zero_le_one
  obtain ⟨e', X', hR', hL'⟩ := exists_run (x := 2) zero_le_two
  have h1 : ∫ ω, psiD 1 (X ω).W ∂e.law = cG := integral_run hR
  have h2 : ∫ ω, psiD 2 (X ω).W ∂e.law = cG := by
    rw [← integral_transfer hL 2, hEq', integral_transfer hL' 2]
    exact integral_run hR'
  obtain ⟨hP, B, -, hae⟩ := run_facts hR
  haveI := hP
  have hm : ∀ y, Measurable fun ω => psiD y (X ω).W := fun y =>
    (measurable_psi y).comp (measurable_stageW.comp hR.1)
  have hint : ∀ y, Integrable (fun ω => psiD y (X ω).W) e.law := fun y =>
    Integrable.mono' (integrable_const (Real.pi / 2)) (hm y).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
  have hlt : ∀ᵐ ω ∂e.law, 0 < psiD 1 (X ω).W - psiD 2 (X ω).W := by
    filter_upwards [hae] with ω h
    obtain ⟨hc, h0, -, hI, hN⟩ := h
    have := fD_lt hc h0 hI hN
    simp only [psiD, StageLaw.reg_eq hc]
    exact sub_pos.2 (Real.arctan_strictMono this)
  have hpos : 0 < ∫ ω, (psiD 1 (X ω).W - psiD 2 (X ω).W) ∂e.law := by
    rw [integral_pos_iff_support_of_nonneg_ae (hlt.mono fun ω h => h.le)
      ((hint 1).sub (hint 2))]
    have hnull : e.law (Function.support fun ω => psiD 1 (X ω).W - psiD 2 (X ω).W)ᶜ = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hlt)
      have h0 : psiD 1 (X ω).W - psiD 2 (X ω).W = 0 :=
        not_not.1 fun h => hω (Function.mem_support.2 h)
      show ¬ (0 < psiD 1 (X ω).W - psiD 2 (X ω).W)
      rw [h0]
      exact lt_irrefl 0
    by_contra hz
    have hz' : e.law (Function.support fun ω => psiD 1 (X ω).W - psiD 2 (X ω).W) = 0 :=
      nonpos_iff_eq_zero.1 (not_lt.1 hz)
    have hu := measure_union_le (μ := e.law)
      (Function.support fun ω => psiD 1 (X ω).W - psiD 2 (X ω).W)
      (Function.support fun ω => psiD 1 (X ω).W - psiD 2 (X ω).W)ᶜ
    rw [Set.union_compl_self, measure_univ, hz', hnull, add_zero] at hu
    exact one_ne_zero (nonpos_iff_eq_zero.1 hu)
  rw [integral_sub (hint 1) (hint 2), h1, h2, sub_self] at hpos
  exact lt_irrefl _ hpos

end IGBlueprint.Lib.N14_3
