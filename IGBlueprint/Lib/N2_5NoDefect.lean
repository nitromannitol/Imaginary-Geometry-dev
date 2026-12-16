import IGBlueprint.Lib.N2_5Every
import InteractingSLE.Spec.Sec7.PhaseSelFullEntr
import InteractingSLE.Spec.Sec7.PhaseSelAdaptCont
import InteractingSLE.Spec.Sec7.SideHeightGeom
import InteractingSLE.Spec.Coupling.AnnounceLifetime
import InteractingSLE.Spec.Ito.FiltrationBasic

/-!
# Node 2.5: the seed image has no singular motion

`seedNoDefect : SeedNoDefectStatement`. Route:

* the lifetime has an announcing sequence `Tₙ < ζ` of stopping times of the usual augmentation
  (`Coupling.exists_isAnnouncingSeq`); restrict to a full-measure good set (`OnGood`) on which the
  path conditions hold, `Tₙ < ζ` and the `Tₙ` exhaust `[0, ζ)`;
* for one stopping time `σ < ζ` (`ae_seed_before`), freeze the driver after `σ`
  (`gp W ζ σ ω s = W (s ∧ σ)`, continuous on `ℝ`) and take the geometric images of the frozen driver
  as global force paths: `rightImg (gp) (Fin.cons 0 xR j)` on the right (index `0` is the seed
  `0⁺`, weight `0`), `−rightImg (−gp) (−xL i)` on the left. Before `σ` these are the force
  coordinates (`Sec7.SideHeight.vR_eq_rightImg_frozenDrive`, `vL_eq_neg_rightImg_frozenDrive`) and
  the seed image; for all times they are adapted (`MartChar.measurable_rightImg_realPath` of the
  stopped driver), force paths, ordered, merge (`rightImg_eq_of_eq`) and left and right never meet
  the driver together (`rightImg_add_rightImg_neg_ge`);
* Leo's `Sec7.PhaseSelFull.ae_forceDefect_right_eq_zero_before` (with `ς = σ`) then kills the
  defect of the seed before `σ`; the colliding weights are those of the word, which stay `≠ −2`
  before `ζ` (`not_threshold`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_5

open InteractingSLE InteractingSLE.MartChar.RealFlow

/-! ### Deterministic facts on geometric images -/

theorem merge_img {g : ℝ → ℝ} (hg : Continuous g) {x x' : ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (h : rightImg g x s = rightImg g x' s) : rightImg g x t = rightImg g x' t := by
  rcases lt_trichotomy x x' with hlt | rfl | hgt
  · exact rightImg_eq_of_eq hg s.coe_nonneg (NNReal.coe_le_coe.2 hst) hlt h
  · rfl
  · exact (rightImg_eq_of_eq hg s.coe_nonneg (NNReal.coe_le_coe.2 hst) hgt h.symm).symm

theorem sep_img {g : ℝ → ℝ} (hg : Continuous g) {x x' : ℝ} {t : ℝ≥0} (ht : 0 < t)
    (hL : -rightImg (fun s => -g s) x' t = g t) : rightImg g x t ≠ g t := by
  have h := rightImg_add_rightImg_neg_ge hg x x' t.coe_nonneg
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 (by exact_mod_cast ht)
  intro h'
  linarith

theorem mono_cons {n : ℕ} {x : Fin n → ℝ} (hm : Monotone x) (h0 : ∀ i, 0 ≤ x i) :
    Monotone (Fin.cons (0 : ℝ) x : Fin (n + 1) → ℝ) := by
  intro i j hij
  induction j using Fin.cases with
  | zero =>
    have : i = 0 := Fin.le_zero_iff.1 hij
    subst this
    exact le_rfl
  | succ j =>
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact h0 j
    | succ i =>
      simp only [Fin.cons_succ]
      exact hm (Fin.succ_le_succ_iff.1 hij)

/-! ### The driver before `ζ`, and frozen after a time -/

section Frozen

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The driver on `{t < ζ}`, and `0` elsewhere. -/
def wo (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) : ℝ≥0 → Ω → ℝ :=
  fun t ω => if (t : ℝ≥0∞) < ζ ω then W t ω else 0

/-- The driver frozen after `σ`, read on `ℝ`. -/
def gp (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (σ : Ω → ℝ≥0) (ω : Ω) : ℝ → ℝ :=
  fun s => wo W ζ (min s.toNNReal (σ ω)) ω

/-- Its reflection. -/
def gn (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (σ : Ω → ℝ≥0) (ω : Ω) : ℝ → ℝ :=
  fun s => -gp W ζ σ ω s

theorem measurable_wo {𝓖 : Filtration ℝ≥0 mΩ} {ζ : Ω → ℝ≥0∞} {W : ℝ≥0 → Ω → ℝ}
    (hW : AdaptedBefore 𝓖 ζ W) (t : ℝ≥0) : Measurable[𝓖 t] (wo W ζ t) := by
  intro A hA
  have hE : MeasurableSet[𝓖 t] {ω | (t : ℝ≥0∞) < ζ ω} := by
    simpa using hW t univ MeasurableSet.univ
  have e : wo W ζ t ⁻¹' A = {ω | (t : ℝ≥0∞) < ζ ω}.ite
      {ω | (t : ℝ≥0∞) < ζ ω ∧ W t ω ∈ A} {ω | (0 : ℝ) ∈ A} := by
    ext ω
    show wo W ζ t ω ∈ A ↔
      (((t : ℝ≥0∞) < ζ ω ∧ W t ω ∈ A) ∧ (t : ℝ≥0∞) < ζ ω) ∨
        ((0 : ℝ) ∈ A ∧ ¬ (t : ℝ≥0∞) < ζ ω)
    by_cases h : (t : ℝ≥0∞) < ζ ω
    · have hf : wo W ζ t ω = W t ω := by simp only [wo, h, ↓reduceIte]
      rw [hf]
      constructor
      · intro hx
        exact Or.inl ⟨⟨h, hx⟩, h⟩
      · rintro (⟨⟨_, hx⟩, _⟩ | ⟨_, hn⟩)
        · exact hx
        · exact absurd h hn
    · have hf : wo W ζ t ω = 0 := by simp only [wo, h, ↓reduceIte]
      rw [hf]
      constructor
      · intro hx
        exact Or.inr ⟨hx, h⟩
      · rintro (⟨_, hn⟩ | ⟨hx, _⟩)
        · exact absurd hn h
        · exact hx
  rw [e]
  exact hE.ite (hW t A hA) (MeasurableSet.const _)

theorem continuousOn_wo {ζ : Ω → ℝ≥0∞} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : ContinuousOn (fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω}) {σ : ℝ≥0}
    (hσ : (σ : ℝ≥0∞) < ζ ω) : ContinuousOn (fun t => wo W ζ t ω) (Iic σ) := by
  have hsub : Iic σ ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) hσ
  refine (hc.mono hsub).congr fun s hs => ?_
  have h : (s : ℝ≥0∞) < ζ ω := hsub hs
  simp only [wo, h, ↓reduceIte]

theorem continuous_gp {ζ : Ω → ℝ≥0∞} {W : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {ω : Ω}
    (hc : ContinuousOn (fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω})
    (hσ : (σ ω : ℝ≥0∞) < ζ ω) : Continuous (gp W ζ σ ω) :=
  (continuousOn_wo hc hσ).comp_continuous (continuous_real_toNNReal.min continuous_const)
    fun _ => mem_Iic.2 (min_le_right _ _)

end Frozen

/-! ### No defect before a stopping time below the lifetime -/

/-- **The seed image has no defect before a stopping time `σ < ζ`**, on an evolution whose path
conditions hold for every `ω`. -/
theorem ae_seed_before {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓖 : Filtration ℝ≥0 mΩ} {κ : ℝ} (hκ : 0 < κ) {nL nR : ℕ}
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    (hord : IsOrderedForceWord xL xR) {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hB : IsFilteredBrownianReal 𝓖 B P) (hWa : AdaptedBefore 𝓖 ζ W)
    (hall : ∀ ω, IsIntegratedSLEPath κ xL xR ρL ρR (fun t => W t ω) (fun i t => VL i t ω)
      (fun i t => VR i t ω) (fun t => B t ω) (ζ ω))
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓖 fun ω => (σ ω : WithTop ℝ≥0))
    (hσζ : ∀ ω, (σ ω : ℝ≥0∞) < ζ ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ σ ω → seedImg (fun s => W s ω) t =
      ∫ s in (0 : ℝ)..t, 2 / (seedImg (fun s => W s ω) s.toNNReal - W s.toNNReal ω) := by
  -- the frozen driver
  have hgpv : ∀ ω (r : ℝ), r.toNNReal ≤ σ ω → gp W ζ σ ω r = W r.toNNReal ω := by
    intro ω r hr
    have hlt : (r.toNNReal : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr) (hσζ ω)
    simp only [gp, wo, min_eq_left hr, hlt, ↓reduceIte]
  have hrepW : ∀ ω (u : ℝ≥0), u ≤ σ ω → gp W ζ σ ω u = W u ω := by
    intro ω u hu
    have h := hgpv ω u (by rw [Real.toNNReal_coe]; exact hu)
    rwa [Real.toNNReal_coe] at h
  have hgpc : ∀ ω, Continuous (gp W ζ σ ω) := fun ω => continuous_gp (hall ω).2.2.2.1 (hσζ ω)
  have hgnc : ∀ ω, Continuous (gn W ζ σ ω) := fun ω => (hgpc ω).neg
  have hgp0 : ∀ ω, gp W ζ σ ω 0 = 0 := fun ω => by
    rw [hgpv ω 0 (by simp), Real.toNNReal_zero]
    exact (hall ω).1
  -- the coordinates before `σ` are geometric images of the frozen driver
  have hTσ : ∀ ω, ENNReal.ofReal (σ ω : ℝ) < ζ ω := fun ω => by
    rw [ENNReal.ofReal_coe_nnreal]
    exact hσζ ω
  have hrep0 : ∀ ω (u : ℝ≥0), u ≤ σ ω →
      seedImg (fun s => W s ω) u = rightImg (gp W ζ σ ω) 0 u := by
    intro ω u hu
    show rightImg (frz (fun s => W s ω) u) 0 u = _
    refine Supp8.GB6.rightImg_congr (hgpc ω) u.coe_nonneg fun r hr => ?_
    have h1 : r.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.2 hr.2
    rw [frz_eq h1, hgpv ω r (h1.trans hu)]
  have hrepR : ∀ ω (u : ℝ≥0), u ≤ σ ω → ∀ j, rightImg (gp W ζ σ ω) (xR j) u = VR j u ω := by
    intro ω u hu j
    have h1 := Sec7.SideHeight.vR_eq_rightImg_frozenDrive (hall ω) (hTσ ω)
      (NNReal.coe_le_coe.2 hu) j
    have h2 : rightImg (frozenDrive (fun t => W t ω) (σ ω)) (xR j) u =
        rightImg (gp W ζ σ ω) (xR j) u :=
      Supp8.GB6.rightImg_congr (hgpc ω) u.coe_nonneg fun r hr => by
        have hr' : r ∈ Icc (0 : ℝ) (σ ω) := ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.2 hu)⟩
        rw [frozenDrive_eq hr', hgpv ω r (Real.toNNReal_le_iff_le_coe.2 hr'.2)]
    have h3 : VR j u ω = rightImg (frozenDrive (fun t => W t ω) (σ ω)) (xR j) u := h1
    rw [h3, h2]
  have hrepL : ∀ ω (u : ℝ≥0), u ≤ σ ω →
      ∀ i, -rightImg (gn W ζ σ ω) (-xL i) u = VL i u ω := by
    intro ω u hu i
    have h1 := Sec7.SideHeight.vL_eq_neg_rightImg_frozenDrive (hall ω) (hTσ ω)
      (NNReal.coe_le_coe.2 hu) i
    have h2 : rightImg (fun s => -frozenDrive (fun t => W t ω) (σ ω) s) (-xL i) u =
        rightImg (gn W ζ σ ω) (-xL i) u :=
      Supp8.GB6.rightImg_congr (hgnc ω) u.coe_nonneg fun r hr => by
        have hr' : r ∈ Icc (0 : ℝ) (σ ω) := ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.2 hu)⟩
        show -frozenDrive (fun t => W t ω) ((σ ω : ℝ≥0) : ℝ) r = -gp W ζ σ ω r
        rw [frozenDrive_eq hr', hgpv ω r (Real.toNNReal_le_iff_le_coe.2 hr'.2)]
    have h3 : VL i u ω = -rightImg (fun s => -frozenDrive (fun t => W t ω) (σ ω) s) (-xL i) u :=
      h1
    rw [h3, h2]
  -- measurability of the stopped driver
  have hwoA : StronglyAdapted 𝓖 (wo W ζ) := fun t => (measurable_wo hWa t).stronglyMeasurable
  have hwoc : ∀ ω, ContinuousOn (wo W ζ · ω) (Iic (σ ω)) := fun ω =>
    continuousOn_wo (hall ω).2.2.2.1 (hσζ ω)
  have hY : ∀ t, Measurable[𝓖 t] (fun ω => wo W ζ (min t (σ ω)) ω) := fun t =>
    Sec7.PhaseSelAdapt.measurable_stopped_value hσ hwoA hwoc t
  have hYc : ∀ ω, Continuous fun t => wo W ζ (min t (σ ω)) ω := fun ω =>
    (hwoc ω).comp_continuous (continuous_id.min continuous_const) fun _ =>
      mem_Iic.2 (min_le_right _ _)
  have hYn : ∀ t, Measurable[𝓖 t] (fun ω => -wo W ζ (min t (σ ω)) ω) := fun t => (hY t).neg
  have hYnc : ∀ ω, Continuous fun t => -wo W ζ (min t (σ ω)) ω := fun ω => (hYc ω).neg
  -- the hypotheses of Leo's no-defect lemma
  have hxc : Monotone (Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) := mono_cons hord.2.2.1 hord.2.2.2
  have hβ := LocalTime.isFilteredPreBrownian_of_isFilteredBrownianReal hB
  have hW : ∀ (t : ℝ≥0) (ω : Ω), (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) →
      gp W ζ σ ω t = Real.sqrt κ * B t ω - (1 / 2) * ((∑ i, ρL i * (-rightImg (gn W ζ σ ω)
        (-xL i) t - xL i)) + ∑ j, (Fin.cons (0 : ℝ) ρR : Fin (nR + 1) → ℝ) j *
          (rightImg (gp W ζ σ ω) ((Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) j) t -
            (Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) j)) := by
    intro t ω htς
    have ht : t ≤ σ ω := WithTop.coe_le_coe.1 htς
    have htζ : (t : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) (hσζ ω)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hweq, hvLeq, hvReq, -, -, -, -, -⟩ := hall ω
    rw [hrepW ω t ht, Fin.sum_univ_succ]
    simp only [hrepL ω t ht, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add, hrepR ω t ht]
    have hL : ∀ i, ∫ s in (0 : ℝ)..t, ρL i / (W s.toNNReal ω - VL i s.toNNReal ω) =
        -(1 / 2) * (ρL i * (VL i t ω - xL i)) := fun i => by
      have e : VL i t ω = xL i + ∫ s in (0 : ℝ)..t, 2 / (VL i s.toNNReal ω - W s.toNNReal ω) :=
        hvLeq t htζ i
      have h2 : ∫ s in (0 : ℝ)..t, ρL i / (W s.toNNReal ω - VL i s.toNNReal ω) =
          -(ρL i / 2) * ∫ s in (0 : ℝ)..t, 2 / (VL i s.toNNReal ω - W s.toNNReal ω) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => ?_
        show ρL i / (W s.toNNReal ω - VL i s.toNNReal ω) =
          -(ρL i / 2) * (2 / (VL i s.toNNReal ω - W s.toNNReal ω))
        rw [two_div_sub]
        ring
      rw [h2, e]
      ring
    have hR : ∀ i, ∫ s in (0 : ℝ)..t, ρR i / (W s.toNNReal ω - VR i s.toNNReal ω) =
        -(1 / 2) * (ρR i * (VR i t ω - xR i)) := fun i => by
      have e : VR i t ω = xR i + ∫ s in (0 : ℝ)..t, 2 / (VR i s.toNNReal ω - W s.toNNReal ω) :=
        hvReq t htζ i
      have h2 : ∫ s in (0 : ℝ)..t, ρR i / (W s.toNNReal ω - VR i s.toNNReal ω) =
          -(ρR i / 2) * ∫ s in (0 : ℝ)..t, 2 / (VR i s.toNNReal ω - W s.toNNReal ω) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => ?_
        show ρR i / (W s.toNNReal ω - VR i s.toNNReal ω) =
          -(ρR i / 2) * (2 / (VR i s.toNNReal ω - W s.toNNReal ω))
        rw [two_div_sub]
        ring
      rw [h2, e]
      ring
    have hw : W t ω = Real.sqrt κ * B t ω
        + (∑ i, ∫ s in (0 : ℝ)..t, ρL i / (W s.toNNReal ω - VL i s.toNNReal ω))
        + (∑ i, ∫ s in (0 : ℝ)..t, ρR i / (W s.toNNReal ω - VR i s.toNNReal ω)) := hweq t htζ
    simp only [hL, hR, ← Finset.mul_sum] at hw
    linarith
  have hWc : ∀ ω, Continuous fun t : ℝ≥0 => gp W ζ σ ω t := fun ω =>
    (hgpc ω).comp NNReal.continuous_coe
  have hWa' : StronglyAdapted 𝓖 (fun (t : ℝ≥0) ω => gp W ζ σ ω t) := fun t => by
    show StronglyMeasurable[𝓖 t] (fun ω => gp W ζ σ ω t)
    have e : (fun ω => gp W ζ σ ω t) = fun ω => wo W ζ (min t (σ ω)) ω := by
      funext ω
      simp only [gp, Real.toNNReal_coe]
    rw [e]
    exact (hY t).stronglyMeasurable
  have hVLa : ∀ i, StronglyAdapted 𝓖 (fun (t : ℝ≥0) ω => -rightImg (gn W ζ σ ω) (-xL i) t) :=
    fun i t => (MartChar.measurable_rightImg_realPath (𝓕 := 𝓖)
      (W := fun t ω => -wo W ζ (min t (σ ω)) ω) hYn hYnc (-xL i) t).neg.stronglyMeasurable
  have hVRa : ∀ j, StronglyAdapted 𝓖 (fun (t : ℝ≥0) ω =>
      rightImg (gp W ζ σ ω) ((Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) j) t) :=
    fun j t => (MartChar.measurable_rightImg_realPath (𝓕 := 𝓖)
      (W := fun t ω => wo W ζ (min t (σ ω)) ω) hY hYc _ t).stronglyMeasurable
  have hpL : ∀ ω i, MartChar.IsForcePath (fun t : ℝ≥0 => gp W ζ σ ω t)
      (fun t : ℝ≥0 => -rightImg (gn W ζ σ ω) (-xL i) t) := fun ω i => by
    have h := (MartChar.isForcePath_rightImg (hgnc ω) (-xL i)).neg
    simp only [gn, neg_neg] at h
    exact h
  have hpR : ∀ ω j, MartChar.IsForcePath (fun t : ℝ≥0 => gp W ζ σ ω t)
      (fun t : ℝ≥0 => rightImg (gp W ζ σ ω) ((Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) j) t) :=
    fun ω j => MartChar.isForcePath_rightImg (hgpc ω) _
  have hordR : ∀ ω (t : ℝ≥0) j, gp W ζ σ ω t ≤
      rightImg (gp W ζ σ ω) ((Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) j) t :=
    fun ω t j => le_rightImg (hgpc ω) _ t.coe_nonneg
  have hantiL : ∀ ω i, Antitone fun t : ℝ≥0 => -rightImg (gn W ζ σ ω) (-xL i) t :=
    fun ω i a b hab => neg_le_neg (rightImg_mono_time (hgnc ω) _ a.coe_nonneg
      (NNReal.coe_le_coe.2 hab))
  have hmonoR : ∀ ω j, Monotone fun t : ℝ≥0 =>
      rightImg (gp W ζ σ ω) ((Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) j) t :=
    fun ω j a b hab => rightImg_mono_time (hgpc ω) _ a.coe_nonneg (NNReal.coe_le_coe.2 hab)
  have hmergeR : ∀ ω i j (s t : ℝ≥0), s ≤ t →
      rightImg (gp W ζ σ ω) ((Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) i) s =
        rightImg (gp W ζ σ ω) ((Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) j) s →
      rightImg (gp W ζ σ ω) ((Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) i) t =
        rightImg (gp W ζ σ ω) ((Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) j) t :=
    fun ω i j s t hst h => merge_img (hgpc ω) hst h
  have hidxR : ∀ ω (t : ℝ≥0), Monotone fun j =>
      rightImg (gp W ζ σ ω) ((Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) j) t :=
    fun ω t i j hij => rightImg_mono_index (hgpc ω) t.coe_nonneg (hxc hij)
  have hsep : ∀ ω (t : ℝ≥0), 0 < t → ∀ i j,
      -rightImg (gn W ζ σ ω) (-xL i) t = gp W ζ σ ω t →
      rightImg (gp W ζ σ ω) ((Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) j) t ≠ gp W ζ σ ω t :=
    fun ω t ht i j hL => sep_img (g := gp W ζ σ ω) (hgpc ω) ht hL
  have h := Sec7.PhaseSelFull.ae_forceDefect_right_eq_zero_before (P := P) (𝓕 := 𝓖) (β := B)
    (ρL := ρL) (ρR := (Fin.cons (0 : ℝ) ρR : Fin (nR + 1) → ℝ)) (xL := fun _ => xL)
    (xR := fun _ => (Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ)) (W := fun t ω => gp W ζ σ ω t)
    (VL := fun i t ω => -rightImg (gn W ζ σ ω) (-xL i) t)
    (VR := fun j t ω => rightImg (gp W ζ σ ω) ((Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) j) t)
    (Real.sqrt_pos.2 hκ).ne' hβ hσ hW hWc hWa' hVLa hVRa hpL hpR hordR hantiL hmonoR hmergeR
    hidxR hsep
  -- the colliding weights before `σ` are those of the word
  have hcol : ∀ ω (u : ℝ≥0), 0 < u → u ≤ σ ω →
      Sec7.Aux117.ColliderNe (Fin.cons (0 : ℝ) ρR : Fin (nR + 1) → ℝ)
        (fun t => gp W ζ σ ω t)
        (fun j t => rightImg (gp W ζ σ ω) ((Fin.cons (0 : ℝ) xR : Fin (nR + 1) → ℝ) j) t) u := by
    intro ω u _ hu
    have huζ : (u : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) (hσζ ω)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnt, -, -⟩ := hall ω
    unfold Sec7.Aux117.ColliderNe
    intro heq
    rw [Finset.sum_filter, Fin.sum_univ_succ] at heq
    simp only [Fin.cons_zero, Fin.cons_succ, ite_self, zero_add, hrepR ω u hu,
      hrepW ω u hu] at heq
    rw [← Finset.sum_filter] at heq
    refine hnt u huζ (Or.inr (le_of_eq ?_))
    convert heq
  filter_upwards [h] with ω hω t ht
  have hd := hω t (WithTop.coe_le_coe.2 ht) (fun u hu0 hut => hcol ω u hu0 (hut.trans ht)) 0
  simp only [MartChar.forceDefect, Fin.cons_zero, NNReal.coe_zero] at hd
  have hz : rightImg (gp W ζ σ ω) 0 0 = 0 := rightImg_zero (hgpc ω) (hgp0 ω) le_rfl
  rw [hrep0 ω t ht]
  have hi : ∫ s in (0 : ℝ)..t, 2 / (seedImg (fun s => W s ω) s.toNNReal - W s.toNNReal ω) =
      ∫ s in (0 : ℝ)..t, 2 / (rightImg (gp W ζ σ ω) 0 (s.toNNReal : ℝ) -
        gp W ζ σ ω (s.toNNReal : ℝ)) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    have hst : s.toNNReal ≤ σ ω := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht
    simp only [hrep0 ω _ hst, hrepW ω _ hst]
  rw [hi]
  linarith

/-! ### The statement -/

/-- **`SeedNoDefectStatement`**: the seed image of an integrated evolution has no singular motion
before the lifetime. -/
theorem seedNoDefect : SeedNoDefectStatement := by
  intro κ hκ nL nR xL xR ρL ρR hord _ Ω mΩ P _ 𝓕 W VL VR B ζ hE
  by_cases h0 : ForceWord.ThresholdCondition ρL ρR 0 xL xR
  · -- the lifetime is `0`
    filter_upwards [hE.2.2.2.2] with ω hp t ht
    exfalso
    obtain ⟨hw0, hvL0, hvR0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnt, -, -⟩ := hp
    have h0ζ : ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (by simp) ht
    apply hnt 0 h0ζ
    have e1 : (fun i => VL i 0 ω) = xL := funext hvL0
    have e2 : (fun i => VR i 0 ω) = xR := funext hvR0
    have e0 : W 0 ω = 0 := hw0
    convert h0 using 1
    all_goals first | exact e0 | exact e1 | exact e2
  · have hE' := Ito.isIntegratedSLEEvolution_usualAugmentation hE
    obtain ⟨T, hT⟩ := Coupling.exists_isAnnouncingSeq hE hκ h0
    unfold Coupling.IsAnnouncingSeq at hT
    obtain ⟨hTst, -, hTζ, hTex⟩ := hT
    have hgood : ∀ᵐ ω ∂P, IsIntegratedSLEPath κ xL xR ρL ρR (fun t => W t ω)
        (fun i t => VL i t ω) (fun i t => VR i t ω) (fun t => B t ω) (ζ ω) ∧
        (∀ n, (T n ω : ℝ≥0∞) < ζ ω) ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∃ n, t ≤ T n ω := by
      filter_upwards [hE.2.2.2.2, ae_all_iff.2 hTζ, hTex] with ω h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨G, hG, hPG, hGp⟩ := OnGood.exists_good hgood
    haveI := OnGood.isProbabilityMeasure_onG hG hPG
    have hE2 := OnGood.evolution_onG hG hPG hE'
    have hcore : ∀ n : ℕ, ∀ᵐ x ∂OnGood.onG P G, ∀ t : ℝ≥0, t ≤ T n x.1 →
        seedImg (fun s => W s x.1) t =
          ∫ s in (0 : ℝ)..t, 2 / (seedImg (fun s => W s x.1) s.toNNReal - W s.toNNReal x.1) :=
      fun n => ae_seed_before (P := OnGood.onG P G) (𝓖 := OnGood.filt (usualAugmentation 𝓕 P) G)
        hκ hord (W := fun t x => W t x.1) (VL := fun i t x => VL i t x.1)
        (VR := fun i t x => VR i t x.1) (B := fun t x => B t x.1) (ζ := fun x => ζ x.1)
        hE2.1 hE2.2.1 (fun x => (hGp x.1 x.2).1) (σ := fun x => T n x.1)
        (OnGood.isStoppingTime_filt (hTst n)) (fun x => (hGp x.1 x.2).2.1 n)
    have hfin : ∀ᵐ x ∂OnGood.onG P G, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ x.1 →
        seedImg (fun s => W s x.1) t =
          ∫ s in (0 : ℝ)..t, 2 / (seedImg (fun s => W s x.1) s.toNNReal - W s.toNNReal x.1) := by
      filter_upwards [ae_all_iff.2 hcore] with x hx t ht
      obtain ⟨n, hn⟩ := (hGp x.1 x.2).2.2 t ht
      exact hx n t hn
    exact (OnGood.ae_onG_iff hG hPG (p := fun ω => ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
      seedImg (fun s => W s ω) t =
        ∫ s in (0 : ℝ)..t, 2 / (seedImg (fun s => W s ω) s.toNNReal - W s.toNNReal ω))).1 hfin

end IGBlueprint.Lib.N2_5

