import IGBlueprint.Lib.N27_3FinPairDef
import IGBlueprint.Lib.N28_2FinFine
import InteractingSLE.Spec.Supplement.G12LowAe

/-!
# K6, part A.1: the logarithmic observable for a low cumulative weight

For a right mark `x_k` and a passive mark `x_j > x_k` put `o = V^k - W`, `e = V^j - V^k`, `Y = log (o/e)`. When the
cumulative weight up to `x_k` is `S ≤ κ/2 - 4`, the function `H(Y) = log (1 + log (1 + e^Y))` is, under the
one-mark reference, a supermartingale whose drift also absorbs the drift difference of the actual word. This file
contains the calculus of `H` and the Ito generator of the observable (after `G12LowObs`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

namespace IGBlueprint.Lib.N27_3K6

open InteractingSLE InteractingSLE.Supp7 InteractingSLE.Supp7.G12Low
open InteractingSLE.Supp7.G12 (GCoord gDriftLin gDriftLin₀ g12Dens rhoY)

/-! ### The function `H` -/

/-- `H(Y) = log (1 + log (1 + e^Y))`. -/
def hH (Y : ℝ) : ℝ := Real.log (1 + Real.log (1 + Real.exp Y))

/-- `H'`. -/
def hH1 (Y : ℝ) : ℝ := Real.exp Y / (1 + Real.exp Y) / (1 + Real.log (1 + Real.exp Y))

/-- `H''`. -/
def hH2 (Y : ℝ) : ℝ :=
  Real.exp Y / (1 + Real.exp Y) ^ 2 / (1 + Real.log (1 + Real.exp Y)) - hH1 Y ^ 2

theorem one_add_exp_pos (Y : ℝ) : 0 < 1 + Real.exp Y := by positivity

theorem log_one_add_exp_pos (Y : ℝ) : 0 < Real.log (1 + Real.exp Y) :=
  Real.log_pos (by linarith [Real.exp_pos Y])

theorem hH_den_pos (Y : ℝ) : 0 < 1 + Real.log (1 + Real.exp Y) := by
  linarith [log_one_add_exp_pos Y]

theorem hH_nonneg (Y : ℝ) : 0 ≤ hH Y := Real.log_nonneg (by linarith [log_one_add_exp_pos Y])

theorem hH1_nonneg (Y : ℝ) : 0 ≤ hH1 Y :=
  div_nonneg (div_nonneg (Real.exp_pos Y).le (one_add_exp_pos Y).le) (hH_den_pos Y).le

theorem hasDerivAt_log_one_add_exp (Y : ℝ) :
    HasDerivAt (fun y => Real.log (1 + Real.exp y)) (Real.exp Y / (1 + Real.exp Y)) Y :=
  ((Real.hasDerivAt_exp Y).const_add 1).log (one_add_exp_pos Y).ne'

theorem hasDerivAt_hH (Y : ℝ) : HasDerivAt hH (hH1 Y) Y :=
  ((hasDerivAt_log_one_add_exp Y).const_add 1).log (hH_den_pos Y).ne'

theorem hasDerivAt_hH1 (Y : ℝ) : HasDerivAt hH1 (hH2 Y) Y := by
  have h1 : HasDerivAt (fun y => Real.exp y / (1 + Real.exp y))
      ((Real.exp Y * (1 + Real.exp Y) - Real.exp Y * Real.exp Y) / (1 + Real.exp Y) ^ 2) Y :=
    (Real.hasDerivAt_exp Y).div ((Real.hasDerivAt_exp Y).const_add 1) (one_add_exp_pos Y).ne'
  have h2 := h1.div ((hasDerivAt_log_one_add_exp Y).const_add 1) (hH_den_pos Y).ne'
  refine h2.congr_deriv ?_
  have a := (one_add_exp_pos Y).ne'
  have b := (hH_den_pos Y).ne'
  unfold hH2 hH1
  field_simp
  ring

theorem contDiff_hH {n : WithTop ℕ∞} : ContDiff ℝ n hH := by
  have h1 : ContDiff ℝ n fun y : ℝ => Real.log (1 + Real.exp y) :=
    (contDiff_const.add Real.contDiff_exp).log fun y => (one_add_exp_pos y).ne'
  exact (contDiff_const.add h1).log fun y => (hH_den_pos y).ne'

theorem continuous_hH1 : Continuous hH1 :=
  continuous_iff_continuousAt.2 fun Y => (hasDerivAt_hH1 Y).continuousAt

theorem continuous_hH2 : Continuous hH2 := by
  unfold hH2
  have h1 : Continuous fun y : ℝ => 1 + Real.exp y := by fun_prop
  have h2 : Continuous fun y : ℝ => 1 + Real.log (1 + Real.exp y) :=
    continuous_const.add (h1.log fun y => (one_add_exp_pos y).ne')
  exact ((Real.continuous_exp.div (h1.pow 2) fun y => pow_ne_zero 2 (one_add_exp_pos y).ne').div h2
    fun y => (hH_den_pos y).ne').sub (continuous_hH1.pow 2)

/-- `H` is increasing. -/
theorem hH_mono : Monotone hH := fun a b hab => by
  unfold hH
  have h1 : 1 + Real.exp a ≤ 1 + Real.exp b := by linarith [Real.exp_le_exp.2 hab]
  have h2 := Real.log_le_log (one_add_exp_pos a) h1
  exact Real.log_le_log (hH_den_pos a) (by linarith)

/-- **The generator bound**: `(κ/2) H'' + b H' ≤ -(κ/2) H'²` when `b₊ ≤ 0`, `b₊ - b₋ = 2` and `κ ≤ 4`. -/
theorem gen_hH_le {κ bm bp : ℝ} (hκ4 : κ ≤ 4) (hbp : bp ≤ 0) (hd : bp - bm = 2) (Y : ℝ) :
    κ / 2 * hH2 Y + lowDrift bm bp Y * hH1 Y ≤ -(κ / 2) * hH1 Y ^ 2 := by
  have a := one_add_exp_pos Y
  have c := hH_den_pos Y
  have hb : lowDrift bm bp Y = bp - 2 / (1 + Real.exp Y) := by
    unfold lowDrift
    have e : bm = bp - 2 := by linarith
    have h1 : 1 + Real.exp (-Y) ≠ 0 := by positivity
    rw [e, Real.exp_neg]
    have h2 := (Real.exp_pos Y).ne'
    field_simp
    ring
  rw [hb]
  set E := Real.exp Y with hE
  have hE0 : 0 < E := Real.exp_pos Y
  set L := 1 + Real.log (1 + E) with hL
  have h1 : hH1 Y = E / (1 + E) / L := rfl
  have h2 : hH2 Y = E / (1 + E) ^ 2 / L - hH1 Y ^ 2 := rfl
  have h3 : 2 / (1 + E) * hH1 Y = 2 * (E / (1 + E) ^ 2 / L) := by
    rw [h1]; field_simp
  have h4 : 0 ≤ E / (1 + E) ^ 2 / L := by positivity
  have h5 : bp * hH1 Y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hbp (hH1_nonneg Y)
  rw [h2, sub_mul, h3]
  nlinarith

/-! ### The observable -/

variable {nL nR : ℕ}

/-- **The observable** `H(log o - log e)`. -/
def hObs (κ : ℝ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (k j₀ : Fin nR)
    (p : GCoord nL nR × ℝ) : ℝ :=
  hH (Real.log (lowO κ xL xR ρL ρR k p) - Real.log (lowE k j₀ p))

variable (κ : ℝ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (k j₀ : Fin nR)

theorem contDiffOn_hObs {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (hObs κ xL xR ρL ρR k j₀) (lowRegion κ xL xR ρL ρR k j₀) := by
  have h1 : ContDiffOn ℝ n (fun p => Real.log (lowO κ xL xR ρL ρR k p) - Real.log (lowE k j₀ p))
      (lowRegion κ xL xR ρL ρR k j₀) :=
    ((contDiff_lowO κ xL xR ρL ρR k).contDiffOn.log fun p hp => hp.1.ne').sub
      ((contDiff_lowE k j₀).contDiffOn.log fun p hp => hp.2.ne')
  exact contDiff_hH.comp_contDiffOn h1

theorem contDiffAt_hObs {n : WithTop ℕ∞} {p : GCoord nL nR × ℝ} (hp : p ∈ lowRegion κ xL xR ρL ρR k j₀) :
    ContDiffAt ℝ n (hObs κ xL xR ρL ρR k j₀) p :=
  (contDiffOn_hObs κ xL xR ρL ρR k j₀).contDiffAt ((isOpen_lowRegion κ xL xR ρL ρR k j₀).mem_nhds hp)

theorem partialFst_hObs {p : GCoord nL nR × ℝ} (hp : p ∈ lowRegion κ xL xR ρL ρR k j₀) (v : GCoord nL nR) :
    Ito.partialFst (hObs κ xL xR ρL ρR k j₀) p v =
      hH1 (Real.log (lowO κ xL xR ρL ρR k p) - Real.log (lowE k j₀ p)) *
        ((v.2.1 k - gDriftLin₀ ρL ρR v) / lowO κ xL xR ρL ρR k p - (v.2.1 j₀ - v.2.1 k) / lowE k j₀ p) := by
  have hd : DifferentiableAt ℝ (hObs κ xL xR ρL ρR k j₀) p :=
    (contDiffAt_hObs κ xL xR ρL ρR k j₀ (n := 1) hp).differentiableAt (by norm_num)
  refine Ito.partialFst_eq_of_hasDerivAt hd ?_
  set o := lowO κ xL xR ρL ρR k p
  set e := lowE k j₀ p
  have hline : (fun t : ℝ => hObs κ xL xR ρL ρR k j₀ (p.1 + t • v, p.2)) = fun t =>
      hH (Real.log (o + t * (v.2.1 k - gDriftLin₀ ρL ρR v)) - Real.log (e + t * (v.2.1 j₀ - v.2.1 k))) := by
    funext t
    simp only [hObs, lowO, lowE, o, e, gDriftLin_add_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 2
    · congr 1; ring
    · congr 1; ring
  rw [hline]
  set d := v.2.1 k - gDriftLin₀ ρL ρR v
  set d' := v.2.1 j₀ - v.2.1 k
  have hin : HasDerivAt (fun t : ℝ => Real.log (o + t * d) - Real.log (e + t * d')) (d / o - d' / e) 0 :=
    (G12.hasDerivAt_log_add_mul hp.1.ne').sub (G12.hasDerivAt_log_add_mul hp.2.ne')
  have h := (hasDerivAt_hH (Real.log (o + 0 * d) - Real.log (e + 0 * d'))).comp 0 hin
  simp only [zero_mul, add_zero] at h
  exact h

theorem hasDerivAt_hObs_snd {p : GCoord nL nR × ℝ} (hp : p ∈ lowRegion κ xL xR ρL ρR k j₀) :
    HasDerivAt (fun y : ℝ => hObs κ xL xR ρL ρR k j₀ (p.1, y))
      (hH1 (Real.log (lowO κ xL xR ρL ρR k p) - Real.log (lowE k j₀ p)) *
        (-Real.sqrt κ / lowO κ xL xR ρL ρR k p)) p.2 := by
  have h1 : HasDerivAt (fun y : ℝ => lowO κ xL xR ρL ρR k (p.1, y)) (-(Real.sqrt κ * 1)) p.2 := by
    exact (((hasDerivAt_id' p.2).const_mul (Real.sqrt κ)).add_const (gDriftLin xL xR ρL ρR p.1)).const_sub
      (p.1.2.1 k)
  have h2 : HasDerivAt (fun y : ℝ => Real.log (lowO κ xL xR ρL ρR k (p.1, y)) - Real.log (lowE k j₀ (p.1, y)))
      (-(Real.sqrt κ * 1) / lowO κ xL xR ρL ρR k p) p.2 := by
    have := (h1.log (by simpa using hp.1.ne')).sub_const (Real.log (lowE k j₀ p))
    simpa only [lowE] using this
  have h := (hasDerivAt_hH _).comp p.2 h2
  refine h.congr_deriv ?_
  simp only [mul_one, neg_div]

theorem partialSnd_hObs {p : GCoord nL nR × ℝ} (hp : p ∈ lowRegion κ xL xR ρL ρR k j₀) :
    Ito.partialSnd (hObs κ xL xR ρL ρR k j₀) p =
      hH1 (Real.log (lowO κ xL xR ρL ρR k p) - Real.log (lowE k j₀ p)) *
        (-Real.sqrt κ / lowO κ xL xR ρL ρR k p) :=
  Ito.partialSnd_eq_of_hasDerivAt ((contDiffAt_hObs κ xL xR ρL ρR k j₀ (n := 1) hp).differentiableAt
    (by norm_num)) (hasDerivAt_hObs_snd κ xL xR ρL ρR k j₀ hp)

theorem partialSndSnd_hObs (hκ : 0 ≤ κ) {p : GCoord nL nR × ℝ} (hp : p ∈ lowRegion κ xL xR ρL ρR k j₀) :
    Ito.partialSndSnd (hObs κ xL xR ρL ρR k j₀) p =
      κ * (hH2 (Real.log (lowO κ xL xR ρL ρR k p) - Real.log (lowE k j₀ p)) -
        hH1 (Real.log (lowO κ xL xR ρL ρR k p) - Real.log (lowE k j₀ p))) / lowO κ xL xR ρL ρR k p ^ 2 := by
  set c := p.1.2.1 k - gDriftLin xL xR ρL ρR p.1 with hc
  set e := lowE k j₀ p with he
  have hline : ContinuousAt (fun y : ℝ => ((p.1, y) : GCoord nL nR × ℝ)) p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hev : ∀ᶠ y in 𝓝 p.2, ((p.1, y) : GCoord nL nR × ℝ) ∈ lowRegion κ xL xR ρL ρR k j₀ :=
    hline.eventually ((isOpen_lowRegion κ xL xR ρL ρR k j₀).mem_nhds (by simpa using hp))
  have ho : ∀ y : ℝ, lowO κ xL xR ρL ρR k (p.1, y) = c - Real.sqrt κ * y := fun y => by
    simp only [lowO, hc]; ring
  have heq : ∀ y : ℝ, lowE k j₀ (p.1, y) = e := fun y => rfl
  set g : ℝ → ℝ := fun y => hH1 (Real.log (c - Real.sqrt κ * y) - Real.log e) *
    (-Real.sqrt κ / (c - Real.sqrt κ * y)) with hg
  have hop : lowO κ xL xR ρL ρR k p = c - Real.sqrt κ * p.2 := by rw [← ho]
  have hne : c - Real.sqrt κ * p.2 ≠ 0 := by rw [← hop]; exact hp.1.ne'
  refine Ito.partialSndSnd_eq_of_hasDerivAt (contDiffAt_hObs κ xL xR ρL ρR k j₀ hp) (g := g)
    (hev.mono fun y hy => ?_) ?_
  · rw [partialSnd_hObs κ xL xR ρL ρR k j₀ hy, ho, heq]
  · have h1 : HasDerivAt (fun y : ℝ => c - Real.sqrt κ * y) (-(Real.sqrt κ * 1)) p.2 :=
      ((hasDerivAt_id p.2).const_mul (Real.sqrt κ)).const_sub c
    have hY : HasDerivAt (fun y : ℝ => Real.log (c - Real.sqrt κ * y) - Real.log e)
        (-(Real.sqrt κ * 1) / (c - Real.sqrt κ * p.2)) p.2 := (h1.log hne).sub_const _
    have hA := (hasDerivAt_hH1 _).comp p.2 hY
    have hB : HasDerivAt (fun y : ℝ => -Real.sqrt κ / (c - Real.sqrt κ * y))
        (-(-(-(Real.sqrt κ * 1)) / (c - Real.sqrt κ * p.2) ^ 2) * Real.sqrt κ) p.2 := by
      have := (h1.inv hne).const_mul (-Real.sqrt κ)
      refine this.congr_deriv ?_
      ring
    have h := hA.mul hB
    refine h.congr_deriv ?_
    rw [hop]
    have hs : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ
    simp only [Function.comp_apply]
    field_simp
    rw [hs]
    ring

/-- **The Ito generator of the observable.** -/
theorem itoGen_hObs (hκ : 0 ≤ κ) {p : GCoord nL nR × ℝ} (hp : p ∈ lowRegion κ xL xR ρL ρR k j₀)
    (v : GCoord nL nR) :
    Ito.itoGen (hObs κ xL xR ρL ρR k j₀) p v =
      hH1 (Real.log (lowO κ xL xR ρL ρR k p) - Real.log (lowE k j₀ p)) *
        ((v.2.1 k - gDriftLin₀ ρL ρR v) / lowO κ xL xR ρL ρR k p - (v.2.1 j₀ - v.2.1 k) / lowE k j₀ p) +
      1 / 2 * (κ * (hH2 (Real.log (lowO κ xL xR ρL ρR k p) - Real.log (lowE k j₀ p)) -
        hH1 (Real.log (lowO κ xL xR ρL ρR k p) - Real.log (lowE k j₀ p))) / lowO κ xL xR ρL ρR k p ^ 2) := by
  rw [Ito.itoGen, partialFst_hObs κ xL xR ρL ρR k j₀ hp, partialSndSnd_hObs κ xL xR ρL ρR k j₀ hκ hp]

/-- **The generator along the density**: `((κ/2) H'' + b H')(Y)/o² - H'(Y) D/o`. -/
theorem itoGen_hObs_dens (hκ : 0 ≤ κ) (S : ℝ) {vL : Fin nL → ℝ} {vR : Fin nR → ℝ} {T b w : ℝ}
    (hw : w = Real.sqrt κ * b + gDriftLin xL xR ρL ρR (vL, vR, T)) (ho : 0 < vR k - w)
    (he : 0 < vR j₀ - vR k) (hgrp : ∀ j, xR j = xR j₀ → vR j = vR j₀) :
    Ito.itoGen (hObs κ xL xR ρL ρR k j₀) ((vL, vR, T), b) (g12Dens j₀ w vL vR) =
      (κ / 2 * hH2 (Real.log (vR k - w) - Real.log (vR j₀ - vR k)) +
        lowDrift (lowBm κ S) (lowBp κ S (rhoY xR ρR j₀)) (Real.log (vR k - w) - Real.log (vR j₀ - vR k)) *
          hH1 (Real.log (vR k - w) - Real.log (vR j₀ - vR k))) / (vR k - w) ^ 2 -
        hH1 (Real.log (vR k - w) - Real.log (vR j₀ - vR k)) *
          ((∑ i, ρL i / (w - vL i)) + ∑ j, (ρR j - lowRefW xR ρR k j₀ S j) / (w - vR j)) / (vR k - w) := by
  have hO : lowO κ xL xR ρL ρR k ((vL, vR, T), b) = vR k - w := by simp only [lowO, hw]
  have hE : lowE k j₀ (((vL, vR, T), b) : GCoord nL nR × ℝ) = vR j₀ - vR k := rfl
  have hp : (((vL, vR, T), b) : GCoord nL nR × ℝ) ∈ lowRegion κ xL xR ρL ρR k j₀ := by
    refine ⟨?_, ?_⟩
    · rw [hO]; exact ho
    · rw [hE]; exact he
  rw [itoGen_hObs κ xL xR ρL ρR k j₀ hκ hp, hO, hE, gDriftLin₀_g12Dens]
  have hsub : ∑ j, (ρR j - lowRefW xR ρR k j₀ S j) / (w - vR j) =
      (∑ j, ρR j / (w - vR j)) - (S / (w - vR k) + rhoY xR ρR j₀ / (w - vR j₀)) := by
    rw [← sum_lowRefW_div xR ρR k j₀ S hgrp, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => sub_div _ _ _
  rw [hsub]
  simp only [g12Dens]
  have ho' : vR k - w ≠ 0 := ho.ne'
  have he' : vR j₀ - vR k ≠ 0 := he.ne'
  have hu' : vR j₀ - w ≠ 0 := by linarith
  have hwk : w - vR k ≠ 0 := by linarith
  have hwj : w - vR j₀ ≠ 0 := by linarith
  have hexp : Real.exp (-(Real.log (vR k - w) - Real.log (vR j₀ - vR k))) = (vR j₀ - vR k) / (vR k - w) := by
    rw [neg_sub, Real.exp_sub, Real.exp_log he, Real.exp_log ho]
  unfold lowDrift lowBm lowBp
  rw [hexp]
  have hd : 1 + (vR j₀ - vR k) / (vR k - w) ≠ 0 := by
    have : 0 < (vR j₀ - vR k) / (vR k - w) := div_pos he ho
    linarith
  field_simp
  ring

/-- **The drift of the observable is at most `D²/κ`**, `D` the drift difference to the one-mark reference. -/
theorem itoGen_hObs_le (hκ : 0 < κ) (hκ4 : κ ≤ 4) {S : ℝ} (hS : S ≤ κ / 2 - 4) (hρ : rhoY xR ρR j₀ = 0)
    {vL : Fin nL → ℝ} {vR : Fin nR → ℝ} {T b w : ℝ}
    (hw : w = Real.sqrt κ * b + gDriftLin xL xR ρL ρR (vL, vR, T)) (ho : 0 < vR k - w)
    (he : 0 < vR j₀ - vR k) (hgrp : ∀ j, xR j = xR j₀ → vR j = vR j₀) :
    Ito.itoGen (hObs κ xL xR ρL ρR k j₀) ((vL, vR, T), b) (g12Dens j₀ w vL vR) ≤
      ((∑ i, ρL i / (w - vL i)) + ∑ j, (ρR j - lowRefW xR ρR k j₀ S j) / (w - vR j)) ^ 2 / κ := by
  rw [itoGen_hObs_dens κ xL xR ρL ρR k j₀ hκ.le S hw ho he hgrp]
  set D := (∑ i, ρL i / (w - vL i)) + ∑ j, (ρR j - lowRefW xR ρR k j₀ S j) / (w - vR j)
  set o := vR k - w
  set Y := Real.log o - Real.log (vR j₀ - vR k)
  have h1 := gen_hH_le (κ := κ) (bm := lowBm κ S) (bp := lowBp κ S (rhoY xR ρR j₀)) hκ4
    (by rw [hρ]; unfold lowBp; linarith) (by rw [hρ]; unfold lowBm lowBp; ring) Y
  have ho2 : 0 < o ^ 2 := by positivity
  have h2 := div_le_div_of_nonneg_right h1 ho2.le
  have h3 : -(κ / 2) * hH1 Y ^ 2 / o ^ 2 - hH1 Y * D / o ≤ D ^ 2 / κ := by
    have e : D ^ 2 / κ - (-(κ / 2) * hH1 Y ^ 2 / o ^ 2 - hH1 Y * D / o) =
        ((κ * (hH1 Y / o) + D) ^ 2 + D ^ 2) / (2 * κ) := by
      field_simp
      ring
    have : 0 ≤ ((κ * (hH1 Y / o) + D) ^ 2 + D ^ 2) / (2 * κ) := by positivity
    linarith
  linarith

end IGBlueprint.Lib.N27_3K6
