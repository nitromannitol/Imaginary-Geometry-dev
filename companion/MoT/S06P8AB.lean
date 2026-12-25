import MoT.S06P8AA
import MoT.S06P1BO2L
import MoT.S04B2H
import MoT.S04L3C
import MoT.SRO3A
import MoT.Sk06Def

/-!
# 6.P8a, part B: the beads which reach a level, seen from the first hit

`ν = beadMeasure γ c`, `c > 0`. Almost every bead is read from its two halves `half` and its maximum `peak` (`ae_shape`). So "reaches `ρ`" is the Borel
set `level γ ρ` up to a null set, `recenter ρ` agrees there with a Borel map `atHit`, and the image of `ν` on `level γ ρ` is `e^{-cρ}` times `hitLaw`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P8A

open Anc6 Sk06 S04B2

variable {γ c : ℝ}

theorem measurable_mode_at {X : Type} [MeasurableSpace X] (x : ℝ) {K : X → Fld quantumStrip} (hK : Measurable K) :
    Measurable fun h => S06O2.mode 0 (K h) x := by
  have h1 : Measurable fun h => (K h, x) := hK.prodMk measurable_const
  have h2 := (S06O2.measurable_mode 0).comp h1
  exact h2

/-- The radial path of a field given on the half-plane. -/
def rad (γ : ℝ) (h : HField) : ℝ → ℝ := S06O2.mode 0 (toStrip γ h)

/-- Its value at `0`; for a bead the maximum. -/
def peak (γ : ℝ) (h : HField) : ℝ := rad γ h 0

/-- The two halves of the radial path, turned over: `t ↦ a(0) - a(s t)`, `s = ± 1`. -/
def half (γ s : ℝ) (h : HField) : HalfPath :=
  if S06O2.ModeGood (toStrip γ h) then Lev.toC fun t => rad γ h 0 - rad γ h (s * t) else 0

/-- The beads whose maximum is at least `ρ`. -/
def level (γ ρ : ℝ) : Set HField := {h | ρ ≤ peak γ h}

theorem measurable_rad (γ x : ℝ) : Measurable fun h => rad γ h x :=
  measurable_mode_at x (measurable_toStrip γ)

theorem measurable_peak (γ : ℝ) : Measurable (peak γ) := measurable_rad γ 0

theorem measurableSet_level (γ ρ : ℝ) : MeasurableSet (level γ ρ) := measurableSet_le measurable_const (measurable_peak γ)

theorem half_apply {γ : ℝ} {h : HField} (hh : S06O2.ModeGood (toStrip γ h)) (s : ℝ) (t : ℝ≥0) :
    half γ s h t = rad γ h 0 - rad γ h (s * t) := by
  have hc : Continuous fun t : ℝ≥0 => rad γ h 0 - rad γ h (s * t) :=
    continuous_const.sub ((hh.continuous 0).comp (continuous_const.mul NNReal.continuous_coe))
  unfold half
  rw [ite_eq_left hh]
  unfold Lev.toC
  rw [dite_eq_left hc]; rfl

theorem measurable_half (γ s : ℝ) : Measurable (half γ s) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have hG : MeasurableSet {h | S06O2.ModeGood (toStrip γ h)} := measurable_toStrip γ S06O2.measurableSet_modeGood
  have e : (fun h => half γ s h t) = {h | S06O2.ModeGood (toStrip γ h)}.indicator fun h => rad γ h 0 - rad γ h (s * t) := by
    funext h
    by_cases hh : S06O2.ModeGood (toStrip γ h)
    · rw [half_apply hh, indicator_of_mem (show h ∈ {h | S06O2.ModeGood (toStrip γ h)} from hh)]
    · rw [indicator_of_notMem (show h ∉ {h | S06O2.ModeGood (toStrip γ h)} from hh)]
      unfold half; rw [ite_eq_right hh]; rfl
  rw [e]
  exact ((measurable_rad γ 0).sub (measurable_rad γ _)).indicator hG

/-- On good fields the radial path is made of its halves. -/
theorem rad_eq {h : HField} (hh : S06O2.ModeGood (toStrip γ h)) : rad γ h = two (peak γ h) (half γ 1 h, half γ (-1) h) := by
  have h0 : ∀ s, half γ s h 0 = 0 := fun s => by rw [half_apply hh]; simp
  funext x
  rcases le_total 0 x with hx | hx
  · rw [two_right (h0 _) hx, half_apply hh, Real.coe_toNNReal x hx, one_mul, peak, sub_sub_cancel]
  · rw [two_left (h0 _) hx, half_apply hh, Real.coe_toNNReal (-x) (by linarith), neg_one_mul, neg_neg, peak, sub_sub_cancel]

/-! ## The sample -/

/-- The sample space of one bead with its maximum. -/
abbrev beadSample (c : ℝ) : Measure ((TwoSided × HField) × ℝ) := (fieldSample hWin latH).prod (maxInt 2 c)

theorem aemeasurable_bead (γ c : ℝ) : AEMeasurable (beadOf γ c 2) (beadSample c) := SRO3.aemeasurable_beadOf latH γ (by norm_num) c

/-- Almost every sample is good. -/
theorem ae_sample (c : ℝ) : ∀ᵐ q ∂beadSample c, S06O2.GoodTwo q.1.1 ∧ GoodLat q.1.2 := by
  have h1 : ∀ᵐ p ∂fieldSample hWin latH, S06O2.GoodTwo p.1 := Measure.quasiMeasurePreserving_fst.ae S06O2.ae_goodTwo
  have h2 : ∀ᵐ p ∂fieldSample hWin latH, GoodLat p.2 := Measure.quasiMeasurePreserving_snd.ae (S06O2.ae_lateral.and S06P1B.lateral_mode_zero)
  exact Measure.quasiMeasurePreserving_fst.ae (h1.and h2)

/-- The radial path of a good sample. -/
theorem rad_bead (γ c : ℝ) {q : (TwoSided × HField) × ℝ} (h1 : S06O2.GoodTwo q.1.1) (h2 : GoodLat q.1.2) :
    S06O2.ModeGood (toStrip γ (beadOf γ c 2 q)) ∧ rad γ (beadOf γ c 2 q) = exc 2 c (q.1.1, q.2) := by
  have hX : S06O2.GoodPath (exc 2 c (q.1.1, q.2)) := by
    obtain ⟨h3, C, hC, h4⟩ := S06O2.hat_good c h1
    refine ⟨continuous_const.add h3, |q.2| + C, by positivity, fun x => (abs_add_le _ _).trans ?_⟩
    have : 1 ≤ (1 + |x|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg x])
    have := h4 x
    have := abs_nonneg q.2
    show |q.2| + |hat 2 c q.1.1 x| ≤ _
    nlinarith
  exact mode_rad γ hX h2

/-- The halves and the maximum of a bead. -/
def shape (γ : ℝ) (h : HField) : (HalfPath × HalfPath) × ℝ := ((half γ (-1) h, half γ 1 h), peak γ h)

theorem measurable_shape (γ : ℝ) : Measurable (shape γ) :=
  ((measurable_half γ _).prodMk (measurable_half γ _)).prodMk (measurable_peak γ)

theorem shape_bead (γ c : ℝ) {q : (TwoSided × HField) × ℝ} (h1 : S06O2.GoodTwo q.1.1) (h2 : GoodLat q.1.2) :
    shape γ (beadOf γ c 2 q) = (hv 2 c q.1.1, q.2) := by
  obtain ⟨h3, h4⟩ := rad_bead γ c h1 h2
  have z1 : cp 2 c q.1.1.2.1 0 = 0 := (S06O2.condPos_good (v := 2) (d := c) (by norm_num) h1.2.1).1
  have z2 : cp 2 c q.1.1.2.2 0 = 0 := (S06O2.condPos_good (v := 2) (d := c) (by norm_num) h1.2.2).1
  have e : rad γ (beadOf γ c 2 q) = two q.2 (cp 2 c q.1.1.2.2, cp 2 c q.1.1.2.1) := h4.trans (exc_eq z1 z2)
  have e0 : rad γ (beadOf γ c 2 q) 0 = q.2 := by rw [e, two_right z1 le_rfl, Real.toNNReal_zero, z2, sub_zero]
  refine Prod.ext (Prod.ext ?_ ?_) e0
  · ext t
    show half γ (-1) _ t = cp 2 c q.1.1.2.1 t
    rw [half_apply h3, e0, e, two_left z2 (by have := t.2; linarith), show -(-1 * (t : ℝ)) = t by ring, Real.toNNReal_coe]; ring
  · ext t
    show half γ 1 _ t = cp 2 c q.1.1.2.2 t
    rw [half_apply h3, e0, e, two_right z1 (by have := t.2; linarith), one_mul, Real.toNNReal_coe]; ring

/-- The law of the shape: two independent halves and the maximum. -/
theorem mp_shape (γ c : ℝ) :
    MeasurePreserving (shape γ) (beadMeasure γ c) (((Lev.condPosLaw 2 c).prod (Lev.condPosLaw 2 c)).prod (maxInt 2 c)) := by
  refine ⟨measurable_shape γ, ?_⟩
  have h1 : MeasurePreserving (fun p : TwoSided × HField => hv 2 c p.1) (fieldSample hWin latH) ((Lev.condPosLaw 2 c).prod (Lev.condPosLaw 2 c)) :=
    (mp_hv 2 c).comp measurePreserving_fst
  have h2 := h1.prod (MeasurePreserving.id (maxInt 2 c))
  rw [beadMeasure, AEMeasurable.map_map_of_aemeasurable (measurable_shape γ).aemeasurable (aemeasurable_bead γ c), ← h2.map_eq]
  exact Measure.map_congr ((ae_sample c).mono fun q hq => shape_bead γ c hq.1 hq.2)

/-- **The shape of almost every bead.** -/
theorem ae_shape (γ : ℝ) (hc : 0 < c) (ρ : ℝ) : ∀ᵐ h ∂beadMeasure γ c, S06O2.ModeGood (toStrip γ h) ∧
    (∀ a : ℝ, 0 < a → GoodHalf a (half γ (-1) h)) ∧ GoodHalf 1 (half γ 1 h) ∧ peak γ h ≠ ρ := by
  have h1 := ae_goodHalf (v := 2) two_pos hc
  have h2 : ∀ᵐ m ∂maxInt 2 c, m ≠ ρ := withDensity_absolutelyContinuous _ _ (Measure.ae_ne volume ρ)
  have q := (mp_shape γ c).quasiMeasurePreserving
  filter_upwards [S06O2.ae_modeGood_bead γ c, q.ae (Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae h1)),
    q.ae (Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae h1)), q.ae (Measure.quasiMeasurePreserving_snd.ae h2)]
    with h a1 a2 a3 a4 using ⟨a1, a2, a3 1 one_pos, a4⟩

/-- The bead seen from the first hit of `ρ`, as a Borel function. -/
def atHit (γ ρ : ℝ) (h : HField) : Fld quantumStrip := slide (-(Lev.lastVisit (half γ (-1) h) (peak γ h - ρ) : ℝ)) (toStrip γ h)

theorem measurable_atHit (γ ρ : ℝ) : Measurable (atHit γ ρ) := by
  have h1 : Measurable fun h => (half γ (-1) h, peak γ h - ρ) := (measurable_half γ _).prodMk ((measurable_peak γ).sub_const ρ)
  exact S06O3.measurable_slide.comp ((measurable_toStrip γ).prodMk (measurable_coe_nnreal_real.comp (S04L3.measurable_lv.comp h1)).neg)

/-- **Reaching a level, and the first-hit chart**, for almost every bead. -/
theorem ae_reaches (γ : ℝ) (hc : 0 < c) (ρ : ℝ) : ∀ᵐ h ∂beadMeasure γ c, (h ∈ level γ ρ ↔ Reaches γ ρ h) ∧
    (h ∈ level γ ρ → recenter ρ (toStrip γ h) = atHit γ ρ h) := by
  filter_upwards [ae_shape γ hc ρ] with h ⟨h1, h2, h3, h4⟩
  have hm : mode 0 (toStrip γ h) = rad γ h := S06O3.mode_eq h1 0
  have hnn : ∀ {a : ℝ} {x : HalfPath}, GoodHalf a x → ∀ t, 0 ≤ x t := fun hx t => by
    rcases eq_or_ne t 0 with rfl | ht
    · exact hx.zero.ge
    · exact (hx.pos t (pos_iff_ne_zero.2 ht)).le
  refine ⟨⟨fun h5 => ⟨0, by rw [hm]; exact h5⟩, fun ⟨x, hx⟩ => ?_⟩, fun h5 => ?_⟩
  · rw [hm, rad_eq h1] at hx
    have a1 := hnn h3 x.toNNReal
    have a2 := hnn (h2 1 one_pos) (-x).toNNReal
    have hx' : ρ ≤ peak γ h - half γ 1 h x.toNNReal - half γ (-1) h (-x).toNNReal := hx
    show ρ ≤ peak γ h
    linarith
  · have h6 : ρ < peak γ h := lt_of_le_of_ne h5 (Ne.symm h4)
    have h7 := (first_hit_path (h2 (peak γ h - ρ) (by linarith)) h3.zero).1
    unfold recenter atHit
    congr 1
    rw [hm, rad_eq h1]
    exact h7

end MoT.S06P8A
