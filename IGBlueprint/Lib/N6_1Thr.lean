import IGBlueprint.Lib.N6_1Side
import IGBlueprint.Lib.N6_1Energy

/-!
# Node 6.1: one side of a comparison along a stage, before the entry

Let `a` be a generated stage whose trace has not met the closed balls `(c i, r i)` by a time
`t` before its lifetime, and `g = a.realDriver`. For two lists of marks forming one side of a
comparison (`SideCmp`, positions `≥ 0`):

* `dead_imgs`, `alive_of_center`: the ball dichotomy at a time;
* `thr_msum_eq`: the weights of the marks whose image is at the driver agree (threshold sums);
* `lintegral_dev_le`, `lintegral_sq_le`: the energy of the drift difference
  `∑ ρ/(g − V)` on `(0, t]` is at most `2 K M² δ²` (`M` the total absolute weight).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint InteractingSLE MartChar MartChar.RealFlow

/-! ### The ball dichotomy along a stage -/

section Stage

variable {a : Stage} {n : ℕ} {c r : Fin n → ℝ}

/-- The trace has not met the closed balls by time `t`. -/
def Avoids (a : Stage) (c r : Fin n → ℝ) (t : ℝ≥0) : Prop :=
  ∀ s ≤ t, ∀ i, a.η s ∉ closedBall (c i : ℂ) (r i)

theorem Avoids.mono {t t' : ℝ≥0} (h : Avoids a c r t) (ht : t' ≤ t) : Avoids a c r t' :=
  fun s hs i => h s (hs.trans ht) i

theorem Avoids.real {t : ℝ≥0} (h : Avoids a c r t) (i : Fin n) :
    ∀ s ≤ t, ∀ y ∈ Icc (c i - r i) (c i + r i), a.η s ≠ y := by
  intro s hs y hy he
  apply h s hs i
  rw [he, mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hy.1, hy.2]

theorem realDriver_zero (hW0 : a.W 0 = 0) : a.realDriver 0 = 0 := by
  show a.W (0 : ℝ).toNNReal = 0
  rw [Real.toNNReal_zero]; exact hW0

theorem continuous_realDriver (hW : Continuous a.W) : Continuous a.realDriver :=
  hW.comp continuous_real_toNNReal

/-- **A swallowed center**: the images of `[0, c + r]` agree. -/
theorem dead_imgs (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (hav : Avoids a c r t) {i : Fin n} (hr : 0 < r i) (hrc : r i < c i)
    (hc : ¬ Alive a.realDriver (c i) t) {y y' : ℝ} (hy : y ∈ Icc 0 (c i + r i))
    (hy' : y' ∈ Icc 0 (c i + r i)) :
    rightImg a.realDriver y t = rightImg a.realDriver y' t := by
  have hd := dead_of_not_alive hg hW hW0 ht hr hrc (hav.real i) hc
  exact rightImg_eq_of_dead_on (α := 0) (β := c i + r i) hd hy hy'

/-- **An alive center**: the points within `r / 2` are alive. -/
theorem alive_of_center (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (hav : Avoids a c r t) {i : Fin n} (hr : 0 < r i) (hrc : r i < c i)
    (hc : Alive a.realDriver (c i) t) {y : ℝ} (hy : |y - c i| < r i / 2) :
    Alive a.realDriver y t := by
  have hdisc := alive_disc hg hW hW0 ht hr hrc (fun s hs => hav s hs i) hc
  obtain ⟨u, hu⟩ := hdisc (y : ℂ) (by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hy)
  have hy0 : a.realDriver 0 < y := by
    rw [realDriver_zero hW0]
    have := neg_abs_le (y - c i)
    linarith
  exact N2_6.alive_of_isForwardSol t.2 hy0 hu

theorem lt_rightImg_of_alive (hW : Continuous a.W) {t : ℝ} (ht : 0 ≤ t) {y : ℝ}
    (hy : Alive a.realDriver y t) : a.realDriver t < rightImg a.realDriver y t := by
  rw [rightImg_eq_gImg (continuous_realDriver hW) ht hy]
  exact hy.lt_gImg (continuous_realDriver hW) ⟨ht, le_rfl⟩

end Stage

/-! ### Weighted sums vanishing on every mark -/

theorem msum_eq_zero {l : Marks} {f : ℝ → ℝ} (h : ∀ p ∈ l, f p.1 = 0) : msum l f = 0 := by
  rw [msum_congr (g := fun _ => 0) h]
  simp [msum]

/-! ### Threshold sums -/

section Threshold

variable {a : Stage} {n : ℕ} {c r : Fin n → ℝ} {δ : ℝ} {l₁ l₂ : Marks}

open Classical in
/-- **The threshold sums of one side agree before the entry.** -/
theorem thr_msum_eq (h : SideCmp c r δ l₁ l₂) (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hav : Avoids a c r t) :
    msum l₁ (fun x => if rightImg a.realDriver x t = a.realDriver t then 1 else 0) =
      msum l₂ (fun x => if rightImg a.realDriver x t = a.realDriver t then 1 else 0) := by
  set ψ : ℝ → ℝ := fun x => if rightImg a.realDriver x t = a.realDriver t then 1 else 0 with hψ
  have key : ∀ p, p ∈ l₁ ∨ p ∈ l₂ → ψ p.1 - ψ (cen c r p.1) = 0 := by
    intro p hp
    rcases cen_cases c r p.1 with ⟨i, hi, hx, he⟩ | he
    · rw [he]
      have hri := h.rpos i
      have hrc : r i < c i := by have := h.rlt i; rwa [abs_of_pos hi] at this
      have hconf := h.conf_of_mem hp hx
      by_cases hc : Alive a.realDriver (c i) t
      · have h1 : |p.1 - c i| < r i / 2 := by nlinarith [h.δ4, h.δ0]
        have hpa := alive_of_center hg hW hW0 ht hav hri hrc hc h1
        have hca := alive_of_center hg hW hW0 ht hav hri hrc hc (y := c i) (by simpa using half_pos hri)
        have e1 := lt_rightImg_of_alive hW t.2 hpa
        have e2 := lt_rightImg_of_alive hW t.2 hca
        have n1 : ¬ rightImg a.realDriver p.1 t = a.realDriver t := e1.ne'
        have n2 : ¬ rightImg a.realDriver (c i) t = a.realDriver t := e2.ne'
        simp only [hψ, n1, n2, if_false, sub_self]
      · have e := dead_imgs hg hW hW0 ht hav hri hrc hc (y := p.1) (y' := c i)
          ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith, by linarith⟩
        simp only [hψ, e, sub_self]
    · rw [he, sub_self]
  have hd := h.msum_sub_eq_cen ψ
  rw [msum_eq_zero (f := fun x => ψ x - ψ (cen c r x)) fun p hp => key p (Or.inl hp),
    msum_eq_zero (f := fun x => ψ x - ψ (cen c r x)) fun p hp => key p (Or.inr hp),
    sub_zero] at hd
  linarith

end Threshold

/-! ### Energy of the drift difference -/

/-- The reciprocal gap `(g s − V_s)⁻¹` of the image of `x`. -/
def gapInv (g : ℝ → ℝ) (x s : ℝ) : ℝ := (g s - rightImg g x s)⁻¹

/-- Its deviation from the reciprocal gap of the center of the ball of `x`. -/
def dev {n : ℕ} (g : ℝ → ℝ) (c r : Fin n → ℝ) (x s : ℝ) : ℝ := gapInv g x s - gapInv g (cen c r x) s

/-- The total absolute weight of a list of marks. -/
def absMass (l : Marks) : ℝ := ∑ i : Fin l.length, |(l.get i).2|

theorem absMass_nonneg (l : Marks) : 0 ≤ absMass l := Finset.sum_nonneg fun _ _ => abs_nonneg _

section Energy

variable {a : Stage} {n : ℕ} {c r : Fin n → ℝ} {δ : ℝ} {l₁ l₂ : Marks}

theorem dev_sq_eq (hW : Continuous a.W) {x y s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hx : Alive a.realDriver x t) (hy : Alive a.realDriver y t) :
    ((a.realDriver s - rightImg a.realDriver x s)⁻¹ - (a.realDriver s - rightImg a.realDriver y s)⁻¹) ^ 2
      = (1 / (gImg a.realDriver x s - a.realDriver s) - 1 / (gImg a.realDriver y s - a.realDriver s)) ^ 2 := by
  have hw := continuous_realDriver hW
  rw [rightImg_eq_gImg hw hs (hx.mono hst), rightImg_eq_gImg hw hs (hy.mono hst)]
  rw [show a.realDriver s - gImg a.realDriver x s = -(gImg a.realDriver x s - a.realDriver s) by ring,
    show a.realDriver s - gImg a.realDriver y s = -(gImg a.realDriver y s - a.realDriver s) by ring,
    inv_neg, inv_neg, one_div, one_div]
  ring

/-- **The energy of one mark** against the center of its ball, before the entry. -/
theorem lintegral_dev_le {K : ℝ} (hK : Distortion K) (hK0 : 0 ≤ K) (h : SideCmp c r δ l₁ l₂)
    (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (hav : Avoids a c r t) {x : ℝ} (hx : x ∈ posSet l₁ ∪ posSet l₂) :
    ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (dev a.realDriver c r x s ^ 2) ≤
      ENNReal.ofReal (2 * K * δ ^ 2) := by
  set g := a.realDriver with hgdef
  have hw : Continuous g := continuous_realDriver hW
  rcases cen_cases c r x with ⟨i, hi, hxi, he⟩ | he
  swap
  · have : ∀ s, dev g c r x s = 0 := fun s => by simp [dev, he]
    simp only [this]
    simp
  have hri := h.rpos i
  have hrc : r i < c i := by have := h.rlt i; rwa [abs_of_pos hi] at this
  have hconf : |x - c i| ≤ δ * r i := h.conf x hx i (by rw [abs_le]; constructor <;> linarith [hxi.1, hxi.2])
  have hdevx : ∀ s, dev g c r x s = gapInv g x s - gapInv g (c i) s := fun s => by rw [dev, he]
  -- alive times
  have hb : ∀ t' : ℝ, 0 ≤ t' → t' ≤ t → Alive g (c i) t' →
      ∫⁻ s in Ioc (0 : ℝ) t', ENNReal.ofReal (dev g c r x s ^ 2) ≤ ENNReal.ofReal (2 * K * δ ^ 2) := by
    intro t' ht0 htt hal
    set u : ℝ≥0 := t'.toNNReal with hu
    have hut : (u : ℝ) = t' := Real.coe_toNNReal _ ht0
    have hul : (u : ℝ≥0∞) < a.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 (by
      rw [← NNReal.coe_le_coe, hut]; exact htt)) ht
    have hav' : Avoids a c r u := hav.mono (by rw [← NNReal.coe_le_coe, hut]; exact htt)
    have hal' : Alive g (c i) (u : ℝ) := by rw [hut]; exact hal
    have hdisc := alive_disc hg hW hW0 hul hri hrc (fun s hs => hav' s hs i) hal'
    rw [hut] at hdisc
    have hxa : Alive g x t' := by
      have := alive_of_center hg hW hW0 hul hav' hri hrc hal' (y := x) (by nlinarith [h.δ4, h.δ0])
      rwa [hut] at this
    have hE := energy_pair_le hK hw ht0 (half_pos hri) hdisc
      (by rw [hgdef, realDriver_zero hW0]; linarith) (x := x) (by nlinarith [h.δ4, h.δ0])
    have hbound : K / 2 * ((x - c i) / (r i / 2)) ^ 2 ≤ 2 * K * δ ^ 2 := by
      have h1 : ((x - c i) / (r i / 2)) ^ 2 ≤ (2 * δ) ^ 2 := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        have : (x - c i) ^ 2 ≤ (δ * r i) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hconf 2
        nlinarith
      nlinarith
    set F : ℝ → ℝ := fun s => (1 / (gImg g x s - g s) - 1 / (gImg g (c i) s - g s)) ^ 2 with hF
    have hcf : ∀ {y : ℝ}, Alive g y t' → ContinuousOn (fun s => gImg g y s - g s) (Icc 0 t') :=
      fun {y} hy => (hy.isPosSol hw).1.congr fun s _ => by simp [gImg]
    have hpos : ∀ {y : ℝ}, Alive g y t' → ∀ s ∈ Icc 0 t', gImg g y s - g s ≠ 0 :=
      fun {y} hy s hs => by
        have := hy.cflow_pos hw hs; simp only [gImg, add_sub_cancel_left]; exact this.ne'
    have hFc : ContinuousOn F (Icc 0 t') := by
      refine (((continuousOn_const.div (hcf hxa) (hpos hxa)).sub
        (continuousOn_const.div (hcf hal) (hpos hal)))).pow 2
    have hFi : IntegrableOn F (Ioc 0 t') := (hFc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hcongr : ∫⁻ s in Ioc (0 : ℝ) t', ENNReal.ofReal (dev g c r x s ^ 2) =
        ∫⁻ s in Ioc (0 : ℝ) t', ENNReal.ofReal (F s) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      rw [hdevx, gapInv, gapInv, dev_sq_eq hW hs.1.le hs.2 hxa hal]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hFi
      (Eventually.of_forall fun s => sq_nonneg _), ← intervalIntegral.integral_of_le ht0]
    exact ENNReal.ofReal_le_ofReal (hE.trans hbound)
  -- swallowed times
  have hz : ∀ s : ℝ, 0 ≤ s → s ≤ t → ¬ Alive g (c i) s → dev g c r x s = 0 := by
    intro s hs0 hst hna
    set u : ℝ≥0 := s.toNNReal with hu
    have hus : (u : ℝ) = s := Real.coe_toNNReal _ hs0
    have hul : (u : ℝ≥0∞) < a.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 (by
      rw [← NNReal.coe_le_coe, hus]; exact hst)) ht
    have hav' : Avoids a c r u := hav.mono (by rw [← NNReal.coe_le_coe, hus]; exact hst)
    have hna' : ¬ Alive g (c i) (u : ℝ) := by rw [hus]; exact hna
    have e := dead_imgs hg hW hW0 hul hav' hri hrc hna' (y := x) (y' := c i)
      ⟨by linarith [hxi.1], hxi.2⟩ ⟨by linarith, by linarith⟩
    rw [hus] at e
    rw [hdevx, gapInv, gapInv, e, sub_self]
  -- the last alive time
  set A : Set ℝ := {s | 0 ≤ s ∧ s ≤ t ∧ Alive g (c i) s} with hA
  have h0A : (0 : ℝ) ∈ A := ⟨le_rfl, t.2, alive_zero_iff.2 (by
    rw [hgdef, realDriver_zero hW0]; linarith)⟩
  have hAbdd : BddAbove A := ⟨t, fun s hs => hs.2.1⟩
  set τ := sSup A with hτ
  have hτ0 : 0 ≤ τ := le_csSup hAbdd h0A
  have hτt : τ ≤ t := csSup_le ⟨0, h0A⟩ fun s hs => hs.2.1
  have hsub : Ioc (0 : ℝ) t ⊆ Ioo 0 τ ∪ ({τ} ∪ Ioc τ t) := by
    intro s hs
    rcases lt_trichotomy s τ with h1 | h1 | h1
    · exact Or.inl ⟨hs.1, h1⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨h1, hs.2⟩)
  have hI1 : ∫⁻ s in Ioo (0 : ℝ) τ, ENNReal.ofReal (dev g c r x s ^ 2) ≤
      ENNReal.ofReal (2 * K * δ ^ 2) := by
    have hU : Ioo (0 : ℝ) τ = ⋃ m : ℕ, Ioc 0 (τ - 1 / ((m : ℝ) + 1)) := by
      ext s
      simp only [mem_Ioo, mem_iUnion, mem_Ioc]
      constructor
      · rintro ⟨hs0, hsτ⟩
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hsτ)
        exact ⟨m, hs0, by linarith⟩
      · rintro ⟨m, hs0, hsm⟩
        have : 0 < 1 / ((m : ℝ) + 1) := by positivity
        exact ⟨hs0, by linarith⟩
    rw [hU, setLIntegral_iUnion_of_directed]
    · refine iSup_le fun m => ?_
      set t' := τ - 1 / ((m : ℝ) + 1)
      by_cases hneg : t' < 0
      · rw [Ioc_eq_empty (by linarith), Measure.restrict_empty, lintegral_zero_measure]
        exact bot_le
      · push Not at hneg
        have hlt : t' < τ := sub_lt_self _ (by positivity)
        obtain ⟨b, hbA, hb'⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hlt
        exact hb t' hneg (hlt.le.trans hτt) (hbA.2.2.mono hb'.le)
    · refine Monotone.directed_le fun m m' hmm => Ioc_subset_Ioc_right ?_
      have : (m : ℝ) + 1 ≤ m' + 1 := by exact_mod_cast Nat.add_le_add_right hmm 1
      have := one_div_le_one_div_of_le (by positivity) this
      linarith
  have hI2 : ∫⁻ s in ({τ} : Set ℝ), ENNReal.ofReal (dev g c r x s ^ 2) = 0 :=
    setLIntegral_measure_zero _ _ (Real.volume_singleton)
  have hI3 : ∫⁻ s in Ioc τ (t : ℝ), ENNReal.ofReal (dev g c r x s ^ 2) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) fun s hs => ?_]
    · simp
    · have hsA : s ∉ A := fun hsA => not_le.2 hs.1 (le_csSup hAbdd hsA)
      have hna : ¬ Alive g (c i) s := fun hal => hsA ⟨hτ0.trans hs.1.le, hs.2, hal⟩
      rw [hz s (hτ0.trans hs.1.le) hs.2 hna]
      simp
  calc ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (dev g c r x s ^ 2)
      ≤ ∫⁻ s in Ioo 0 τ ∪ ({τ} ∪ Ioc τ t), ENNReal.ofReal (dev g c r x s ^ 2) := lintegral_mono_set hsub
    _ ≤ (∫⁻ s in Ioo 0 τ, ENNReal.ofReal (dev g c r x s ^ 2)) +
        ((∫⁻ s in ({τ} : Set ℝ), ENNReal.ofReal (dev g c r x s ^ 2)) +
          ∫⁻ s in Ioc τ (t : ℝ), ENNReal.ofReal (dev g c r x s ^ 2)) :=
        (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
    _ ≤ ENNReal.ofReal (2 * K * δ ^ 2) := by rw [hI2, hI3, add_zero, add_zero]; exact hI1

end Energy

/-! ### Cauchy–Schwarz over the marks of both lists -/

/-- `∑ |ρ| d(x)²` over a list. -/
def sqSum (l : Marks) (d : ℝ → ℝ) : ℝ := ∑ i : Fin l.length, |(l.get i).2| * d (l.get i).1 ^ 2

theorem sq_msum_sub_le (l₁ l₂ : Marks) (d : ℝ → ℝ) :
    (msum l₁ d - msum l₂ d) ^ 2 ≤ (absMass l₁ + absMass l₂) * (sqSum l₁ d + sqSum l₂ d) := by
  let rr : Fin l₁.length ⊕ Fin l₂.length → ℝ := Sum.elim (fun i => (l₁.get i).2 * d (l₁.get i).1)
    (fun j => -((l₂.get j).2 * d (l₂.get j).1))
  let ff : Fin l₁.length ⊕ Fin l₂.length → ℝ := Sum.elim (fun i => |(l₁.get i).2|) (fun j => |(l₂.get j).2|)
  let gg : Fin l₁.length ⊕ Fin l₂.length → ℝ := Sum.elim (fun i => |(l₁.get i).2| * d (l₁.get i).1 ^ 2)
    (fun j => |(l₂.get j).2| * d (l₂.get j).1 ^ 2)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin l₁.length ⊕ Fin l₂.length)) (r := rr)
    (f := ff) (g := gg) (fun k _ => by cases k <;> simp [ff, abs_nonneg])
    (fun k _ => by cases k <;> simp [gg] <;> positivity)
    (fun k _ => by
      cases k <;> simp only [rr, ff, gg, Sum.elim_inl, Sum.elim_inr] <;>
      · rw [show ∀ a b : ℝ, |a| * (|a| * b) = a ^ 2 * b from fun a b => by rw [← mul_assoc, ← sq, sq_abs]]
        ring_nf; exact le_rfl)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hcs
  simp only [rr, ff, gg, Sum.elim_inl, Sum.elim_inr] at hcs
  have e : msum l₁ d - msum l₂ d = ∑ i : Fin l₁.length, (l₁.get i).2 * d (l₁.get i).1 +
      ∑ j : Fin l₂.length, -((l₂.get j).2 * d (l₂.get j).1) := by
    rw [Finset.sum_neg_distrib]; rfl
  rw [e]
  exact hcs

section Energy2

variable {a : Stage} {n : ℕ} {c r : Fin n → ℝ} {δ : ℝ} {l₁ l₂ : Marks}

theorem aemeasurable_gapInv (hW : Continuous a.W) (x : ℝ) (t : ℝ) :
    AEMeasurable (fun s => gapInv a.realDriver x s) (volume.restrict (Ioc (0 : ℝ) t)) := by
  have hw := continuous_realDriver hW
  have h1 : AEMeasurable (fun s => rightImg a.realDriver x s) (volume.restrict (Ioc (0 : ℝ) t)) :=
    ((continuousOn_rightImg hw x).mono fun s hs => (show (0 : ℝ) ≤ s from hs.1.le)).aemeasurable
      measurableSet_Ioc
  exact (hw.aemeasurable.sub h1).inv

/-- **The energy of one side**: `∫₀ᵗ (∑ρ/(g − V) − ∑ρ'/(g − V'))² ≤ 2 K M² δ²` before the
entry. -/
theorem lintegral_sq_le {K : ℝ} (hK : Distortion K) (hK0 : 0 ≤ K) (h : SideCmp c r δ l₁ l₂)
    (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (hav : Avoids a c r t) :
    ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ((msum l₁ (fun x => gapInv a.realDriver x s) -
      msum l₂ (fun x => gapInv a.realDriver x s)) ^ 2) ≤
      ENNReal.ofReal ((absMass l₁ + absMass l₂) ^ 2 * (2 * K * δ ^ 2)) := by
  set g := a.realDriver with hgdef
  set M := absMass l₁ + absMass l₂ with hM
  have hM0 : 0 ≤ M := add_nonneg (absMass_nonneg _) (absMass_nonneg _)
  set B := ENNReal.ofReal (2 * K * δ ^ 2) with hB
  set μ := volume.restrict (Ioc (0 : ℝ) t)
  have hdev : ∀ x, AEMeasurable (fun s => dev g c r x s) μ := fun x =>
    (aemeasurable_gapInv hW x t).sub (aemeasurable_gapInv hW (cen c r x) t)
  have hpt : ∀ s, (msum l₁ (fun x => gapInv g x s) - msum l₂ (fun x => gapInv g x s)) ^ 2 ≤
      M * (sqSum l₁ (fun x => dev g c r x s) + sqSum l₂ (fun x => dev g c r x s)) := by
    intro s
    rw [h.msum_sub_eq_cen (fun x => gapInv g x s)]
    exact sq_msum_sub_le l₁ l₂ (fun x => dev g c r x s)
  have hsq : ∀ (l : Marks), (∀ i : Fin l.length, (l.get i).1 ∈ posSet l₁ ∪ posSet l₂) →
      ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (sqSum l (fun x => dev g c r x s)) ≤
        ENNReal.ofReal (absMass l) * B := by
    intro l hl
    have e : ∀ s, ENNReal.ofReal (sqSum l (fun x => dev g c r x s)) =
        ∑ i : Fin l.length, ENNReal.ofReal |(l.get i).2| *
          ENNReal.ofReal (dev g c r (l.get i).1 s ^ 2) := fun s => by
      rw [sqSum, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
      exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (abs_nonneg _)
    simp only [e]
    rw [lintegral_finset_sum' _ fun i _ => ((hdev _).pow_const 2).ennreal_ofReal.const_mul _]
    calc ∑ i : Fin l.length, ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal |(l.get i).2| *
            ENNReal.ofReal (dev g c r (l.get i).1 s ^ 2)
        = ∑ i : Fin l.length, ENNReal.ofReal |(l.get i).2| *
            ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (dev g c r (l.get i).1 s ^ 2) :=
          Finset.sum_congr rfl fun i _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∑ i : Fin l.length, ENNReal.ofReal |(l.get i).2| * B :=
          Finset.sum_le_sum fun i _ => by
            gcongr
            exact lintegral_dev_le hK hK0 h hg hW hW0 ht hav (hl i)
      _ = ENNReal.ofReal (absMass l) * B := by
          rw [← Finset.sum_mul, absMass, ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
  have hl₁ : ∀ i : Fin l₁.length, (l₁.get i).1 ∈ posSet l₁ ∪ posSet l₂ := fun i =>
    mem_posSet_union (Or.inl (List.get_mem _ _))
  have hl₂ : ∀ i : Fin l₂.length, (l₂.get i).1 ∈ posSet l₁ ∪ posSet l₂ := fun i =>
    mem_posSet_union (Or.inr (List.get_mem _ _))
  have hnn : ∀ (l : Marks) s, 0 ≤ sqSum l (fun x => dev g c r x s) := fun l s =>
    Finset.sum_nonneg fun i _ => by positivity
  calc ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ((msum l₁ (fun x => gapInv g x s) -
        msum l₂ (fun x => gapInv g x s)) ^ 2)
      ≤ ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal M *
          (ENNReal.ofReal (sqSum l₁ (fun x => dev g c r x s)) +
            ENNReal.ofReal (sqSum l₂ (fun x => dev g c r x s))) := by
        refine lintegral_mono fun s => ?_
        rw [← ENNReal.ofReal_add (hnn _ _) (hnn _ _), ← ENNReal.ofReal_mul hM0]
        exact ENNReal.ofReal_le_ofReal (hpt s)
    _ = ENNReal.ofReal M * ((∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (sqSum l₁ (fun x => dev g c r x s))) +
          ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (sqSum l₂ (fun x => dev g c r x s))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left']
        refine AEMeasurable.ennreal_ofReal ?_
        exact Finset.aemeasurable_fun_sum _ fun i _ => ((hdev _).pow_const 2).const_mul _
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal (absMass l₁) * B + ENNReal.ofReal (absMass l₂) * B) :=
        by gcongr
           · exact hsq l₁ hl₁
           · exact hsq l₂ hl₂
    _ = ENNReal.ofReal (M ^ 2 * (2 * K * δ ^ 2)) := by
        rw [← add_mul, ← ENNReal.ofReal_add (absMass_nonneg _) (absMass_nonneg _), ← mul_assoc,
          ← ENNReal.ofReal_mul hM0, hB, ← ENNReal.ofReal_mul (by positivity), ← hM]
        congr 1
        ring

end Energy2

end IGBlueprint.Lib.N6_1
