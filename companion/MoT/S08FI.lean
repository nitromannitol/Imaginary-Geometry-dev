import MoT.S08FC
import MoT.S08FF
import MoT.S08BF

/-!
# Piece 8f, part I: the future curve in the half-plane, read from the driver

`p : C(ℝ≥0, ℝ × ℝ)` is the path of the driving point and the force point, both minus the driving point at the start.
* `tauH p`: the first contact; `drvH p`: the driver, stopped there; `invH p r`: the inverse map at the time `r`;
* `eH p`: the curve of the driver with the time scaled by `tauH p`, with its limits at the times `0` and `1`; `VH p`: the force point at the start.
They are Borel, and `readH` says what they are if `p` agrees with the driver of the chord after `v` up to the end of the excursion.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint IGBlueprint.Lib
open QuantumZipper (fwdMap fwdMapInv fwdHull)
open scoped Real NNReal

namespace MoT.S08F
open Anc8 S08A S08E S08B

/-- The gap, zero exactly at the contacts. -/
def gapH (p : C(ℝ≥0, ℝ × ℝ)) : C(ℝ≥0, ℝ) := ⟨fun s => (p s).2 - (p s).1, by fun_prop⟩

/-- The first contact. -/
def tauH (p : C(ℝ≥0, ℝ × ℝ)) : ℝ≥0 := hit (gapH p)

/-- The driver from zero, stopped at the first contact. -/
def drvH (p : C(ℝ≥0, ℝ × ℝ)) (t : ℝ≥0) : ℝ := (p (min t (tauH p))).1 - (p 0).1

/-- The inverse map at the time `r`. -/
def invH (p : C(ℝ≥0, ℝ × ℝ)) (r : ℝ≥0) (z : ℂ) : ℂ := fwdMapInv (fun x : ℝ => drvH p x.toNNReal) (r : ℝ) (if 0 < z.im then z else Complex.I)

/-- The curve of the driver. -/
def tipH (p : C(ℝ≥0, ℝ × ℝ)) (t : ℝ≥0) : ℂ := limUnder atTop fun j : ℕ => invH p t (((1 / ((j : ℝ) + 1) : ℝ) : ℂ) * Complex.I)

/-- The values of the curve with the time scaled to `[0, 1]`. -/
def valH (p : C(ℝ≥0, ℝ × ℝ)) (θ : ℝ≥0) : ℂ :=
  if θ = 0 then 0 else if θ < 1 then tipH p (θ * tauH p) else limUnder atTop fun m => tipH p (sm m * tauH p)

/-- The curve with the time scaled to `[0, 1]`. -/
def eH (p : C(ℝ≥0, ℝ × ℝ)) : C(ℝ≥0, ℂ) := mkP (valH p)

/-- The force point at the start. -/
def VH (p : C(ℝ≥0, ℝ × ℝ)) : ℂ := ((p 0).2 : ℂ)

theorem measurable_tauH : Measurable tauH := by
  refine measurable_hit.comp (ContinuousMap.measurable_iff_eval.2 fun s => ?_)
  exact (measurable_snd.comp (measurable_ev s)).sub (measurable_fst.comp (measurable_ev s))

theorem continuous_drvH (p : C(ℝ≥0, ℝ × ℝ)) : Continuous (drvH p) :=
  ((continuous_fst.comp p.continuous).comp (continuous_id.min continuous_const)).sub continuous_const

theorem drvH_zero (p : C(ℝ≥0, ℝ × ℝ)) : drvH p 0 = 0 := by
  rw [drvH, min_eq_left (show (0 : ℝ≥0) ≤ _ from bot_le), sub_self]

theorem measurable_drvH (t : ℝ≥0) : Measurable fun p => drvH p t :=
  (measurable_fst.comp (measurable_at measurable_ev (measurable_const.min measurable_tauH))).sub (measurable_fst.comp (measurable_ev 0))

theorem measurable_invH : Measurable fun x : C(ℝ≥0, ℝ × ℝ) × (ℝ≥0 × ℂ) => invH x.1 x.2.1 x.2.2 := by
  refine InteractingSLE.Theorem14.WalkLaw.measurable_fwdMapInv_randomTime (B := fun t (x : C(ℝ≥0, ℝ × ℝ) × (ℝ≥0 × ℂ)) => drvH x.1 t)
    (fun t => (measurable_drvH t).comp measurable_fst) (fun x => continuous_drvH x.1) (fun x => drvH_zero x.1)
    (T := fun x => x.2.1) (measurable_fst.comp measurable_snd) (Z := fun x => if 0 < x.2.2.im then x.2.2 else Complex.I) ?_ fun x => ?_
  · have h : Measurable fun x : C(ℝ≥0, ℝ × ℝ) × (ℝ≥0 × ℂ) => x.2.2 := measurable_snd.comp measurable_snd
    exact Measurable.ite (measurableSet_lt measurable_const (Complex.measurable_im.comp h)) h measurable_const
  · show 0 < (if 0 < x.2.2.im then x.2.2 else Complex.I).im
    split_ifs with h
    · exact h
    · simp

section
attribute [local irreducible] invH

theorem measurable_invH' {X : Type*} [MeasurableSpace X] {p : X → C(ℝ≥0, ℝ × ℝ)} (hp : Measurable p) {t : X → ℝ≥0} (ht : Measurable t)
    {z : X → ℂ} (hz : Measurable z) : Measurable fun x => invH (p x) (t x) (z x) := by
  have h : Measurable fun x => (p x, (t x, z x)) := hp.prodMk (ht.prodMk hz)
  exact measurable_invH.comp h

theorem measurable_tipH {X : Type*} [MeasurableSpace X] {p : X → C(ℝ≥0, ℝ × ℝ)} (hp : Measurable p) {t : X → ℝ≥0} (ht : Measurable t) :
    Measurable fun x => tipH (p x) (t x) := by
  unfold tipH
  exact measurable_lim (u := fun j x => invH (p x) (t x) (((1 / ((j : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) fun _ => measurable_invH' hp ht measurable_const

end

theorem measurable_eH : Measurable eH := by
  refine measurable_mkP fun θ => ?_
  unfold valH
  split_ifs
  · exact measurable_const
  · exact measurable_tipH measurable_id (measurable_tauH.const_mul _)
  · exact measurable_lim fun m => measurable_tipH measurable_id (measurable_tauH.const_mul _)

theorem measurable_VH : Measurable VH := Complex.measurable_ofReal.comp (measurable_snd.comp (measurable_ev 0))

/-! ### The values -/

theorem later_nn (a : Stage) (v r : ℝ≥0) : later a v r = a.W (v + r) - a.W v := by
  show a.W ((v : ℝ) + r).toNNReal - a.W (v : ℝ).toNNReal = _
  rw [← NNReal.coe_add, Real.toNNReal_coe, Real.toNNReal_coe]

variable {a : Stage} {T : ℝ≥0} {g : ArcGap a T} {ψ : ℂ → ℂ} {x y : ℝ → ℝ} {v : ℝ≥0}

theorem ahead_cont (C : S08B.Cut a g ψ x y v) {t : ℝ≥0} (ht : t ∈ Ioo v g.1.2) : ContinuousAt (ahead a v) t :=
  ContinuousAt.comp (f := a.η) (centered_at C.ch (C.out_ahead ht)) C.ch.cont.continuousAt

theorem later_cont (C : S08B.Cut a g ψ x y v) : Continuous (later a v) :=
  ((cW C.ch).comp (continuous_const.add continuous_id)).sub continuous_const

theorem later_zero (a : Stage) (v : ℝ≥0) : later a v 0 = 0 := by simp [later]

theorem small_im (j : ℕ) : 0 < (((1 / ((j : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, mul_one, zero_mul, add_zero]; positivity

theorem small_tendsto : Tendsto (fun j : ℕ => ((1 / ((j : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝[H] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall small_im⟩
  · have h1 := ((Complex.continuous_ofReal.tendsto _).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I
    rwa [Complex.ofReal_zero, zero_mul] at h1

/-- What the reading gives for the driver of a chord after `v`, up to the end of the excursion. -/
theorem readH (C : S08B.Cut a g ψ x y v) {p : C(ℝ≥0, ℝ × ℝ)} (hp : ∀ s, v + s ≤ g.1.2 → p s = Sk08.aheadH a v s) :
    VH p = (forceAt a v : ℂ) ∧ (∀ r, v + r ≤ g.1.2 → ∀ z ∈ H, invH p r z = fwdMapInv (later a v) r z) ∧
      eH p 0 = 0 ∧ (∃ b : ℝ, eH p 1 = b) ∧ ∀ θ ∈ Ioo (0 : ℝ≥0) 1, eH p θ = ahead a v (v + θ * (g.1.2 - v)) := by
  set τ := g.1.2 - v with hτ
  have hvM : v < g.1.2 := C.mem.2
  have hvτ : v + τ = g.1.2 := add_tsub_cancel_of_le hvM.le
  have hτ0 : 0 < τ := tsub_pos_of_lt hvM
  have hle : ∀ s, s ≤ τ → v + s ≤ g.1.2 := fun s hs => hvτ ▸ by gcongr
  have ht : tauH p = τ := by
    refine hit_eq ?_ fun s hs => ?_
    · show (p τ).2 - (p τ).1 = 0
      rw [hp τ (hle τ le_rfl)]
      show a.V .right 0 (v + τ) - a.W v - (a.W (v + τ) - a.W v) = 0
      have h1 : a.V .right 0 g.1.2 = a.W g.1.2 := g.2.1.right
      rw [hvτ, h1, sub_self]
    · show (p s).2 - (p s).1 ≠ 0
      rw [hp s (hle s hs.le)]
      show a.V .right 0 (v + s) - a.W v - (a.W (v + s) - a.W v) ≠ 0
      intro h1
      have h2 : a.V .right 0 (v + s) = a.W (v + s) := by linarith
      exact g.2.1.empty (v + s) ⟨C.mem.1.trans_le le_self_add, by rw [← hvτ]; gcongr⟩ h2
  have hd : ∀ r ≤ τ, EqOn (fun x : ℝ => drvH p x.toNNReal) (later a v) (Icc 0 (r : ℝ)) := fun r hr x hx => by
    have hx' : (x.toNNReal : ℝ) = x := Real.coe_toNNReal _ hx.1
    have hxr : x.toNNReal ≤ τ := (Real.toNNReal_le_iff_le_coe.2 hx.2).trans hr
    show (p (min x.toNNReal (tauH p))).1 - (p 0).1 = _
    rw [ht, min_eq_left hxr, hp _ (hle _ hxr), hp 0 (hle 0 bot_le)]
    conv_rhs => rw [← hx', later_nn]
    show a.W (v + x.toNNReal) - a.W v - (a.W (v + 0) - a.W v) = _
    rw [add_zero, sub_self, sub_zero]
  have hinv : ∀ r ≤ τ, ∀ z ∈ H, invH p r z = fwdMapInv (later a v) r z := fun r hr z hz => by
    have hz' : 0 < z.im := hz
    rw [invH, ite_eq_left hz']
    exact InteractingSLE.LP.fwdMapInv_eq_of_eqOn_Icc ((continuous_drvH p).comp continuous_real_toNNReal) (later_cont C)
      (by simp [drvH_zero]) (later_zero a v) r.coe_nonneg (hd r hr) hz
  have hmem : ∀ {θ : ℝ≥0}, θ ∈ Ioo (0 : ℝ≥0) 1 → v + θ * τ ∈ Ioo v g.1.2 := fun {θ} hθ =>
    ⟨lt_add_of_pos_right _ (mul_pos hθ.1 hτ0), by rw [← hvτ]; gcongr; exact mul_lt_of_lt_one_left hτ0 hθ.2⟩
  have htip : ∀ θ ∈ Ioo (0 : ℝ≥0) 1, tipH p (θ * τ) = ahead a v (v + θ * τ) := fun θ hθ => by
    have h1 := (C.ahead_later (hmem hθ)).comp small_tendsto
    rw [show ((v + θ * τ : ℝ≥0) : ℝ) - v = ((θ * τ : ℝ≥0) : ℝ) by push_cast; ring] at h1
    refine Tendsto.limUnder_eq (h1.congr fun j => ?_)
    exact (hinv _ (mul_le_of_le_one_left bot_le hθ.2.le) _ (small_im j)).symm
  have hsc : Tendsto (fun θ : ℝ≥0 => v + θ * τ) (𝓝[<] 1) (𝓝[<] g.1.2) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun θ : ℝ≥0 => v + θ * τ := by fun_prop
      have h2 := h1.tendsto 1
      rw [one_mul, hvτ] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ≥0) < 1 from one_pos)] with θ hθ using (hmem hθ).2
  have hend := C.ahead_end.comp hsc
  set b : ℝ := flow a v g.q
  have hb : (limUnder atTop fun m => tipH p (sm m * τ)) = b := by
    refine Tendsto.limUnder_eq ((hend.comp sm_tendsto).congr fun m => ?_)
    refine (htip (sm m) ⟨?_, sm_lt m⟩).symm
    refine tsub_pos_of_lt ?_
    rw [div_lt_one (by positivity)]
    exact lt_of_lt_of_le one_lt_two le_add_self
  have hval : ∀ θ, valH p θ = if θ = 0 then 0 else if θ < 1 then ahead a v (v + θ * τ) else (b : ℂ) := fun θ => by
    unfold valH
    rw [ht, hb]
    split_ifs with h1 h2
    · rfl
    · exact htip θ ⟨pos_iff_ne_zero.2 h1, h2⟩
    · rfl
  have hv1 : valH p 1 = b := by rw [hval]; simp
  have hv0 : valH p 0 = 0 := by rw [hval]; simp
  have hvi : ∀ θ ∈ Ioo (0 : ℝ≥0) 1, valH p θ = ahead a v (v + θ * τ) := fun θ hθ => by
    rw [hval, ite_eq_right hθ.1.ne', ite_eq_left hθ.2]
  have hcont : Continuous (valH p) := by
    refine continuous_iff_continuousAt.2 fun θ => ?_
    rcases eq_or_lt_of_le (show 0 ≤ θ from bot_le) with h0 | h0
    · rw [← h0]
      refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
      · rw [ContinuousWithinAt, show Iio (0 : ℝ≥0) = ∅ from Iio_bot, nhdsWithin_empty]; exact tendsto_bot
      · rw [ContinuousWithinAt, hv0]
        have h1 : Tendsto (fun θ : ℝ≥0 => v + θ * τ) (𝓝[>] 0) (𝓝[>] v) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h1 : Continuous fun θ : ℝ≥0 => v + θ * τ := by fun_prop
            have h2 := h1.tendsto 0
            rw [zero_mul, add_zero] at h2
            exact h2.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0) < 1 from one_pos)] with θ hθ using (hmem hθ).1
        refine (C.ahead_tip.comp h1).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0) < 1 from one_pos)] with θ hθ using (hvi θ hθ).symm
    · rcases lt_trichotomy θ 1 with h1 | h1 | h1
      · have h2 : ContinuousAt (fun θ : ℝ≥0 => ahead a v (v + θ * τ)) θ :=
          ContinuousAt.comp (f := fun θ : ℝ≥0 => v + θ * τ) (ahead_cont C (hmem ⟨h0, h1⟩)) (by fun_prop)
        exact h2.congr (mem_of_superset (Ioo_mem_nhds h0 h1) fun θ hθ => (hvi θ hθ).symm)
      · rw [h1]
        refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
        · rw [ContinuousWithinAt, hv1]
          refine hend.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ≥0) < 1 from one_pos)] with θ hθ using (hvi θ hθ).symm
        · rw [ContinuousWithinAt, hv1]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with θ hθ
          rw [hval, ite_eq_right (one_pos.trans (show 1 < θ from hθ)).ne', ite_eq_right (not_lt.2 (le_of_lt hθ))]
      · refine (continuousAt_const (y := (b : ℂ))).congr (mem_of_superset (Ioi_mem_nhds h1) fun θ hθ => ?_)
        show (b : ℂ) = valH p θ
        rw [hval, ite_eq_right (one_pos.trans (show 1 < θ from hθ)).ne', ite_eq_right (not_lt.2 (le_of_lt hθ))]
  refine ⟨?_, fun r hr z hz => hinv r ?_ z hz, by rw [eH, mkP_eq hcont, hv0], ⟨b, by rw [eH, mkP_eq hcont, hv1]⟩,
    fun θ hθ => by rw [eH, mkP_eq hcont, hvi θ hθ]⟩
  · rw [VH, hp 0 (hle 0 bot_le)]
    show ((a.V .right 0 (v + 0) - a.W v : ℝ) : ℂ) = _
    rw [add_zero]; rfl
  · rw [← hvτ] at hr; exact le_of_add_le_add_left hr

end MoT.S08F
