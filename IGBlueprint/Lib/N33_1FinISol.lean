import IGBlueprint.Lib.N33_1FinIRad

/-!
# Node 33.1: the radial path of a chord solves the radial equation

`rad_solves`: along every chord path whose conformal radius at `u` goes to zero before `u` is swallowed. The Brownian
motion is the innovation, read off the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open IGBlueprint.Lib.N6_3 (seeded)
open scoped NNReal ENNReal Real Interval Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ} {u : ℂ} {τ : ℝ}

/-- An angle with its mark: the entries of `solves` for one index. -/
structure Entry (W : Angle) (v : ℝ) (V : Angle) : Prop where
  cont : Continuous V
  mem : ∀ t, V t - W t ∈ Icc 0 (2 * π)
  coll : ∀ t, noCollisionTime (fun s => V s - W s) t
  eq : ∀ t, V t = v + cotInt (fun s => V s - W s) t

namespace Blow

variable (h : Blow a.realDriver u τ)
include h

omit h in
theorem dl_zero : dl a.realDriver u 0 = 0 := by simp [dl, logDerivFwd]

theorem fwd_zero : fwdMap a.realDriver 0 u = u := by
  have h1 := InteractingSLE.Ito.fwdMap_eq_sub_add_integral h.cont le_rfl (h.live 0 le_rfl h.pos) (s := 0) ⟨le_rfl, le_rfl⟩
  rw [h1, h.zero]; simp

theorem rW_zero : rW a.realDriver u 0 = 2 * (u - ((0 : ℝ) : ℂ)).arg := by
  rw [rW, NNReal.coe_zero, h.tm_zero, h.fwd_zero, dl_zero]; simp

theorem cont_tm : Continuous fun s : ℝ≥0 => tm a.realDriver u s :=
  h.tm_cont.comp_continuous NNReal.continuous_coe fun s => s.coe_nonneg

theorem cont_z : Continuous fun s : ℝ≥0 => fwdMap a.realDriver (tm a.realDriver u s) u := by
  have key : ContinuousOn (fun s : ℝ => fwdMap a.realDriver (tm a.realDriver u s) u) (Ici 0) := by
    intro s (hs : 0 ≤ s)
    refine (h.z_cont (s + 1) (by linarith) s ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin ?_
    have : Iio (s + 1) ∈ 𝓝 s := Iio_mem_nhds (by linarith)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with r h3 h4 using ⟨h3, h4.le⟩
  exact key.comp_continuous NNReal.continuous_coe fun s => s.coe_nonneg

theorem cont_dl : Continuous fun s : ℝ≥0 => dl a.realDriver u (tm a.realDriver u s) := by
  have h1 : Continuous fun s : ℝ≥0 => 2 * (fwdMap a.realDriver (tm a.realDriver u s) u).arg :=
    continuous_const.mul (continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (f := fun s : ℝ≥0 => fwdMap a.realDriver (tm a.realDriver u s) u)
        (Complex.continuousAt_arg (Or.inr (h.im_pos s.coe_nonneg).ne')) h.cont_z.continuousAt)
  exact (h1.sub h.rW_cont).congr fun s => by
    show 2 * (fwdMap a.realDriver (tm a.realDriver u s) u).arg -
      (2 * (fwdMap a.realDriver (tm a.realDriver u s) u).arg - dl a.realDriver u (tm a.realDriver u s)) = _
    ring

theorem cont_an {V : ℝ → ℝ} (hV : Continuous V) :
    Continuous fun s : ℝ≥0 => an a.realDriver V u (tm a.realDriver u s) := by
  have h1 : Continuous fun s : ℝ≥0 => fwdMap a.realDriver (tm a.realDriver u s) u -
      ((V (tm a.realDriver u s) - a.realDriver (tm a.realDriver u s) : ℝ) : ℂ) :=
    h.cont_z.sub (Complex.continuous_ofReal.comp ((hV.comp h.cont_tm).sub (h.cont.comp h.cont_tm)))
  refine (continuous_const.mul (continuous_iff_continuousAt.2 fun s => ?_)).sub h.cont_dl
  exact ContinuousAt.comp (f := fun s : ℝ≥0 => fwdMap a.realDriver (tm a.realDriver u s) u -
      ((V (tm a.realDriver u s) - a.realDriver (tm a.realDriver u s) : ℝ) : ℂ))
    (Complex.continuousAt_arg (Or.inr (by simpa using (h.im_pos s.coe_nonneg).ne'))) h1.continuousAt

omit h in
theorem gap_half (V : ℝ → ℝ) (s : ℝ≥0) :
    an a.realDriver V u (tm a.realDriver u s) - rW a.realDriver u s = 2 * hg a.realDriver V u (tm a.realDriver u s) := by
  rw [an, rW, hg]; ring

/-- **The entry of a mark.** -/
theorem entry {V : ℝ → ℝ} {p : Prop} (hm : Mark a.realDriver V p) (hV : Continuous V) :
    Entry (rW a.realDriver u) (2 * (u - (V 0 : ℂ)).arg + if p then fullTurn else 0)
      (fun s => an a.realDriver V u (tm a.realDriver u s) + if p then fullTurn else 0) := by
  have hG : ∀ s : ℝ≥0, an a.realDriver V u (tm a.realDriver u s) + (if p then fullTurn else 0) - rW a.realDriver u s =
      2 * (hg a.realDriver V u (tm a.realDriver u s) + if p then π else 0) := fun s => by
    rw [add_sub_right_comm, gap_half, mul_add]
    congr 1
    split_ifs
    · rfl
    · simp
  have hr : ∀ {t : ℝ≥0} {s : ℝ}, s ∈ Ι (0 : ℝ) t → ((s.toNNReal : ℝ≥0) : ℝ) = s := fun hs => by
    rw [uIoc_of_le (NNReal.coe_nonneg _)] at hs
    exact Real.coe_toNNReal _ hs.1.le
  -- away from the collisions the half gap is in `(0, π)`
  have hin : ∀ s : ℝ≥0, V (tm a.realDriver u s) ≠ a.realDriver (tm a.realDriver u s) →
      hg a.realDriver V u (tm a.realDriver u s) + (if p then π else 0) ∈ Ioo 0 π := fun s hs => by
    have h1 := half_gap_mem (h.im_pos s.coe_nonneg) (y := V (tm a.realDriver u s) - a.realDriver (tm a.realDriver u s)) (b := p)
      (fun hp => sub_pos.2 (lt_of_le_of_ne (hm.right hp _ (h.tm_nonneg s.coe_nonneg)) hs.symm))
      (fun hp => sub_neg.2 (lt_of_le_of_ne (hm.left hp _ (h.tm_nonneg s.coe_nonneg)) hs))
    have h2 : _ ≤ hg a.realDriver V u (tm a.realDriver u s) + (if p then π else 0) := h1.1
    have h3 : _ ≤ π - (hg a.realDriver V u (tm a.realDriver u s) + (if p then π else 0)) := h1.2.1
    exact ⟨h1.2.2.trans_le h2, sub_pos.1 (h1.2.2.trans_le h3)⟩
  refine ⟨(h.cont_an hV).add continuous_const, fun t => ?_, fun t => ⟨?_, ?_, ?_⟩, fun t => ?_⟩
  · show an a.realDriver V u (tm a.realDriver u t) + (if p then fullTurn else 0) - rW a.realDriver u t ∈ _
    rw [hG]
    by_cases hs : V (tm a.realDriver u t) = a.realDriver (tm a.realDriver u t)
    · rw [hg, hs, sub_self]
      simp only [Complex.ofReal_zero, sub_zero, sub_self, zero_add]
      split_ifs
      · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
      · exact ⟨by simp, by linarith [Real.pi_pos]⟩
    · have := hin t hs
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · -- the collisions are null in the radial clock
    have hT := h.tm_nonneg t.coe_nonneg
    have hd : ∀ r ∈ Icc 0 (tm a.realDriver u t), HasDerivWithinAt (ck a.realDriver u) (sp a.realDriver u r)
        (Icc 0 (tm a.realDriver u t)) r := fun r hr => ck_deriv h.cont hT (h.alive t.coe_nonneg) hr
    have hnull : volume (ck a.realDriver u '' {r | r ∈ Icc 0 (tm a.realDriver u t) ∧ V r = a.realDriver r}) = 0 := by
      refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun r hr => ((hd r hr.1).differentiableWithinAt).mono fun x hx => hx.1) ?_
      refine measure_mono_null (fun r hr => ?_) hm.ne
      simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_not]
      exact ⟨hr.1.1, hr.2⟩
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    refine measure_mono_null (fun s hs => ?_) hnull
    simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp] at hs
    obtain ⟨hsI, hs⟩ := hs
    refine ⟨tm a.realDriver u s, ⟨h.tm_mem hsI, ?_⟩, h.ck_tm hsI.1⟩
    by_contra hne
    refine hs ?_
    show an a.realDriver V u (tm a.realDriver u s.toNNReal) + (if p then fullTurn else 0) - rW a.realDriver u s.toNNReal ∈ _
    rw [hG]
    have := hin s.toNNReal (by rwa [Real.coe_toNNReal s hsI.1])
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · refine (((h.gap_int hm t.coe_nonneg hV.continuousOn).1).const_mul 2⁻¹).congr fun s hs => ?_
    show 2⁻¹ * _ = (an a.realDriver V u (tm a.realDriver u s.toNNReal) + (if p then fullTurn else 0) -
      rW a.realDriver u s.toNNReal)⁻¹
    rw [hG, hr hs, mul_inv]
  · refine (((h.gap_int hm t.coe_nonneg hV.continuousOn).2).const_mul 2⁻¹).congr fun s hs => ?_
    show 2⁻¹ * _ = (2 * π - (an a.realDriver V u (tm a.realDriver u s.toNNReal) + (if p then fullTurn else 0) -
      rW a.realDriver u s.toNNReal))⁻¹
    rw [hG, hr hs, ← mul_sub, mul_inv]
  · have h1 := h.angle_eq hm t.coe_nonneg
    have h2 : an a.realDriver V u 0 = 2 * (u - (V 0 : ℂ)).arg := by
      rw [an, h.fwd_zero, dl_zero, h.zero]; simp
    show an a.realDriver V u (tm a.realDriver u t) + _ = _
    rw [h1, h2, add_right_comm]
    congr 1
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
    show _ = Real.cot ((an a.realDriver V u (tm a.realDriver u s.toNNReal) + (if p then fullTurn else 0) -
      rW a.realDriver u s.toNNReal) / 2)
    rw [hG, hr hs, mul_div_cancel_left₀ _ two_ne_zero]
    split_ifs
    · rw [cot_add_pi']
    · rw [add_zero]

/-- **The entry of the end of the chord.** -/
theorem entry_end : Entry (rW a.realDriver u) fullTurn (fun s => rTh a.realDriver u s) := by
  have hG : ∀ s : ℝ≥0, rTh a.realDriver u s - rW a.realDriver u s =
      2 * (π - (fwdMap a.realDriver (tm a.realDriver u s) u).arg) := fun s => by
    rw [rTh, rW]; show 2 * π - _ - _ = _; ring
  have hmem : ∀ s : ℝ≥0, π - (fwdMap a.realDriver (tm a.realDriver u s) u).arg ∈ Ioo 0 π := fun s => by
    have hz := h.im_pos s.coe_nonneg
    have h0 : fwdMap a.realDriver (tm a.realDriver u s) u ≠ 0 := fun e => by rw [e] at hz; simp at hz
    have a1 := Complex.arg_nonneg_iff.2 hz.le
    have a2 := Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')
    have a3 : (fwdMap a.realDriver (tm a.realDriver u s) u).arg ≠ 0 := fun e => by
      have := Complex.arg_eq_zero_iff.1 e; linarith [this.2]
    exact ⟨by linarith, by linarith [lt_of_le_of_ne a1 a3.symm]⟩
  have hc : Continuous fun s : ℝ≥0 => rTh a.realDriver u s := continuous_const.sub h.cont_dl
  have hgc : Continuous fun s : ℝ≥0 => rTh a.realDriver u s - rW a.realDriver u s := hc.sub h.rW_cont
  have hne : ∀ s : ℝ≥0, rTh a.realDriver u s - rW a.realDriver u s ∈ Ioo 0 (2 * π) := fun s => by
    rw [hG]; have := hmem s; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  refine ⟨hc, fun t => Ioo_subset_Icc_self (hne t), fun t => ⟨ae_of_all _ fun s => hne _, ?_, ?_⟩, fun t => ?_⟩
  · exact ((hgc.comp continuous_real_toNNReal).inv₀ fun s => (hne _).1.ne').intervalIntegrable _ _
  · exact ((continuous_const.sub (hgc.comp continuous_real_toNNReal)).inv₀ fun s =>
      (sub_pos.2 (hne _).2).ne').intervalIntegrable _ _
  · have hw := h.window t.coe_nonneg
    have h1 := InteractingSLE.Ito.integral_eq_sub_of_hasDerivWithinAt_Icc hw.pole ?_ t.coe_nonneg le_rfl
    · rw [h.at_zero.2.2] at h1
      show rTh a.realDriver u t = fullTurn + ∫ s in (0 : ℝ)..t, _
      have h2 : ∫ s in (0 : ℝ)..t, Real.cot ((rTh a.realDriver u s.toNNReal - rW a.realDriver u s.toNNReal) / 2) =
          ∫ s in (0 : ℝ)..t, Real.cot ((rTh a.realDriver u s - rW a.realDriver u s.toNNReal) / 2) :=
        intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => by
          rw [uIoc_of_le t.coe_nonneg] at hs; rw [Real.coe_toNNReal s hs.1.le])
      rw [h2, h1]; ring
    · have h3 : ContinuousOn (fun s : ℝ => Real.cot ((rTh a.realDriver u s.toNNReal - rW a.realDriver u s.toNNReal) / 2))
          (Icc 0 (t : ℝ)) := by
        have h4 : Continuous fun s : ℝ≥0 => (rTh a.realDriver u s - rW a.realDriver u s) / 2 := hgc.div_const 2
        simp only [Real.cot_eq_cos_div_sin]
        exact (((Real.continuous_cos.comp h4).div (Real.continuous_sin.comp h4) fun s => by
          have := hne s
          exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [this.1]) (by linarith [this.2])).ne').comp
            continuous_real_toNNReal).continuousOn
      exact h3.congr fun s hs => by beta_reduce; rw [Real.coe_toNNReal s hs.1]

end Blow

end IGBlueprint.Lib.N33_1Fin
