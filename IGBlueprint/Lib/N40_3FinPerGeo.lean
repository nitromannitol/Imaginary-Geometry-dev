import IGBlueprint.Lib.N28_1FinGood
import IGBlueprint.Lib.N40_2RepLin
import IGBlueprint.Lib.N21_3Pas

/-!
# Node 40.3: the plane geometry of a switched ray

`goodPlane_of_nice`: a generated ray with nice drivers, which never visits `0`, has all the properties of
`N28_1Fin.GoodPlane`. So the loop geometry of 28.1 and 28.2 (proved there from `GoodPlane` alone) holds for the ray of
every plan. The contact rule on short windows is read backwards from the contact with the order of the gaps.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin
open IGBlueprint.Lib.N20_0 (exteriorDriver)
open IGBlueprint.Lib.N40_2Cor (Nice RayNice PastRule)

variable {W X : Angle} {e : PlaneRay}

theorem sideRule_of_past (h : PastRule W X) (s : ℝ≥0) : SideRule (shiftW W s) (shiftW X s) := by
  intro v hv ε hε
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 hv
  obtain ⟨r₀, δ, h1, h2, h3, h4⟩ := h (s + v) (min ε v) (lt_min hε hv')
  have hr1 : r₀ < s + v := by
    rcases h1 with ⟨-, h1⟩ | h1
    · exact absurd h1 (add_pos_of_nonneg_of_pos bot_le hv).ne'
    · exact h1
  rw [NNReal.coe_add] at h2
  have hsr : s ≤ r₀ := by
    rw [← NNReal.coe_le_coe]; linarith [min_le_right ε (v : ℝ)]
  obtain ⟨r, rfl⟩ := exists_add_of_le hsr
  rw [NNReal.coe_add] at h2
  have hrv : r < v := lt_of_add_lt_add_left hr1
  have e1 : shiftW (shiftW W s) r = shiftW W (s + r) := by funext u; simp only [shiftW, add_assoc]
  refine ⟨r, hrv, by linarith [min_le_left ε (v : ℝ)], fun c hc => ?_⟩
  rw [e1] at hc
  exact h4.2 (v - r) (tsub_pos_of_lt hrv) (by
    rw [tsub_le_iff_left]
    have : s + v ≤ s + (r + δ) := by rw [← add_assoc]; exact h3
    exact le_of_add_le_add_left this) c hc

/-- **The contact rule on short windows** follows from the rule close to the contacts. -/
theorem windowRule_of_side (hA : AllGen W) (hF : ForceEq W X) (hS : SideRule W X)
    (hi : Function.Injective (radialCoverTip W)) {b : ℝ≥0} (hb : (b : ℝ) ≤ (1/80)^2)
    (hosc : ∀ u ≤ b, |W u - W 0| ≤ 1/80) : WindowRule W X 0 b := by
  have hpi := Real.pi_gt_three
  have hW0 : shiftW W 0 = W := N23_1Fin.shiftW_zero W
  rw [WindowRule, hW0]
  refine ⟨hi.injOn, fun v hv hvb c hc => ?_⟩
  have hsm : ∀ w ≤ b, ‖radialCoverTip W w - (W 0 : ℂ)‖ ≤ 61 * (1/80) := fun w hw =>
    radialCoverTip_small hA.cont (hA.gen0 w) (by norm_num) le_rfl ((NNReal.coe_le_coe.2 hw).trans hb)
      fun r hr => hosc r (hr.trans hw)
  have hcirc : radialTip W v ∈ circle := by
    rw [← radialCoverTip_exp hA.cont (hA.gen0 v), hc]
    show Complex.exp (Complex.I * c) ∈ circle
    rw [mul_comm]; simp [circle, Complex.norm_exp_ofReal_mul_I]
  have hne : ∀ u < v, radialTip W u ≠ radialTip W v := by
    intro u hu he
    rw [← radialCoverTip_exp hA.cont (hA.gen0 u), ← radialCoverTip_exp hA.cont (hA.gen0 v)] at he
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have h1 : radialCoverTip W u = radialCoverTip W v + (2 * π * k : ℝ) := by
      refine mul_left_cancel₀ Complex.I_ne_zero (hk.trans ?_)
      push_cast; ring
    have h2 : ‖((2 * π * k : ℝ) : ℂ)‖ ≤ 122/80 := by
      have h3 : ((2 * π * k : ℝ) : ℂ) = (radialCoverTip W u - W 0) - (radialCoverTip W v - W 0) := by rw [h1]; ring
      rw [h3]
      exact (norm_sub_le _ _).trans (by linarith [hsm u (hu.le.trans hvb), hsm v hvb])
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at h2
    have hk0 : k = 0 := by
      have a1 : (k : ℝ) < 1 := by by_contra! h; nlinarith [h2.2]
      have a2 : (-1 : ℝ) < k := by by_contra! h; nlinarith [h2.1]
      have a1' : k < 1 := by exact_mod_cast a1
      have a2' : -1 < k := by exact_mod_cast a2
      omega
    rw [hk0] at h1
    exact hu.ne (hi (by simpa using h1))
  have hgap := fun u hu k => backGap_ne hA hcirc hne (u := u) hu k
  obtain ⟨r, hrv, -, hr⟩ := hS v hv 1 one_pos
  have hrI : (r : ℝ) ∈ Ico (0 : ℝ) v := ⟨r.coe_nonneg, NNReal.coe_lt_coe.2 hrv⟩
  have hXc : Continuous fun u : ℝ => X u.toNNReal := hF.cont.comp continuous_real_toNNReal
  have h0 : c = W 0 + backGap W v 0 := by
    have := coverTip_eq_backGap hA hcirc
    rw [hc] at this; exact_mod_cast this
  have hcs : |c - W 0| ≤ 61 * (1/80) := by
    have := hsm v hvb
    rw [hc, ← Complex.ofReal_sub, Complex.norm_real] at this; exact this
  obtain ⟨c1, c2⟩ := abs_le.1 hcs
  rcases rule_at hA hcirc hrv hr with h | h
  · left
    have hall := stay_between (backGap_continuousOn hA) hrI (a := 0) (b := 2*π)
      ⟨(hF.mem r).1.trans_lt h.1, by linarith [h.2]⟩
      (fun u hu => by simpa using hgap u hu 0) (fun u hu => by simpa using hgap u hu 1)
    have h1 : ¬ (backGap W v 0 - X (0 : ℝ).toNNReal ≤ 0) := fun hle => by
      have h1 := no_separation (f := fun u => backGap W v u - X u.toNNReal) hrI.1
        (((backGap_continuousOn hA).mono (Icc_subset_Icc_right hrI.2.le)).sub hXc.continuousOn) hle
        (fun a ha hpos => by
          exact gap_mono_right hA hF v (W v) ha.1 ha.2 hrI.2.le (fun u hu =>
            back_real_of_circle hA hcirc (Real.toNNReal_le_iff_le_coe.2 (hu.2.trans hrI.2.le))) (fun u hu => by
            have h3 := hall u ⟨ha.1.trans hu.1, hu.2.trans_lt hrI.2⟩
            have h4 := hpos u hu
            exact ⟨by unfold backGap at h4; linarith, h3.2⟩))
      simp only [Real.toNNReal_coe] at h1
      linarith [h.1]
    rw [Real.toNNReal_zero] at h1
    constructor <;> linarith [not_le.1 h1]
  · right
    have hall := stay_between (backGap_continuousOn hA) hrI (a := -(2*π)) (b := 0)
      ⟨by linarith [h.1], by linarith [h.2, (hF.mem r).2]⟩
      (fun u hu => by simpa using hgap u hu (-1)) (fun u hu => by simpa using hgap u hu 0)
    have hd (u : ℝ) : coverStep W u.toNNReal v ((W v+2*π : ℝ) : ℂ) = coverStep W u.toNNReal v (W v)+2*π := by
      have h := coverStep_deck hA (u := u.toNNReal) (v := v) (W v : ℂ) 1
      push_cast at h ⊢
      simpa using h
    have hre (u : ℝ) : (coverStep W u.toNNReal v ((W v+2*π : ℝ) : ℂ)).re-W u.toNNReal = backGap W v u+2*π := by
      rw [hd, Complex.add_re]
      unfold backGap
      simp only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,Complex.ofReal_re,Complex.ofReal_im]
      ring
    have h1 : ¬ (X (0 : ℝ).toNNReal - (backGap W v 0 + 2*π) ≤ 0) := fun hle => by
      have h1 := no_separation (f := fun u => X u.toNNReal-(backGap W v u+2*π)) hrI.1
        (hXc.continuousOn.sub (((backGap_continuousOn hA).mono (Icc_subset_Icc_right hrI.2.le)).add continuousOn_const))
        hle (fun a ha hpos => by
          have h2 := gap_mono_left hA hF v (W v+2*π) ha.1 ha.2 hrI.2.le (fun u hu => by
            have huv : u.toNNReal ≤ v := Real.toNNReal_le_iff_le_coe.2 (hu.2.trans hrI.2.le)
            rw [hd,Complex.add_im,back_real_of_circle hA hcirc huv]
            simp) (fun u hu => by
            have h3 := hall u ⟨ha.1.trans hu.1,hu.2.trans_lt hrI.2⟩
            have h4 := hpos u hu
            rw [hre]
            constructor <;> linarith [h3.1])
          rw [hre,hre] at h2
          exact h2)
      simp only [Real.toNNReal_coe] at h1
      linarith [h.2]
    rw [Real.toNNReal_zero] at h1
    constructor <;> linarith [not_le.1 h1]

/-- The pair of drivers at every time. -/
theorem nice_at (h : RayNice e) (s : ℝ) : ∃ a ≤ s, Nice (exteriorDriver e.U a) (fun u => fullTurn - e.X (a + u)) ∧
    exteriorDriver e.U s = shiftW (exteriorDriver e.U a) (s - a).toNNReal ∧
    gapOf e s = shiftW (fun u : ℝ≥0 => fullTurn - e.X (a + u)) (s - a).toNNReal := by
  obtain ⟨a, ha, hn⟩ := h s
  refine ⟨a, ha, hn, ?_, ?_⟩ <;> funext u <;>
    simp only [shiftW, exteriorDriver, gapOf, fullTurn, NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.2 ha)] <;>
    ring_nf

theorem passive_of_nice (h : RayNice e) (c : ℝ) : N21_3.PassiveFrom e.U e.X c := by
  obtain ⟨a, ha, hn, -, -⟩ := nice_at h c
  have h0 : N21_3.PassiveFrom e.U e.X a := by
    have hF := hn.force
    have e1 : (fun t : ℝ≥0 => e.X (a + t)) = fun t : ℝ≥0 => 2 * π - (fullTurn - e.X (a + t)) := by
      funext t; unfold fullTurn; ring
    have hm : ∀ t : ℝ≥0, e.X (a + t) ∈ Icc 0 (2*π) := fun t => by
      have := hF.mem t
      simp only [fullTurn] at this
      constructor <;> linarith [this.1, this.2]
    refine ⟨?_, hm 0, fun t => ⟨hm t, ?_, ?_⟩⟩
    · show Continuous fun t : ℝ≥0 => e.X (a + t)
      rw [e1]; exact continuous_const.sub hF.cont
    · show noCollisionTime (fun t : ℝ≥0 => e.X (a + t)) t
      rw [e1]; exact N21_3.noCollisionTime_reflect (hF.coll t)
    · have h1 := hF.eqn t
      have h2 : cotInt (fun u : ℝ≥0 => fullTurn - e.X (a + u)) t = -cotInt (fun t : ℝ≥0 => e.X (a+t)) t := by
        unfold cotInt
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun u _ => N21_3.cot_two_pi_sub _
      rw [h2] at h1
      simp only [exteriorDriver, NNReal.coe_zero, add_zero] at h1 ⊢
      simp only [Real.sqrt_one, one_mul, mul_zero, zero_mul, sub_zero, zero_add]
      linarith
  have h1 := N21_3.passiveFrom_shift h0 (c - a).toNNReal
  rwa [Real.coe_toNNReal _ (sub_nonneg.2 ha), add_sub_cancel] at h1

theorem inn_side (hg : e.generated) (h : RayNice e) (s : ℝ) : inn e s ∈ SideEvent := by
  obtain ⟨a, ha, hn, e1, e2⟩ := nice_at h s
  have hA := inward_allGen hg s
  obtain ⟨n, hn'⟩ := N22_1Fin.exists_turn (e.U s)
  have hW : ∀ u, exteriorDriver e.U s u = (e.inward s).W u + 2 * π * (-n : ℤ) := by
    intro u
    show -e.U (s + u) = -fracTurn (e.U s) - (e.U (s + u) - e.U s) + 2 * π * (-n : ℤ)
    unfold fullTurn at hn'
    push_cast; linarith
  have hA' : AllGen (exteriorDriver e.U s) := N40_2Cor.allGen_exterior (N20_0.continuous_of_generated hg).1
    (N20_0.exteriorGenerated_of_generated hg) s
  have hF : ForceEq (exteriorDriver e.U s) (gapOf e s) := by
    have h1 := inward_forceEq (passive_of_nice h s)
    refine ⟨h1.cont, h1.mem, h1.coll, fun t => ?_⟩
    rw [hW t, hW 0]; linarith [h1.eqn t]
  have hS : SideRule (exteriorDriver e.U s) (gapOf e s) := by rw [e1, e2]; exact sideRule_of_past hn.past _
  refine mem_sideEvent hA fun b hb hb' hosc => ?_
  have h1 := windowRule_of_side hA' hF hS (N40_2Rep.exterior_injective h s) hb' fun u hu => by
    have h2 : |(e.inward s).W u - (e.inward s).W 0| ≤ 1/80 := hosc u hu
    rw [hW u, hW 0, add_sub_add_right_eq_sub]; exact h2
  refine ⟨?_, fun u hu hub c hc => ?_⟩
  · have := N40_2Rep.inward_simple hg h s
    refine Function.Injective.injOn fun x y hxy => N40_2Rep.exterior_injective h s ?_
    have h0 : shiftW (inn e s).W 0 = (e.inward s).W := N23_1Fin.shiftW_zero _
    rw [h0] at hxy
    rw [coverTip_add_turn hW hA.cont (hA.gen0 x), coverTip_add_turn hW hA.cont (hA.gen0 y), hxy]
  · have h0 : shiftW (inn e s).W 0 = (e.inward s).W := N23_1Fin.shiftW_zero _
    rw [h0] at hc
    have h2 := h1.2 u hu hub (c + 2 * π * (-n : ℤ)) (by
      rw [show shiftW (exteriorDriver e.U s) 0 = _ from N23_1Fin.shiftW_zero _,
        coverTip_add_turn hW hA.cont (hA.gen0 u), hc]
      push_cast; ring)
    have h3 : (inn e s).V 0 0 - (inn e s).W 0 = gapOf e s 0 := inn_V e s 0
    show ((e.inward s).W 0 + ((inn e s).V 0 0 - (inn e s).W 0) < c ∧ c < (e.inward s).W 0 + π) ∨
      ((e.inward s).W 0 - π < c ∧ c < (e.inward s).W 0 + ((inn e s).V 0 0 - (inn e s).W 0) - 2*π)
    rw [h3]
    rw [hW 0] at h2
    rcases h2 with h2 | h2
    · exact Or.inl ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · exact Or.inr ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- **A nice ray is a good plane ray.** -/
theorem goodPlane_of_nice (hg : e.generated) (hne : ∀ t, e.η t ≠ 0) (h : RayNice e) : GoodPlane e := by
  obtain ⟨l, hl, hle⟩ := exists_logLift (N24_5.continuous_η_of_generated hg) hne
  exact ⟨hg, hne, ⟨l, hl, injective_logLift hg hne (fun s => N40_2Rep.inward_simple hg h s) hl hle, hle⟩,
    passive_of_nice h, fun s => N40_2Rep.inward_simple hg h s, fun s => inn_side hg h s⟩

end IGBlueprint.Lib.N40_3Fin
