import IGBlueprint.Lib.N35_2FinReach
import IGBlueprint.Lib.N20_1LevelStop

/-!
# Node 35.2: a small last gap rarely grows before it vanishes, on the code experiment
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Sec2.Assembly

/-- The constant of the generator bound. -/
def C3 (a : CircleWord) (δ β : ℝ) : ℝ := 2 * β * δ ^ (β - 2) * Rw a * ((a.total + 2) / 2)

theorem measurable_gap_past (a : CircleWord) (i : a.Idx) {u t : ℝ≥0} (hu : u ≤ t) :
    ∃ F : N20_1Z.Hist → ℝ, Measurable F ∧ ∀ r : Radial, r.gap a i u = F (r.past t) := by
  refine ⟨fun h => h.2.1 i.val u + a.offset i - h.1 u,
    (((measurable_pi_apply u).comp ((measurable_pi_apply i.val).comp
      (measurable_fst.comp measurable_snd))).add_const _).sub
      ((measurable_pi_apply u).comp measurable_fst), fun r => ?_⟩
  simp [Radial.gap, Radial.past, min_eq_right hu]

theorem hasDerivAt_pow_one {β y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => y ^ β) (β * y ^ (β - 1)) y :=
  Real.hasDerivAt_rpow_const (.inl hy.ne')

theorem hasDerivAt_pow_two {β y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => β * y ^ (β - 1)) (β * (β - 1) * y ^ (β - 2)) y :=
  ((Real.hasDerivAt_rpow_const (p := β - 1) (.inl hy.ne')).const_mul β).congr_deriv (by
    rw [show β - 1 - 1 = β - 2 by ring]; ring)

variable {a b : CircleWord} {ε q μ : ℝ}

/-- **The reach bound** at a fixed localization. -/
theorem reach_loc (hq : 0 < q) (hε : 0 < ε) (hb : Cls a ε b) {P : Measure PCode}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace PCode)}
    {X : PCode → Radial} (hX : RadialSDE q μ b P F X N21_1Pair.codeNoise)
    (hXc : ∀ c, Continuous (X c).W ∧ ∀ i, Continuous ((X c).V i)) {m i₀ : a.Idx}
    (hm : ∀ i, i ≤ m) (hi : ∀ i, i₀ ≤ i) {β y₀ : ℝ} (hβ : β ∈ Ioo 0 1) (hy₀ : y₀ ≤ π)
    (hsm : 2 * ((a.total + 2) / 2) + (1 + Rw a) * (q * |μ|) * y₀ ≤ q * (1 - β) / 2)
    (hs : b.gap (hb.sib.lab m) ∈ Ioo 0 y₀) {η : ℝ} (hη : 0 < η) (hηs : η ≤ b.gap (hb.sib.lab m))
    (n : ℕ) (T : ℝ≥0) :
    P {c | ∃ t ≤ T, y₀ ≤ (X c).gap a m t ∧
      ∀ u ≤ t, |N21_1Pair.codeNoise u c| < n ∧ η < (X c).gap a m u} ≤
    ENNReal.ofReal ((((1 + Rw a) * b.gap (hb.sib.lab m)) ^ β +
      C3 a (ε / 2) β * (b.gap (hb.sib.lab m) ^ β / β)) / (ε / 2 * y₀) ^ β) := by
  set s := b.gap (hb.sib.lab m) with hsdef
  have hR := Rw_nonneg a
  have hδ : 0 < ε / 2 := by linarith
  have ha₀ : 0 ≤ (a.total + 2) / 2 := by linarith [hb.total_ge]
  have hy₀0 : 0 < y₀ := hs.1.trans hs.2
  have hηy : η ≤ y₀ := hηs.trans hs.2.le
  set y : ℝ := s + ∑ j, a.ρ j / 2 * (s - b.gap (hb.sib.lab j)) with hydef
  let N := N21_1Pair.codeNoise
  let S : ℝ≥0 → PCode → ℝ := fun t c => (X c).gap a m t - (X c).gap a m 0 + s
  let f := fd q μ ((a.total + 2) / 2) η y₀
  let G : Set PCode := {c | (X c).solves q μ b fun t => N t c}
  have hG : ∀ᵐ c ∂P, c ∈ G := hX.2.2.2.2
  have hB0 : ∀ c, N 0 c = 0 := N21_1Pair.codeNoise_zero
  have hg0 : ∀ c ∈ G, ∀ i, (X c).gap a i 0 = b.gap (hb.sib.lab i) := fun c hc i =>
    gap_zero_of_solves hb.sib hc (hB0 c) i
  have hSg : ∀ c ∈ G, ∀ t, S t c = (X c).gap a m t := fun c hc t => by
    simp only [S, hg0 c hc m, hsdef]; ring
  have hlt : ∀ c ∈ G, (X c).life = ⊤ := fun c hc => life_eq_top hε hb hc (hB0 c)
  have hrun : ∀ c ∈ G, Run a q μ (X c) (N · c) := fun c hc =>
    run_of_solves hb.sib hc (hlt c hc) (hB0 c)
  have hcut : ∀ c ∈ G, ∀ t, Cls a ε ((X c).atCut a t) := fun c hc t =>
    cls_cut hb hc (hB0 c) (by rw [hlt c hc]; exact le_top)
  have hYy : ∀ c ∈ G, Yg a m (X c) 0 = y := fun c hc => by
    unfold Yg; simp only [hg0 c hc]; rfl
  have hYp : ∀ c ∈ G, ∀ t, (∀ u ≤ t, S u c ∈ Icc η y₀) →
      Yp f S N y (-Real.sqrt q) t c = Yg a m (X c) t := fun c hc t ht => by
    rw [← hYy c hc]; exact Yp_eq_Yg (hrun c hc) (hSg c hc) ht
  have hD : ∀ c ∈ G, ∀ t, 0 ≤ (X c).gap a m t - (X c).gap a i₀ t ∧
      (X c).gap a m t - (X c).gap a i₀ t ≤ (X c).gap a m t := fun c hc t =>
    ⟨(hrun c hc).diff_nonneg (hm i₀) t, by linarith [((hrun c hc).mem i₀ t).1]⟩
  have hYge : ∀ c ∈ G, ∀ t, ε / 2 * (X c).gap a m t ≤ Yg a m (X c) t := fun c hc t =>
    Yg_ge (hcut c hc t) hm
  have hYle : ∀ c ∈ G, ∀ t, Yg a m (X c) t ≤ (1 + Rw a) * (X c).gap a m t := fun c hc t => by
    have h1 := (abs_le.1 (abs_Yg_sub_le (hrun c hc) hm hi t)).2
    have h2 := mul_le_mul_of_nonneg_left (hD c hc t).2 hR
    linarith
  obtain ⟨c₀, hc₀⟩ := hG.exists
  have hyge : ε / 2 * s ≤ y := by have := hYge c₀ hc₀ 0; rwa [hYy c₀ hc₀, hg0 c₀ hc₀] at this
  have hyle : y ≤ (1 + Rw a) * s := by have := hYle c₀ hc₀ 0; rwa [hYy c₀ hc₀, hg0 c₀ hc₀] at this
  have hy0 : 0 < y := (mul_pos hδ hs.1).trans_le hyge
  have hSm : ∀ t, Measurable[F t] (S t) := fun t => by
    obtain ⟨F1, h1, e1⟩ := measurable_gap_past a m (le_refl t)
    obtain ⟨F2, h2, e2⟩ := measurable_gap_past a m (zero_le : 0 ≤ t)
    have : S t = fun c => F1 ((X c).past t) - F2 ((X c).past t) + s := funext fun c => by
      simp only [S]; rw [e1, e2]
    rw [this]
    have hp : Measurable[F t] fun c => (X c).past t := hX.2.2.2.1 t
    exact ((h1.comp hp).sub (h2.comp hp)).add_const _
  have hSc : ∀ c, Continuous (S · c) := fun c =>
    ((((hXc c).2 _).add continuous_const).sub (hXc c).1).sub continuous_const |>.add continuous_const
  have hC3 : 0 ≤ C3 a (ε / 2) β := by
    have := (Real.rpow_pos_of_pos hδ (β - 2)).le
    have := hβ.1.le
    unfold C3; positivity
  have hlo : ε / 2 * η / 2 ≤ y := by
    have := mul_le_mul_of_nonneg_left hηs hδ.le
    have : 0 < ε / 2 * η := by positivity
    linarith
  have hhi : y ≤ (1 + Rw a) * y₀ + 1 := by
    have := mul_le_mul_of_nonneg_left hs.2.le (show 0 ≤ 1 + Rw a by linarith)
    linarith
  have hm1 := measure_reach_le (P := P) (𝓕 := F) (f := f) (e := -Real.sqrt q) (y := y) (s := s) (η := η)
    (y₀ := y₀) (lo := ε / 2 * η / 2) (hi := (1 + Rw a) * y₀ + 1) (n := n) hX.2.2.1
    (continuous_fd hη hηy hy₀) (abs_fd_le (q := q) (μ := μ) ha₀ hη hηy hy₀) hSm hSc N21_1Pair.continuous_codeNoise hB0
    (fun c => by simp [S]) ⟨hηs, hs.2.le⟩
    ⟨hlo, hhi⟩ (by positivity) (Nat.cast_nonneg n)
    (h := fun y => y ^ β) (h1 := fun y => β * y ^ (β - 1)) (h2 := fun y => β * (β - 1) * y ^ (β - 2))
    (fun y hy => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt)
    (fun y hy => hasDerivAt_pow_one hy) (fun y hy => hasDerivAt_pow_two hy)
    (fun y hy => Real.rpow_nonneg (le_of_lt hy) _) T
    (J := C3 a (ε / 2) β * (s ^ β / β)) (a := (ε / 2 * y₀) ^ β) (Real.rpow_pos_of_pos (by positivity) _)
    (G := G) (E := {c | ∃ t ≤ T, y₀ ≤ (X c).gap a m t ∧
      ∀ u ≤ t, |N u c| < n ∧ η < (X c).gap a m u}) hG ?_ ?_ ?_
  · refine hm1.trans (ENNReal.ofReal_le_ofReal ?_)
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
    exact add_le_add (Real.rpow_le_rpow hy0.le hyle hβ.1.le) le_rfl
  · -- the integrated generator
    intro c hc t _ hrange
    have hr := hrun c hc
    have hrange' : ∀ u ≤ t, (X c).gap a m u ∈ Icc η y₀ := fun u hu => hSg c hc u ▸ (hrange u hu).1
    have hJ0 : 0 ≤ C3 a (ε / 2) β * (s ^ β / β) :=
      mul_nonneg hC3 (div_nonneg (Real.rpow_nonneg hs.1.le _) hβ.1.le)
    by_cases hint : IntervalIntegrable (fun u => gnI f (fun y => β * y ^ (β - 1))
        (fun y => β * (β - 1) * y ^ (β - 2)) S N y (-Real.sqrt q) u c) volume 0 t
    swap
    · rw [intervalIntegral.integral_undef hint]; exact hJ0
    have hcont : Continuous fun u : ℝ => C3 a (ε / 2) β *
        (((X c).gap a m u.toNNReal - (X c).gap a i₀ u.toNNReal) ^ β * rt η ((X c).gap a m) u) :=
      continuous_const.mul (((((hr.cont m).comp continuous_real_toNNReal).sub
        ((hr.cont i₀).comp continuous_real_toNNReal)).rpow_const fun _ => .inr hβ.1.le).mul
          (continuous_rt hη (hr.cont m)))
    refine (intervalIntegral.integral_mono_on t.coe_nonneg hint (hcont.intervalIntegrable _ _)
      fun u hu => ?_).trans ?_
    · have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
      have hgu := hrange' _ hut
      have hgu0 : 0 < (X c).gap a m u.toNNReal := hη.trans_le hgu.1
      unfold gnI
      rw [hYp c hc _ fun v hv => (hrange v (hv.trans hut)).1, rt_eq hgu.1, hSg c hc]
      show β * _ ^ (β - 1) * fd _ _ _ _ _ _ + _ ≤ _
      rw [fd_eq hgu, neg_sq]
      have := gen_le (μ := μ) hq ha₀ hR hβ hδ hy₀ hsm (S := (X c).gap a m u.toNNReal)
        (Y := Yg a m (X c) u.toNNReal) (D := (X c).gap a m u.toNNReal - (X c).gap a i₀ u.toNNReal)
        ⟨hgu0, hgu.2⟩ (hD c hc _) (hYge c hc _) (abs_Yg_sub_le hr hm hi _)
      refine this.trans_eq ?_
      unfold C3
      ring
    · rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hC3
      refine (int_pow_le hη (hr.cont m) (hr.cont i₀) (hr.nc m) (hr.nc i₀)
        (fun v => hr.mono i₀ m v (hm i₀)) (fun v hv => ⟨(hrange' v hv).1, (hrange' v hv).2.trans hy₀⟩)
        (fun v _ => hr.diff m i₀ v) hβ.1).trans ?_
      refine div_le_div_of_nonneg_right (Real.rpow_le_rpow (hD c hc 0).1 ?_ hβ.1.le) hβ.1.le
      have := (hD c hc 0).2
      rwa [hg0 c hc m] at this ⊢
  · -- the localized event
    rintro c hc ⟨t, htT, hyt, hu⟩
    -- the first time at which the level is reached
    have hSc' : Continuous ((X c).gap a m) := (hrun c hc).cont m
    let A : Set ℝ≥0 := Icc 0 t ∩ {v | y₀ ≤ (X c).gap a m v}
    have hAcl : IsClosed A := isClosed_Icc.inter (isClosed_le continuous_const hSc')
    have hAne : A.Nonempty := ⟨t, ⟨zero_le, le_rfl⟩, hyt⟩
    have hv := hAcl.csInf_mem hAne (OrderBot.bddBelow _)
    set v := sInf A
    have hbelow : ∀ u ≤ v, (X c).gap a m u ≤ y₀ := by
      intro u huv
      by_contra hcon
      push Not at hcon
      -- continuity gives an earlier time at the level
      have h0 : (X c).gap a m 0 < y₀ := by rw [hg0 c hc m]; exact hs.2
      obtain ⟨w, hw, hwy⟩ := intermediate_value_Icc (zero_le : 0 ≤ u) hSc'.continuousOn
        ⟨h0.le, hcon.le⟩
      have hwA : w ∈ A := ⟨⟨zero_le, hw.2.trans (huv.trans hv.1.2)⟩, hwy.ge⟩
      have hvw : v ≤ w := csInf_le (OrderBot.bddBelow _) hwA
      have : w = u := le_antisymm hw.2 (huv.trans hvw)
      rw [this] at hwy
      exact absurd hwy hcon.ne'
    have hrange : ∀ u ≤ v, S u c ∈ Icc η y₀ := fun u huv => by
      rw [hSg c hc]; exact ⟨(hu u (huv.trans hv.1.2)).2.le, hbelow u huv⟩
    refine ⟨v, hv.1.2.trans htT, by rw [hSg c hc]; exact hv.2, fun u huv => ?_⟩
    have h1 := hu u (huv.trans hv.1.2)
    have h2 := hbelow u huv
    refine ⟨h1.1, by rw [hSg c hc]; exact h1.2, ?_, ?_⟩ <;>
      rw [hYp c hc u fun w hw => hrange w (hw.trans huv)]
    · refine lt_of_lt_of_le ?_ (hYge c hc u)
      have := mul_lt_mul_of_pos_left h1.2 hδ
      have : 0 < ε / 2 * η := by positivity
      linarith
    · have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + Rw a by linarith)
      linarith [hYle c hc u]
  · intro c hc t ht hrange
    rw [hYp c hc t fun u hu => (hrange u hu).1]
    have := hYge c hc t
    rw [← hSg c hc, ht] at this
    exact Real.rpow_le_rpow (by positivity) this hβ.1.le

end IGBlueprint.Lib.N35_2Fin
