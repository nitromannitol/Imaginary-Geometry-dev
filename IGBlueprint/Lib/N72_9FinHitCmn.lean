import IGBlueprint.Lib.N72_9FinCut
import IGBlueprint.Lib.N65_4FinGo
import IGBlueprint.Lib.N15_8FinArc
import IGBlueprint.Lib.N72_9Fin

/-!
# Node 72.9, `HitStep`: the common start of the banks

The left bank `A` is compared with the image `B` of the right bank `R` on the next sheet (`coverShift 1`). Both begin with one line (`start`). If they go on together at each
common start which ends over the half-plane, then they agree up to the first point of `A` which is not over the half-plane, and this point is an inner point of both banks,
since neither bank passes the opening on another sheet (`joint_of_go`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9FinHit
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_9Fin IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N59_1Fin (Ahead)
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked map_ofFun ofFun_reparam ofFun_run)

/-- One turn. -/
def tw : ℂ := 2 * π * Complex.I

theorem shift_kp (v : ℂ) : coverShift 1 (kp v) = kp (v + tw) := by
  have h : ∀ v : ℂ, kp v = exchange (pt (-Complex.I * v)) := fun _ => rfl
  rw [h, h]
  show exchange (translate ((fullTurn : ℂ) * ((1 : ℤ) : ℂ)) (exchange (exchange (pt (-Complex.I * v))))) = _
  rw [N3_2.exchange_exchange]
  show exchange (pt (_ + _)) = _
  congr 2
  unfold tw fullTurn; push_cast
  linear_combination (2 * π : ℂ) * Complex.I_sq

theorem shift_cont : Continuous (coverShift 1) :=
  N17_2Rev.continuous_exchange.comp ((N5_2.continuous_translate _).comp N17_2Rev.continuous_exchange)

theorem shift_zero : coverShift 1 (pt 0) = pt 0 := by
  have e : exchange (pt 0) = pole := by simp [exchange, dilation, invert, atInfinity, pt, pole]
  have e' : exchange pole = pt 0 := by rw [← e, N3_2.exchange_exchange]
  show exchange (translate _ (exchange (pt 0))) = pt 0
  rw [e]; exact e'

theorem shift_inj : Function.Injective (coverShift 1) := by
  intro a b h
  by_cases ha : a = pt 0 <;> by_cases hb : b = pt 0
  · rw [ha, hb]
  · rw [ha, shift_zero, ← kp_kv hb, shift_kp] at h; exact absurd h.symm (kp_ne _)
  · rw [hb, shift_zero, ← kp_kv ha, shift_kp] at h; exact absurd h (kp_ne _)
  · rw [← kp_kv ha, ← kp_kv hb, shift_kp, shift_kp] at h
    rw [← kp_kv ha, ← kp_kv hb, add_right_cancel (kp_inj h)]

theorem shift_proj (a : Sph) : coneProjection (coverShift 1 a) = coneProjection a := by
  by_cases ha : a = pt 0
  · rw [ha, shift_zero]
  · rw [← kp_kv ha, shift_kp, proj_kp, proj_kp, Complex.exp_add]
    unfold tw; rw [Complex.exp_two_pi_mul_I, mul_one]

theorem kp_half {v : ℂ} : kp v ∈ half ↔ v.re < 0 := by
  constructor
  · intro h; have := kv_re_lt h; rwa [kv_kp] at this
  · intro h
    have h0 : v ≠ 0 := fun e => by rw [e] at h; exact lt_irrefl _ h
    refine ⟨coverTurn v, ?_, (kp_eq h0).symm⟩
    show 0 < (coverTurn v).im
    have h1 := Complex.normSq_pos.2 h0
    have e : (coverTurn v).im = -v.re / Complex.normSq v := by
      unfold coverTurn; rw [Complex.div_im]; simp
    rw [e]; exact div_pos (neg_pos.2 h) h1

theorem shift_half {a : Sph} : coverShift 1 a ∈ half ↔ a ∈ half := by
  by_cases ha : a = pt 0
  · rw [ha, shift_zero]
  · rw [← kp_kv ha, shift_kp, kp_half, kp_half]; unfold tw; simp

theorem pole_half : pole ∉ half := by rw [← kp_zero, kp_half]; simp

/-- The clock of the image on the next sheet. -/
theorem exists_next {R : Curve} (hR : R.Simple) : ∃ κ, Clk κ ∧ StrictMonoOn κ (Icc 0 1) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, (R.map (coverShift 1)).run (κ r) = coverShift 1 (R.run r) := by
  have hc : ContinuousOn R.run (Icc 0 1) := (N17_2Window.continuous_run R).continuousOn
  have h1 : R.map (coverShift 1) = Curve.ofFun fun s => coverShift 1 (R.run s) := by
    conv_lhs => rw [← ofFun_run R]
    exact map_ofFun hc (shift_cont.comp_continuousOn hc)
  obtain ⟨κ, h⟩ := exists_clocked (shift_cont.comp_continuousOn hc)
  refine ⟨κ, h.toClk, h.strict fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun e => ?_⟩, fun r hr => by rw [h1]; exact h.run r hr⟩
  exact hab.ne' (hR ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ (shift_inj e))

variable {A R : Curve} {κ : ℝ → ℝ}

theorem next_simple (hR : R.Simple) (hκ : Clk κ) (hr : ∀ r ∈ Icc (0 : ℝ) 1, (R.map (coverShift 1)).run (κ r) = coverShift 1 (R.run r)) :
    (R.map (coverShift 1)).Simple := by
  intro a ha b hb e
  obtain ⟨u, hu, rfl⟩ := hκ.surj ha
  obtain ⟨w, hw, rfl⟩ := hκ.surj hb
  rw [hr u hu, hr w hw] at e
  rw [hR hu hw (shift_inj e)]

theorem mul_le1 {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := (mul_le_of_le_one_left hb0 ha).trans hb

theorem simple_part (hA : A.Simple) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : (A.part 0 t).Simple := by
  intro a ha b hb e
  rw [N48_3Fin.part_run A ⟨h0.le, h1⟩ ha, N48_3Fin.part_run A ⟨h0.le, h1⟩ hb] at e
  exact mul_left_cancel₀ h0.ne' (hA ⟨mul_nonneg h0.le ha.1, mul_le1 h1 ha.1 ha.2⟩ ⟨mul_nonneg h0.le hb.1, mul_le1 h1 hb.1 hb.2⟩ e)

/-- **The common start.** -/
theorem start (hA : A.Simple) (hR : R.Simple) (hA0 : A.start = pt 0) (hR0 : R.start = pt 0) (hA1 : A.finish = pole) (hR1 : R.finish = pole)
    (hκ : Clk κ) (hκs : StrictMonoOn κ (Icc 0 1)) (hr : ∀ r ∈ Icc (0 : ℝ) 1, (R.map (coverShift 1)).run (κ r) = coverShift 1 (R.run r))
    {ℓ : ℝ → ℂ} {S : ℝ} (hℓ : ProperLine ℓ) (gR : ∀ u ≤ S, kp (ℓ u) ∈ R.trace) (gA : ∀ u ≤ S, kp (deck 1 (ℓ u)) ∈ A.trace) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1, A.part 0 t = (R.map (coverShift 1)).part 0 v ∧ ∀ s ∈ Ioc (0 : ℝ) t, A.run s ∈ half := by
  set B := R.map (coverShift 1) with hB
  obtain ⟨S', hS'⟩ := eventually_atBot.1 (hℓ.lo.eventually (eventually_lt_atBot 0))
  have hS1 : min S S' ≤ S := min_le_left _ _
  have hS2 : min S S' ≤ S' := min_le_right _ _
  set T := min S S'
  have dk : ∀ v, deck 1 v = v + tw := fun v => by unfold deck tw fullTurn; push_cast; ring
  have hre : ∀ t ≤ T, (ℓ t).re < 0 := fun t ht => hS' t (ht.trans hS2)
  have hre' : ∀ t ≤ T, ((deck 1 ∘ ℓ) t).re < 0 := fun t ht => by
    show (deck 1 (ℓ t)).re < 0
    rw [dk]; unfold tw; simpa using hre t ht
  obtain ⟨v, hv, e1, e2⟩ := cut hR hR0 hR1 hℓ hre fun t ht => gR t (ht.trans hS1)
  obtain ⟨t, ht, e3, e4⟩ := cut hA hA0 hA1 (N29_2.properLine_deck hℓ 1) hre' fun t ht => gA t (ht.trans hS1)
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hvI := Ioo_subset_Icc_self hv
  have hkv : κ v ∈ Ioo (0 : ℝ) 1 := ⟨hκ.zero ▸ hκs i0 hvI hv.1, hκ.one ▸ hκs hvI i1 hv.2⟩
  have hBs := next_simple hR hκ hr
  have hB0 : B.run 0 = pt 0 := by
    have := hr 0 i0
    rw [hκ.zero] at this
    rw [this, show R.run 0 = pt 0 from hR0, shift_zero]
  refine ⟨t, ht, κ v, hkv, ?_, fun s hs => ?_⟩
  · refine N15_8Fin.ext_trace (simple_part hA ht.1 ht.2.le) (simple_part hBs hkv.1 hkv.2.le) ?_ ?_
    · rw [N60_4Fin.part_start, N60_4Fin.part_start, hB0]; exact hA0
    · rw [N15_1.trace_part _ le_rfl ht.1.le ht.2.le, N15_1.trace_part _ le_rfl hkv.1.le hkv.2.le]
      have k : ∀ {c : Curve} {b : ℝ}, 0 ≤ b → c.run '' Icc 0 b = insert (c.run 0) (c.run '' Ioc 0 b) := fun {c b} hb => by
        rw [← image_insert_eq, Ioc_insert_left hb]
      rw [k ht.1.le, k hkv.1.le, hB0, show A.run 0 = pt 0 from hA0, e4]
      congr 1
      have e5 : B.run '' Ioc 0 (κ v) = coverShift 1 '' (R.run '' Ioc 0 v) := by
        ext y; constructor
        · rintro ⟨u, hu, rfl⟩
          obtain ⟨w, hw, rfl⟩ := hκ.surj (⟨hu.1.le, hu.2.trans hkv.2.le⟩ : u ∈ Icc (0:ℝ) 1)
          refine ⟨_, ⟨w, ⟨lt_of_le_of_ne hw.1 fun h => ?_, ?_⟩, rfl⟩, (hr w hw).symm⟩
          · rw [← h, hκ.zero] at hu; exact lt_irrefl _ hu.1
          · by_contra h; exact absurd (hκs hvI hw (not_le.1 h)) (not_lt.2 hu.2)
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          have hw' : w ∈ Icc (0:ℝ) 1 := ⟨hw.1.le, hw.2.trans hv.2.le⟩
          exact ⟨κ w, ⟨hκ.zero ▸ hκs i0 hw' hw.1, hκ.mono hw' hvI hw.2⟩, hr w hw'⟩
      rw [e5, e2, image_image]
      refine image_congr fun u _ => ?_
      rw [shift_kp]
      show kp (deck 1 (ℓ u)) = _
      rw [dk]
  · obtain ⟨u, hu, e5⟩ : A.run s ∈ (fun t => kp ((deck 1 ∘ ℓ) t)) '' Iic T := e4 ▸ ⟨s, hs, rfl⟩
    rw [← e5]; exact kp_half.2 (hre' u hu)

/-- **The common start up to the circle.** The banks go on together over the half-plane (`hgo`), and neither passes the opening on the sheet of the other. -/
theorem joint_of_go {Z : BankPair} {A R : Curve} (eA : Z .left = A) (eR : Z .right = R) (hA : A.Simple) (hR : R.Simple) (hA0 : A.start = pt 0) (hR0 : R.start = pt 0)
    (hA1 : A.finish = pole) (hR1 : R.finish = pole) (hAF : ContinuousOn coneProjection A.trace)
    (hRF : ContinuousOn coneProjection R.trace) (nA : kp tw ∉ A.trace) (nR : kp (-tw) ∉ R.trace)
    {ℓ : ℝ → ℂ} {S : ℝ} (hℓ : ProperLine ℓ) (gR : ∀ u ≤ S, kp (ℓ u) ∈ R.trace) (gA : ∀ u ≤ S, kp (deck 1 (ℓ u)) ∈ A.trace)
    (hgo : ∀ κ, Clk κ → StrictMonoOn κ (Icc 0 1) → (∀ r ∈ Icc (0 : ℝ) 1, (R.map (coverShift 1)).run (κ r) = coverShift 1 (R.run r)) →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, A.part 0 t = (R.map (coverShift 1)).part 0 (κ w) → A.run t ∈ half → Ahead A (R.map (coverShift 1)) t (κ w)) :
    ∃ t v, Joint Z t v := by
  obtain ⟨κ, hκ, hκs, hr⟩ := exists_next hR
  set B := R.map (coverShift 1) with hB
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨t₀, ht₀, v₀, hv₀, h0, hbef⟩ := start hA hR hA0 hR0 hA1 hR1 hκ hκs hr hℓ gR gA
  have hne : A.run t₀ ≠ A.run 0 := fun e => ht₀.1.ne' (hA (Ioo_subset_Icc_self ht₀) i0 e)
  obtain ⟨t, ht, t', ht', htt, hcom, hend⟩ := N65_4Fin.go_far (P := fun t => A.run t ∈ half) (Ioo_subset_Icc_self ht₀) (Ioo_subset_Icc_self hv₀) h0 hne
    fun t ht t' ht' _ e hP => by
      obtain ⟨w, hw, rfl⟩ := hκ.surj (Ioo_subset_Icc_self ht')
      refine hgo κ hκ hκs hr t ht w ⟨lt_of_le_of_ne hw.1 fun h => ?_, lt_of_le_of_ne hw.2 fun h => ?_⟩ e hP
      · rw [← h, hκ.zero] at ht'; exact lt_irrefl _ ht'.1
      · rw [h, hκ.one] at ht'; exact lt_irrefl _ ht'.2
  have hrun := (N65_4Fin.head_iff (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self ht')).1 hcom
  have hB1 : B.run 1 = kp tw := by
    have := hr 1 i1
    rwa [hκ.one, show R.run 1 = kp 0 from hR1.trans kp_zero.symm, shift_kp, zero_add] at this
  have htw : kp tw ∉ half := by rw [kp_half]; unfold tw; simp
  -- the bank leaves the half-plane by the time `t`
  have hoff : A.run t ∉ half := by
    rcases hend with h | h | h
    · rw [h, show A.run 1 = pole from hA1]; exact pole_half
    · have := hrun 1 i1
      rw [mul_one, mul_one, h, hB1] at this
      rw [this]; exact htw
    · exact h
  -- the first such time
  have ho : IsOpen half := N1_1.isOpen_half
  have hK : IsCompact (Icc t₀ t ∩ A.run ⁻¹' halfᶜ) := isCompact_Icc.inter_right (ho.isClosed_compl.preimage (N17_2Window.continuous_run A))
  obtain ⟨s, ⟨hs, hsn⟩, hmin⟩ := hK.exists_isLeast ⟨t, ⟨htt, le_rfl⟩, hoff⟩
  have hs0 : 0 < s := ht₀.1.trans_le hs.1
  have hin : ∀ r ∈ Ioo (0 : ℝ) s, A.run r ∈ half := fun r hr => by
    by_contra h
    have h1 : t₀ < r := not_le.1 fun h2 => h (hbef r ⟨hr.1, h2⟩)
    exact absurd (hmin ⟨⟨h1.le, hr.2.le.trans hs.2⟩, h⟩) (not_le.2 hr.2)
  have hq : s / t ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hs0 ht.1, (div_le_one ht.1).2 hs.2⟩
  obtain ⟨w, hw, hwk⟩ := hκ.surj (⟨(mul_pos ht'.1 hq.1).le, mul_le1 ht'.2 hq.1.le hq.2⟩ : t' * (s / t) ∈ Icc (0 : ℝ) 1)
  have hw0 : 0 < w := lt_of_le_of_ne hw.1 fun h => by
    rw [← h, hκ.zero] at hwk; exact (mul_pos ht'.1 hq.1).ne hwk
  have hcs : ∀ r ∈ Icc (0 : ℝ) 1, A.run (s * r) = B.run (κ w * r) := fun r hr' => by
    have := hrun (s / t * r) ⟨mul_nonneg hq.1.le hr'.1, mul_le1 hq.2 hr'.1 hr'.2⟩
    rw [show t * (s / t * r) = s * r by field_simp [ht.1.ne'], ← mul_assoc] at this
    rw [hwk]; exact this
  have hsw : A.run s = coverShift 1 (R.run w) := by
    have := hcs 1 i1
    rw [mul_one, mul_one, hr w hw] at this; exact this
  have hs1 : s < 1 := lt_of_le_of_ne (hs.2.trans ht.2) fun h => nR ⟨w, hw, by
    have h1 : R.run w ≠ pt 0 := fun e => hw0.ne' (hR hw i0 (e.trans hR0.symm))
    rw [h, show A.run 1 = kp 0 from hA1.trans kp_zero.symm, ← kp_kv h1, shift_kp] at hsw
    rw [← kp_kv h1]; congr 1; linear_combination -(kp_inj hsw)⟩
  have hw1 : w < 1 := lt_of_le_of_ne hw.2 fun h => nA ⟨s, ⟨hs0.le, hs1.le⟩, by
    rw [hsw, h, show R.run 1 = kp 0 from hR1.trans kp_zero.symm, shift_kp, zero_add]⟩
  have hkw : 0 < κ w := hκ.zero ▸ hκs i0 hw hw0
  have hrc : Continuous A.run := N17_2Window.continuous_run A
  -- the point is in the disc exactly over the half-plane
  have hproj : ∀ r ∈ Ioc (0 : ℝ) 1, coneProjection (A.run r) = pt (Complex.exp (kv (A.run r))) := fun r hr' => by
    rw [← proj_kp, kp_kv fun e => hr'.1.ne' (hA (Ioc_subset_Icc_self hr') i0 (e.trans hA0.symm))]
  refine ⟨s, w, ⟨hs0, hs1⟩, ⟨hw0, hw1⟩, ?_, ?_, fun r hr' => ?_⟩
  · rw [eA, eR, N60_4Fin.part_map le_rfl hs0.le hs1.le hAF, N60_4Fin.part_map le_rfl hw0.le hw1.le hRF]
    have hψ : Clk fun r => κ (w * r) / κ w := by
      have m : ∀ r ∈ Icc (0:ℝ) 1, w * r ∈ Icc (0:ℝ) 1 := fun r h => ⟨mul_nonneg hw0.le h.1, mul_le1 hw1.le h.1 h.2⟩
      refine ⟨fun a ha b hb hab => div_le_div_of_nonneg_right (hκ.mono (m a ha) (m b hb) (mul_le_mul_of_nonneg_left hab hw0.le)) hkw.le,
        fun a ha => ⟨div_nonneg (hκ.maps (m a ha)).1 hkw.le, (div_le_one hkw).2 (hκ.mono (m a ha) hw (mul_le_of_le_one_right hw0.le ha.2))⟩, fun y hy => ?_⟩
      obtain ⟨u, hu, e⟩ := hκ.surj (⟨mul_nonneg hkw.le hy.1, mul_le1 (hκ.maps hw).2 hy.1 hy.2⟩ : κ w * y ∈ Icc (0:ℝ) 1)
      have huw : u ≤ w := not_lt.1 fun h => by
        have := hκs hw hu h
        rw [e] at this; nlinarith [hy.2]
      refine ⟨u / w, ⟨div_nonneg hu.1 hw0.le, (div_le_one hw0).2 huw⟩, ?_⟩
      show κ (w * (u / w)) / κ w = y
      rw [mul_div_cancel₀ _ hw0.ne', e, mul_div_cancel_left₀ _ hkw.ne']
    refine (ofFun_reparam ?_ hψ fun u hu => ?_).symm
    · exact hAF.comp (hrc.comp (by fun_prop)).continuousOn fun u hu => ⟨_, ⟨by nlinarith [hu.1], by nlinarith [hu.1, hu.2]⟩, rfl⟩
    · have hwu : w * u ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hw0.le hu.1, mul_le1 hw1.le hu.1 hu.2⟩
      show coneProjection (A.run (0 + (s - 0) * (κ (w * u) / κ w))) = coneProjection (R.run (0 + (w - 0) * u))
      rw [zero_add, sub_zero, zero_add, sub_zero, hcs _ (hψ.maps hu), mul_div_cancel₀ _ hkw.ne', hr _ hwu, shift_proj]
  · rw [eA, hproj s ⟨hs0, hs1.le⟩]
    rintro ⟨z, hz, e⟩
    have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (show z ∈ Metric.ball (0 : ℂ) 1 from hz)
    rw [OnePoint.coe_injective e, Complex.norm_exp, Real.exp_lt_one_iff] at h1
    refine hsn ?_
    rw [← kp_kv fun e => hs0.ne' (hA ⟨hs0.le, hs1.le⟩ i0 (e.trans hA0.symm)), kp_half]; exact h1
  · rw [eA]
    rcases hr'.1.eq_or_lt with h | h
    · rw [← h, show A.run 0 = pt 0 from hA0]
      refine ⟨0, Metric.mem_ball_self one_pos, ?_⟩
      show pt 0 = dilation (-1) (coverDisk Complex.I (pt 0))
      simp [coverDisk, dilation, atInfinity, pt]
    · rw [hproj r ⟨h, hr'.2.le.trans hs1.le⟩]
      refine ⟨_, ?_, rfl⟩
      show _ ∈ Metric.ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
      exact kv_re_lt (hin r ⟨h, hr'.2⟩)

end IGBlueprint.Lib.N72_9FinHit
