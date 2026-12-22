import IGBlueprint.Lib.N27_4FinCap

/-!
# Node 27.4: the cap is valid

`Kit.cap_realizes`: the sector of the cap is incident to the receiver and to the incoming passage,
and the accumulated arguments of the incoming passage agree with the two-point lift.
`exists_cap`: the complete list of clauses.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint
open QuantumZipper (Hbar)
open IGBlueprint.Lib.N6_3Nest (cdisk cdisk_sub_closure halfDisk_sub_cdisk isCompact_cdisk)

variable {e : Side} {Γ Δ Γ' Δ' : ℝ≥0 → ℂ} {s₁ t₁ : ℝ≥0} {xb : ℝ} {W : ℂ → ℂ} {α : ℂ → ℝ}
  {q : ℝ≥0 → ℂ} {κ : ℝ≥0 → ℝ≥0} {a b : Passage} {ζ ξ : ℝ≥0∞} {τ σ : ℝ → ℝ≥0} {S T : ℝ≥0} {c : ℝ}
  {V : ℝ ≃o ℝ} {L : ℂ → ℂ → ℝ} {Y : ℝ} {ua ub : ℝ≥0 → ℝ} {sx S₂ : ℝ≥0} {κi : ℝ≥0 → ℝ≥0}

theorem argOf_pos_mul {x : ℝ} {z : ℂ} (h : ArgOf x z) {c : ℝ} (hc : 0 < c) : ArgOf x ((c : ℂ) * z) := by
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') h.1, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, Complex.ofReal_mul, mul_assoc, ← h.2]

theorem quot_scale (W : ℂ → ℂ) {c : ℂ} (hc : c ≠ 0) (z w : ℂ) :
    (W (c * w) - W (c * z)) / (w - z) = c * ((W (c * w) - W (c * z)) / (c * w - c * z)) := by
  rw [← mul_sub, ← mul_div_assoc, mul_div_mul_left _ _ hc]

theorem neg_sign_arg (e : Side) {Y : ℝ} (hY : 0 < Y) : (-((e.sign * Y : ℝ) : ℂ)).arg = e.select 0 π := by
  cases e
  · rw [show (-((Side.left.sign * Y : ℝ) : ℂ)) = (Y : ℂ) by simp [Side.sign], Complex.arg_ofReal_of_nonneg hY.le]
    rfl
  · rw [show (-((Side.right.sign * Y : ℝ) : ℂ)) = ((-Y : ℝ) : ℂ) by simp [Side.sign],
      Complex.arg_ofReal_of_neg (by linarith)]
    rfl

namespace Kit

theorem cap_pair (K : Kit e Γ Δ s₁ t₁ W α κ q a b ζ ξ τ σ S T c V L Y ua ub sx S₂ κi) :
    PairLift (closure (halfDisk 2)) (fun z => W (c * z)) (fun z w => L (c * z) (c * w)) := by
  have hmc : Continuous fun z : ℂ => (c : ℂ) * z := continuous_const.mul continuous_id
  refine ⟨K.hL.1.comp (f := fun p : ℂ × ℂ => ((c : ℂ) * p.1, (c : ℂ) * p.2))
    ((hmc.comp continuous_fst).prodMk (hmc.comp continuous_snd)).continuousOn fun p hp =>
      ⟨K.mem_bar _ hp.1, K.mem_bar _ hp.2.1, fun h => hp.2.2 (mul_left_cancel₀ K.c_ne h)⟩, ?_⟩
  intro z hz w hw hzw
  have h1 := K.hL.2 _ (K.mem_bar z hz) _ (K.mem_bar w hw) fun h => hzw (mul_left_cancel₀ K.c_ne h)
  refine ⟨?_, h1.2⟩
  rw [quot_scale W K.c_ne]
  exact argOf_pos_mul h1.1 K.hc

/-- The accumulated arguments of the incoming passage. -/
theorem cap_turn (K : Kit e Γ Δ s₁ t₁ W α κ q a b ζ ξ τ σ S T c V L Y ua ub sx S₂ κi)
    (hb : Rides b Δ' ξ σ) {v : ℝ} (hv : v ∈ Ioo 0 (ub t₁)) :
    b.arg v (ub t₁) - L ((e.sign * V.symm (t₁ - σ v) : ℝ) : ℂ) 0 = e.select 0 π := by
  have hiu := K.hub _ K.h1T
  have ht₁' : (0 : ℝ) < t₁ := K.ht₁
  have hY0 := K.hY0
  have key := turn_clause K.hL (Y := e.sign * Y) (mul_ne_zero (side_ne e) hY0.ne') K.hturn
    (p := b.pos) (a := b.arg) (I := Ico 0 1) hb.sec (v := fun t => ub ((t₁ : ℝ) - V (t * Y)).toNNReal)
    (T := ub t₁) hiu.1 ?_ ?_ ?_ (by rw [K.hbi, K.hW0]) ?_
  · have hv' : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1.le, hv.2.trans hiu.1.2⟩
    have h1 : (σ v : ℝ) < t₁ := by
      have := (hb.mono.lt_iff_lt hv' hiu.1).2 hv.2
      rw [hiu.2] at this; exact this
    have h2 : 0 < V.symm (t₁ - σ v) := by
      rw [OrderIso.lt_symm_apply, K.hV0]; linarith
    have h3 : V.symm (t₁ - σ v) ≤ Y := by
      rw [OrderIso.symm_apply_le, K.hVY]; linarith [(σ v).coe_nonneg]
    have h4 := key (V.symm (t₁ - σ v) / Y) ⟨div_pos h2 hY0, (div_le_one hY0).2 h3⟩
    have h5 : V.symm (t₁ - σ v) / Y * Y = V.symm (t₁ - σ v) := div_mul_cancel₀ _ hY0.ne'
    simp only [h5, OrderIso.apply_symm_apply, sub_sub_cancel, Real.toNNReal_coe, K.hub' v hv'] at h4
    rw [show V.symm (t₁ - σ v) / Y * (e.sign * Y) = e.sign * (V.symm (t₁ - σ v) / Y * Y) by ring, h5,
      neg_sign_arg e hY0] at h4
    exact h4
  · refine K.hubc.comp (continuous_real_toNNReal.comp (continuous_const.sub
      (V.continuous.comp (continuous_id.mul continuous_const)))).continuousOn fun t ht => ?_
    refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) K.h1T
    rw [Real.toNNReal_le_iff_le_coe]
    show (t₁ : ℝ) - V (t * Y) ≤ t₁
    linarith [K.hVp (mul_pos ht.1 hY0)]
  · intro t ht
    have h1 := K.hVp (mul_pos ht.1 hY0)
    have h2 : ((t₁ : ℝ) - V (t * Y)).toNNReal < t₁ := by
      rw [Real.toNNReal_lt_iff_lt_coe (by linarith [K.hpos (mul_pos ht.1 hY0) (by nlinarith [ht.2]) |>.1])]
      linarith
    exact ⟨(K.hub _ ((ENNReal.coe_lt_coe.2 h2).trans K.h1T)).1, (K.hubm _ _ K.h1T).1 h2⟩
  · intro t ht
    have h1 := K.hVp (mul_pos ht.1 hY0)
    obtain ⟨h3, h4⟩ := K.hpos (mul_pos ht.1 hY0) (by nlinarith [ht.2])
    have h2 : ((t₁ : ℝ) - V (t * Y)).toNNReal ≤ t₁ := by
      rw [Real.toNNReal_le_iff_le_coe]; linarith
    have h5 := K.hub _ ((ENNReal.coe_le_coe.2 h2).trans_lt K.h1T)
    rw [K.hbp _ h5.1 (by rw [h5.2]; exact h2.trans (K.ht₁κ.le.trans K.hκT)), h5.2, ← h4]
    congr 2; ring
  · have h1 : ub ((t₁ : ℝ) - V (1 * Y)).toNNReal = 0 := by
      rw [one_mul, K.hVY, sub_self, Real.toNNReal_zero, K.hub00]
    simp only [h1]
    exact hb.start _ ⟨K.hi0, hiu.1.2⟩

/-- The incident sector. -/
theorem cap_realizes (K : Kit e Γ Δ s₁ t₁ W α κ q a b ζ ξ τ σ S T c V L Y ua ub sx S₂ κi)
    (hp : Plate W α) (ha : Rides a Γ' ζ τ) (hb : Rides b Δ' ξ σ) :
    ∃ x y, (theCap W α L ua ub s₁ t₁ (κ sx) c).chart.realizes e a b (ua s₁) (ub t₁) x y ∧
      ∀ᶠ v in 𝓝[<] (ub t₁), b.arg v (ub t₁) - L (c * (y v : ℂ)) (c * 0) = e.select 0 π := by
  have hiu := K.hub _ K.h1T
  have hou := K.hua _ K.h1S
  have hc := K.hc
  have hcm : ∀ r : ℝ, (c : ℂ) * ((r / c : ℝ) : ℂ) = (r : ℂ) := fun r => by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hc.ne']
  have hmc : Continuous fun z : ℂ => (c : ℂ) * z := continuous_const.mul continuous_id
  have hIa : Ico (0 : ℝ) 1 ∈ 𝓝 (ua s₁) := Ico_mem_nhds K.ho0 hou.1.2
  have hIb : Ico (0 : ℝ) 1 ∈ 𝓝 (ub t₁) := Ico_mem_nhds K.hi0 hiu.1.2
  have hτ : ContinuousAt τ (ua s₁) := ha.cont.continuousAt hIa
  have hσ : ContinuousAt σ (ub t₁) := hb.cont.continuousAt hIb
  refine ⟨fun u => -(e.sign * -V.symm (s₁ - τ u)) / c, fun v => e.sign * V.symm (t₁ - σ v) / c,
    ⟨two_pos, ?_, K.inj_cap, ?_, K.cap_pair, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hp.cont.comp hmc.continuousOn fun z hz => K.mem_bar z hz
  · intro z hz
    have h1 : DifferentiableWithinAt ℂ W QuantumZipper.H ((c : ℂ) * z) := hp.hol _ (K.mem_up z hz)
    exact h1.comp z ((differentiable_id.const_mul (c : ℂ)).differentiableAt.differentiableWithinAt)
      fun w hw => K.mem_up w hw
  · show W (c * 0) = _
    rw [mul_zero, K.hao, K.hm, K.hW0]
  · show W (c * 0) = _
    rw [mul_zero, K.hbi, K.hW0]
  · have h1 : Tendsto (fun u => -(e.sign * -V.symm (s₁ - τ u)) / c) (𝓝 (ua s₁))
        (𝓝 (-(e.sign * -V.symm (s₁ - τ (ua s₁))) / c)) := by
      have h2 : ContinuousAt (fun u => (s₁ : ℝ) - τ u) (ua s₁) :=
        continuousAt_const.sub (NNReal.continuous_coe.continuousAt.comp hτ)
      exact (((V.symm.continuous.continuousAt.comp h2).neg.const_mul _).neg.div_const c).tendsto
    rw [hou.2, sub_self, K.hsymm0, neg_zero, mul_zero, neg_zero, zero_div] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · have h1 : Tendsto (fun v => e.sign * V.symm (t₁ - σ v) / c) (𝓝 (ub t₁))
        (𝓝 (e.sign * V.symm (t₁ - σ (ub t₁)) / c)) := by
      have h2 : ContinuousAt (fun u => (t₁ : ℝ) - σ u) (ub t₁) :=
        continuousAt_const.sub (NNReal.continuous_coe.continuousAt.comp hσ)
      exact (((V.symm.continuous.continuousAt.comp h2).const_mul _).div_const c).tendsto
    rw [hiu.2, sub_self, K.hsymm0, mul_zero, zero_div] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · have h1 : ∀ᶠ u in 𝓝 (ua s₁), τ u < S :=
      hτ.eventually (gt_mem_nhds (by rw [hou.2]; exact K.hs₁S₂.trans K.hS₂S))
    filter_upwards [nhdsWithin_le_nhds hIa, nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with u hu huS huo
    have h2 : s₁ < τ u := by
      have := (ha.mono.lt_iff_lt hou.1 hu).2 huo
      rwa [hou.2] at this
    have h2' : (s₁ : ℝ) < τ u := h2
    have h3 : 0 < -V.symm (s₁ - τ u) := by
      have : V.symm (s₁ - τ u) < 0 := by rw [OrderIso.symm_apply_lt, K.hV0]; linarith
      linarith
    refine ⟨?_, ?_⟩
    · have := opp_ray_of (e := e) (div_pos h3 hc)
      convert this using 1; ring
    · show W (c * ((_ / c : ℝ) : ℂ)) = _
      rw [hcm, K.hahead _ h2.le, K.hap u hu huS.le]
  · filter_upwards [nhdsWithin_le_nhds hIb, self_mem_nhdsWithin] with v hv hvo
    have h2 : σ v < t₁ := by
      have := (hb.mono.lt_iff_lt hv hiu.1).2 hvo
      rwa [hiu.2] at this
    have h2' : (σ v : ℝ) < t₁ := h2
    have h3 : 0 < V.symm (t₁ - σ v) := by rw [OrderIso.lt_symm_apply, K.hV0]; linarith
    refine ⟨?_, ?_⟩
    · have := ray_of (e := e) (div_pos h3 hc)
      convert this using 1; ring
    · show W (c * ((_ / c : ℝ) : ℂ)) = _
      rw [hcm, K.hback _ h2.le, K.hbp v hv (h2.le.trans (K.ht₁κ.le.trans K.hκT))]
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds K.hi0), self_mem_nhdsWithin] with v hv hvo
    rw [hcm, mul_zero]
    exact K.cap_turn hb ⟨hv, hvo⟩

theorem closure_H : closure IGBlueprint.H = Hbar := closure_upper

/-- **The cap is valid.** -/
theorem cap_valid (K : Kit e Γ Δ s₁ t₁ W α κ q a b ζ ξ τ σ S T c V L Y ua ub sx S₂ κi)
    (h : Wedge e Γ Δ xb W α s₁ t₁) (hF : Fut W Δ t₁ q κ) (hΓu : ∀ s > 0, 0 < (Γ s).im)
    (hΔu : ∀ t > 0, 0 < (Δ t).im) (ha : Rides a Γ' ζ τ) (hb : Rides b Δ' ξ σ) :
    (theCap W α L ua ub s₁ t₁ (κ sx) c).valid e a b := by
  have hiu := K.hub _ K.h1T
  have hou := K.hua _ K.h1S
  have hS₂ := K.hua _ K.h2S
  have hc := K.hc
  have hcY := K.hcY
  have hd : ∀ z ∈ halfDisk 2, DifferentiableAt ℂ W ((c : ℂ) * z) := fun z hz =>
    (h.plate.hol _ (K.mem_up z hz)).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (K.mem_up z hz))
  have hopp : ∀ x ∈ e.opp.ray ∩ Icc (-2) 2, ∃ s : ℝ≥0, s₁ < s ∧ s ≤ S₂ ∧ W (c * (x : ℂ)) = Γ s := by
    rintro x ⟨hx, hx2⟩
    obtain ⟨t, ht, rfl, htx⟩ := mem_opp_ray hx
    have ht2 : t ≤ 2 := by rw [← htx, abs_le]; exact hx2
    have hct : 0 < c * t := mul_pos hc ht
    have h1 : V (-(c * t)) < 0 := by rw [← K.hV0]; exact V.strictMono (by linarith)
    have h2 : V (-(2 * c)) ≤ V (-(c * t)) := V.monotone (by nlinarith)
    refine ⟨((s₁ : ℝ) + -V (-(c * t))).toNNReal, ?_, ?_, ?_⟩
    · rw [Real.lt_toNNReal_iff_coe_lt]; linarith
    · rw [Real.toNNReal_le_iff_le_coe, K.hS₂r]; linarith
    · rw [← K.hneg hct.le]
      congr 1; push_cast; ring
  have hray : ∀ x ∈ e.ray ∩ Icc (-2) 2, ∃ s : ℝ≥0, 0 < s ∧ s < t₁ ∧ W (c * (x : ℂ)) = Δ s := by
    rintro x ⟨hx, hx2⟩
    obtain ⟨t, ht, rfl, htx⟩ := mem_ray hx
    have ht2 : t ≤ 2 := by rw [← htx, abs_le]; exact hx2
    have hct : 0 < c * t := mul_pos hc ht
    have hctY : c * t < Y := by nlinarith
    have h1 : V (c * t) < t₁ := by rw [← K.hVY]; exact V.strictMono hctY
    have h2 := K.hVp hct
    refine ⟨((t₁ : ℝ) - V (c * t)).toNNReal, ?_, ?_, ?_⟩
    · rw [Real.toNNReal_pos]; linarith
    · rw [Real.toNNReal_lt_iff_lt_coe (by linarith)]; linarith
    · rw [← (K.hpos hct hctY.le).2]
      congr 1; push_cast; ring
  obtain ⟨x, y, hxy, hturn⟩ := K.cap_realizes h.plate ha hb
  refine ⟨rfl, ⟨⟨?_, ?_⟩, ?_⟩, K.hgateA _ K.hs₁ (K.hs₁S₂.trans K.hS₂S).le, K.hgateB, ⟨K.hi0, K.hif⟩,
    ⟨x, y, hxy, hturn⟩, ?_, ⟨ua S₂, ?_, K.hgateA _ (K.hs₁.trans K.hs₁S₂) K.hS₂S.le, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact h.plate.lift.1.comp (continuous_const.mul continuous_id).continuousOn fun z hz => K.mem_up z hz
  · intro z hz
    show ArgOf (α (c * z)) (deriv (fun z => W (c * z)) z)
    have h1 : HasDerivAt (fun z => W ((c : ℂ) * z)) (deriv W (c * z) * c) z := by
      have h2 : HasDerivAt (fun z : ℂ => (c : ℂ) * z) c z := by
        simpa using (hasDerivAt_id z).const_mul (c : ℂ)
      exact (hd z hz).hasDerivAt.comp z h2
    rw [h1.deriv, mul_comm (deriv W _) _]
    exact argOf_pos_mul (h.plate.lift.2 _ (K.mem_up z hz)) hc
  · intro z hz
    refine (K.hdiag _ (K.mem_up z hz)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((continuous_const.mul continuous_id).tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw h2
      exact hw (mul_left_cancel₀ K.c_ne h2)
  · intro z hz
    have hz' : z ∈ closure (halfDisk 2) := hz
    have hz2 := closure_halfDisk_sub hz'
    show (0 : ℝ) < (W (c * z)).im
    rcases (show (0 : ℝ) ≤ z.im from hz2.1).lt_or_eq with h1 | h1
    · refine h.plate.up ?_
      show (0 : ℝ) < ((c : ℂ) * z).im
      rw [Complex.im_ofReal_mul]; exact mul_pos hc h1
    · obtain ⟨r, rfl⟩ : ∃ r : ℝ, z = r := ⟨z.re, Complex.ext rfl (by rw [← h1, Complex.ofReal_im])⟩
      have hr : r ∈ Icc (-2 : ℝ) 2 := by
        have := hz2.2
        rw [Complex.norm_real, Real.norm_eq_abs] at this
        exact abs_le.1 this
      rcases neg_or_pos e r with h2 | ⟨t, ht, h2⟩ | ⟨t, ht, h2⟩
      · rw [h2, Complex.ofReal_zero, mul_zero, K.hW0]; exact hΔu _ K.ht₁
      · obtain ⟨s, hs, -, h3⟩ := hray r ⟨h2 ▸ ray_of ht, hr⟩
        rw [h3]; exact hΔu _ hs
      · obtain ⟨s, hs, -, h3⟩ := hopp r ⟨h2 ▸ opp_ray_of ht, hr⟩
        rw [h3]; exact hΓu _ (K.hs₁.trans hs)
  · show ua s₁ < ua S₂
    rw [← ha.mono.lt_iff_lt hou.1 hS₂.1, hou.2, hS₂.2]; exact K.hs₁S₂
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ (⟨v, hv, hv2⟩ | ⟨v, hv, hv2⟩)
    · have hv' : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_lt hS₂.1.2⟩
      have h1 : τ v ≤ S₂ := by rw [← hS₂.2]; exact (ha.mono.le_iff_le hv' hS₂.1).2 hv.2
      rw [K.hap v hv' (h1.trans K.hS₂S.le)] at hv2
      exact h.avoid _ (K.mem_up z hz) _ hv2.symm
    · have hv' : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_lt hiu.1.2⟩
      have h1 : σ v ≤ t₁ := by rw [← hiu.2]; exact (hb.mono.le_iff_le hv' hiu.1).2 hv.2
      have h1' : (σ v : ℝ) ≤ t₁ := h1
      rw [K.hbp v hv' (h1.trans (K.ht₁κ.le.trans K.hκT))] at hv2
      refine h.bank.off _ (K.mem_up z hz) ⟨t₁ - σ v, ?_⟩
      rw [rim_pos K.hm (by linarith), back_time]; exact hv2
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨s, hs, hs2, h3⟩ := hopp x hx
    have h4 := K.hua s ((ENNReal.coe_le_coe.2 hs2).trans_lt K.h2S)
    refine ⟨ua s, ⟨?_, ?_⟩, ?_⟩
    · show ua s₁ < ua s
      rw [← ha.mono.lt_iff_lt hou.1 h4.1, hou.2, h4.2]; exact hs
    · rw [← ha.mono.le_iff_le h4.1 hS₂.1, h4.2, hS₂.2]; exact hs2
    · rw [K.hap _ h4.1 (by rw [h4.2]; exact hs2.trans K.hS₂S.le), h4.2, ← h3]; rfl
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨s, hs, hs2, h3⟩ := hray x hx
    have h4 := K.hub s ((ENNReal.coe_lt_coe.2 hs2).trans K.h1T)
    refine ⟨ub s, ⟨h4.1.1, (K.hubm _ _ K.h1T).1 hs2⟩, ?_⟩
    rw [K.hbp _ h4.1 (by rw [h4.2]; exact hs2.le.trans (K.ht₁κ.le.trans K.hκT)), h4.2, ← h3]; rfl
  · intro t ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := K.fut_pos hF hb t ⟨ht.1, ht.2.le⟩
    have h6 : κi (σ t) < sx := by
      rw [← hF.mono.lt_iff_lt, h5, ← (K.hub _ K.h2T).2]
      exact (hb.mono.lt_iff_lt h1 (K.hub _ K.h2T).1).2 ht.2
    refine ⟨((c⁻¹ : ℝ) : ℂ) * q (κi (σ t)), ⟨?_, ?_⟩, ?_⟩
    · rw [closure_H]
      exact (K.scaled _ (hF.up _) 1 (by rw [one_mul]; exact (K.hsxl _ h6).le)).1
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc),
        inv_mul_lt_iff₀ hc, mul_one]
      exact K.hsxl _ h6
    · show W (c * (((c⁻¹ : ℝ) : ℂ) * _)) = _
      rw [K.c_inv, h4]
  · have hfu := K.hub _ K.h2T
    refine ⟨((c⁻¹ : ℝ) : ℂ) * q sx, ⟨?_, ?_⟩, ?_⟩
    · rw [closure_H]
      exact (K.scaled _ (hF.up _) 1 (by rw [one_mul, K.hsx])).1
    · show _ ∈ sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hc), K.hsx, inv_mul_cancel₀ hc.ne']
    · show W (c * (((c⁻¹ : ℝ) : ℂ) * _)) = _
      show _ = b.pos (ub (κ sx))
      rw [K.c_inv, hF.read, K.hbp _ hfu.1 (by rw [hfu.2]; exact K.hκT), hfu.2]

end Kit

/-- **The record cap.** -/
theorem exists_cap (h : Wedge e Γ Δ xb W α s₁ t₁) (hF : Fut W Δ t₁ q κ) (hm : Γ s₁ = Δ t₁)
    (hs₁ : 0 < s₁) (ht₁ : 0 < t₁) (hΔ0 : Δ 0 = xb) (hΓi : Function.Injective Γ)
    (hΔi : Function.Injective Δ) (hΓu : ∀ s > 0, 0 < (Γ s).im) (hΔu : ∀ t > 0, 0 < (Δ t).im)
    (ha : Rides a Γ' ζ τ) (hb : Rides b Δ' ξ σ) (hS : (S : ℝ≥0∞) < ζ) (hT : (T : ℝ≥0∞) < ξ)
    (hΓ' : ∀ s ≤ S, Γ' s = Γ s) (hΔ' : ∀ t ≤ T, Δ' t = Δ t) (hc : 0 < c)
    (hcY : ∀ Y : ℝ, W ((e.sign * Y : ℝ) : ℂ) = xb → 2 * c < Y)
    (hcS : W ((-(e.sign * (2 * c)) : ℝ) : ℂ) ∈ Γ '' Iio S)
    (hcT : ∀ s, (∀ r < s, ‖q r‖ < c) → κ s ≤ T) :
    ∃ R : RecordCap, R.chart.f = (fun z => W (c * z)) ∧ R.arg = (fun z => α (c * z)) ∧
      R.valid e a b ∧
      (∃ s : ℝ≥0, 0 < s ∧ ‖q s‖ = c ∧ (∀ r < s, ‖q r‖ < c) ∧
        R.segment b = Curve.ofFun fun u => pt (((c⁻¹ : ℝ) : ℂ) * q ((s : ℝ) * u).toNNReal)) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, a.pos s = b.pos t → Γ' (τ s) = Γ (τ s) →
        (∃ r, σ t = κ r ∧ ∀ r' ≤ r, ‖q r'‖ < c) → R.covers a b s t := by
  obtain ⟨V, L, Y, ua, ub, sx, S₂, κi, K⟩ := exists_kit h hF hm hs₁ ht₁ hΔ0 hΓi hΔi hΓu hΔu ha hb hS hT
    hΓ' hΔ' hc hcY hcS hcT
  exact ⟨theCap W α L ua ub s₁ t₁ (κ sx) c, rfl, rfl, K.cap_valid h hF hΓu hΔu ha hb,
    ⟨sx, K.hsx0, K.hsx, K.hsxl, K.cap_segment hF hb⟩,
    fun s hs t ht hst hag ⟨r, hr, hr'⟩ => K.cap_covers h hF ha hb hs ht hst hag hr hr'⟩

end IGBlueprint.Lib.N27_4Fin
