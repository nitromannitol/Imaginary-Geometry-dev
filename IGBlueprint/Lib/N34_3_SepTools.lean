import IGBlueprint.S29LiftsData
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N30_1ArcSphereChart
import IGBlueprint.Lib.N24_5RayCore

/-! Node 34.3, card 04, tools for the separation of the two wall branches: the
complement of a proper simple log line under `exp` is connected, the gap
region between two such lines is connected once `exp` maps it bijectively onto
the slit, and the closure of a region can be read after packing. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

/-- The complement of a closed curve from `0` to `∞` which is simple is connected. -/
theorem slit_connected {f : ℝ → ℂ} (hf : Continuous f)
    (hinj : Function.Injective fun t => Complex.exp (f t))
    (hbot : Tendsto (fun t => (f t).re) atBot atBot)
    (htop : Tendsto (fun t => (f t).re) atTop atTop) :
    IsConnected (insert 0 (Complex.exp '' range f))ᶜ := by
  set g : ℝ → ℂ := fun t => Complex.exp (f t) with hg
  have hgc : Continuous g := Complex.continuous_exp.comp hf
  have hrange : Complex.exp '' range f = range g := (range_comp Complex.exp f).symm
  rw [hrange]
  set K : Set ℂ := insert 0 (range g) with hK
  have hg0 : Tendsto g atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := Real.tendsto_exp_atBot.comp hbot
    refine this.congr fun t => ?_
    simp [hg, Complex.norm_exp]
  have hgtop : Tendsto (fun t => ‖g t‖) atTop atTop := by
    have := Real.tendsto_exp_atTop.comp htop
    refine this.congr fun t => ?_
    simp [hg, Complex.norm_exp]
  have hg_ne : ∀ t, g t ≠ 0 := fun t => Complex.exp_ne_zero _
  -- a point off the curve
  have hKc : IsClosed K := by
    refine isClosed_of_closure_subset fun w hw => ?_
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    have hev : ∀ᶠ t in atTop, ‖w‖ + 1 < ‖g t‖ := hgtop.eventually_gt_atTop _
    have hw0' : 0 < ‖w‖ / 2 := by have := norm_pos_iff.2 hw0; positivity
    have hev0 : ∀ᶠ t in atBot, ‖g t‖ < ‖w‖ / 2 := by
      have := (tendsto_zero_iff_norm_tendsto_zero.1 hg0).eventually (gt_mem_nhds hw0')
      exact this
    obtain ⟨T, hT⟩ := eventually_atTop.1 hev
    obtain ⟨S, hS⟩ := eventually_atBot.1 hev0
    have hcpt : IsClosed (g '' Icc S T) := (isCompact_Icc.image hgc).isClosed
    refine Or.inr ?_
    by_contra hnot
    have hnot' : w ∉ g '' Icc S T := fun h => hnot (image_subset_range _ _ h)
    set V : Set ℂ := (g '' Icc S T)ᶜ ∩ (Metric.ball w (min 1 (‖w‖/2))) with hV
    have hVo : IsOpen V := hcpt.isOpen_compl.inter Metric.isOpen_ball
    have hwV : w ∈ V := ⟨hnot', Metric.mem_ball_self (lt_min one_pos hw0')⟩
    obtain ⟨u, huV, huK⟩ := mem_closure_iff.1 hw V hVo hwV
    have hud : ‖u - w‖ < min 1 (‖w‖/2) := by
      rw [← dist_eq_norm]; exact huV.2
    have hu1 : ‖u - w‖ < 1 := hud.trans_le (min_le_left _ _)
    have hu2 : ‖u - w‖ < ‖w‖/2 := hud.trans_le (min_le_right _ _)
    rcases huK with rfl | ⟨t, rfl⟩
    · rw [zero_sub, norm_neg] at hu2
      linarith
    · have htT : t ≤ T := by
        by_contra hc
        have h1 := hT t (le_of_lt (not_le.1 hc))
        have h2 : ‖g t‖ ≤ ‖w‖ + ‖g t - w‖ := by
          have := norm_add_le w (g t - w)
          rwa [add_sub_cancel] at this
        linarith
      have htS : S ≤ t := by
        by_contra hc
        have h1 := hS t (le_of_lt (not_le.1 hc))
        have h2 : ‖w‖ ≤ ‖g t‖ + ‖g t - w‖ := by
          have := norm_sub_le (g t) (g t - w)
          rwa [sub_sub_cancel] at this
        linarith
      exact huV.1 ⟨t, ⟨htS, htT⟩, rfl⟩
  have hne : (Kᶜ).Nonempty := by
    by_contra hcon
    have hall : ∀ w, w ∈ K := fun w => by
      by_contra h
      exact hcon ⟨w, h⟩
    -- an arc would contain a disc
    have h01 : ‖g 0‖ ≠ 0 := norm_ne_zero_iff.2 (hg_ne 0)
    have hr0 : 0 < ‖g 0‖ / 2 := by positivity
    obtain ⟨S, hS⟩ := eventually_atBot.1
      ((tendsto_zero_iff_norm_tendsto_zero.1 hg0).eventually (gt_mem_nhds hr0))
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hgtop.eventually_gt_atTop (‖g 0‖ * 2))
    set a := min S (-1) with ha
    set b := max T 1 with hb
    have hab : a < b := lt_of_le_of_lt (min_le_right _ _)
      (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    have ha0 : a < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    set c : ℝ → ℂ := fun u => g (a + (b-a)*u) with hc
    have hcc : ContinuousOn c (Icc 0 1) := (hgc.comp (by fun_prop)).continuousOn
    have hci : InjOn c (Icc 0 1) := by
      intro u _ v _ h
      have h' := hinj h
      have : (b-a)*u = (b-a)*v := by linarith
      exact mul_left_cancel₀ (ne_of_gt (sub_pos.2 hab)) this
    set τ := -a/(b-a) with hτ
    have hτ0 : 0 < τ := div_pos (by linarith) (by linarith)
    have hτ1 : τ < 1 := by rw [hτ, div_lt_one (by linarith)]; linarith
    have hcτ : c τ = g 0 := by
      have : a + (b-a)*τ = 0 := by
        rw [hτ, mul_div_cancel₀ _ (ne_of_gt (sub_pos.2 hab))]; ring
      simp [hc, this]
    refine N24_5Ray.not_ball_subset_arc hcc hci hτ0 hτ1 hr0 (fun w hw => ?_)
    rw [hcτ, Metric.mem_ball, dist_eq_norm] at hw
    have hw1 : ‖g 0‖ / 2 < ‖w‖ := by
      have := norm_sub_le w (w - g 0)
      rw [sub_sub_cancel] at this
      linarith
    have hw2 : ‖w‖ < ‖g 0‖ * 2 := by
      have := norm_add_le (g 0) (w - g 0)
      rw [add_sub_cancel] at this
      linarith
    rcases hall w with h | ⟨t, ht⟩
    · rw [h, norm_zero] at hw1
      linarith
    have htS : S < t := by
      by_contra h
      have := hS t (not_lt.1 h)
      rw [ht] at this
      linarith
    have htT : t < T := by
      by_contra h
      have := hT t (not_lt.1 h)
      rw [ht] at this
      linarith
    have hta : a ≤ t := (min_le_left _ _).trans htS.le
    have htb : t ≤ b := htT.le.trans (le_max_left _ _)
    refine ⟨(t-a)/(b-a), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    have : a + (b-a)*((t-a)/(b-a)) = t := by
      rw [mul_div_cancel₀ _ (ne_of_gt (sub_pos.2 hab))]; ring
    simp [hc, this, ht]
  obtain ⟨c, hc⟩ := hne
  have hc0 : c ≠ 0 := fun h => hc (Or.inl h)
  have hcg : ∀ t, g t ≠ c := fun t h => hc (Or.inr ⟨t, h⟩)
  -- the image arc under `z ↦ 1/(z-c)`
  set φ : ℂ → ℂ := fun z => (z - c)⁻¹ with hφ
  set w : ℝ → ℂ := fun u => if u ≤ 0 then φ 0 else if 1 ≤ u then 0 else
    φ (g (Real.log (u/(1-u)))) with hw
  have hw0 : w 0 = φ 0 := by simp [hw]
  have hw1 : w 1 = 0 := by
    have : ¬ (1:ℝ) ≤ 0 := by norm_num
    simp [hw, this]
  have hwm : ∀ u ∈ Ioo (0:ℝ) 1, w u = φ (g (logit u)) := fun u hu => by
    simp only [hw, if_neg (not_le.2 hu.1), if_neg (not_le.2 hu.2)]
    rfl
  have hφ0 : φ 0 ≠ 0 := by
    simp only [hφ, zero_sub, ne_eq, inv_eq_zero, neg_eq_zero]
    exact hc0
  have hφg : ∀ t, φ (g t) ≠ 0 := fun t => inv_ne_zero (sub_ne_zero.2 (hcg t))
  have hφinj : ∀ x y, φ x = φ y → x = y := fun x y h => by
    have := inv_injective h
    exact sub_left_inj.1 this
  have hφc : ∀ z, z ≠ c → ContinuousAt φ z := fun z hz =>
    (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 hz)
  have hwc : ContinuousOn w (Icc 0 1) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · subst h0
      have hsplit : Icc (0:ℝ) 1 ⊆ insert 0 (Ioo 0 1 ∪ {1}) := by
        intro x hx
        rcases eq_or_lt_of_le hx.1 with h | h
        · exact Or.inl h.symm
        rcases eq_or_lt_of_le hx.2 with h' | h'
        · exact Or.inr (Or.inr h')
        · exact Or.inr (Or.inl ⟨h, h'⟩)
      refine ContinuousWithinAt.mono ?_ hsplit
      rw [continuousWithinAt_insert_self, continuousWithinAt_union]
      refine ⟨?_, ?_⟩
      · rw [ContinuousWithinAt, hw0]
        have h1 : Tendsto (fun u => φ (g (logit u))) (𝓝[Ioo (0:ℝ) 1] 0) (𝓝 (φ 0)) :=
          (hφc 0 hc0.symm).tendsto.comp (hg0.comp tendsto_logit_zero)
        exact h1.congr' (eventually_mem_nhdsWithin.mono fun x hx => (hwm x hx).symm)
      · refine continuousWithinAt_of_notMem_closure ?_
        rw [closure_singleton, mem_singleton_iff]
        norm_num
    rcases eq_or_lt_of_le hu.2 with h1 | h1
    · subst h1
      have hsplit : Icc (0:ℝ) 1 ⊆ insert 1 (Ioo 0 1 ∪ {0}) := by
        intro x hx
        rcases eq_or_lt_of_le hx.2 with h | h
        · exact Or.inl h
        rcases eq_or_lt_of_le hx.1 with h' | h'
        · exact Or.inr (Or.inr h'.symm)
        · exact Or.inr (Or.inl ⟨h', h⟩)
      refine ContinuousWithinAt.mono ?_ hsplit
      rw [continuousWithinAt_insert_self, continuousWithinAt_union]
      refine ⟨?_, ?_⟩
      · rw [ContinuousWithinAt, hw1]
        have hsub : Tendsto (fun t => ‖g t - c‖) atTop atTop := by
          refine tendsto_atTop_mono (fun t => norm_sub_norm_le (g t) c) ?_
          exact tendsto_atTop_add_const_right _ _ hgtop
        have hφt : Tendsto (fun t => φ (g t)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine (tendsto_inv_atTop_zero.comp hsub).congr fun t => ?_
          simp [hφ, norm_inv]
        have h1 : Tendsto (fun u => φ (g (logit u))) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 0) :=
          hφt.comp tendsto_logit_one
        exact h1.congr' (eventually_mem_nhdsWithin.mono fun x hx => (hwm x hx).symm)
      · refine continuousWithinAt_of_notMem_closure ?_
        rw [closure_singleton, mem_singleton_iff]
        norm_num
    · have hmem : Ioo (0:ℝ) 1 ∈ 𝓝 u := Ioo_mem_nhds h0 h1
      have h3 : ContinuousAt (fun u => g (logit u)) u :=
        ContinuousAt.comp (g := g) (f := logit) hgc.continuousAt (continuousAt_logit ⟨h0, h1⟩)
      have h2 : ContinuousAt (fun u => φ (g (logit u))) u :=
        ContinuousAt.comp (g := φ) (f := fun u => g (logit u)) (hφc _ (hcg _)) h3
      refine (h2.congr ?_).continuousWithinAt
      exact Filter.mem_of_superset hmem fun x hx => (hwm x hx).symm
  have hwi : InjOn w (Icc 0 1) := by
    have hcase : ∀ x ∈ Icc (0:ℝ) 1, x = 0 ∨ x = 1 ∨ x ∈ Ioo (0:ℝ) 1 := fun x hx => by
      rcases eq_or_lt_of_le hx.1 with h | h
      · exact Or.inl h.symm
      rcases eq_or_lt_of_le hx.2 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h, h'⟩)
    intro x hx y hy h
    rcases hcase x hx with rfl | rfl | hx' <;> rcases hcase y hy with rfl | rfl | hy'
    · rfl
    · rw [hw0, hw1] at h; exact absurd h hφ0
    · rw [hw0, hwm y hy'] at h
      exact absurd (hφinj _ _ h).symm (hg_ne _)
    · rw [hw0, hw1] at h; exact absurd h.symm hφ0
    · rfl
    · rw [hw1, hwm y hy'] at h; exact absurd h.symm (hφg _)
    · rw [hw0, hwm x hx'] at h
      exact absurd (hφinj _ _ h) (hg_ne _)
    · rw [hw1, hwm x hx'] at h; exact absurd h (hφg _)
    · rw [hwm x hx', hwm y hy'] at h
      exact logit_injOn hx' hy' (hinj (hφinj _ _ h))
  have hconn : IsConnected (w '' Icc 0 1)ᶜ :=
    InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc zero_lt_one hwc hwi
  -- pull back
  set ψ : ℂ → ℂ := fun v => v⁻¹ + c with hψ
  have h0mem : (0:ℂ) ∈ w '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, hw1⟩
  have hψc : ContinuousOn ψ (w '' Icc 0 1)ᶜ := by
    intro v hv
    have : v ≠ 0 := fun h => hv (h ▸ h0mem)
    exact ((continuousAt_id.inv₀ this).add continuousAt_const).continuousWithinAt
  have himg : ψ '' (w '' Icc 0 1)ᶜ = Kᶜ \ {c} := by
    have hφψ : ∀ v, φ (ψ v) = v := fun v => by simp [hφ, hψ]
    have hψφ : ∀ z, ψ (φ z) = z := fun z => by simp [hφ, hψ]
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv0 : v ≠ 0 := fun h => hv (h ▸ h0mem)
      refine ⟨?_, ?_⟩
      · rintro (h | ⟨t, ht⟩)
        · refine hv ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
          rw [hw0, ← h, hφψ]
        · obtain ⟨u, hu, hut⟩ := logit_surj t
          refine hv ⟨u, Ioo_subset_Icc_self hu, ?_⟩
          rw [hwm u hu, hut, ht, hφψ]
      · intro h
        simp only [hψ, mem_singleton_iff, add_eq_right, inv_eq_zero] at h
        exact hv0 h
    · rintro ⟨hz, hzc⟩
      refine ⟨φ z, ?_, hψφ z⟩
      rintro ⟨u, hu, huz⟩
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · subst h0
        rw [hw0] at huz
        exact hz (Or.inl (hφinj _ _ huz).symm)
      rcases eq_or_lt_of_le hu.2 with h1 | h1
      · subst h1
        rw [hw1] at huz
        exact inv_ne_zero (sub_ne_zero.2 (by simpa using hzc)) huz.symm
      rw [hwm u ⟨h0, h1⟩] at huz
      exact hz (Or.inr ⟨_, hφinj _ _ huz⟩)
  have hd : IsConnected (Kᶜ \ {c}) := himg ▸ hconn.image ψ hψc
  refine hd.subset_closure diff_subset (fun z hz => ?_)
  by_cases hzc : z = c
  · rw [hzc]
    refine mem_closure_iff.2 fun V hV hcV => ?_
    have hVK : V ∩ Kᶜ ∈ 𝓝 c := (hV.inter hKc.isOpen_compl).mem_nhds ⟨hcV, hc⟩
    have : ((V ∩ Kᶜ) ∩ {c}ᶜ).Nonempty := by
      have h1 : V ∩ Kᶜ ∈ 𝓝[≠] c := mem_nhdsWithin_of_mem_nhds hVK
      exact Filter.nonempty_of_mem (inter_mem h1 self_mem_nhdsWithin)
    obtain ⟨u, ⟨huV, huK⟩, huc⟩ := this
    exact ⟨u, huV, huK, huc⟩
  · exact subset_closure ⟨hz, hzc⟩

/-- The region above a line with closed range is open. -/
theorem isOpen_above {a : Passage} (hc : IsClosed (range a.pos)) : IsOpen a.above := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hz
  have hzc : z ∈ (range a.pos)ᶜ := connectedComponentIn_subset _ _ (hY Y le_rfl)
  refine Filter.mem_of_superset
    ((hc.isOpen_compl.connectedComponentIn (x := z)).mem_nhds (mem_connectedComponentIn hzc))
    fun w hw => ?_
  refine eventually_atTop.2 ⟨Y, fun y hy => ?_⟩
  rw [connectedComponentIn_eq (hY y hy)]
  exact hw

/-- The region below a line with closed range is open. -/
theorem isOpen_below {a : Passage} (hc : IsClosed (range a.pos)) : IsOpen a.below := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  obtain ⟨Y, hY⟩ := eventually_atBot.1 hz
  have hzc : z ∈ (range a.pos)ᶜ := connectedComponentIn_subset _ _ (hY Y le_rfl)
  refine Filter.mem_of_superset
    ((hc.isOpen_compl.connectedComponentIn (x := z)).mem_nhds (mem_connectedComponentIn hzc))
    fun w hw => ?_
  refine eventually_atBot.2 ⟨Y, fun y hy => ?_⟩
  rw [connectedComponentIn_eq (hY y hy)]
  exact hw

/-- A region which `exp` maps bijectively onto a connected set is connected. -/
theorem connected_of_bijOn_exp {G S : Set ℂ} (hG : IsOpen G) (h : BijOn Complex.exp G S)
    (hS : IsConnected S) : IsConnected G := by
  obtain ⟨s, hs⟩ := hS.nonempty
  obtain ⟨g, hg, -⟩ := h.surjOn hs
  refine ⟨⟨g, hg⟩, fun U V hU hV hcov hGU hGV => ?_⟩
  have h1 : IsOpen (Complex.exp '' (G ∩ U)) := Complex.isOpenMap_exp _ (hG.inter hU)
  have h2 : IsOpen (Complex.exp '' (G ∩ V)) := Complex.isOpenMap_exp _ (hG.inter hV)
  have hsub : S ⊆ Complex.exp '' (G ∩ U) ∪ Complex.exp '' (G ∩ V) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := h.surjOn hy
    rcases hcov hx with hxU | hxV
    · exact Or.inl ⟨x, ⟨hx, hxU⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hx, hxV⟩, rfl⟩
  have hne : ∀ W : Set ℂ, (G ∩ W).Nonempty → (S ∩ Complex.exp '' (G ∩ W)).Nonempty := by
    intro W ⟨x, hx⟩
    exact ⟨_, h.mapsTo hx.1, mem_image_of_mem _ hx⟩
  obtain ⟨y, -, ⟨u, hu, hue⟩, ⟨v, hv, hve⟩⟩ :=
    hS.isPreconnected _ _ h1 h2 hsub (hne U hGU) (hne V hGV)
  have huv : u = v := h.injOn hu.1 hv.1 (hue.trans hve.symm)
  exact ⟨u, hu.1, hu.2, huv ▸ hv.2⟩

/-- The inverse of the packing on its image. -/
def unpackC (w : ℂ) : ℂ :=
  (Real.tan (π * w.re / 2) : ℂ) +
    (Real.tan (π * (w.im / (1 - |w.re|)) / 2) : ℂ) * Complex.I

theorem unpackC_packedC (w : ℂ) : unpackC (packedC w) = w := by
  have h1 : (1:ℝ) - |squeeze w.re| ≠ 0 := by
    have := abs_squeeze_lt w.re
    exact ne_of_gt (by linarith)
  unfold unpackC
  rw [packedC_re, packedC_im, mul_div_cancel_left₀ _ h1, tan_squeeze, tan_squeeze,
    Complex.re_add_im]

theorem continuousAt_unpackC (w : ℂ) : ContinuousAt unpackC (packedC w) := by
  have h1 : (1:ℝ) - |squeeze w.re| ≠ 0 := by
    have := abs_squeeze_lt w.re
    exact ne_of_gt (by linarith)
  have hcos : ∀ x : ℝ, |x| < 1 → Real.cos (π * x / 2) ≠ 0 := fun x hx => by
    refine ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · have := (abs_lt.1 hx).1
      nlinarith [Real.pi_pos]
    · have := (abs_lt.1 hx).2
      nlinarith [Real.pi_pos]
  have hre : ContinuousAt (fun u : ℂ => Real.tan (π * u.re / 2)) (packedC w) := by
    refine ContinuousAt.comp (g := Real.tan) (f := fun u : ℂ => π * u.re / 2)
      (Real.continuousAt_tan.2 ?_) (by fun_prop)
    rw [packedC_re]
    exact hcos _ (abs_squeeze_lt _)
  have him : ContinuousAt (fun u : ℂ => Real.tan (π * (u.im / (1 - |u.re|)) / 2)) (packedC w) := by
    refine ContinuousAt.comp (g := Real.tan) (f := fun u : ℂ => π * (u.im / (1 - |u.re|)) / 2)
      (Real.continuousAt_tan.2 ?_) ?_
    · rw [packedC_re, packedC_im, mul_div_cancel_left₀ _ h1]
      exact hcos _ (abs_squeeze_lt _)
    · refine ContinuousAt.div_const (continuousAt_const.mul
        (ContinuousAt.div Complex.continuous_im.continuousAt ?_ ?_)) 2
      · exact (continuous_const.sub (continuous_abs.comp Complex.continuous_re)).continuousAt
      · rw [packedC_re]; exact h1
  exact (Complex.continuous_ofReal.continuousAt.comp hre).add
    ((Complex.continuous_ofReal.continuousAt.comp him).mul continuousAt_const)

/-- Closure of a plane region can be read after packing. -/
theorem mem_closure_of_packed {S : Set ℂ} {w : ℂ} (h : packed w ∈ closure (packed '' S)) :
    w ∈ closure S := by
  have himg : packed '' S = pt '' (packedC '' S) := by
    rw [image_image]; rfl
  have h1 : packedC w ∈ closure (packedC '' S) := by
    have hi : IsInducing pt := OnePoint.isOpenEmbedding_coe.isInducing
    rw [hi.closure_eq_preimage_closure_image, mem_preimage, ← himg]
    exact h
  have h2 := (continuousAt_unpackC w).continuousWithinAt.mem_closure_image h1
  rw [unpackC_packedC, image_image] at h2
  simpa only [unpackC_packedC, image_id'] using h2

end IGBlueprint.Lib.N34_3
