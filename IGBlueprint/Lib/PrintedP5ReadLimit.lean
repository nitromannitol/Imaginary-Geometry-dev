import IGBlueprint.Lib.PrintedP5HeightRead
import IGBlueprint.Lib.PrintedP5OffArc

/-!
# IG IV, Theorem 1.7: two means with the same readings differ by a constant at the arcs

Two samples have the same stopped line, and their means are read with the same rule, up to the constants `c₁` and `c₂`.
Then the difference of the two means tends to `c₂ - c₁` in every conformal half disk whose diameter lies in a simple arc
of the stopped line (`read_limit`). The set `K` off which the means live may be larger than the line, and other parts
of it may touch the arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N46_2Fin (Arcy size_lt arcy_of_cont lifted_eq)

/-- Two functions which are odd across the diameter after the same function and two constants are taken off differ at
the centre by the difference of the constants. -/
theorem odd_limit {ρ : ℝ} (hρ : 0 < ρ) {g₁ g₂ m : ℂ → ℝ} {c₁ c₂ : ℝ}
    (h1 : oddAcross ρ fun z => g₁ z - (m z + c₁)) (h2 : oddAcross ρ fun z => g₂ z - (m z + c₂)) :
    Tendsto (fun z => g₂ z - g₁ z) (𝓝[IGBlueprint.H] 0) (𝓝 (c₂ - c₁)) := by
  obtain ⟨u₁, hu₁, he₁, ho₁⟩ := h1
  obtain ⟨u₂, hu₂, he₂, ho₂⟩ := h2
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self hρ
  have z₁ : u₁ 0 = 0 := by
    have := ho₁ 0 h0
    rw [star_zero] at this
    linarith
  have z₂ : u₂ 0 = 0 := by
    have := ho₂ 0 h0
    rw [star_zero] at this
    linarith
  have hc : Tendsto (fun z => u₂ z - u₁ z + (c₂ - c₁)) (𝓝[IGBlueprint.H] 0) (𝓝 (u₂ 0 - u₁ 0 + (c₂ - c₁))) :=
    (((hu₂ 0 h0).1.continuousAt.sub (hu₁ 0 h0).1.continuousAt).tendsto.mono_left nhdsWithin_le_nhds).add_const _
  rw [z₁, z₂, sub_zero, zero_add] at hc
  have hd : halfDisk ρ ∈ 𝓝[IGBlueprint.H] (0 : ℂ) := by
    have h9 := N30_2Fin.halfDisk_mem_nhdsWithin (r := ρ) (x := 0) ⟨by linarith, hρ⟩
    rwa [Complex.ofReal_zero] at h9
  refine hc.congr' ?_
  filter_upwards [hd] with z hz
  rw [he₂ hz, he₁ hz]
  dsimp only
  ring

variable {a b : OffRay} {S : ℝ}

/-- An arc of a stopped line, found on every line with the same stopped curve. -/
theorem arc_second (ha : Arcy a) (hb : Arcy b) (hS : 0 < S) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S)
    (h : offStopped a S = offStopped b S) {s r : ℝ} (hs0 : 0 < s) (hsr : s < r) (hrT : r ≤ offTime a S)
    (hi : InjOn a.pos (Icc s r)) :
    ∃ s' r' : ℝ, s' < r' ∧ Icc s' r' ⊆ Icc 0 (offTime b S) ∧ InjOn b.pos (Icc s' r') ∧
      a.liftedPart s = b.liftedPart s' ∧ a.liftedPart r = b.liftedPart r' ∧ b.pos s' = a.pos s ∧
      ∀ t ∈ Ioo s r, ∃ t' ∈ Ioo s' r', b.u t' = a.u t := by
  have hTs := (offTime_least ha.1 hs).1
  have hsT : Icc s r ⊆ Icc 0 (offTime a S) := Icc_subset_Icc hs0.le hrT
  have hr0 : 0 ≤ r := hs0.le.trans hsr.le
  have hsmem : s ∈ Icc 0 (offTime a S) := hsT ⟨le_rfl, hsr.le⟩
  have hrmem : r ∈ Icc 0 (offTime a S) := hsT ⟨hsr.le, le_rfl⟩
  have hx0 : 0 < a.size s := by
    have := size_lt ha le_rfl hs0
    rwa [size_start ha.1] at this
  have hxy : a.size s < a.size r := size_lt ha hs0.le hsr
  have hyS : a.size r ≤ S := (size_mono ha hr0 hrT).trans_eq hTs.2
  have hxS : a.size s ≤ S := hxy.le.trans hyS
  have hF := follow ha hb hS hs h
  have hbS : ∃ t : ℝ, 0 ≤ t ∧ b.size t = S := reached_of_eq ha.1 hS hs h
  have hxm := time_mem hb hbS (x := a.size s) ⟨hx0.le, hxS⟩
  have hym := time_mem hb hbS (x := a.size r) ⟨hx0.le.trans hxy.le, hyS⟩
  have hsurj : Icc (offTime b (a.size s)) (offTime b (a.size r)) ⊆ (fun t => offTime b (a.size t)) '' Icc s r :=
    intermediate_value_Icc hsr.le (hF.cont.mono hsT)
  refine ⟨offTime b (a.size s), offTime b (a.size r), hF.mono hsmem hrmem hsr, Icc_subset_Icc hxm.1.1 hym.1.2, ?_,
    ?_, ?_, congrArg Complex.exp (hF.pos s hsmem), fun t ht => ?_⟩
  · intro x hx y hy he
    obtain ⟨x0, hx0', rfl⟩ := hsurj hx
    obtain ⟨y0, hy0, rfl⟩ := hsurj hy
    have e1 : b.u (offTime b (a.size x0)) = a.u x0 := hF.pos x0 (hsT hx0')
    have e2 : b.u (offTime b (a.size y0)) = a.u y0 := hF.pos y0 (hsT hy0)
    have : x0 = y0 := hi hx0' hy0 (by
      show Complex.exp (a.u x0) = Complex.exp (a.u y0)
      rw [← e1, ← e2]
      exact he)
    rw [this]
  · have h4 := lifted_same ha hb hS hs h hx0 hxS
    unfold offStopped at h4
    rwa [offTime_size ha hs0.le] at h4
  · have h4 := lifted_same ha hb hS hs h (hx0.trans hxy) hyS
    unfold offStopped at h4
    rwa [offTime_size ha hr0] at h4
  · have htm : t ∈ Icc 0 (offTime a S) := hsT (Ioo_subset_Icc_self ht)
    exact ⟨_, ⟨hF.mono hsmem htm ht.1, hF.mono htm hrmem ht.2⟩, hF.pos t htm⟩

/-- **The difference of two means at an arc.** The two samples have the same stopped line and the same rule. -/
theorem read_limit {U : Window} {p : Seed} {W : ArcRule} {q v c₁ c₂ : ℝ} {K : Set ℂ} {M₁ M₂ : Fld U}
    (ha : Arcy a) (hb : Arcy b) (hS : 0 < S) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S)
    (h : offStopped a S = offStopped b S) (hq : 0 < q) (hqS : q ≤ S)
    (hr1 : offRead p W q a (Icc 0 (offTime a S)) v c₁ K M₁)
    (hr2 : offRead p W q b (Icc 0 (offTime b S)) v c₂ K M₂)
    {s r : ℝ} (hs0 : 0 < s) (hsr : s < r) (hrT : r ≤ offTime a S) (hi : InjOn a.pos (Icc s r))
    {f : ℂ → ℂ} {R : ℝ} (hf : N30_4Fin.Chart f R) (hfr : ∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ a.pos '' Ioo s r)
    (hm : MapsTo f (halfDisk R) (points U \ K)) :
    Tendsto (fun z => hvalue M₂ (f z) - hvalue M₁ (f z)) (𝓝[IGBlueprint.H] 0) (𝓝 (c₂ - c₁)) := by
  have h0R : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith [hf.pos], hf.pos⟩
  obtain ⟨t₁, ht₁, hft⟩ := hfr 0 h0R
  have hpc : Continuous a.pos := Complex.continuous_exp.comp ha.1
  have hP0 : a.pos t₁ ≠ 0 := Complex.exp_ne_zero _
  have hw : Complex.exp (a.u t₁) = a.pos t₁ := rfl
  -- the points of the arc whose logarithm is far away
  set C : Set ℂ := a.pos '' (Icc s r ∩ {t | 1 ≤ ‖a.u t - a.u t₁‖}) with hC
  have hCc : IsClosed C :=
    ((isCompact_Icc.inter_right (isClosed_le continuous_const (ha.1.sub continuous_const).norm)).image hpc).isClosed
  have htC : a.pos t₁ ∉ C := by
    rintro ⟨t, ⟨ht, ht1⟩, he⟩
    have e : t = t₁ := hi ht (Ioo_subset_Icc_self ht₁) he
    have ht2 : (1 : ℝ) ≤ ‖a.u t - a.u t₁‖ := ht1
    rw [e, sub_self, norm_zero] at ht2
    linarith
  set O : Set ℂ := Metric.ball (a.pos t₁) (‖a.pos t₁‖ / 2) ∩ Cᶜ with hO
  have hOn : O ∈ 𝓝 (f ((0 : ℝ) : ℂ)) := by
    rw [← hft]
    exact (Metric.isOpen_ball.inter hCc.isOpen_compl).mem_nhds
      ⟨Metric.mem_ball_self (half_pos (norm_pos_iff.2 hP0)), htC⟩
  have key := tendsto_chart hf h0R hOn (g := fun w => hvalue M₂ w - hvalue M₁ w) (c := c₂ - c₁) ?_
  · rwa [Complex.ofReal_zero] at key
  intro f' R' hf' hre hin
  have hcl : MapsTo f' (closure (halfDisk R')) (closure O) := fun z hz =>
    ((hf'.cont z hz).mono subset_closure).mem_closure hz fun w hw => (hin w hw).1
  have hslit : ∀ z ∈ closure (halfDisk R'), f' z / Complex.exp (a.u t₁) ∈ Complex.slitPlane := fun z hz => by
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h1 : ‖f' z - a.pos t₁‖ ≤ ‖a.pos t₁‖ / 2 := by
      rw [← dist_eq_norm]
      exact Metric.closure_ball_subset_closedBall (closure_mono inter_subset_left (hcl hz))
    have h2 : ‖f' z / Complex.exp (a.u t₁) - 1‖ ≤ 1 / 2 := by
      rw [hw, div_sub_one hP0, norm_div, div_le_iff₀ (norm_pos_iff.2 hP0)]
      linarith
    have h3 := (Complex.abs_re_le_norm (f' z / Complex.exp (a.u t₁) - 1)).trans h2
    rw [Complex.sub_re, Complex.one_re, abs_le] at h3
    linarith [h3.1]
  set G : ℂ → ℂ := fun z => a.u t₁ + Complex.log (f' z / Complex.exp (a.u t₁)) with hG
  have hGc : ContinuousOn G (closure (halfDisk R')) :=
    continuousOn_const.add ((hf'.cont.div_const _).clog hslit)
  have hGe : ∀ z ∈ closure (halfDisk R'), Complex.exp (G z) = f' z := fun z hz => by
    rw [hG]
    dsimp only
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz)),
      mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  have hGr : ∀ y ∈ Ioo (-R') R', ∃ t ∈ Ioo s r, G y = a.u t := fun y hy => by
    obtain ⟨hyO, x, hx, hyx⟩ := hre y hy
    obtain ⟨t, ht, he⟩ := hfr x hx
    rw [← hyx] at he
    have h1 : ‖a.u t - a.u t₁‖ < 1 := by
      by_contra hc
      exact hyO.2 ⟨t, ⟨Ioo_subset_Icc_self ht, not_lt.1 hc⟩, he⟩
    have h2 := (Complex.abs_im_le_norm (a.u t - a.u t₁)).trans_lt h1
    rw [abs_lt] at h2
    have h4 := Real.pi_gt_three
    have h5 : f' y / Complex.exp (a.u t₁) = Complex.exp (a.u t - a.u t₁) := by
      rw [← he, Complex.exp_sub]
      rfl
    refine ⟨t, ht, ?_⟩
    show a.u t₁ + Complex.log (f' y / Complex.exp (a.u t₁)) = a.u t
    rw [h5, Complex.log_exp (by linarith [h2.1]) (by linarith [h2.2]), add_sub_cancel]
  have hm' : MapsTo f' (halfDisk R') (points U \ K) := fun z hz => by
    obtain ⟨-, x, hx, hzx⟩ := hin z hz
    rw [hzx]
    exact hm hx
  obtain ⟨-, -, -, harc1⟩ := hr1 s r hsr (Icc_subset_Icc hs0.le hrT) hi
  obtain ⟨s', r', hsr', hsub', hi', hls, hlr, hpos, htr⟩ := arc_second ha hb hS hs h hs0 hsr hrT hi
  obtain ⟨-, -, -, harc2⟩ := hr2 s' r' hsr' hsub' hi'
  rw [← lifted_same ha hb hS hs h hq hqS, ← hls, ← hlr] at harc2
  have hGr' : ∀ y ∈ Ioo (-R') R', ∃ t ∈ Ioo s' r', G y = b.u t := fun y hy => by
    obtain ⟨t, ht, he⟩ := hGr y hy
    obtain ⟨t', ht', he'⟩ := htr t ht
    exact ⟨t', ht', he.trans he'.symm⟩
  have hρ : R' / 2 ∈ Ioo 0 R' := ⟨half_pos hf'.pos, half_lt_self hf'.pos⟩
  have o1 := harc1 f' G R' hf'.pos hf'.cont hf'.inj hf'.diff hm' hGc hGe hGr (R' / 2) hρ
  have o2 := harc2 f' G R' hf'.pos hf'.cont hf'.inj hf'.diff hm' hGc hGe hGr' (R' / 2) hρ
  rw [hpos] at o2
  have key := odd_limit (half_pos hf'.pos)
    (m := fun z => (W (offStopped a q) (a.liftedPart s) (a.liftedPart r)).1.mean (Seed.flow p.q 0 0)
      (W (offStopped a q) (a.liftedPart s) (a.liftedPart r)).2.1 (f' z - a.pos s) + p.A * (G z).im + p.b * (G z).re)
    (c₁ := c₁ + (W (offStopped a q) (a.liftedPart s) (a.liftedPart r)).2.2 * period p.q - v)
    (c₂ := c₂ + (W (offStopped a q) (a.liftedPart s) (a.liftedPart r)).2.2 * period p.q - v)
    (by simpa only [add_assoc] using o1) (by simpa only [add_assoc] using o2)
  rw [Complex.ofReal_zero]
  convert key using 2
  ring

end IGBlueprint.PrintedP5
