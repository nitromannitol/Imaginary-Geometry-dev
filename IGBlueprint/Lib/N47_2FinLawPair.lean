import IGBlueprint.Lib.N47_2FinLawFar

/-!
# Node 47.2, step `LawStep`: the secant of the chart between two points of the walk

`pair_of`: the limits of `core` at two real points. `pin_id`: the identity of `Pin` for any two points of the walk on one side, from the
points which match a hull. `th_unique`: the secants of the walk are determined by their values at the end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint

variable {f : ℂ → ℂ} {S : ℂ × ℂ → ℝ} {T : ℂ → ℂ → ℝ} {W : ℝ → ℂ} {t : ℝ}

theorem real_cl (x : ℝ) : (x : ℂ) ∈ closure H := cl_iff.2 (by simp)

theorem nebot_real (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_cl x)

/-- **The secant between two real points**, the first with the limits of `core`. -/
theorem pair_of (hf : ContinuousOn f (closure H)) (hT : PairLift (closure H) f T) (hST : ∀ z ∈ H, ∀ w ∈ H, z ≠ w → S (z, w) = T z w)
    (h0 : 0 ≤ t) (hW : ContinuousOn W (Icc 0 t)) (hW0 : (W 0).im = 0) {x y : ℝ} (hxy : x ≠ y)
    (hE : ∀ w ∈ H, Tendsto (fun z => S (z, w) + ar0 (w - x) - br W t (f w)) (𝓝[H] (x : ℂ)) (𝓝 0))
    (hy : ∀ s ∈ Icc 0 t, W s ≠ f y) (hyi : 0 ≤ (f y).im) : T x y + ar0 (y - x) = br W t (f y) := by
  have hpair : ∀ {p q : ℂ}, p ∈ closure H → q ∈ closure H → p ≠ q → ∀ {F : Filter (ℂ × ℂ)}, Tendsto Prod.fst F (𝓝[closure H] p) →
      Tendsto Prod.snd F (𝓝[closure H] q) → Tendsto (Function.uncurry T) F (𝓝 (T p q)) := by
    intro p q hp hq hpq F h1 h2
    have h3 := hT.1 (p, q) ⟨hp, hq, hpq⟩
    refine h3.tendsto.comp (f := fun z : ℂ × ℂ => z) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (tendsto_nhdsWithin_iff.1 h1).1.prodMk_nhds (tendsto_nhdsWithin_iff.1 h2).1
    · have h4 := (tendsto_nhdsWithin_iff.1 h1).1.prodMk_nhds (tendsto_nhdsWithin_iff.1 h2).1
      have h5 : ∀ᶠ z : ℂ × ℂ in 𝓝 (p, q), z.1 ≠ z.2 := (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hpq
      filter_upwards [(tendsto_nhdsWithin_iff.1 h1).2, (tendsto_nhdsWithin_iff.1 h2).2, h4.eventually h5] with z a1 a2 a3 using ⟨a1, a2, a3⟩
  have hin : ∀ x : ℝ, 𝓝[H] (x : ℂ) ≤ 𝓝[closure H] (x : ℂ) := fun x => nhdsWithin_mono _ subset_closure
  have := nebot_real x
  have := nebot_real y
  -- the first point goes to the line
  have h1 : ∀ w ∈ H, T x w + ar0 (w - x) - br W t (f w) = 0 := fun w hw => by
    have hne : (x : ℂ) ≠ w := fun h => off_real hw x (by rw [← h, sub_self])
    have h2 : Tendsto (fun z => T z w) (𝓝[H] (x : ℂ)) (𝓝 (T x w)) :=
      (hpair (real_cl x) (subset_closure hw) hne (F := (𝓝[H] (x : ℂ)).map fun z => (z, w)) (tendsto_map'_iff.2 (tendsto_id.mono_left (hin x)))
        (tendsto_map'_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, Eventually.of_forall fun _ => subset_closure hw⟩))).comp tendsto_map
    have h3 : Tendsto (fun z => S (z, w) + ar0 (w - x) - br W t (f w)) (𝓝[H] (x : ℂ)) (𝓝 (T x w + ar0 (w - x) - br W t (f w))) := by
      refine ((h2.add_const _).sub_const _).congr' ?_
      have h4 : ∀ᶠ z in 𝓝[H] (x : ℂ), z ≠ w := nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)
      filter_upwards [self_mem_nhdsWithin, h4] with z hz h5
      rw [hST z hz w hw h5]
    exact tendsto_nhds_unique h3 (hE w hw)
  -- the second one too
  have hyx : (x : ℂ) ≠ y := fun h => hxy (Complex.ofReal_injective h)
  have h2 : Tendsto (fun w => T x w) (𝓝[H] (y : ℂ)) (𝓝 (T x y)) :=
    (hpair (real_cl x) (real_cl y) hyx (F := (𝓝[H] (y : ℂ)).map fun w => ((x : ℂ), w))
      (tendsto_map'_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, Eventually.of_forall fun _ => real_cl x⟩))
      (tendsto_map'_iff.2 (tendsto_id.mono_left (hin y)))).comp tendsto_map
  have h3 : Tendsto (fun w : ℂ => ar0 (w - x)) (𝓝[H] (y : ℂ)) (𝓝 (ar0 (y - x))) := by
    have h4 : ContinuousAt (fun w : ℂ => ar0 (w - x)) (y : ℂ) := ContinuousAt.comp (f := fun w : ℂ => w - x)
      (ar0_cont (by simp) (sub_ne_zero.2 hyx.symm)) (continuousAt_id.sub continuousAt_const)
    exact h4.tendsto.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun w => br W t (f w)) (𝓝[H] (y : ℂ)) (𝓝 (br W t (f y))) :=
    (br_cont h0 hW hW0 hyi hy).tendsto.comp ((hf y (real_cl y)).tendsto.mono_left (hin y))
  have h5 : Tendsto (fun w => T x w + ar0 (w - x) - br W t (f w)) (𝓝[H] (y : ℂ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw using (h1 w hw).symm)
  have h6 := tendsto_nhds_unique ((h2.add h3).sub h4) h5
  linarith

/-- The argument off the path is continuous in the time. -/
theorem br_time {t₂ : ℝ} (h0 : 0 ≤ t₂) (hW : ContinuousOn W (Icc 0 t₂)) {z : ℂ} (hz : ∀ s ∈ Icc 0 t₂, W s ≠ z) :
    ContinuousOn (fun s => br W s z) (Icc 0 t₂) := by
  obtain ⟨L, hL⟩ := N29_5Fin.exists_liftOn h0 hW hz
  have h1 : EqOn (fun s => br W s z) (fun s => ar0 (z - W 0) + (L s - L 0).im) (Icc 0 t₂) := fun s hs => by
    have h2 : N29_5Fin.LiftOn W 0 s z L := ⟨hL.1.mono (Icc_subset_Icc le_rfl hs.2), fun r hr => hL.2 r ⟨hr.1, hr.2.trans hs.2⟩⟩
    show ar0 (z - W 0) + _ = _
    rw [h2.turn_eq hs.1]
  exact (continuousOn_const.add (Complex.continuous_im.comp_continuousOn (hL.1.sub continuousOn_const))).congr h1

theorem isOpen_ray (s : Side) : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)

/-- What is used of the walk on `[0,1)`. -/
structure Path01 (W : ℝ → ℂ) : Prop where
  cont : ContinuousOn W (Ico 0 1)
  inj : InjOn W (Ico 0 1)
  zero : (W 0).im = 0
  up : ∀ r ∈ Ico (0 : ℝ) 1, 0 ≤ (W r).im
  inv : ∀ t ∈ Ico (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ p in 𝓝 (W t), ∀ r ∈ Ico (0 : ℝ) 1, W r = p → |r - t| < ε

theorem Path01.seg (h : Path01 W) {t : ℝ} (ht : t < 1) : ContinuousOn W (Icc 0 t) := h.cont.mono fun _ hr => ⟨hr.1, hr.2.trans_lt ht⟩

theorem Path01.ne (h : Path01 W) {t t' : ℝ} (h1 : t < t') (h2 : t' < 1) (h0 : 0 ≤ t) : ∀ s ∈ Icc 0 t, W s ≠ W t' := fun _ hs he =>
  (hs.2.trans_lt h1).ne (h.inj ⟨hs.1, (hs.2.trans_lt h1).trans h2⟩ ⟨h0.trans h1.le, h2⟩ he)

/-- **The secant of the chart between two points of the walk.** -/
theorem pin_id (hf : ContinuousOn f (closure H)) (hT : PairLift (closure H) f T) (hST : ∀ z ∈ H, ∀ w ∈ H, z ≠ w → S (z, w) = T z w)
    (hW : Path01 W) {s : Side} {E : Set ℝ} (hE : E.Finite) (hon : ∀ x ∈ s.ray, 0 < (f x).im → ∃ r ∈ Ico (0 : ℝ) 1, f x = W r)
    (hm : ∀ x ∈ s.ray, x ∉ E → ∀ r ∈ Ico (0 : ℝ) 1, f x = W r → 0 < (W r).im → ∀ w ∈ H,
      Tendsto (fun z => S (z, w) + ar0 (w - x) - br W r (f w)) (𝓝[H] (x : ℂ)) (𝓝 0))
    {x y t t' : ℝ} (hx : x ∈ s.ray) (hxy : x ≠ y) (h0 : 0 ≤ t) (htt : t < t') (ht1 : t' < 1) (h1 : f x = W t) (h1' : 0 < (W t).im)
    (h2 : f y = W t') : T x y + ar0 (y - x) = br W t (W t') := by
  have ht : t ∈ Ico (0 : ℝ) 1 := ⟨h0, htt.trans ht1⟩
  have hgen : ∀ x' ∈ s.ray, x' ∉ E → x' ≠ y → ∀ r ∈ Ico (0 : ℝ) 1, r < t' → f x' = W r → 0 < (W r).im →
      T x' y + ar0 (y - x') = br W r (W t') := fun x' a1 a2 a3 r a4 a5 a6 a7 => by
    rw [← h2]
    exact pair_of hf hT hST a4.1 (hW.seg a4.2) hW.zero a3 (hm x' a1 a2 r a4 a6 a7) (by rw [h2]; exact hW.ne a5 ht1 a4.1)
      (by rw [h2]; exact hW.up t' ⟨h0.trans htt.le, ht1⟩)
  set F : Filter ℝ := 𝓝[s.ray \ E] x with hF
  have hne : F.NeBot := by
    have e1 : 𝓝[≠] x ≤ F := by
      rw [hF]
      refine le_inf inf_le_left (le_principal_iff.2 ?_)
      have e2 : s.ray ∩ (E \ {x})ᶜ ∈ 𝓝 x := inter_mem ((isOpen_ray s).mem_nhds hx)
        ((hE.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
      filter_upwards [mem_nhdsWithin_of_mem_nhds e2, self_mem_nhdsWithin] with v hv hvx
      exact ⟨hv.1, fun h => hv.2 ⟨h, hvx⟩⟩
    exact Filter.NeBot.mono inferInstance e1
  have hFx : Tendsto (fun v : ℝ => (v : ℂ)) F (𝓝[closure H] (x : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds, Eventually.of_forall real_cl⟩
  have hfx : Tendsto (fun v : ℝ => f v) F (𝓝 (W t)) := by
    rw [← h1]; exact (hf x (real_cl x)).tendsto.comp hFx
  -- the times
  have hex : ∀ᶠ v : ℝ in F, ∃ r ∈ Ico (0 : ℝ) 1, f v = W r ∧ 0 < (W r).im := by
    have e1 : ∀ᶠ p in 𝓝 (W t), 0 < p.im := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds h1'
    filter_upwards [hfx.eventually e1, self_mem_nhdsWithin] with v hv hvr
    obtain ⟨r, hr, e2⟩ := hon v hvr.1 hv
    exact ⟨r, hr, e2, e2 ▸ hv⟩
  classical
  let ρ : ℝ → ℝ := fun v => if h : ∃ r ∈ Ico (0 : ℝ) 1, f v = W r ∧ 0 < (W r).im then h.choose else 0
  have hρ : ∀ᶠ v : ℝ in F, ρ v ∈ Ico (0 : ℝ) 1 ∧ f v = W (ρ v) ∧ 0 < (W (ρ v)).im := by
    filter_upwards [hex] with v hv
    have e : ρ v = hv.choose := dite_eq_left hv
    rw [e]
    exact ⟨hv.choose_spec.1, hv.choose_spec.2⟩
  have hρt : Tendsto ρ F (𝓝 t) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hfx.eventually (hW.inv t ht ε hε), hρ] with v a1 a2
    exact a1 _ a2.1 a2.2.1.symm
  obtain ⟨t₂, b1, b2⟩ := exists_between htt
  have hlim2 : Tendsto (fun v => br W (ρ v) (W t')) F (𝓝 (br W t (W t'))) := by
    have e1 := br_time (h0.trans b1.le) (hW.seg (b2.trans ht1)) (hW.ne b2 ht1 (h0.trans b1.le)) t ⟨h0, b1.le⟩
    refine e1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hρt, ?_⟩)
    filter_upwards [hρ, hρt.eventually (gt_mem_nhds b1)] with v a1 a2 using ⟨a1.1.1, a2.le⟩
  have hyx : (x : ℂ) ≠ y := fun h => hxy (Complex.ofReal_injective h)
  have hlim1 : Tendsto (fun v : ℝ => T v y + ar0 ((y : ℂ) - v)) F (𝓝 (T x y + ar0 ((y : ℂ) - x))) := by
    refine Tendsto.add ?_ ?_
    · have e1 := hT.1 ((x : ℂ), (y : ℂ)) ⟨real_cl x, real_cl y, hyx⟩
      refine e1.tendsto.comp (f := fun v : ℝ => ((v : ℂ), (y : ℂ))) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
      · have e2 : ∀ᶠ v : ℝ in F, v ≠ y := nhdsWithin_le_nhds (isOpen_ne.mem_nhds hxy)
        filter_upwards [e2] with v hv using ⟨real_cl v, real_cl y, fun h => hv (Complex.ofReal_injective h)⟩
    · have e1 : ContinuousAt (fun v : ℝ => ar0 ((y : ℂ) - v)) x := ContinuousAt.comp (f := fun v : ℝ => (y : ℂ) - v)
        (ar0_cont (by simp) (sub_ne_zero.2 hyx.symm)) (continuousAt_const.sub Complex.continuous_ofReal.continuousAt)
      exact e1.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hlim1 (hlim2.congr' ?_)
  filter_upwards [hρ, self_mem_nhdsWithin, hρt.eventually (gt_mem_nhds htt),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds hxy : ∀ᶠ v : ℝ in 𝓝 x, v ≠ y)] with v a1 a2 a3 a4
  exact (hgen v a2.1 a2.2 a4 _ a1.1 a3 a1.2.1 a1.2.2).symm

/-- **The secants of the walk are determined by their values at the end.** -/
theorem th_unique (hW : Path01 W) (hinf : Tendsto W (𝓝[<] (1 : ℝ)) (cobounded ℂ)) {t t' : ℝ} (h0 : 0 ≤ t) (htt : t < t') (ht1 : t' < 1)
    {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Ico t' 1)) (ha : ∀ r ∈ Ico t' 1, ArgOf (θ r) (W r - W t))
    (he : ∀ ε > 0, ∀ᶠ r in 𝓝[<] (1 : ℝ), θ r ∈ Ioo (-ε) (π + ε)) : θ t' = br W t (W t') := by
  have hr1 : ∀ r ∈ Ico t' 1, r ∈ Ico (0 : ℝ) 1 := fun r hr => ⟨(h0.trans htt.le).trans hr.1, hr.2⟩
  have hb : ContinuousOn (fun r => br W t (W r)) (Ico t' 1) := fun r hr =>
    (br_cont h0 (hW.seg (htt.trans ht1)) hW.zero (hW.up r (hr1 r hr)) (hW.ne (htt.trans_le hr.1) hr.2 h0)).comp_continuousWithinAt
      ((hW.cont r (hr1 r hr)).mono hr1)
  have hd : ∀ r ∈ Ico t' 1, ∃ n : ℤ, θ r - br W t (W r) = n * fullTurn := fun r hr =>
    N27_1Fin.argOf_diff (ha r hr) (br_argOf h0 (hW.seg (htt.trans ht1)) (hW.ne (htt.trans_le hr.1) hr.2 h0))
  have hfar := hinf.eventually (br_far h0 (hW.seg (htt.trans ht1)) one_half_pos)
  have hin : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ico t' 1 := Ico_mem_nhdsLT ht1
  have hev := ((he (1 / 2) one_half_pos).and (hfar.and hin))
  obtain ⟨r, h1, h2, h3⟩ := hev.exists
  have h4 := ar0_mem (w := W r - W 0) (by rw [Complex.sub_im, hW.zero, sub_zero]; exact hW.up r (hr1 r h3))
  obtain ⟨n, hn⟩ := hd r h3
  have h5 : |θ r - br W t (W r)| < 2 * π := by
    rw [abs_lt] at h2 ⊢
    have := Real.pi_gt_three
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2]
  have h6 : n = 0 := by
    rw [hn, show fullTurn = 2 * π from rfl, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)] at h5
    have h7 : |(n : ℝ)| < 1 := by
      by_contra h
      nlinarith [not_lt.1 h, Real.pi_pos]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
  have h7 := N29_1.connected_turn_constant isPreconnected_Ico (hθ.sub hb) hd ⟨le_rfl, ht1⟩ h3
  rw [h6, Int.cast_zero, zero_mul] at hn
  have h8 : θ t' - br W t (W t') = 0 := h7.trans hn
  linarith

end IGBlueprint.Lib.N47_2FinLaw
