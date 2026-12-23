import IGBlueprint.Lib.N24_3FinClock
import IGBlueprint.Lib.N24_3FinTopo
import IGBlueprint.Lib.N28_2P3ChaTip
import IGBlueprint.Lib.N47_2FinStb
import IGBlueprint.Lib.N74_1Arc
import IGBlueprint.S23

/-!
# Node 37.4: a ray before a time at which it does not return to its past

`fresh_near`: when the point `e.η T` is visited for the first time at `T`, the ray is injective near `T` and does not visit its past.
`ext_step`: the exterior of the past at the time `s` is the exterior at the time `T` up to the piece of the ray between `s` and `T`.
`tail_ext`: the points of this piece are in the exterior at the time `s`, and their exterior coordinates are near the driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (F J ext Hull hull_trace)

variable {e : PlaneRay} {T S s : ℝ}

/-- **No return near a fresh point.** -/
theorem fresh_near (hTS : T ≤ S) (hg : e.geometricTo S) (hl : e.simpleLiftTo S) (hfree : ∀ u < T, e.η u ≠ e.η T) :
    ∃ s₀ < T, ∀ v ∈ Ioc s₀ T, ∀ u < v, e.η u ≠ e.η v := by
  obtain ⟨l, hlc, hli, hle⟩ := hl
  have h0 : e.η T ≠ 0 := by rw [← hle T hTS]; exact Complex.exp_ne_zero _
  have hηT : ContinuousWithinAt e.η (Iic T) T := (hg.2.2.1 T hTS).mono (Iic_subset_Iic.2 hTS)
  have hlT : ContinuousWithinAt l (Iic T) T := (hlc T hTS).mono (Iic_subset_Iic.2 hTS)
  have hm : 0 < ‖e.η T‖ := norm_pos_iff.2 h0
  -- the start of the ray is near the origin
  obtain ⟨A, hA⟩ : ∃ A, ∀ u ≤ A, ‖e.η u‖ < ‖e.η T‖ / 2 := by
    have h1 : ∀ᶠ u in atBot, ‖e.η u‖ < ‖e.η T‖ / 2 := by
      have h2 := hg.1.norm
      rw [norm_zero] at h2
      exact h2.eventually (gt_mem_nhds (half_pos hm))
    exact eventually_atBot.1 h1
  -- the times at which the lift is far
  set C : Set ℝ := {u | u ∈ Icc A T ∧ π ≤ ‖l u - l T‖} with hC
  have hCc : IsCompact C := by
    have h1 : IsClosed C := by
      have h2 : ContinuousOn (fun u => ‖l u - l T‖) (Icc A T) :=
        ((hlc.mono fun u hu => (hu.2.trans hTS : u ≤ S)).sub continuousOn_const).norm
      exact h2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    exact isCompact_Icc.of_isClosed_subset h1 fun u hu => hu.1
  have hCi : IsCompact (e.η '' C) := hCc.image_of_continuousOn (hg.2.2.1.mono fun u hu => (hu.1.2.trans hTS : u ≤ S))
  have hTC : e.η T ∉ e.η '' C := by
    rintro ⟨u, ⟨hu, hu'⟩, he⟩
    rcases hu.2.eq_or_lt with h | h
    · rw [h, sub_self, norm_zero] at hu'; linarith [Real.pi_pos]
    · exact hfree u h he
  have ev : ∀ᶠ v in 𝓝[≤] T, e.η v ∉ e.η '' C ∧ ‖e.η T‖ / 2 < ‖e.η v‖ ∧ ‖l v - l T‖ < π := by
    refine (hηT.eventually (hCi.isClosed.isOpen_compl.mem_nhds hTC)).and
      ((hηT.norm.eventually (lt_mem_nhds (half_lt_self hm))).and ?_)
    have h1 : Tendsto (fun v => ‖l v - l T‖) (𝓝[≤] T) (𝓝 ‖l T - l T‖) := (hlT.sub continuousWithinAt_const).norm
    rw [sub_self, norm_zero] at h1
    exact h1.eventually (gt_mem_nhds Real.pi_pos)
  obtain ⟨s₀, hs₀, h1⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 ev
  refine ⟨s₀, hs₀, fun v hv u huv he => ?_⟩
  obtain ⟨h2, h3, h4⟩ := h1 hv
  have huT : u ≤ T := huv.le.trans hv.2
  apply h2
  refine ⟨u, ⟨⟨?_, huT⟩, ?_⟩, he⟩
  · by_contra! h5
    have := hA u h5.le
    rw [he] at this; linarith
  · have h5 : Complex.exp (l u) = Complex.exp (l v) := by rw [hle u (huT.trans hTS), hle v (hv.2.trans hTS), he]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero, zero_mul, add_zero] at hn
      exact huv.ne (hli (huT.trans hTS : u ≤ S) (hv.2.trans hTS : v ≤ S) hn)
    have h6 : 2 * π ≤ ‖l u - l v‖ := by
      rw [hn, add_sub_cancel_left, norm_mul, Complex.norm_intCast]
      have h7 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h8 : ‖(2 * (π : ℂ) * Complex.I)‖ = 2 * π := by
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; norm_num
      rw [h8]
      nlinarith [Real.pi_pos]
    have h7 := norm_sub_le_norm_sub_add_norm_sub (l u) (l T) (l v)
    rw [norm_sub_rev (l T) (l v)] at h7
    linarith

/-- The ray is new after the time `s`. -/
structure Frsh (e : PlaneRay) (T s : ℝ) : Prop where
  lt : s < T
  geo : e.geometricTo T
  ne : ∀ v ∈ Ioc s T, ∀ u < v, e.η u ≠ e.η v
  zero : ∀ v ≤ T, e.η v ≠ 0

theorem Frsh.off (h : Frsh e T s) {y : ℝ} (hy : y ∈ Ioc s T) : e.η y ∉ e.trace s := by
  rintro (h1 | ⟨u, hu, h1⟩)
  · exact h.zero y hy.2 h1
  · exact h.ne y hy u (lt_of_le_of_lt hu hy.1) h1

theorem Frsh.inj (h : Frsh e T s) : InjOn e.η (Icc s T) := by
  have key : ∀ u ∈ Icc s T, ∀ v ∈ Icc s T, u < v → e.η u ≠ e.η v := fun u hu v hv huv =>
    h.ne v ⟨hu.1.trans_lt huv, hv.2⟩ u huv
  intro u hu v hv he
  rcases lt_trichotomy u v with h1 | h1 | h1
  · exact absurd he (key u hu v hv h1)
  · exact h1
  · exact absurd he.symm (key v hv u hu h1)

theorem trace_split (hst : s ≤ T) : e.trace T = e.trace s ∪ e.η '' Icc s T := by
  unfold PlaneRay.trace
  rw [insert_union, ← image_union, Iic_union_Icc_eq_Iic hst]

/-- **One step of the exterior.** -/
theorem Frsh.ext_step (h : Frsh e T s) : ext (e.trace s) ⊆ ext (e.trace T) ∪ e.η '' Ioc s T := by
  intro x hx
  by_cases hxB : x ∈ e.η '' Icc s T
  · obtain ⟨y, hy, rfl⟩ := hxB
    rcases hy.1.eq_or_lt with h1 | h1
    · exact absurd (mem_insert_of_mem _ ⟨y, h1.symm.le, rfl⟩ : e.η y ∈ e.trace s) (Hull.ext_disjoint hx)
    · exact Or.inr ⟨y, ⟨h1, hy.2⟩, rfl⟩
  left
  have hA := (hull_trace h.geo h.lt.le).comp
  have hc : ContinuousOn e.η (Icc s T) := h.geo.2.2.1.mono fun u hu => hu.2
  have hB : IsCompact (e.η '' Icc s T) := isCompact_Icc.image_of_continuousOn hc
  have hAB : IsPreconnected (e.trace s ∩ e.η '' Icc s T) := by
    have h1 : e.trace s ∩ e.η '' Icc s T = {e.η s} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨h2, y, hy, rfl⟩
        rcases hy.1.eq_or_lt with h3 | h3
        · rw [← h3]; rfl
        · exact absurd h2 (h.off ⟨h3, hy.2⟩)
      · rintro _ rfl
        exact ⟨mem_insert_of_mem _ ⟨s, self_mem_Iic, rfl⟩, s, ⟨le_rfl, h.lt.le⟩, rfl⟩
    rw [h1]; exact isPreconnected_singleton
  have hxA : x ∉ e.trace s := Hull.ext_disjoint hx
  show pt x ∈ unboundedComp (e.trace T)
  rw [trace_split h.lt.le]
  refine N47_2Fin.jan_sph hA hB hAB N47_2Fin.pole_not_image (fun h1 => ?_) hx ?_
  · rcases N47_2Fin.pt_mem_image.1 h1 with h2 | h2
    exacts [hxA h2, hxB h2]
  · -- an arc does not separate the sphere
    have hpos : 0 < T - s := sub_pos.2 h.lt
    set g : ℝ → ℂ := fun t => e.η (s + (T - s) * t) with hgd
    have hm : MapsTo (fun t : ℝ => s + (T - s) * t) (Icc 0 1) (Icc s T) := fun t ht =>
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have h1 : ContinuousOn g (Icc 0 1) := hc.comp (by fun_prop) hm
    have h2 : InjOn g (Icc 0 1) := fun t ht t' ht' he => by
      have h3 := h.inj (hm ht) (hm ht') he
      exact mul_left_cancel₀ hpos.ne' (add_left_cancel h3)
    have h3 : g '' Icc 0 1 = e.η '' Icc s T := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩; exact ⟨_, hm ht, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        refine ⟨(y - s) / (T - s), ⟨div_nonneg (by linarith [hy.1]) hpos.le, (div_le_one hpos).2 (by linarith [hy.2])⟩, ?_⟩
        rw [hgd]; beta_reduce
        rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel]
    have h4 := N74_1Arc.unboundedComp_arc h1 h2
    rw [h3] at h4
    show pt x ∈ unboundedComp (e.η '' Icc s T)
    rw [h4]
    exact fun h5 => hxB (N47_2Fin.pt_mem_image.1 h5)

/-- **The exterior coordinates of the tail.** -/
theorem Frsh.tail (h : Frsh e T s) {y : ℝ} (hy : y ∈ Ioc s T) :
    e.η y ∈ ext (e.trace s) ∧ J (e.trace s) (e.η y) = N24_3Fin.psi e s y (cis (-e.U y)) := by
  have hn := N24_3Fin.norm_cis' (-e.U y)
  have h0 : cis (-e.U y) ≠ 0 := by intro h; simp [h] at hn
  have tr := N24_3Fin.trans_e h.geo hy.1.le hy.2
  exact N28_2P3.tipAt_ext (hull_trace h.geo h.lt.le) (tr.le hn.le) (tr.ne _ hn.le h0) (N24_3Fin.tip_e h.geo hy.1.le hy.2) (h.off hy)

/-- **The exterior coordinates at `s` and at `T` are near.** -/
theorem coord_near (hg : e.geometricTo T) {ε : ℝ} (hε : 0 < ε) : ∃ s₀ < T, ∀ s ∈ Ioo s₀ T,
    (∀ x ∈ ext (e.trace T), ‖J (e.trace s) x - J (e.trace T) x‖ < ε) ∧
    (Frsh e T s → ∀ y ∈ Ioc s T, ‖J (e.trace s) (e.η y) - cis (-e.U s)‖ < ε) := by
  obtain ⟨κ, hκ, hκ4, hκε⟩ : ∃ κ > 0, κ ≤ 1 / 4 ∧ 21 * κ < ε :=
    ⟨min (1 / 4) (ε / 22), by positivity, min_le_left _ _, by have := min_le_right (1 / 4) (ε / 22); linarith⟩
  obtain ⟨δ, hδ, hosc⟩ := N24_3Fin.osc_e hg le_rfl hκ
  have hm : 0 < min δ (κ ^ 2) := by positivity
  refine ⟨T - min δ (κ ^ 2), by linarith, fun s hs => ?_⟩
  have hd1 : T - δ < s := by linarith [hs.1, min_le_left δ (κ ^ 2)]
  have hd2 : T - s < κ ^ 2 := by linarith [hs.1, min_le_right δ (κ ^ 2)]
  have hKs := hull_trace hg hs.2.le
  have hKT := hull_trace hg le_rfl
  refine ⟨fun x hx => ?_, fun hF y hy => ?_⟩
  · have hp := N24_3Fin.mem_punc.1 (hKT.J_mem hx)
    have h1 := (N24_3Fin.trans_e hg hs.2.le le_rfl).eq_J hKs (hKT.J_mem hx)
    rw [hKT.F_J hx] at h1
    rw [← h1]
    have := N24_3Fin.psi_near hg hs.2.le le_rfl hκ hκ4 hd2.le (fun r hr => hosc s r hd1 hs.2.le hr) hp.1.le
    linarith
  · rw [(hF.tail hy).2]
    have hn := N24_3Fin.norm_cis' (-e.U y)
    have h1 := N24_3Fin.psi_near hg hy.1.le hy.2 hκ hκ4 (by linarith [hy.2])
      (fun r hr => hosc s r hd1 hs.2.le ⟨hr.1, hr.2.trans hy.2⟩) hn.le
    have h2 : ‖cis (-e.U y) - cis (-e.U s)‖ ≤ κ := by
      have h9 : ‖cis (-e.U y) - cis (-e.U s)‖ ≤ |(-e.U y) - (-e.U s)| := by
        have h10 : cis (-e.U y) - cis (-e.U s) = cis (-e.U s) * (cis ((-e.U y) - (-e.U s)) - 1) := by
          rw [mul_sub, ← N24_5Scale.cis_add, mul_one]; congr 2; ring
        rw [h10, norm_mul, N24_3Fin.norm_cis', one_mul]
        have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (-e.U y) - (-e.U s))
        rw [mul_comm] at this
        exact this
      refine h9.trans ?_
      have := hosc s y hd1 hs.2.le ⟨hy.1.le, hy.2⟩
      rwa [neg_sub_neg, abs_sub_comm]
    calc _ = ‖(N24_3Fin.psi e s y (cis (-e.U y)) - cis (-e.U y)) + (cis (-e.U y) - cis (-e.U s))‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ < ε := by linarith

end IGBlueprint.Lib.N37_4Fin
