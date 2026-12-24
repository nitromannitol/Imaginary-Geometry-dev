import IGBlueprint.Lib.N78_SideLoc
import IGBlueprint.Lib.N29_5FinOrd
import IGBlueprint.Lib.N79_1RulOrdTrn

/-!
# Node 79.1, second line: a line above `f` takes the corners of `f`

`f` is a proper line with a horizontal tail on the left, `f t'` lies on the imaginary axis. `hook f t'` is `f` after the time `t'` with a horizontal tail at the
height of `f t'`. `through_up`: a second line `y`, which starts between the two tails, stays on the upper side of `f` and comes to a later point of `f`, goes
through `f t'` before. `through_down`: the mirror image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N79_1Dkx

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1RulOrd (Tail)

variable {f y : ℝ → ℂ} {a b : ℂ} {t' : ℝ}

/-- `f` after the time `t'`, with a horizontal tail. -/
def hook (f : ℝ → ℂ) (t' : ℝ) : ℝ → ℂ := fun t => if t ≤ 0 then f t' + (t : ℂ) else f (t' + t)

theorem hook_neg {t : ℝ} (ht : t ≤ 0) : hook f t' t = f t' + (t : ℂ) := by unfold hook; rw [ite_eq_left ht]

theorem hook_pos {t : ℝ} (ht : 0 < t) : hook f t' t = f (t' + t) := by unfold hook; rw [ite_eq_right (not_le.2 ht)]

theorem _root_.IGBlueprint.Lib.N79_1RulOrd.Tail.below (h : Tail f a) (hf : ProperLine f) {z : ℂ} (hz : z.re < 0) (hi : z.im < a.im) : z ∈ downSet f := by
  refine hf.mem_downSet_of_ray fun t ht => ?_
  rintro ⟨u, hu⟩
  have h1 := congrArg Complex.re hu
  have h2 := congrArg Complex.im hu
  simp at h1 h2
  rcases lt_or_ge u 0 with h3 | h3
  · rw [h.left u h3] at h2; simp at h2; linarith
  · linarith [h.right u h3]

theorem hook_tail (h : Tail f a) (h0 : 0 ≤ t') (hr : (f t').re = 0) : Tail (hook f t') (f t') := by
  refine ⟨hr, fun t ht => hook_neg ht.le, fun t ht => ?_⟩
  rcases ht.eq_or_lt with rfl | h1
  · rw [hook_neg le_rfl]; simp [hr]
  · rw [hook_pos h1]; exact h.right _ (by linarith)

theorem hook_line (hf : ProperLine f) (h : Tail f a) (h0 : 0 ≤ t') (hr : (f t').re = 0) : ProperLine (hook f t') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold hook
    refine Continuous.if_le (by fun_prop) (hf.cont.comp (by fun_prop)) continuous_id continuous_const fun x hx => ?_
    rw [hx]; simp
  · have key : ∀ s t : ℝ, s ≤ 0 → 0 < t → hook f t' s ≠ hook f t' t := fun s t hs ht e => by
      rw [hook_neg hs, hook_pos ht] at e
      have h1 := congrArg Complex.re e
      have h2 := h.right (t' + t) (by linarith)
      rw [Complex.add_re, hr, Complex.ofReal_re, zero_add] at h1
      have hs0 : s = 0 := le_antisymm hs (h1 ▸ h2)
      rw [hs0, Complex.ofReal_zero, add_zero] at e
      linarith [hf.inj e]
    intro s t e
    rcases le_or_gt s 0 with hs | hs <;> rcases le_or_gt t 0 with ht | ht
    · rw [hook_neg hs, hook_neg ht] at e
      exact_mod_cast add_left_cancel e
    · exact absurd e (key s t hs ht)
    · exact absurd e.symm (key t s ht hs)
    · rw [hook_pos hs, hook_pos ht] at e
      linarith [hf.inj e]
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    simp [hook_neg ht, hr]
  · refine (hf.hi.comp (tendsto_atTop_add_const_left atTop t' tendsto_id)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [hook_pos ht]

/-- The first piece of `f` is off the hook. -/
theorem off_hook (hf : ProperLine f) (h : Tail f a) (h0 : 0 ≤ t') (hr : (f t').re = 0) (ha : a.im ≠ (f t').im) {u : ℝ} (hu : u < t') :
    f u ∉ range (hook f t') := by
  rintro ⟨t, e⟩
  rcases le_or_gt t 0 with ht | ht
  · rw [hook_neg ht] at e
    rcases lt_or_ge u 0 with h1 | h1
    · rw [h.left u h1] at e
      have := congrArg Complex.im e
      simp at this
      exact ha this.symm
    · have h2 := congrArg Complex.re e
      have h3 := h.right u h1
      rw [Complex.add_re, hr, Complex.ofReal_re, zero_add] at h2
      have : t = 0 := le_antisymm ht (h2 ▸ h3)
      rw [this, Complex.ofReal_zero, add_zero] at e
      exact hu.ne' (hf.inj e)
  · rw [hook_pos ht] at e
    linarith [hf.inj e]

/-- With the hook above the tail of `f`, no point of `f` is above the hook. -/
theorem not_up (hf : ProperLine f) (h : Tail f a) (h0 : 0 ≤ t') (hr : (f t').re = 0) (ha : a.im < (f t').im) (u : ℝ) : f u ∉ upSet (hook f t') := by
  have hg := hook_line hf h h0 hr
  have hT := hook_tail h h0 hr
  rcases lt_or_ge u t' with hu | hu
  · obtain ⟨hU, hD, hd, hc, -⟩ := hg.sides
    have h1 : f '' Iio t' ⊆ downSet (hook f t') := by
      refine (isPreconnected_Iio.image f hf.cont.continuousOn).subset_right_of_subset_union hU hD hd ?_ ?_
      · rw [hc]; rintro _ ⟨v, hv, rfl⟩; exact off_hook hf h h0 hr ha.ne hv
      · refine ⟨f (-1), ⟨-1, show (-1:ℝ) < t' by linarith, rfl⟩, hT.below hg ?_ ?_⟩
        · rw [h.re_neg (by norm_num)]; norm_num
        · rw [h.left _ (by norm_num)]; simpa using ha
    exact fun h2 => Set.disjoint_left.1 hd h2 (h1 ⟨u, hu, rfl⟩)
  · rcases hu.eq_or_lt with rfl | hu
    · have := (N29_5Fin.range_notMem_sides hg 0).1
      rwa [hook_neg le_rfl, Complex.ofReal_zero, add_zero] at this
    · have := (N29_5Fin.range_notMem_sides hg (u - t')).1
      rwa [hook_pos (by linarith), add_sub_cancel] at this

/-- Near a point of `f` after `t'` the upper sides of `f` and of the hook agree. -/
theorem side_loc (hf : ProperLine f) (h : Tail f a) (h0 : 0 ≤ t') (hr : (f t').re = 0) (ha : a.im < (f t').im) {s : ℝ} (hs : t' < s) :
    ∃ M ∈ 𝓝 (f s), ∀ z ∈ M, z ∈ upSet f → z ∉ downSet (hook f t') := by
  have hg := hook_line hf h h0 hr
  obtain ⟨hU, hD, hd, hc, -, -, -, -, hcl⟩ := hg.sides'
  have hsub := N29_5Fin.up_subset hf hg (not_up hf h h0 hr ha)
  set R : Set ℂ := {z | z.re ≤ 0 ∧ z.im = (f t').im} with hR
  have hRc : IsClosed R := (isClosed_le Complex.continuous_re continuous_const).inter (isClosed_eq Complex.continuous_im continuous_const)
  have hsR : f s ∉ R := fun h1 => by
    have h2 : (f s).re = 0 := le_antisymm h1.1 (h.right s (by linarith))
    exact hs.ne' (hf.inj (Complex.ext (by rw [h2, hr]) h1.2))
  obtain ⟨M, hM, V, hV, h1, h2⟩ := N78_SideLoc.up_loc hf s (hRc.isOpen_compl.mem_nhds hsR)
  have hVg : V ⊆ upSet (hook f t') ∪ downSet (hook f t') := fun z hz => by
    rw [hc]
    rintro ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · refine (h2 hz).2 ?_
      rw [hook_neg ht]
      exact ⟨by simpa [hr] using ht, by simp⟩
    · have := (h2 hz).1
      rw [hook_pos ht] at this
      exact (N29_5Fin.range_notMem_sides hf _).1 this
  have hsr : f s ∈ range (hook f t') := ⟨s - t', by rw [hook_pos (by linarith), add_sub_cancel]⟩
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 (hcl hsr).1 M hM
  have hVu := hV.subset_left_of_subset_union hU hD hd hVg ⟨w, h1 ⟨hsub hw2, hw1⟩, hw2⟩
  exact ⟨M, hM, fun z hz hz' hz'' => Set.disjoint_left.1 hd (hVu (h1 ⟨hz', hz⟩)) hz''⟩

/-- **A line above `f` takes the corner `f t'`.** -/
theorem through_up (hf : ProperLine f) (h : Tail f a) (hy : ProperLine y) (k : Tail y b) (h0 : 0 ≤ t') (hr : (f t').re = 0) (hab : a.im < b.im)
    (hb : b.im < (f t').im) (hup : ∀ u, y u ∉ downSet f) {t T : ℝ} (ht : t' < t) (e : y T = f t) : ∃ u ∈ Ioo 0 T, y u = f t' := by
  by_contra hn
  push Not at hn
  have ha := hab.trans hb
  have hg := hook_line hf h h0 hr
  have hT := hook_tail h h0 hr
  obtain ⟨hU, hD, hd, hc, -⟩ := hg.sides
  have hT0 : 0 ≤ T := by
    by_contra hc
    have h1 := k.re_neg (not_le.1 hc)
    rw [e] at h1
    linarith [h.right t (by linarith)]
  -- a time at which the line is on the hook
  have hit : ∀ u ≤ T, y u ∈ range (hook f t') → ∃ s > t', y u = f s := by
    rintro u hu ⟨s, hs⟩
    rcases le_or_gt s 0 with h1 | h1
    · exfalso
      rw [hook_neg h1] at hs
      rcases lt_or_ge u 0 with h2 | h2
      · rw [k.left u h2] at hs
        have := congrArg Complex.im hs
        simp at this
        exact hb.ne this.symm
      · have h3 := congrArg Complex.re hs
        have h4 := k.right u h2
        rw [Complex.add_re, hr, Complex.ofReal_re, zero_add] at h3
        have : s = 0 := le_antisymm h1 (h3 ▸ h4)
        rw [this, Complex.ofReal_zero, add_zero] at hs
        rcases h2.eq_or_lt with rfl | h2
        · have h5 : Tendsto (fun r : ℝ => (y r).im) (𝓝[<] 0) (𝓝 (y 0).im) :=
            ((Complex.continuous_im.comp hy.cont).tendsto 0).mono_left nhdsWithin_le_nhds
          have h6 : Tendsto (fun r : ℝ => (y r).im) (𝓝[<] 0) (𝓝 b.im) :=
            tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with r hr; rw [k.left r hr]; simp)
          have h7 := tendsto_nhds_unique h5 h6
          rw [← hs] at h7
          exact hb.ne h7.symm
        · rcases hu.eq_or_lt with rfl | hu
          · rw [e] at hs; exact ht.ne (hf.inj hs)
          · exact hn u ⟨h2, hu⟩ hs.symm
    · exact ⟨t' + s, by linarith, by rw [← hs, hook_pos h1]⟩
  have key : Icc (-1) T ⊆ y ⁻¹' downSet (hook f t') := by
    refine isPreconnected_Icc.subset_of_closure_inter_subset (hD.preimage hy.cont) ⟨-1, ⟨le_rfl, by linarith⟩, ?_⟩ ?_
    · refine hT.below hg ?_ ?_
      · rw [k.re_neg (by norm_num)]; norm_num
      · rw [k.left _ (by norm_num)]; simpa using hb
    · rintro u ⟨h1, h2⟩
      by_contra h3
      have h4 : y u ∉ upSet (hook f t') := fun h4 => by
        obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 h1 _ (hy.cont.continuousAt.preimage_mem_nhds (hU.mem_nhds h4))
        exact Set.disjoint_left.1 hd hw1 hw2
      obtain ⟨s, hs, e1⟩ := hit u h2.2 (N29_5Fin.mem_range_of_notMem hg h4 h3)
      obtain ⟨M, hM, hM'⟩ := side_loc hf h h0 hr ha hs
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 h1 _ (hy.cont.continuousAt.preimage_mem_nhds (by rw [e1]; exact interior_mem_nhds.2 hM))
      have h5 : y w ∈ closure (upSet f) := (N29_5Fin.mem_closure_upSet hf).2 (hup w)
      obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := mem_closure_iff.1 h5 _ (isOpen_interior.inter hD) ⟨hw1, hw2⟩
      exact hM' z (interior_subset hz1) hz3 hz2
  have h1 : y T ∈ downSet (hook f t') := key ⟨by linarith, le_rfl⟩
  have h2 := (N29_5Fin.range_notMem_sides hg (t - t')).2
  rw [hook_pos (by linarith), add_sub_cancel, ← e] at h2
  exact h2 h1

theorem tail_conj (h : Tail f a) : Tail (fun t => (starRingEnd ℂ) (f t)) ((starRingEnd ℂ) a) :=
  ⟨by simpa using h.re, fun t ht => by rw [h.left t ht]; simp, fun t ht => by simpa using h.right t ht⟩

/-- **The mirror image**: a line below `f`. -/
theorem through_down (hf : ProperLine f) (h : Tail f a) (hy : ProperLine y) (k : Tail y b) (h0 : 0 ≤ t') (hr : (f t').re = 0) (hab : b.im < a.im)
    (hb : (f t').im < b.im) (hup : ∀ u, y u ∉ upSet f) {t T : ℝ} (ht : t' < t) (e : y T = f t) : ∃ u ∈ Ioo 0 T, y u = f t' := by
  obtain ⟨u, hu, h1⟩ := through_up (N29_5.properLine_conj hf) (tail_conj h) (N29_5.properLine_conj hy) (tail_conj k) h0 (by simpa using hr)
    (by simpa using hab) (by simpa using hb) (fun u hu => hup u (by simpa using N29_5.upSet_of_downSet_conj hu)) ht (by rw [e])
  exact ⟨u, hu, (starRingEnd ℂ).injective h1⟩

end IGBlueprint.Lib.N79_1Dkx
