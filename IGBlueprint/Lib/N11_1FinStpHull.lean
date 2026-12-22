import IGBlueprint.Lib.N4_1ChainPair
import IGBlueprint.Lib.N4_1ChainClear
import InteractingSLE.Foundations.Topology.JaniszewskiHalfPlane
import InteractingSLE.Spec.Supplement.SBLwChart
import InteractingSLE.Spec.Supplement.SB2JRight

/-! # Node 11.1, `Step`: a hull and its two edges

`Blob P l r`: a connected compact set of the closed half-plane with the extreme real points `l` and `r`.
`Edge K l r`: a hull `K` which is away from the real points outside `[l, r]`. The boundary values of its
mapping-out function are increasing outside `[l, r]`, with the limits `lo K l` and `hi K r` at the edges, and
take all values outside `[lo K l, hi K r]`. `cluster` describes the inverse at the real line. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage InteractingSLE.Sec7
open QuantumZipper (H Hbar)
open IGBlueprint.Lib.N4_1Chain

namespace IGBlueprint.Lib.N11_1FinStpHull

structure Blob (P : Set ℂ) (l r : ℝ) : Prop where
  comp : IsCompact P
  conn : IsPreconnected P
  up : ∀ z ∈ P, 0 ≤ z.im
  memL : (l : ℂ) ∈ P
  memR : (r : ℂ) ∈ P
  bd : ∀ y : ℝ, (y : ℂ) ∈ P → l ≤ y ∧ y ≤ r

structure Edge (K : Set ℂ) (l r : ℝ) : Prop where
  hull : IsHPHull K
  le : l ≤ r
  free : ∀ y : ℝ, y < l ∨ r < y → IsFree K y

namespace Blob

variable {P : Set ℂ} {l r : ℝ}

theorem exist (hc : IsCompact P) (hp : IsPreconnected P) (hu : ∀ z ∈ P, 0 ≤ z.im) (h0 : (0 : ℂ) ∈ P) :
    ∃ l r, Blob P l r := by
  have h1 : IsCompact {y : ℝ | (y : ℂ) ∈ P} := Complex.isometry_ofReal.isClosedEmbedding.isCompact_preimage hc
  have h2 : {y : ℝ | (y : ℂ) ∈ P}.Nonempty := ⟨0, by simpa using h0⟩
  obtain ⟨l, hl, hl'⟩ := h1.exists_isLeast h2
  obtain ⟨r, hr, hr'⟩ := h1.exists_isGreatest h2
  exact ⟨l, r, hc, hp, hu, hl, hr, fun y hy => ⟨hl' hy, hr' hy⟩⟩

variable (h : Blob P l r)
include h

theorem edge : Edge (fillH P) l r where
  hull := by
    refine isHPHull_fillH_of_isPreconnected h.comp.isBounded ?_
    exact h.conn.union (l : ℂ) h.memL (by simp) isPreconnected_lowerHalf
  le := (h.bd l h.memL).2
  free := by
    rintro y (hy | hy)
    · exact InteractingSLE.Theorem14.SB.Lw.exists_ball_disjoint_fillH h.comp fun u hu => hy.trans_le (h.bd u hu).1
    · exact InteractingSLE.Theorem14.SB.Lx.exists_ball_disjoint_fillH_right h.comp fun u hu => (h.bd u hu).2.trans_lt hy

end Blob

/-- The edges in the image half-plane. -/
def hi (K : Set ℂ) (r : ℝ) : ℝ := sInf (bv K '' Ioi r)
def lo (K : Set ℂ) (l : ℝ) : ℝ := sSup (bv K '' Iio l)

namespace Edge

variable {K : Set ℂ} {l r : ℝ} (h : Edge K l r)
include h

theorem bound : ∃ m : ℝ, 0 ≤ m ∧ (∀ z ∈ H \ K, ‖mapOut K z - z‖ ≤ m) ∧ ∀ y, IsFree K y → |bv K y - y| ≤ m := by
  obtain ⟨R, hR, hKR⟩ := h.hull.exists_subset_ball
  have h1 : ∀ z ∈ H \ K, ‖mapOut K z - z‖ ≤ 13 * R := fun z hz =>
    norm_mapOut_sub_le h.hull hR (by simpa using hKR.trans ball_subset_closedBall) hz
  refine ⟨13 * R, by positivity, h1, fun y hy => ?_⟩
  obtain ⟨ρ, hρ, hd⟩ := hy
  exact InteractingSLE.Theorem14.SB.Fm.abs_bdryVal_sub_le h.hull h1 hρ hd

theorem cont {y : ℝ} (hy : IsFree K y) : ContinuousAt (bv K) y := by
  obtain ⟨d, e, hd, -⟩ := hasDerivAt_bv_le h.hull h.hull subset_rfl hy
  exact hd.continuousAt

theorem monoR : StrictMonoOn (bv K) (Ioi r) :=
  strictMonoOn_bv h.hull (convex_Ioi r) fun _ hx => h.free _ (Or.inr hx)

theorem monoL : StrictMonoOn (bv K) (Iio l) :=
  strictMonoOn_bv h.hull (convex_Iio l) fun _ hx => h.free _ (Or.inl hx)

theorem across {y y' : ℝ} (hy : y < l) (hy' : r < y') : bv K y < bv K y' := by
  obtain ⟨m, -, hm, -⟩ := h.bound
  exact bv_lt_bv h.hull (hy.trans_le (h.le.trans hy'.le)) (fun u hu => h.free u (Or.inl (hu.trans_lt hy)))
    (h.free _ (Or.inr hy')) hm

theorem bddR : BddBelow (bv K '' Ioi r) :=
  ⟨bv K (l - 1), by rintro _ ⟨y, hy, rfl⟩; exact (h.across (by linarith) hy).le⟩

theorem bddL : BddAbove (bv K '' Iio l) :=
  ⟨bv K (r + 1), by rintro _ ⟨y, hy, rfl⟩; exact (h.across hy (by linarith)).le⟩

theorem hi_lt {y : ℝ} (hy : r < y) : hi K r < bv K y := by
  obtain ⟨u, hu, hu'⟩ := exists_between hy
  exact (csInf_le h.bddR ⟨u, hu, rfl⟩).trans_lt (h.monoR hu hy hu')

theorem lt_lo {y : ℝ} (hy : y < l) : bv K y < lo K l := by
  obtain ⟨u, hu, hu'⟩ := exists_between hy
  exact (h.monoL hy hu' hu).trans_le (le_csSup h.bddL ⟨u, hu', rfl⟩)

theorem lo_le_hi : lo K l ≤ hi K r := by
  refine csSup_le ⟨_, mem_image_of_mem _ (show l - 1 ∈ Iio l from sub_one_lt l)⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  refine le_csInf ⟨_, mem_image_of_mem _ (show r + 1 ∈ Ioi r from lt_add_one r)⟩ ?_
  rintro _ ⟨y', hy', rfl⟩
  exact (h.across hy hy').le

theorem exists_hi {v : ℝ} (hv : hi K r < v) : ∃ y, r < y ∧ bv K y = v := by
  obtain ⟨m, hm, -, hb⟩ := h.bound
  obtain ⟨_, ⟨u, hu, rfl⟩, huv⟩ := exists_lt_of_csInf_lt ⟨_, mem_image_of_mem _ (show r + 1 ∈ Ioi r from lt_add_one r)⟩ hv
  set u' := max u (v + m) with hu'
  have h1 : v ≤ bv K u' := by
    have h2 := (abs_le.1 (hb u' (h.free _ (Or.inr (lt_max_of_lt_left hu))))).1
    have h3 : v + m ≤ u' := le_max_right _ _
    linarith
  have hc : ContinuousOn (bv K) (Icc u u') := fun s hs =>
    (h.cont (h.free s (Or.inr (lt_of_lt_of_le hu hs.1)))).continuousWithinAt
  obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc (le_max_left _ _) hc ⟨huv.le, h1⟩
  exact ⟨y, lt_of_lt_of_le hu hy.1, hyv⟩

theorem exists_lo {v : ℝ} (hv : v < lo K l) : ∃ y, y < l ∧ bv K y = v := by
  obtain ⟨m, hm, -, hb⟩ := h.bound
  obtain ⟨_, ⟨u, hu, rfl⟩, huv⟩ := exists_lt_of_lt_csSup ⟨_, mem_image_of_mem _ (show l - 1 ∈ Iio l from sub_one_lt l)⟩ hv
  set u' := min u (v - m) with hu'
  have h1 : bv K u' ≤ v := by
    have h2 := (abs_le.1 (hb u' (h.free _ (Or.inl (min_lt_of_left_lt hu))))).2
    have h3 : u' ≤ v - m := min_le_right _ _
    linarith
  have hc : ContinuousOn (bv K) (Icc u' u) := fun s hs =>
    (h.cont (h.free s (Or.inl (lt_of_le_of_lt hs.2 hu)))).continuousWithinAt
  obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc (min_le_left _ _) hc ⟨h1, huv.le⟩
  exact ⟨y, lt_of_le_of_lt hy.2 hu, hyv⟩

theorem tendR : Tendsto (bv K) (𝓝[>] r) (𝓝[>] hi K r) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy using ha.trans (h.hi_lt hy)
  · obtain ⟨y, hy, hya⟩ := h.exists_hi ha
    filter_upwards [Ioo_mem_nhdsGT hy] with u hu
    rw [← hya]; exact h.monoR hu.1 hy hu.2
  · filter_upwards [self_mem_nhdsWithin] with y hy using h.hi_lt hy

theorem tendL : Tendsto (bv K) (𝓝[<] l) (𝓝[<] lo K l) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩, ?_⟩
  · obtain ⟨y, hy, hya⟩ := h.exists_lo ha
    filter_upwards [Ioo_mem_nhdsLT hy] with u hu
    rw [← hya]; exact h.monoL hy hu.2 hu.1
  · filter_upwards [self_mem_nhdsWithin] with y hy using (h.lt_lo hy).trans ha
  · filter_upwards [self_mem_nhdsWithin] with y hy using h.lt_lo hy

/-- **The inverse at the real line.** -/
theorem cluster {v : ℝ} {𝒰 : Ultrafilter ℂ} (hU : (𝒰 : Filter ℂ) ≤ 𝓝[H] (v : ℂ)) :
    ∃ z : ℂ, Tendsto (inv K) 𝒰 (𝓝 z) ∧ 0 ≤ z.im ∧ z ∉ H \ K ∧
      ∀ y : ℝ, z = y → IsFree K y → bv K y = v := by
  obtain ⟨m, hm, hm', -⟩ := h.bound
  have hH : ∀ᶠ w in (𝒰 : Filter ℂ), w ∈ H := hU self_mem_nhdsWithin
  have h0 : Tendsto id (𝒰 : Filter ℂ) (𝓝 (v : ℂ)) := hU.trans nhdsWithin_le_nhds
  have h1 : ∀ᶠ w in (𝒰 : Filter ℂ), inv K w ∈ closedBall (v : ℂ) (m + 1) := by
    filter_upwards [hH, h0 (ball_mem_nhds _ one_pos)] with w hw hw1
    obtain ⟨h2, h3⟩ := inv_spec h.hull hw
    have h4 := hm' _ h2
    rw [h3] at h4
    rw [mem_closedBall, dist_eq_norm, show inv K w - v = (w - v) - (w - inv K w) by ring]
    have h5 : ‖w - (v : ℂ)‖ < 1 := by simpa [dist_eq_norm] using hw1
    linarith [norm_sub_le (w - (v : ℂ)) (w - inv K w)]
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall (v : ℂ) (m + 1)).ultrafilter_le_nhds (𝒰.map (inv K))
    (le_principal_iff.2 h1)
  have hz : Tendsto (inv K) 𝒰 (𝓝 z) := hz
  have hin : ∀ᶠ w in (𝒰 : Filter ℂ), inv K w ∈ H \ K ∧ mapOut K (inv K w) = w :=
    hH.mono fun w hw => inv_spec h.hull hw
  refine ⟨z, hz, ?_, fun hzK => ?_, fun y hy hf => ?_⟩
  · exact (isClosed_le continuous_const continuous_im).mem_of_tendsto hz
      (hin.mono fun w hw => (show 0 < (inv K w).im from hw.1.1).le)
  · have hc : ContinuousAt (mapOut K) z :=
      ((isMapOut_mapOut h.hull).1.1.differentiableAt (h.hull.isOpen.mem_nhds hzK)).continuousAt
    have h2 : Tendsto id (𝒰 : Filter ℂ) (𝓝 (mapOut K z)) :=
      (hc.tendsto.comp hz).congr' (hin.mono fun w hw => hw.2)
    have h3 := tendsto_nhds_unique h0 h2
    have h4 : 0 < (mapOut K z).im := mapOut_mem h.hull hzK
    rw [← h3] at h4
    simp at h4
  · subst hy
    have h2 : Tendsto (inv K) 𝒰 (𝓝[H] (y : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hz, hin.mono fun w hw => hw.1.1⟩
    have h3 : Tendsto id (𝒰 : Filter ℂ) (𝓝 ((bv K y : ℝ) : ℂ)) :=
      ((tendsto_bv h.hull hf).comp h2).congr' (hin.mono fun w hw => hw.2)
    exact_mod_cast (tendsto_nhds_unique h0 h3).symm

/-- The inverse at the value of a free point. -/
theorem inv_tend {y : ℝ} (hy : IsFree K y) : Tendsto (inv K) (𝓝[H] ((bv K y : ℝ) : ℂ)) (𝓝[H] (y : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨fun N hN => ?_, ?_⟩
  · obtain ⟨ε, hε, h1⟩ := exists_mem_image h.hull hy hN
    show ∀ᶠ w in 𝓝[H] ((bv K y : ℝ) : ℂ), inv K w ∈ N
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε), self_mem_nhdsWithin] with w hw hwH
    obtain ⟨z, ⟨hz, hz'⟩, rfl⟩ := h1 w hw hwH
    show inv K (mapOut K z) ∈ N
    rwa [inv_mapOut h.hull hz']
  · exact eventually_nhdsWithin_of_forall fun w hw => (inv_spec h.hull hw).1.1

end Edge

end IGBlueprint.Lib.N11_1FinStpHull
