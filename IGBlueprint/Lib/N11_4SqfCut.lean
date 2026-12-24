import IGBlueprint.Lib.N11_4SqfFot
import IGBlueprint.Lib.N11_4SqaPck
import IGBlueprint.Lib.N61_1C

/-! # Node 11.4, the middle of a walk, `EdgeStep`: what a shut gate leaves of the line

`lg_cut`: a simple arc of the half plane between two points of the line separates the points of the line between them from the end of the line.
`near_line`, `far_line`: which points of the line are limits of the domain with a shut gate. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqa
open IGBlueprint.Lib.N11_4Sqb (strip strip_sub front_pt)

/-! ### The cut -/

/-- The turn of the half plane to the lower one. -/
theorem flip_ext : Extended (dilation (-1)) half IGBlueprint.R11w.Rrd.below := by
  have hc : Continuous (dilation (-1)) := N61_1.continuous_dilation (by norm_num)
  have e : ∀ z : ℂ, dilation (-1) (pt z) = pt (-z) := fun z => by
    show pt (((-1 : ℝ) : ℂ) * z) = pt (-z)
    congr 1; push_cast; ring
  have oB : IsOpen IGBlueprint.R11w.Rrd.below := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
  refine ⟨⟨⟨N17_2Far.isOpen_half, half_ne, conn_half⟩, ⟨oB, ⟨pt (-Complex.I), _, by simp, rfl⟩, IGBlueprint.R11w.Rrd.below_conn⟩, ⟨?_, ?_, ?_⟩, hc.continuousOn, fun z _ _ => ?_⟩,
    hc.continuousOn⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [e]
    exact ⟨-z, by have h : 0 < z.im := hz; simpa using h, rfl⟩
  · rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ k
    rw [e, e] at k
    exact congrArg pt (neg_injective (OnePoint.coe_injective k))
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : z.im < 0 := hz
    exact ⟨pt (-z), ⟨-z, by show 0 < (-z).im; simpa using hz', rfl⟩, by rw [e, neg_neg]⟩
  · have : localCoord (dilation (-1)) = fun w => -w := by
      ext w; show value (dilation (-1) (pt w)) = -w
      rw [e]; rfl
    rw [this]; exact differentiableAt_id.neg

variable {G : Gate}

/-- The domain in the half plane with the gate shut. -/
def sht (G : Gate) : Set Sph := Fr G ∪ G '' rect

theorem lg_val (L : Lg G) {z : ℂ} (hz : z ∈ long) : pt (value (G z)) = G z := N17_2Chart.pt_value fun e => L.pole_not ⟨z, hz, e⟩

theorem arc_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (⟨4, t⟩ : ℂ) ∈ long := ⟨four_four, ht⟩

/-- A point of the end line of the gate on the line is a foot. -/
theorem lg_foot (L : Lg G) {a b u : ℝ} (ha : G ⟨4, 0⟩ = realPt a) (hb : G ⟨4, 1⟩ = realPt b) (h : realPt u ∈ G '' arc 4) : u = a ∨ u = b := by
  obtain ⟨⟨x, t⟩, ⟨rfl : x = 4, ht⟩, e⟩ := h
  have ri : ∀ {v w : ℝ}, realPt v = realPt w → v = w := fun k => by exact_mod_cast (OnePoint.coe_injective k : ((_ : ℝ) : ℂ) = _)
  rcases ht.1.eq_or_lt with k | k
  · left; exact ri (e.symm.trans ((by rw [show t = 0 from k.symm] : G ⟨4, t⟩ = G ⟨4, 0⟩).trans ha))
  · rcases ht.2.eq_or_lt with k' | k'
    · right; exact ri (e.symm.trans ((by rw [show t = 1 from k'] : G ⟨4, t⟩ = G ⟨4, 1⟩).trans hb))
    · exact absurd (e ▸ L.up ⟨4, t⟩ ⟨four_four, k, k'⟩) (Stp.real_not u)

/-- **A gate cuts the line.** -/
theorem lg_cut (L : Lg G) {a b m : ℝ} (ha : G ⟨4, 0⟩ = realPt a) (hb : G ⟨4, 1⟩ = realPt b) (hm : (a < m ∧ m < b) ∨ (b < m ∧ m < a)) {N : Set Sph}
    (hN : IsPreconnected N) (hNb : N ⊆ closure half) (hNA : Disjoint N (G '' arc 4)) (h : realPt m ∈ N) (hp : pole ∈ N) : False := by
  have e : ∀ v : ℝ, dilation (-1) (realPt (-v)) = realPt v := fun v => by
    show pt (((-1 : ℝ) : ℂ) * ((-v : ℝ) : ℂ)) = pt (v : ℂ)
    congr 1; push_cast; ring
  have hc : ContinuousOn (fun t : ℝ => G ⟨4, t⟩) (Icc 0 1) := L.cont.comp (ver_cont 4).continuousOn fun t ht => arc_mem ht
  refine IGBlueprint.R11w.Rrd.crosscut' (ψ := dilation (-1)) (V := IGBlueprint.R11w.Rrd.below) flip_ext ?_ (a := -a) (b := -m) (c := -b) (by
    rcases hm with h | h
    · exact .inr ⟨by linarith, by linarith⟩
    · exact .inl ⟨by linarith, by linarith⟩) (τ := fun t => value (G ⟨4, t⟩)) ?_ ?_ ((e a).trans (ha.symm.trans (lg_val L (arc_mem ⟨le_rfl, zero_le_one⟩)).symm))
    ((e b).trans (hb.symm.trans (lg_val L (arc_mem ⟨zero_le_one, le_rfl⟩)).symm)) ?_ hN (disjoint_left.2 fun q hq hq' => disjoint_left.1 IGBlueprint.R11w.Rrd.below_half hq' (hNb hq)) ?_
    ((e m).symm ▸ h) hp
  · rintro ⟨w, -, k⟩; exact OnePoint.coe_ne_infty w k
  · exact OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 (hc.congr fun t ht => lg_val L (arc_mem ht))
  · intro s hs t ht (k : value (G ⟨4, s⟩) = value (G ⟨4, t⟩))
    have := L.inj (arc_mem hs) (arc_mem ht) (by rw [← lg_val L (arc_mem hs), ← lg_val L (arc_mem ht), k])
    exact congrArg Complex.im this
  · intro t ht k
    rw [lg_val L (arc_mem ht)] at k
    refine disjoint_left.1 IGBlueprint.R11w.Rrd.below_half k ?_
    rcases ht.1.eq_or_lt with j | j
    · rw [show t = 0 from j.symm, ha]; exact Stp.real_cl _
    · rcases ht.2.eq_or_lt with j' | j'
      · rw [show t = 1 from j', hb]; exact Stp.real_cl _
      · exact subset_closure (L.up _ ⟨four_four, j, j'⟩)
  · intro t ht k
    rw [lg_val L (arc_mem ht)] at k
    exact disjoint_left.1 hNA k ⟨_, ⟨rfl, ht⟩, rfl⟩

theorem sht_half (L : Lg G) : sht G ⊆ half := union_subset (fun _ h => (L.front_off h).1) (by rintro _ ⟨z, hz, rfl⟩; exact L.up z (rect_strip hz))

theorem sht_off (L : Lg G) : Disjoint (sht G) (G '' arc 4) := by
  refine disjoint_union_left.2 ⟨disjoint_left.2 fun q h => (L.front_off h).2, disjoint_left.2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  have : w = z := L.inj (arc_long four_four hw) (rect_sub_long hz) e
  have h1 := hz.1
  rw [← this, hw.1] at h1; norm_num at h1

theorem sht_conn (L : Lg G) : IsPreconnected (sht G) :=
  isPreconnected_connectedComponentIn.union (G ⟨-1, 1/2⟩) (mem_connectedComponentIn L.start) ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩
    (N11_4Tfr.rect_conv.isPreconnected.image G (L.cont.mono rect_sub_long))

theorem sht_real {v : ℝ} (h : realPt v ∈ sht G) (L : Lg G) : False := Stp.real_not v (sht_half L h)

/-- What a gate which does not hide the end leaves of the line. -/
theorem near_line (L : Lg G) {a b v : ℝ} (ha : G ⟨4, 0⟩ = realPt a) (hb : G ⟨4, 1⟩ = realPt b) (hp : pole ∈ closure (Fr G)) (h : realPt v ∈ closure (sht G)) :
    ¬((a < v ∧ v < b) ∨ (b < v ∧ v < a)) := fun hv => by
  refine lg_cut L ha hb hv (N := sht G ∪ {realPt v, pole}) ((sht_conn L).subset_closure subset_union_left (union_subset subset_closure ?_)) (union_subset ?_ ?_) ?_
    (.inr (.inl rfl)) (.inr (.inr rfl))
  · rintro _ (rfl | rfl)
    · exact h
    · exact closure_mono subset_union_left hp
  · exact (sht_half L).trans subset_closure
  · rintro _ (rfl | rfl)
    · exact Stp.real_cl v
    · exact N4_5.pole_mem_closure_half
  · refine disjoint_union_left.2 ⟨sht_off L, disjoint_left.2 ?_⟩
    rintro _ (rfl | rfl) k
    · rcases lg_foot L ha hb k with rfl | rfl <;> rcases hv with hv | hv <;> linarith [hv.1, hv.2]
    · exact L.pole_not (image_mono (arc_long four_four) k)

/-- What a gate which hides the end leaves of the line. -/
theorem far_line (L : Lg G) {a b : ℝ} (ha : G ⟨4, 0⟩ = realPt a) (hb : G ⟨4, 1⟩ = realPt b) (h0 : pt 0 ∈ closure (Fr G)) (hs : a * b < 0) :
    pole ∉ closure (sht G) ∧ ∀ v, realPt v ∈ closure (sht G) → (a ≤ v ∧ v ≤ b) ∨ (b ≤ v ∧ v ≤ a) := by
  have hz : (a < 0 ∧ 0 < b) ∨ (b < 0 ∧ 0 < a) := (mul_neg_iff.1 hs).symm.imp id fun h => ⟨h.2, h.1⟩
  have o0 : pt 0 ∉ G '' arc 4 := fun h => L.zero_not (image_mono (arc_long four_four) h)
  have op : pole ∉ G '' arc 4 := fun h => L.pole_not (image_mono (arc_long four_four) h)
  -- a set which joins the domain to the end does not exist
  have key : ∀ Q : Set Sph, IsPreconnected Q → Q ⊆ closure half → Disjoint Q (G '' arc 4) → pole ∈ Q → (∃ q ∈ Q, q ∈ closure (sht G)) → False := by
    rintro Q hQ hc hd hp ⟨q, hq, hq'⟩
    have c1 : IsPreconnected (sht G ∪ {pt 0, q}) := (sht_conn L).subset_closure subset_union_left (union_subset subset_closure (by
      rintro _ (rfl | rfl)
      · exact closure_mono subset_union_left h0
      · exact hq'))
    have c2 := c1.union q (.inr (.inr rfl)) hq hQ
    refine lg_cut L ha hb (m := 0) hz c2 (union_subset (union_subset ((sht_half L).trans subset_closure) ?_) hc) (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨sht_off L, disjoint_left.2 ?_⟩, hd⟩)
      (.inl (.inr (.inl N7_3Fin.realPt_zero))) (.inr hp)
    · rintro _ (rfl | rfl)
      · exact N7_3Fin.realPt_zero ▸ Stp.real_cl 0
      · exact hc hq
    · rintro _ (rfl | rfl)
      · exact o0
      · exact disjoint_left.1 hd hq
  refine ⟨fun hp => key {pole} isPreconnected_singleton (by rintro _ rfl; exact N4_5.pole_mem_closure_half) (disjoint_singleton_left.2 op) rfl ⟨_, rfl, hp⟩, fun v hv => ?_⟩
  by_contra hn
  have hv' : (a < v ∧ b < v) ∨ (v < a ∧ v < b) := by
    by_contra k
    refine hn ?_
    rcases le_or_gt v a with h1 | h1 <;> rcases le_or_gt v b with h2 | h2
    · rcases h1.eq_or_lt with rfl | h1
      · exact (le_total v b).imp (fun h => ⟨le_rfl, h⟩) fun h => ⟨h, le_rfl⟩
      · rcases h2.eq_or_lt with rfl | h2
        · exact .inr ⟨le_rfl, h1.le⟩
        · exact absurd (.inr ⟨h1, h2⟩) k
    · exact .inr ⟨h2.le, h1⟩
    · exact .inl ⟨h1.le, h2⟩
    · exact absurd (.inl ⟨h1, h2⟩) k
  -- the ray from `v` away from the feet
  have seg : ∀ J : Set ℝ, IsPreconnected J → J ⊆ Icc (-1) 1 → prm a ∉ J → prm b ∉ J → (∃ r ∈ J, lin r = pole) → prm v ∈ J → False := by
    rintro J hJ h1 ha' hb' ⟨r, hr, er⟩ hvJ
    refine key (lin '' J) (hJ.image _ (lin_cont.mono h1)) (by rintro _ ⟨x, -, rfl⟩; exact lin_cl x) (disjoint_left.2 ?_) ⟨r, hr, er⟩ ⟨_, ⟨_, hvJ, rfl⟩, by rwa [lin_prm]⟩
    rintro _ ⟨x, hx, rfl⟩ k
    by_cases hx1 : |x| < 1
    · have ex : prm (x / (1 - |x|)) = x := by
        have h3 := lin_prm (x / (1 - |x|))
        rw [← lin_in hx1] at h3
        by_contra ne
        rcases lt_or_gt_of_ne ne with j | j
        · have := lin_mono (prm_lt _) hx1 j
          rw [lin_in (prm_lt _), lin_in hx1] at h3
          exact this.ne (by exact_mod_cast (OnePoint.coe_injective h3 : ((_ : ℝ) : ℂ) = _))
        · have := lin_mono hx1 (prm_lt _) j
          rw [lin_in (prm_lt _), lin_in hx1] at h3
          exact this.ne' (by exact_mod_cast (OnePoint.coe_injective h3 : ((_ : ℝ) : ℂ) = _))
      rw [lin_in hx1] at k
      rcases lg_foot L ha hb k with j | j
      · rw [j] at ex; exact ha' (ex ▸ hx)
      · rw [j] at ex; exact hb' (ex ▸ hx)
    · rw [lin_out hx1] at k; exact op k
  have bd := abs_lt.1 (prm_lt v)
  rcases hv' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact seg (Icc (prm v) 1) isPreconnected_Icc (Icc_subset_Icc bd.1.le le_rfl) (fun h => absurd (prm_mono h1) (not_lt.2 h.1)) (fun h => absurd (prm_mono h2) (not_lt.2 h.1))
      ⟨1, ⟨bd.2.le, le_rfl⟩, lin_one⟩ ⟨le_rfl, bd.2.le⟩
  · exact seg (Icc (-1) (prm v)) isPreconnected_Icc (Icc_subset_Icc le_rfl bd.2.le) (fun h => absurd (prm_mono h1) (not_lt.2 h.2)) (fun h => absurd (prm_mono h2) (not_lt.2 h.2))
      ⟨-1, ⟨le_rfl, bd.1.le⟩, lin_neg_one⟩ ⟨bd.1.le, le_rfl⟩

end IGBlueprint.Lib.N11_4Sqf
