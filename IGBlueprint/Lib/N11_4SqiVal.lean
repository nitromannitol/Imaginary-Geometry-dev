import IGBlueprint.Lib.N11_4SqiCfg

/-! # Node 11.4, the chart of a face: what lies between two strands

`once`: a point of an arc off `N` and `C` is seen once. `joined`: every point of the cut which is not in `Ne` (`N`, its turns, and the parts of the two strands
next to `N`) is joined to `C` off `Ne`. `val`: over the interval from the one strand to the other, on the side of `N`, lies `Ne`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqi
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

variable {N C : Set Sph} {a b : ℝ → Sph}

/-- The part below the line is connected, and every point off the half plane is in its closure. -/
theorem below_conn : IsPreconnected ((closure half)ᶜ : Set Sph) ∧ halfᶜ ⊆ closure ((closure half)ᶜ : Set Sph) := by
  have e : ((closure half)ᶜ : Set Sph) = pt '' {z : ℂ | z.im < 0} := by
    ext p
    induction p using OnePoint.rec with
    | infty =>
      refine iff_of_false (fun h => h N17_2Chart.pole_mem) ?_
      rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h
    | coe z =>
      have h1 : pt z ∈ closure half ↔ 0 ≤ z.im := ⟨im_nonneg_of_mem_closure_half, N6_1.pt_mem_closure_half'⟩
      constructor
      · intro h; exact ⟨z, not_le.1 fun k => h (h1.2 k), rfl⟩
      · rintro ⟨w, hw, h⟩ k
        obtain rfl := OnePoint.coe_injective h
        exact not_le.2 hw (h1.1 k)
  have hc : IsPreconnected ((closure half)ᶜ : Set Sph) := by
    rw [e]; exact ((convex_halfSpace_im_lt 0).isPreconnected).image _ OnePoint.continuous_coe.continuousOn
  refine ⟨hc, fun p hp => ?_⟩
  have h2 : ∀ w : ℂ, w.im ≤ 0 → pt w ∈ closure ((closure half)ᶜ : Set Sph) := fun w hw => by
    rw [e]
    refine image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt ?_)
    rw [Complex.closure_setOfPred_im_lt]; exact hw
  induction p using OnePoint.rec with
  | infty =>
    refine isClosed_closure.mem_of_tendsto (f := fun n : ℕ => pt (n : ℂ)) (b := atTop) ?_ (Eventually.of_forall fun n => h2 _ (by simp))
    have h1 : Tendsto (fun n : ℕ => (n : ℂ)) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa using tendsto_natCast_atTop_atTop (R := ℝ)
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h1
    exact OnePoint.tendsto_coe_infty.comp h1
  | coe w => exact h2 w (not_lt.1 fun h => hp (mem_image_of_mem pt h))

/-- `N`, its turns, and the parts of the strands next to `N`. -/
def Ne (N C : Set Sph) (a b : ℝ → Sph) (s₀ s t₀ t : ℝ) : Set Sph :=
  (N ∪ tr N C a) ∪ (N ∪ tr N C b) ∪ a '' Icc s₀ s ∪ b '' Icc t₀ t

theorem Ne_swap (s₀ s t₀ t : ℝ) : Ne N C b a t₀ t s₀ s = Ne N C a b s₀ s t₀ t := by
  unfold Ne; rw [union_right_comm, union_comm (N ∪ tr N C b)]

theorem St.sub {c : ℝ → Sph} {s₀ s₁ s : ℝ} (h : St N C c s₀ s₁) (hs : s ∈ Ioo s₀ s₁) : Icc s₀ s ⊆ Icc (0 : ℝ) 1 :=
  Icc_subset_Icc h.lo (hs.2.le.trans h.hi)

theorem St.offC {c : ℝ → Sph} {s₀ s₁ s : ℝ} (h : St N C c s₀ s₁) (hd : Disjoint N C) (hs : s ∈ Ioo s₀ s₁) : ∀ r ∈ Icc s₀ s, c r ∉ C := fun r hr => by
  rcases hr.1.eq_or_lt with rfl | k
  · exact disjoint_left.1 hd h.inN
  · exact fun e => h.off r ⟨k, hr.2.trans_lt hs.2⟩ (Or.inr e)

namespace Cfg
variable (G : Cfg N C a b)
include G

theorem Ne_closed {s₀ s₁ s t₀ t₁ t : ℝ} (ha : St N C a s₀ s₁) (hb : St N C b t₀ t₁) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) :
    IsClosed (Ne N C a b s₀ s t₀ t) :=
  ((G.tr_closed.union G.swap.tr_closed).union (isCompact_Icc.image_of_continuousOn (G.ac.mono (ha.sub hs))).isClosed).union
    (isCompact_Icc.image_of_continuousOn (G.bc.mono (hb.sub ht))).isClosed

theorem Ne_conn {s₀ s₁ s t₀ t₁ t : ℝ} (ha : St N C a s₀ s₁) (hb : St N C b t₀ t₁) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) :
    IsPreconnected (Ne N C a b s₀ s t₀ t) := by
  obtain ⟨n, hn, -⟩ := G.nL
  have h1 : t₀ ∈ Icc t₀ t := ⟨le_rfl, ht.1.le⟩
  have h2 : s₀ ∈ Icc s₀ s := ⟨le_rfl, hs.1.le⟩
  refine ((G.tr_conn.union n (Or.inl hn) (Or.inl hn) G.swap.tr_conn).union (a s₀) (Or.inl (Or.inl ha.inN)) (mem_image_of_mem a h2)
    (isPreconnected_Icc.image _ (G.ac.mono (ha.sub hs)))).union (b t₀) (Or.inl (Or.inl (Or.inl hb.inN))) (mem_image_of_mem b h1)
    (isPreconnected_Icc.image _ (G.bc.mono (hb.sub ht)))

omit G in
theorem Ne_cut {s₀ s₁ s t₀ t₁ t : ℝ} (ha : St N C a s₀ s₁) (hb : St N C b t₀ t₁) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) :
    Ne N C a b s₀ s t₀ t ⊆ cut N C a b := by
  rintro p ((((h | h) | (h | h)) | h) | h)
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inr (tr_sub a h))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inr (tr_sub b h)
  · exact Or.inl (Or.inr (image_mono (ha.sub hs) h))
  · exact Or.inr (image_mono (hb.sub ht) h)

/-- From a point of `a` which is neither in `N` nor on a turn of `N` one comes to `C` without meeting `N`. -/
theorem way {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h1 : a u ∉ N) (h2 : a u ∉ tr N C a) : ∃ r ∈ Icc (0 : ℝ) 1, a r ∈ C ∧ ∀ w ∈ uIcc u r, a w ∉ N := by
  by_cases h3 : a u ∈ C
  · exact ⟨u, hu, h3, fun w hw => by rw [uIcc_self] at hw; exact (mem_singleton_iff.1 hw) ▸ h1⟩
  have hc : IsClosed (N ∪ C) := G.nCl.union G.cCl
  obtain ⟨t, ⟨⟨ht, hts⟩, htl⟩⟩ := (isCompact_Icc.of_isClosed_subset ((G.ac.mono (Icc_subset_Icc_left hu.1)).preimage_isClosed_of_isClosed isClosed_Icc hc)
    inter_subset_left).exists_isLeast ⟨1, ⟨hu.2, le_rfl⟩, Or.inr G.a1⟩
  obtain ⟨r, ⟨⟨hr, hrs⟩, hrl⟩⟩ := (isCompact_Icc.of_isClosed_subset ((G.ac.mono (Icc_subset_Icc_right hu.2)).preimage_isClosed_of_isClosed isClosed_Icc hc)
    inter_subset_left).exists_isGreatest ⟨0, ⟨le_rfl, hu.1⟩, Or.inl G.a0⟩
  have k1 : ∀ w, u ≤ w → w < t → a w ∉ N ∪ C := fun w hw hwt k => not_le.2 hwt (htl ⟨⟨hw, hwt.le.trans ht.2⟩, k⟩)
  have k2 : ∀ w, w ≤ u → r < w → a w ∉ N ∪ C := fun w hw hwt k => not_le.2 hwt (hrl ⟨⟨hr.1.trans hwt.le, hw⟩, k⟩)
  rcases hts with hts | hts
  · rcases hrs with hrs | hrs
    · refine absurd ⟨r, u, t, hr.1, hr.2, ht.1, ht.2, rfl, hrs, hts, fun w hw => ?_⟩ h2
      rcases hw.1.eq_or_lt with rfl | h4
      · exact disjoint_left.1 G.disj hrs
      rcases hw.2.eq_or_lt with rfl | h5
      · exact disjoint_left.1 G.disj hts
      rcases le_total u w with h | h
      · exact fun k => k1 w h h5 (Or.inr k)
      · exact fun k => k2 w h h4 (Or.inr k)
    · refine ⟨r, ⟨hr.1, hr.2.trans hu.2⟩, hrs, fun w hw => ?_⟩
      rw [uIcc_of_ge hr.2] at hw
      rcases hw.1.eq_or_lt with rfl | h
      · exact disjoint_right.1 G.disj hrs
      · exact fun k => k2 w hw.2 h (Or.inl k)
  · refine ⟨t, ⟨hu.1.trans ht.1, ht.2⟩, hts, fun w hw => ?_⟩
    rw [uIcc_of_le ht.1] at hw
    rcases hw.2.eq_or_lt with rfl | h
    · exact disjoint_right.1 G.disj hts
    · exact fun k => k1 w hw.1 h (Or.inl k)

/-- Such a way misses `Ne`. -/
theorem piece {s₀ s₁ s t₀ t₁ t : ℝ} (ha : St N C a s₀ s₁) (hb : St N C b t₀ t₁) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) {w r : ℝ}
    (hw : w ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (hrC : a r ∈ C) (hoff : ∀ x ∈ uIcc w r, a x ∉ N) (hws : w ∉ Icc s₀ s) :
    Disjoint (Ne N C a b s₀ s t₀ t) (C ∪ a '' uIcc w r) := by
  have hI : uIcc w r ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hw hr
  have oa := ha.offC G.disj hs
  have ob := hb.offC G.disj ht
  refine disjoint_left.2 ?_
  rintro q hq (hC | ⟨x, hx, rfl⟩)
  · rcases hq with (((h | h) | (h | h)) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · exact disjoint_left.1 G.disj h hC
    · exact disjoint_left.1 (tr_off a) h hC
    · exact disjoint_left.1 G.disj h hC
    · exact disjoint_left.1 (tr_off b) h hC
    · exact oa x hx hC
    · exact ob x hx hC
  · have hxN := hoff x hx
    rw [mem_uIcc] at hx
    rcases hq with (((h | ⟨r', y, t', h0, h1, h2, h3, e, m1, m2, h⟩) | (h | h)) | ⟨y, hy, e⟩) | ⟨y, hy, e⟩
    · exact hxN h
    · obtain rfl := G.ai ⟨h0.trans h1, h2.trans h3⟩ (hI (mem_uIcc.2 hx)) e
      have k1 : ¬ (r' ≤ r ∧ r ≤ t') := fun k => h r k hrC
      have k2 : ¬ (w ≤ r' ∧ r' ≤ r ∨ r ≤ r' ∧ r' ≤ w) := fun k => hoff r' (mem_uIcc.2 k) m1
      have k3 : ¬ (w ≤ t' ∧ t' ≤ r ∨ r ≤ t' ∧ t' ≤ w) := fun k => hoff t' (mem_uIcc.2 k) m2
      rcases lt_or_ge r r' with l | l
      · exact k2 (Or.inr ⟨l.le, by rcases hx with k | k <;> linarith [k.1, k.2]⟩)
      · have l' : t' < r := not_le.1 fun k => k1 ⟨l, k⟩
        exact k3 (Or.inl ⟨by rcases hx with k | k <;> linarith [k.1, k.2], l'.le⟩)
    · exact hxN h
    · obtain ⟨y, hy, e⟩ := tr_sub b h
      rcases G.meet x (hI (mem_uIcc.2 hx)) y hy e.symm with k | k
      · exact hxN k
      · exact disjoint_left.1 (tr_off b) h k
    · obtain rfl := G.ai (ha.sub hs hy) (hI (mem_uIcc.2 hx)) e
      have k1 : ¬ (s₀ ≤ r ∧ r ≤ s) := fun k => oa r k hrC
      have k2 : ¬ (w ≤ s₀ ∧ s₀ ≤ r ∨ r ≤ s₀ ∧ s₀ ≤ w) := fun k => hoff s₀ (mem_uIcc.2 k) ha.inN
      have k3 : ¬ (s₀ ≤ w ∧ w ≤ s) := hws
      rcases hx with ⟨x1, x2⟩ | ⟨x1, x2⟩
      · have l1 : s₀ < w := not_le.1 fun k => k2 (Or.inl ⟨k, hy.1.trans x2⟩)
        exact k3 ⟨l1.le, x1.trans hy.2⟩
      · have l1 : s₀ < r := not_le.1 fun k => k2 (Or.inr ⟨k, hy.1.trans x2⟩)
        exact k1 ⟨l1.le, x1.trans hy.2⟩
    · rcases G.meet x (hI (mem_uIcc.2 hx)) y (hb.sub ht hy) e.symm with k | k
      · exact hxN k
      · exact ob y hy (e ▸ k)

/-- A point of the arc `a` off `Ne` is joined to `C` off `Ne`. -/
theorem joined_a {s₀ s₁ s t₀ t₁ t : ℝ} (ha : St N C a s₀ s₁) (hb : St N C b t₀ t₁) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (h : a u ∉ Ne N C a b s₀ s t₀ t) :
    ∃ B, IsPreconnected B ∧ C ⊆ B ∧ a u ∈ B ∧ B ⊆ cut N C a b ∧ Disjoint (Ne N C a b s₀ s t₀ t) B := by
  obtain ⟨r, hr, hrC, ho⟩ := G.way hu (fun k => h (Or.inl (Or.inl (Or.inl (Or.inl k))))) fun k => h (Or.inl (Or.inl (Or.inl (Or.inr k))))
  have hI : uIcc u r ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hu hr
  refine ⟨C ∪ a '' uIcc u r, G.cCo.union _ hrC ⟨r, right_mem_uIcc, rfl⟩ (isPreconnected_uIcc.image _ (G.ac.mono hI)), subset_union_left,
    Or.inr ⟨u, left_mem_uIcc, rfl⟩, ?_, G.piece ha hb hs ht hu hr hrC ho fun k => h (Or.inl (Or.inr ⟨u, k, rfl⟩))⟩
  rintro p (hp | hp)
  · exact Or.inl (Or.inl (Or.inr hp))
  · exact Or.inl (Or.inr (image_mono hI hp))

theorem joined {s₀ s₁ s t₀ t₁ t : ℝ} (ha : St N C a s₀ s₁) (hb : St N C b t₀ t₁) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) {p : Sph}
    (hp : p ∈ cut N C a b) (h : p ∉ Ne N C a b s₀ s t₀ t) :
    ∃ B, IsPreconnected B ∧ C ⊆ B ∧ p ∈ B ∧ B ⊆ cut N C a b ∧ Disjoint (Ne N C a b s₀ s t₀ t) B := by
  have oC : Disjoint (Ne N C a b s₀ s t₀ t) C := by
    have := G.piece ha hb hs ht (w := s₁) (r := s₁) ⟨ha.lo.trans ha.lt.le, ha.hi⟩ ⟨ha.lo.trans ha.lt.le, ha.hi⟩ ha.inC
      (fun x hx => by rw [uIcc_self] at hx; exact (mem_singleton_iff.1 hx) ▸ disjoint_right.1 G.disj ha.inC) fun k => absurd k.2 (not_le.2 hs.2)
    exact this.mono_right subset_union_left
  have sC : C ⊆ cut N C a b := fun q hq => Or.inl (Or.inl (Or.inr hq))
  have hNe : Ne N C a b s₀ s t₀ t ⊆ closure half := by
    rintro q ((((h | h) | (h | h)) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact G.nSub h
    · obtain ⟨x, hx, rfl⟩ := tr_sub a h; exact G.aSub x hx
    · exact G.nSub h
    · obtain ⟨x, hx, rfl⟩ := tr_sub b h; exact G.bSub x hx
    · exact G.aSub x (ha.sub hs hx)
    · exact G.bSub x (hb.sub ht hx)
  rcases hp with (((hp | hp) | hp) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
  · obtain ⟨c, hc, hch⟩ := G.cL
    -- the part below the line, with the two points
    set L : Set Sph := (closure half)ᶜ with hLd
    have cL : IsPreconnected (insert p (insert c L)) := by
      have k := below_conn
      refine k.1.subset_closure (fun x hx => Or.inr (Or.inr hx)) ?_
      rintro x (rfl | rfl | hx)
      · exact k.2 hp
      · exact k.2 hch
      · exact subset_closure hx
    refine ⟨C ∪ insert p (insert c L), G.cCo.union c hc (Or.inr (Or.inl rfl)) cL, subset_union_left, Or.inr (Or.inl rfl), ?_, ?_⟩
    · rintro x (hx | rfl | rfl | hx)
      · exact sC hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hp)))
      · exact sC hc
      · exact Or.inl (Or.inl (Or.inl (Or.inl fun k => hx (subset_closure k))))
    · refine disjoint_left.2 ?_
      rintro x hx (h1 | rfl | rfl | h1)
      · exact disjoint_left.1 oC hx h1
      · exact h hx
      · exact disjoint_left.1 oC hx hc
      · exact h1 (hNe hx)
  · exact absurd (Or.inl (Or.inl (Or.inl (Or.inl hp)))) h
  · exact ⟨C, G.cCo, Subset.rfl, hp, sC, oC⟩
  · exact G.joined_a ha hb hs ht hu h
  · obtain ⟨B, h1, h2, h3, h4, h5⟩ := G.swap.joined_a hb ha ht hs hu (by rwa [Ne_swap])
    exact ⟨B, h1, h2, h3, cut_swap (N := N) ▸ h4, Ne_swap (N := N) s₀ s t₀ t ▸ h5⟩

end Cfg

end IGBlueprint.Lib.N11_4Sqi
