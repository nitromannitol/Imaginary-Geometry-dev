import IGBlueprint.Lib.N11_4SqaLft

/-! # Node 11.4, shutting a gate: the domain with the gate shut

`Fr G`: what lies before the middle line of the gate in the half plane. `far_sign`: the two rails lie on one side of `0` if and only if the gate does not hide `∞`.
`wide`: the side of the end line `{re = 4}` which touches `0` is `Fr G` with the open rectangle. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not pole_not half_cases half_conn)
open IGBlueprint.Lib.N11_4Sqb (strip strip_sub strip_conn front_pt mid_strip isOpen_rect)
open IGBlueprint.Lib.N9_3Fin (Cht)

variable {far : Bool} {K : Set Sph} {c : Sph} {ψ : SphereMap} {S : Set ℝ} {h : ℝ → ℝ} {G : Gate}

/-- A connected set which touches `0` is on the side of the chart. -/
theorem Sd.touch (H : Sd far K c ψ S h) (hc : c ∈ K) (hK : IsClosed K) (h0 : pt 0 ∉ K) {C : Set Sph} (hC : IsPreconnected C) (hs : C ⊆ half \ K)
    (hn : pt 0 ∈ closure C) : C ⊆ ψ '' half := by
  obtain ⟨V, hV, h1, h2, h3⟩ := half_conn (pt 0) hK.isOpen_compl h0
  have z0 : pt 0 ∈ closure (ψ '' half) := by
    rw [closure_img H.cht]; exact ⟨pt 0, zero_mem_closure_half, H.zero⟩
  obtain ⟨u, hu, huC⟩ := mem_closure_iff.1 hn V hV h1
  obtain ⟨v, hv, hvC⟩ := mem_closure_iff.1 z0 V hV h1
  have k : V ∩ half ⊆ ψ '' half := by
    refine stay_in H.cht (H.bdry hc) h3 (fun q hq => ⟨hq.2, h2 hq.1⟩) ⟨v, ⟨hv, ?_⟩, hvC⟩
    obtain ⟨p, hp, rfl⟩ := hvC
    exact H.cht.up hp
  exact stay_in H.cht (H.bdry hc) hC hs ⟨u, huC, k ⟨hu, (hs huC).1⟩⟩

theorem Sd.front (H : Sd far K c ψ S h) (hc : c ∈ K) (hK : IsClosed K) (h0 : pt 0 ∉ K) {p : Sph} (hp : p ∈ half \ K)
    (hn : pt 0 ∈ closure (connectedComponentIn (half \ K) p)) : ψ '' half = connectedComponentIn (half \ K) p := by
  have h1 := H.touch hc hK h0 isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hn
  refine Subset.antisymm ?_ h1
  exact (img_conn H.cht).subset_connectedComponentIn (h1 (mem_connectedComponentIn hp)) fun q hq =>
    ⟨by obtain ⟨u, hu, rfl⟩ := hq; exact H.cht.up hu, disjoint_left.1 H.off hq⟩

theorem halfK_open (hK : IsClosed K) : IsOpen (half \ K) := N17_2Far.isOpen_half.sdiff hK

theorem comp_cl (hK : IsClosed K) (p : Sph) : closure (connectedComponentIn (half \ K) p) ∩ half ⊆ connectedComponentIn (half \ K) p ∪ K := by
  rintro q ⟨h1, h2⟩
  by_cases hq : q ∈ K
  · exact .inr hq
  left
  have : LocallyConnectedSpace Sph := inferInstance
  have hqA : q ∈ half \ K := ⟨h2, hq⟩
  obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 h1 _ (halfK_open hK).connectedComponentIn (mem_connectedComponentIn hqA)
  rw [connectedComponentIn_eq hu', ← connectedComponentIn_eq hu]
  exact mem_connectedComponentIn hqA

/-- What lies before the middle line. -/
def Fr (G : Gate) : Set Sph := connectedComponentIn (half \ G '' arc 0) (G ⟨-1, 1/2⟩)

theorem arc_compact (x : ℝ) : IsCompact (arc x) := by
  have : arc x = {x} ×ℂ Icc (0 : ℝ) 1 := rfl
  rw [this]; exact isCompact_singleton.reProdIm isCompact_Icc

theorem arc_closed {x : ℝ} (hc : ContinuousOn G (arc x)) : IsClosed (G '' arc x) := ((arc_compact x).image_of_continuousOn hc).isClosed

theorem Lg.arcK (L : Lg G) {x : ℝ} (hx : |x| ≤ 4) : IsClosed (G '' arc x) := arc_closed (L.cont.mono (arc_long hx))

theorem Lg.zero_not (L : Lg G) : pt 0 ∉ G '' long := by
  rintro ⟨z, hz, e⟩
  by_cases h : z.im = 0 ∨ z.im = 1
  · obtain ⟨v, h0, e'⟩ := L.line z hz h
    rw [e', ← N14_1FinTrcLst.real_zero] at e
    exact h0 (N14_1FinTrcLst.real_inj e)
  · rw [not_or] at h
    have h1 := L.up z ⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm h.1), lt_of_le_of_ne hz.2.2 h.2⟩
    rw [e, ← N14_1FinTrcLst.real_zero] at h1
    exact real_not 0 h1

theorem Lg.pole_not (L : Lg G) : pole ∉ G '' long := by
  rintro ⟨z, hz, e⟩
  by_cases h : z.im = 0 ∨ z.im = 1
  · obtain ⟨v, -, e'⟩ := L.line z hz h
    rw [e'] at e
    exact N14_1FinTrcLst.real_pole v e
  · rw [not_or] at h
    have h1 := L.up z ⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm h.1), lt_of_le_of_ne hz.2.2 h.2⟩
    rw [e] at h1
    exact N14_1FinTrcFwd.pole_not h1

theorem Lg.half_im (L : Lg G) {z : ℂ} (hz : z ∈ long) (h : G z ∈ half) : z ∈ strip := by
  by_contra hn
  have hi : z.im = 0 ∨ z.im = 1 := by
    by_contra k
    rw [not_or] at k
    exact hn ⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm k.1), lt_of_le_of_ne hz.2.2 k.2⟩
  obtain ⟨v, -, e⟩ := L.line z hz hi
  rw [e] at h; exact real_not v h

theorem off_arc {A : Set ℂ} (inj : InjOn G A) {x : ℝ} (hx : arc x ⊆ A) {B : Set ℂ} (hB : B ⊆ A) (hn : ∀ z ∈ B, z.re ≠ x) (up : ∀ z ∈ B, G z ∈ half) :
    G '' B ⊆ half \ G '' arc x := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨up z hz, ?_⟩
  rintro ⟨w, hw, e⟩
  have := inj (hx hw) (hB hz) e
  exact hn z hz (this ▸ hw.1)

theorem lo_conn : IsPreconnected {z ∈ strip | z.re < 0} := by
  have e : {z ∈ strip | z.re < 0} = Ico (-4 : ℝ) 0 ×ℂ Ioo 0 1 := by
    ext z
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨(abs_le.1 h1).1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨abs_le.2 ⟨h1, by linarith⟩, h3⟩, h2⟩
  rw [e]
  exact (((convex_Ico _ _).linear_preimage Complex.reLm).inter ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected

theorem hi_conn : IsPreconnected {z ∈ strip | 0 < z.re} := by
  have e : {z ∈ strip | 0 < z.re} = Ioc (0 : ℝ) 4 ×ℂ Ioo 0 1 := by
    ext z
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, (abs_le.1 h1).2⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨abs_le.2 ⟨by linarith, h2⟩, h3⟩, h1⟩
  rw [e]
  exact (((convex_Ioc _ _).linear_preimage Complex.reLm).inter ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected

theorem four_zero : |(0 : ℝ)| ≤ 4 := by norm_num
theorem four_four : |(4 : ℝ)| ≤ 4 := by norm_num

theorem Lg.start (L : Lg G) : G ⟨-1, 1/2⟩ ∈ half \ G '' arc 0 :=
  off_arc L.inj (arc_long four_zero) (B := {z ∈ strip | z.re < 0}) (fun _ h => strip_sub h.1) (fun _ h => h.2.ne) (fun _ h => L.up _ h.1)
    ⟨_, ⟨front_pt, by norm_num⟩, rfl⟩

theorem Lg.lo (L : Lg G) {z : ℂ} (hz : z ∈ strip) (h : z.re < 0) : G z ∈ Fr G := by
  refine (lo_conn.image G (L.cont.mono fun _ h => strip_sub h.1)).subset_connectedComponentIn ⟨_, ⟨front_pt, by norm_num⟩, rfl⟩ ?_ ⟨z, ⟨hz, h⟩, rfl⟩
  exact off_arc L.inj (arc_long four_zero) (fun _ h => strip_sub h.1) (fun _ h => h.2.ne) fun _ h => L.up _ h.1

theorem Lg.hi (L : Lg G) {z : ℂ} (hz : z ∈ strip) (h : 0 < z.re) : G z ∉ Fr G := by
  intro k
  have h1 : G '' {z ∈ strip | 0 < z.re} ⊆ Fr G := by
    unfold Fr at k ⊢
    rw [connectedComponentIn_eq k]
    exact (hi_conn.image G (L.cont.mono fun _ h => strip_sub h.1)).subset_connectedComponentIn ⟨z, ⟨hz, h⟩, rfl⟩
      (off_arc L.inj (arc_long four_zero) (fun _ h => strip_sub h.1) (fun _ h => h.2.ne') fun _ h => L.up _ h.1)
  have m1 : (⟨-1, 1/2⟩ : ℂ) ∈ N11_4Tfr.Lo := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have m2 : (⟨1, 1/2⟩ : ℂ) ∈ N11_4Tfr.Hi := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  refine N11_4Tfr.cross_sep (L.cont.mono withRails_sub_long) (L.inj.mono withRails_sub_long) (fun z hz => L.up z ⟨hz.1.le, hz.2⟩) (fun z hz => ?_)
    (S := Fr G) isPreconnected_connectedComponentIn ?_ m1 m2 (mem_connectedComponentIn L.start) (h1 ⟨_, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, rfl⟩)
  · obtain ⟨v, -, e⟩ := L.line z (withRails_sub_long hz.1) (not_rect hz)
    exact ⟨v, e⟩
  · rw [← arc_zero]; exact connectedComponentIn_subset _ _

theorem Lg.arc_side (L : Lg G) {x a b : ℝ} (hx : |x| ≤ 4) (ha : G ⟨x, 0⟩ = realPt a) (hb : G ⟨x, 1⟩ = realPt b) (hF : far = false → 0 < a * b)
    (hT : far = true → a * b < 0) : ∃ ψ S h, Sd far (G '' arc x) (G ⟨x, 1/2⟩) ψ S h :=
  side_arc (L.cont.mono (arc_long hx)) (L.inj.mono (arc_long hx)) (fun _ ht => L.up _ ⟨hx, ht⟩) ha hb hF hT

theorem mid_arc (x : ℝ) : G ⟨x, 1/2⟩ ∈ G '' arc x := ⟨_, ⟨rfl, by norm_num⟩, rfl⟩

/-- **The rails lie on one side of `0` if and only if the gate does not hide `∞`.** -/
theorem Lg.far_sign (L : Lg G) {a b : ℝ} (a0 : a ≠ 0) (b0 : b ≠ 0) (ha : G ⟨0, 0⟩ = realPt a) (hb : G ⟨0, 1⟩ = realPt b)
    (hn : pt 0 ∈ closure (Fr G)) (hs : pole ∈ closure (Fr G) ↔ far = false) : (far = false → 0 < a * b) ∧ (far = true → a * b < 0) := by
  have z0 : pt 0 ∉ G '' arc 0 := fun h => L.zero_not (image_mono (arc_long four_zero) h)
  rcases lt_or_gt_of_ne (mul_ne_zero a0 b0) with k | k
  · obtain ⟨ψ, S, h, H⟩ := L.arc_side (far := true) four_zero ha hb (fun h => absurd h (by simp)) fun _ => k
    have e := H.front (mid_arc 0) (L.arcK four_zero) z0 L.start hn
    have h1 : pole ∉ closure (Fr G) := by
      unfold Fr
      rw [← e, closure_img H.cht]
      rintro ⟨p, hp, h2⟩
      rcases half_cases hp with h3 | rfl | ⟨x, rfl⟩
      · exact N14_1FinTrcFwd.pole_not (h2 ▸ H.cht.up h3)
      · rw [H.topT rfl] at h2
        exact L.pole_not ⟨_, ⟨by norm_num, by norm_num⟩, h2⟩
      · exact H.nop x h2
    refine ⟨fun h2 => absurd (hs.2 h2) h1, fun _ => k⟩
  · obtain ⟨ψ, S, h, H⟩ := L.arc_side (far := false) four_zero ha hb (fun _ => k) fun h => absurd h (by simp)
    have e := H.front (mid_arc 0) (L.arcK four_zero) z0 L.start hn
    have h1 : pole ∈ closure (Fr G) := by
      unfold Fr
      rw [← e, closure_img H.cht]
      exact ⟨pole, N4_5.pole_mem_closure_half, H.topF rfl⟩
    refine ⟨fun _ => k, fun h2 => ?_⟩
    rw [hs.1 h1] at h2; exact absurd h2 (by simp)

theorem open_rect (cont : ContinuousOn G rect) (inj : InjOn G rect) (up : MapsTo G rect half) : IsOpen (G '' rect) := by
  have hf : ∀ z ∈ rect, G z ≠ pole := fun z hz e => N14_1FinTrcFwd.pole_not (e ▸ up hz)
  have h1 : IsOpen ((value ∘ G) '' rect) := by
    refine N14_1FinTrcInn.open_image isOpen_rect ?_ ?_
    · exact (N10_8Fin.Wc.value_cont (K := {p | p ≠ pole}) (fun h => h rfl)).comp cont hf
    · intro u hu v hv e
      refine inj hu hv ?_
      rw [← N17_2Chart.pt_value (hf u hu), ← N17_2Chart.pt_value (hf v hv)]
      exact congrArg pt e
  have h2 : G '' rect = pt '' ((value ∘ G) '' rect) := by
    rw [image_image]
    exact image_congr fun z hz => (N17_2Chart.pt_value (hf z hz)).symm
  rw [h2]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ h1

theorem rect_strip : rect ⊆ strip := fun _ h => ⟨h.1.le, h.2⟩

theorem Lg.front_off (L : Lg G) : Fr G ⊆ half \ G '' arc 4 := fun q hq => by
  have h1 := connectedComponentIn_subset _ _ hq
  refine ⟨h1.1, ?_⟩
  rintro ⟨z, hz, rfl⟩
  exact L.hi (L.half_im (arc_long four_four hz) h1.1) (by rw [hz.1]; norm_num) hq

theorem Lg.front_cl (L : Lg G) : closure (Fr G) ∩ half ⊆ Fr G ∪ G '' arc 0 := comp_cl (L.arcK four_zero) _

/-- **The domain with the gate shut.** -/
theorem Lg.wide (L : Lg G) (hn : pt 0 ∈ closure (Fr G)) (H : Sd far (G '' arc 4) (G ⟨4, 1/2⟩) ψ S h) : ψ '' half = Fr G ∪ G '' rect := by
  have : LocallyConnectedSpace Sph := inferInstance
  have hK := L.arcK four_four
  have z0 : pt 0 ∉ G '' arc 4 := fun h => L.zero_not (image_mono (arc_long four_four) h)
  have h1 : Fr G ⊆ ψ '' half := H.touch (mid_arc 4) hK z0 isPreconnected_connectedComponentIn L.front_off hn
  have h2 : G '' rect ⊆ ψ '' half := by
    refine stay_in H.cht (H.bdry (mid_arc 4)) (N11_4Tfr.rect_conv.isPreconnected.image G (L.cont.mono rect_sub_long)) ?_ ?_
    · exact off_arc L.inj (arc_long four_four) rect_sub_long (fun z hz e => by have := hz.1; rw [e] at this; norm_num at this) fun z hz => L.up z (rect_strip hz)
    · have m : (⟨-1, 1/2⟩ : ℂ) ∈ rect := ⟨by norm_num, by norm_num⟩
      exact ⟨_, ⟨_, m, rfl⟩, h1 (mem_connectedComponentIn L.start)⟩
  refine Subset.antisymm ?_ (union_subset h1 h2)
  have oU : IsOpen (Fr G ∪ G '' rect) := (halfK_open (L.arcK four_zero)).connectedComponentIn.union
    (open_rect (L.cont.mono rect_sub_long) (L.inj.mono rect_sub_long) fun z hz => L.up z (rect_strip hz))
  refine (img_conn H.cht).subset_of_closure_inter_subset oU ⟨_, h1 (mem_connectedComponentIn L.start), .inl (mem_connectedComponentIn L.start)⟩ ?_
  rintro q ⟨hq, hqV⟩
  have qh : q ∈ half := by obtain ⟨p, hp, rfl⟩ := hqV; exact H.cht.up hp
  have qK : q ∉ G '' arc 4 := disjoint_left.1 H.off hqV
  rw [closure_union] at hq
  have inn : ∀ z ∈ long, G z = q → q ∈ Fr G ∪ G '' rect := fun z hz e => by
    have hs := L.half_im hz (by rw [e]; exact qh)
    rcases hs.1.lt_or_eq with k | k
    · exact .inr ⟨z, ⟨k, hs.2⟩, e⟩
    · rcases eq_or_eq_neg_of_abs_eq k with k | k
      · exact absurd ⟨z, ⟨k, hz.2⟩, e⟩ qK
      · left; rw [← e]; exact L.lo hs (by rw [k]; norm_num)
  rcases hq with hq | hq
  · rcases L.front_cl ⟨hq, qh⟩ with k | ⟨z, hz, e⟩
    · exact .inl k
    · exact inn z (arc_long four_zero hz) e
  · have h3 : closure (G '' rect) ⊆ G '' long :=
      closure_minimal (image_mono rect_sub_long) (long_compact.image_of_continuousOn L.cont).isClosed
    obtain ⟨z, hz, e⟩ := h3 hq
    exact inn z hz e

end IGBlueprint.Lib.N11_4Sqa
