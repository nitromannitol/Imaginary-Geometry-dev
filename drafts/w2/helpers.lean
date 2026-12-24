section Helpers

open Metric Function
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Piece.N77_4 (Cross extPath extPath_mid uc)
open IGBlueprint.Piece.N78_LastChamber

variable {m h0 h1 F : ℝ} {β γ b c : ℝ → ℂ} {U : Set Sph} {f : SphereMap} {e l : Sph}

/-! ### The pocket between the two pieces -/

theorem sub_down (P : N78_LastChamber.Pocket m h0 h1 β γ U) (hm : 0 < m) (h01 : h0 < h1) (B : Bank m h0 β)
    (C : Bank m h1 γ) {z : ℂ} (hz : pt z ∈ U) : z ∈ downSet γ := by
  obtain ⟨hU, hD, hdis, hcov, -⟩ := C.line.sides
  have mid : (h0 + h1) / 2 ∈ Ioo h0 h1 := ⟨by linarith, by linarith⟩
  set w : ℂ := (m : ℂ) + ((h0 + h1) / 2 : ℝ) * Complex.I with hw
  have wm : w.re = m := by simp [hw]
  have wi : w.im ∈ Ioo h0 h1 := by simpa [hw] using mid
  obtain ⟨r, hr, hh⟩ := half_disk P hm B C wm wi (all_heights P hm h01 B C _ mid)
  have wD : w ∈ downSet γ := by
    refine C.line.mem_downSet_of_ray fun t ht rg => ?_
    have re : (w - (t : ℂ) * Complex.I).re = m := by simp [wm]
    have := (C.far _ re.ge).1 rg
    simp [hw] at this
    linarith [mid.2]
  obtain ⟨r', hr', hu⟩ := Metric.isOpen_iff.1 hD w wD
  set t := min r r' / 2 with ht
  have t0 : 0 < t := half_pos (lt_min hr hr')
  have tr : t < r := (half_lt_self (lt_min hr hr')).trans_le (min_le_left _ _)
  have tr' : t < r' := (half_lt_self (lt_min hr hr')).trans_le (min_le_right _ _)
  set v : ℂ := w - t with hv
  have d : dist v w = t := by
    rw [dist_eq_norm, hv]
    simp [abs_of_pos t0]
  have vU : pt v ∈ U := hh v (by rw [Metric.mem_ball, d]; exact tr) (by simp [hv, wm, t0])
  have vd : v ∈ downSet γ := hu (by rw [Metric.mem_ball, d]; exact tr')
  have e : pt '' (pt ⁻¹' U) = U := image_preimage_eq_of_subset (P.strip.trans (image_subset_range _ _))
  have pc : IsPreconnected (pt ⁻¹' U) := by
    have i : IsInducing pt := OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing
    rw [← i.isPreconnected_image, e]
    exact preconnected_model P
  have sub : pt ⁻¹' U ⊆ downSet γ ∪ upSet γ := by
    intro ζ hζ
    rw [union_comm, hcov]; exact (P.free ζ hζ).2
  exact pc.subset_left_of_subset_union hD hU hdis.symm sub ⟨v, vU, vd⟩ hz

/-- The far segment of the pocket. -/
def seg (m h0 h1 : ℝ) : Set ℂ := (fun y : ℝ => (m : ℂ) + (y : ℂ) * Complex.I) '' Icc h0 h1

theorem far_mem_closure (P : N78_LastChamber.Pocket m h0 h1 β γ U) (hm : 0 < m) (h01 : h0 < h1) (B : Bank m h0 β)
    (C : Bank m h1 γ) : pt '' seg m h0 h1 ⊆ closure U := by
  have cont : Continuous fun y : ℝ => pt ((m : ℂ) + (y : ℂ) * Complex.I) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have : Icc h0 h1 ⊆ (fun y : ℝ => pt ((m : ℂ) + (y : ℂ) * Complex.I)) ⁻¹' closure U := by
    rw [← closure_Ioo h01.ne]
    exact closure_minimal (fun y hy => all_heights P hm h01 B C y hy) (isClosed_closure.preimage cont)
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact this hy

theorem closure_far (P : N78_LastChamber.Pocket m h0 h1 β γ U) {v : Sph} (hv : v ∈ closure U)
    (far : v ∈ pt '' {z : ℂ | z.re = m}) : v ∈ pt '' seg m h0 h1 := by
  obtain ⟨z, hz, rfl⟩ := far
  have im := P.heights z hz hv
  refine ⟨z, ⟨z.im, im, ?_⟩, rfl⟩
  apply Complex.ext <;> simp [show z.re = m from hz]

theorem pole_not_closure (P : N78_LastChamber.Pocket m h0 h1 β γ U) (hm : 0 < m) (h01 : h0 < h1) (B : Bank m h0 β)
    (C : Bank m h1 γ) : pole ∉ closure U := by
  obtain ⟨M, hM⟩ := B.bdd
  obtain ⟨M', hM'⟩ := C.bdd
  set N := max M M' with hN
  set K : Set ℂ := Icc 0 m ×ℂ Icc (-N) N with hK
  have Kc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have sub : U ⊆ pt '' K := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := P.strip hv
    have up := sub_up P hm h01 B C hv
    have dn := sub_down P hm h01 B C hv
    refine ⟨z, ⟨⟨hz.1.le, hz.2.le⟩, ?_, ?_⟩, rfl⟩
    · by_contra lo
      have : z ∈ downSet β := by
        refine B.line.mem_downSet_of_ray fun t ht rg => ?_
        obtain ⟨s, hs⟩ := rg
        have h1' := (hM s).2
        rw [hs] at h1'
        simp at h1'
        have := le_max_left M M'
        linarith [not_le.1 lo]
      obtain ⟨-, -, dis, -⟩ := B.line.sides
      exact dis.le_bot ⟨up, this⟩
    · by_contra hi
      have : z ∈ upSet γ := by
        refine C.line.mem_upSet_of_ray fun t ht rg => ?_
        obtain ⟨s, hs⟩ := rg
        have h1' := (hM' s).1
        rw [hs] at h1'
        simp at h1'
        have := le_max_right M M'
        linarith [not_le.1 hi]
      obtain ⟨-, -, dis, -⟩ := C.line.sides
      exact dis.le_bot ⟨this, dn⟩
  intro hp
  have cl : IsClosed (pt '' K) := (Kc.image OnePoint.continuous_coe).isClosed
  obtain ⟨z, -, hz⟩ := closure_minimal sub cl hp
  exact OnePoint.coe_ne_infty z hz

/-- The boundary of the pocket lies on the two pieces and the far segment. -/
theorem boundary (P : N78_LastChamber.Pocket m h0 h1 (extPath b) (extPath c) U) (hm : 0 < m) (h01 : h0 < h1)
    (hb : Path m F h0 b) (hc : Path m F h1 c) {v : Sph} (hv : v ∈ closure U) (nv : v ∉ U) :
    v ∈ pt '' (b '' Icc 0 1 ∪ c '' Icc 0 1 ∪ seg m h0 h1) := by
  have B := hb.bank hm
  have C := hc.bank hm
  have np : v ≠ pole := fun h => pole_not_closure P hm h01 B C (h ▸ hv)
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 np
  refine ⟨z, ?_, rfl⟩
  have emb : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  have zc : z ∈ closure (pt ⁻¹' U) := by
    have : pt '' (pt ⁻¹' U) = U :=
      image_preimage_eq_of_subset (P.strip.trans (image_subset_range _ _))
    rw [emb.isEmbedding.closure_eq_preimage_closure_image, this]
    exact hv
  have re : z.re ∈ Icc 0 m := by
    have : closure (pt ⁻¹' U) ⊆ {w : ℂ | w.re ∈ Icc 0 m} := by
      refine closure_minimal (fun w hw => ?_) (isClosed_Icc.preimage Complex.continuous_re)
      obtain ⟨u, hu, eu⟩ := P.strip hw
      have : u = w := OnePoint.coe_injective eu
      exact Ioo_subset_Icc_self (this ▸ hu)
    exact this zc
  by_cases zb : z ∈ b '' Icc 0 1
  · exact Or.inl (Or.inl zb)
  by_cases zc' : z ∈ c '' Icc 0 1
  · exact Or.inl (Or.inr zc')
  refine Or.inr ?_
  rcases eq_or_lt_of_le re.2 with r1 | r1
  · have far : pt z ∈ pt '' {w : ℂ | w.re = m} := ⟨z, r1, rfl⟩
    obtain ⟨w, hw, ew⟩ := closure_far P hv far
    exact (OnePoint.coe_injective ew) ▸ hw
  exfalso
  rcases eq_or_lt_of_le re.1 with r0 | r0
  swap
  · have zs : z.re ∈ Ioo 0 m := ⟨r0, r1⟩
    have nb : z ∉ range (extPath b) := fun h => zb ((range_strip hb zs).1 h)
    have nc : z ∉ range (extPath c) := fun h => zc' ((range_strip hc zs).1 h)
    have op : IsOpen ({w : ℂ | w.re ∈ Ioo 0 m} ∩ ((range (extPath b))ᶜ ∩ (range (extPath c))ᶜ)) :=
      (isOpen_Ioo.preimage Complex.continuous_re).inter
        ((closed_range B.line).isOpen_compl.inter (closed_range C.line).isOpen_compl)
    obtain ⟨r, hr, hb'⟩ := Metric.isOpen_iff.1 op z ⟨zs, nb, nc⟩
    obtain ⟨w, wb, wU⟩ := mem_closure_iff_nhds.1 zc _ (ball_mem_nhds z hr)
    have : pt '' ball z r ⊆ U := by
      refine P.comp (ball z r) (convex_ball z r).isPreconnected (fun u hu => ?_) ⟨pt w, ⟨w, wb, rfl⟩, wU⟩
      obtain ⟨a, b', c'⟩ := hb' hu
      exact ⟨a, not_or.2 ⟨b', c'⟩⟩
    exact nv (this ⟨z, mem_ball_self hr, rfl⟩)
  -- the left edge, away from the two pieces
  have z0 : z.re = 0 := r0.symm
  have zeq : z = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [z0]
  have zF : z.im ≠ F := fun h => zb ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hb.zero]; apply Complex.ext <;> simp [z0, h]⟩
  have side : ∀ (u : ℝ → ℂ) (h : ℝ), Path m F h u → z ∉ u '' Icc 0 1 →
      segment ℝ (z - 1) z ⊆ (range (extPath u))ᶜ := by
    rintro u h hu zu w hw ⟨s, hs⟩
    rw [segment_eq_image'] at hw
    obtain ⟨θ, hθ, rfl⟩ := hw
    have wre : (z - 1 + θ • (z - (z - 1))).re = θ - 1 := by simp [z0]; ring
    have wim : (z - 1 + θ • (z - (z - 1))).im = z.im := by simp
    rcases lt_or_ge s 0 with s0 | s0
    · rw [IGBlueprint.Piece.N77_4.extPath_left _ s0.le] at hs
      have := congrArg Complex.im hs
      rw [wim, hu.zero] at this
      simp at this
      exact zF this.symm
    rcases lt_or_ge 1 s with s1 | s1
    · rw [IGBlueprint.Piece.N77_4.extPath_right _ s1.le] at hs
      have := congrArg Complex.re hs
      rw [wre] at this
      simp [hu.one] at this
      linarith [hθ.2]
    rw [extPath_mid u ⟨s0, s1⟩] at hs
    have r := (hu.re s ⟨s0, s1⟩).1
    rw [hs, wre] at r
    have θ1 : θ = 1 := le_antisymm hθ.2 (by linarith)
    refine zu ⟨s, ⟨s0, s1⟩, ?_⟩
    rw [hs, θ1]
    simp
  have m1 : (z - 1).re = -1 := by simp [z0]
  rcases lt_or_gt_of_ne zF with lt | gt
  · have low : z - 1 ∈ downSet (extPath b) := by
      refine B.line.mem_downSet_of_ray fun t ht rg => ?_
      obtain ⟨s, hs⟩ := rg
      have re' : (z - 1 - (t : ℂ) * Complex.I).re = -1 := by simp [m1]
      rcases lt_or_ge s 0 with s0 | s0
      · rw [IGBlueprint.Piece.N77_4.extPath_left _ s0.le] at hs
        have := congrArg Complex.im hs
        rw [hb.zero] at this
        simp at this
        linarith
      rcases lt_or_ge 1 s with s1 | s1
      · rw [IGBlueprint.Piece.N77_4.extPath_right _ s1.le] at hs
        have := congrArg Complex.re hs
        rw [re'] at this
        simp [hb.one] at this
        linarith
      rw [extPath_mid b ⟨s0, s1⟩] at hs
      have r := (hb.re s ⟨s0, s1⟩).1
      rw [hs, re'] at r
      linarith
    obtain ⟨oU, oD, dis, cov, -⟩ := B.line.sides
    have zD : z ∈ downSet (extPath b) := by
      refine (convex_segment (z - 1) z).isPreconnected.subset_left_of_subset_union oD oU dis.symm
        ?_ ⟨z - 1, left_mem_segment _ _ _, low⟩ (right_mem_segment _ _ _)
      rw [union_comm, cov]
      exact side b h0 hb zb
    have : pt '' downSet (extPath b) ∈ 𝓝 (pt z) :=
      (emb.isOpenMap _ oD).mem_nhds ⟨z, zD, rfl⟩
    obtain ⟨w, ⟨u, uD, rfl⟩, wU⟩ := mem_closure_iff_nhds.1 hv _ this
    exact dis.le_bot ⟨sub_up P hm h01 B C wU, uD⟩
  · have high : z - 1 ∈ upSet (extPath c) := by
      refine C.line.mem_upSet_of_ray fun t ht rg => ?_
      obtain ⟨s, hs⟩ := rg
      have re' : (z - 1 + (t : ℂ) * Complex.I).re = -1 := by simp [m1]
      rcases lt_or_ge s 0 with s0 | s0
      · rw [IGBlueprint.Piece.N77_4.extPath_left _ s0.le] at hs
        have := congrArg Complex.im hs
        rw [hc.zero] at this
        simp at this
        linarith
      rcases lt_or_ge 1 s with s1 | s1
      · rw [IGBlueprint.Piece.N77_4.extPath_right _ s1.le] at hs
        have := congrArg Complex.re hs
        rw [re'] at this
        simp [hc.one] at this
        linarith
      rw [extPath_mid c ⟨s0, s1⟩] at hs
      have r := (hc.re s ⟨s0, s1⟩).1
      rw [hs, re'] at r
      linarith
    obtain ⟨oU, oD, dis, cov, -⟩ := C.line.sides
    have zU : z ∈ upSet (extPath c) := by
      refine (convex_segment (z - 1) z).isPreconnected.subset_left_of_subset_union oU oD dis
        ?_ ⟨z - 1, left_mem_segment _ _ _, high⟩ (right_mem_segment _ _ _)
      rw [cov]
      exact side c h1 hc zc'
    have : pt '' upSet (extPath c) ∈ 𝓝 (pt z) :=
      (emb.isOpenMap _ oU).mem_nhds ⟨z, zU, rfl⟩
    obtain ⟨w, ⟨u, uU, rfl⟩, wU⟩ := mem_closure_iff_nhds.1 hv _ this
    exact dis.le_bot ⟨uU, sub_down P hm h01 B C wU⟩

/-- The pocket of a chamber which reaches the far edge. -/
theorem pocket_of {H0 H1 : ℝ} (hm : 0 < m) {a0 a1 : ℝ → ℂ} (hb : Path m F h0 b) (hc : Path m F h1 c)
    (ha0 : Path m H0 h0 a0) (ha1 : Path m H1 h1 a1) (S : Set Sph)
    (hS : S = pt '' {z : ℂ | z.re ∈ Ioo 0 m} \ (pt '' (b '' Icc 0 1) ∪ pt '' (c '' Icc 0 1)))
    (comp : ∃ z ∈ S, U = connectedComponentIn S z)
    (gap : U ⊆ pt '' (upSet (extPath a0) ∩ downSet (extPath a1))) (ch : StripChart f U e l)
    (meets : (closure U ∩ pt '' {z : ℂ | z.re = m}).Nonempty) :
    N78_LastChamber.Pocket m h0 h1 (extPath b) (extPath c) U ∧ e ∈ closure U := by
  have L0 := ha0.bank hm
  have L1 := ha1.bank hm
  obtain ⟨p, -, hD⟩ := comp
  have sub : U ⊆ S := hD ▸ connectedComponentIn_subset _ _
  obtain ⟨model, hent⟩ := disk_model ch
  refine ⟨⟨?_, ?_, ?_, model, ?_, ?_⟩, hent⟩
  · intro v hv
    exact (hS ▸ sub hv : v ∈ pt '' {z : ℂ | z.re ∈ Ioo 0 m} \ _).1
  · intro W hW hsub ⟨v, ⟨w, hw, ew⟩, hv⟩
    have i : IsPreconnected (pt '' W) := hW.image _ OnePoint.continuous_coe.continuousOn
    have s : pt '' W ⊆ S := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨zs, zn⟩ := hsub hz
      rw [hS]
      refine ⟨⟨z, zs, rfl⟩, ?_⟩
      rintro (⟨y, hy, ey⟩ | ⟨y, hy, ey⟩)
      · exact zn (Or.inl ((range_strip hb zs).2 (OnePoint.coe_injective ey ▸ hy)))
      · exact zn (Or.inr ((range_strip hc zs).2 (OnePoint.coe_injective ey ▸ hy)))
    have : pt '' W ⊆ connectedComponentIn S v := i.subset_connectedComponentIn ⟨w, hw, ew⟩ s
    rw [hD] at hv ⊢
    rwa [← connectedComponentIn_eq hv] at this
  · intro z hz
    have h := sub hz
    rw [hS] at h
    obtain ⟨⟨w, hw, ew⟩, hn⟩ := h
    have zs : z.re ∈ Ioo 0 m := OnePoint.coe_injective ew ▸ hw
    exact ⟨fun r => hn (Or.inl (mem_image_of_mem _ ((range_strip hb zs).1 r))),
      fun r => hn (Or.inr (mem_image_of_mem _ ((range_strip hc zs).1 r)))⟩
  · intro z zm hz
    have emb : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
    have zc : z ∈ closure (upSet (extPath a0) ∩ downSet (extPath a1)) := by
      rw [emb.isEmbedding.closure_eq_preimage_closure_image]
      exact closure_mono gap hz
    obtain ⟨-, hD0, dis0, -⟩ := L0.line.sides
    obtain ⟨hU1, -, dis1, -⟩ := L1.line.sides
    constructor
    · by_contra hn
      have lo : z ∈ downSet (extPath a0) := by
        refine L0.line.mem_downSet_of_ray fun t ht r => ?_
        have re : (z - (t : ℂ) * Complex.I).re = m := by simp [zm]
        have := (L0.far _ re.ge).1 r
        simp at this
        exact hn (by linarith)
      have : Disjoint (downSet (extPath a0)) (closure (upSet (extPath a0))) :=
        (dis0.symm).closure_right hD0
      exact this.le_bot ⟨lo, closure_mono inter_subset_left zc⟩
    · by_contra hn
      have hi : z ∈ upSet (extPath a1) := by
        refine L1.line.mem_upSet_of_ray fun t ht r => ?_
        have re : (z + (t : ℂ) * Complex.I).re = m := by simp [zm]
        have := (L1.far _ re.ge).1 r
        simp at this
        exact hn (by linarith)
      have : Disjoint (upSet (extPath a1)) (closure (downSet (extPath a1))) :=
        dis1.closure_right hU1
      exact this.le_bot ⟨hi, closure_mono inter_subset_right zc⟩
  · obtain ⟨v, hv, z, hz, rfl⟩ := meets
    exact ⟨z, hz, hv⟩

/-! ### Arcs and the order along a piece -/

theorem pre_preconnected {g : ℝ → Sph} {L : ℝ} (gc : ContinuousOn g (Icc 0 L))
    (gi : InjOn g (Icc 0 L)) {Q : Set Sph} (hQ : IsPreconnected Q) (sub : Q ⊆ g '' Icc 0 L) :
    IsPreconnected (Icc 0 L ∩ g ⁻¹' Q) ∧
      ∀ t ∈ Icc 0 L, g t ∈ closure Q → t ∈ closure (Icc 0 L ∩ g ⁻¹' Q) := by
  set k : Icc (0 : ℝ) L → Sph := (Icc 0 L).restrict g with hk
  have ce : IsClosedEmbedding k := gc.restrict.isClosedEmbedding gi.injective
  have img : k '' (k ⁻¹' Q) = Q := by
    refine image_preimage_eq_of_subset fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := sub hq
    exact ⟨⟨t, ht⟩, rfl⟩
  have val : ((↑) : Icc (0 : ℝ) L → ℝ) '' (k ⁻¹' Q) = Icc 0 L ∩ g ⁻¹' Q := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.2, hu⟩
    · rintro ⟨ht, hq⟩
      exact ⟨⟨t, ht⟩, hq, rfl⟩
  constructor
  · rw [← val]
    refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
    rw [← ce.isEmbedding.isInducing.isPreconnected_image, img]
    exact hQ
  · intro t ht h
    have : (⟨t, ht⟩ : Icc (0 : ℝ) L) ∈ closure (k ⁻¹' Q) := by
      rw [ce.isEmbedding.closure_eq_preimage_closure_image, img]
      exact h
    rw [← val]
    exact image_closure_subset_closure_image continuous_subtype_val ⟨_, this, rfl⟩

/-- A connected part of an arc which gets close to both ends is the whole open arc. -/
theorem arc_fill {g : ℝ → Sph} {L : ℝ} (L0 : 0 ≤ L) (gc : ContinuousOn g (Icc 0 L))
    (gi : InjOn g (Icc 0 L)) {Q : Set Sph} (hQ : IsPreconnected Q) (sub : Q ⊆ g '' Icc 0 L)
    (a0 : g 0 ∈ closure Q) (a1 : g L ∈ closure Q) : g '' Ioo 0 L ⊆ Q := by
  obtain ⟨pc, cl⟩ := pre_preconnected gc gi hQ sub
  have c0 := cl 0 ⟨le_rfl, L0⟩ a0
  have c1 := cl L ⟨L0, le_rfl⟩ a1
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨u, hu, uT⟩ := mem_closure_iff.1 c0 (Iio t) isOpen_Iio ht.1
  obtain ⟨v, hv, vT⟩ := mem_closure_iff.1 c1 (Ioi t) isOpen_Ioi ht.2
  exact (pc.ordConnected.out uT vT ⟨le_of_lt hu, le_of_lt hv⟩).2

theorem order_of_times {B : Curve} {g : ℝ → Sph} (gc : ContinuousOn g (Icc 0 1))
    (gi : InjOn g (Icc 0 1)) (tr : B.trace = g '' Icc 0 1) (st : B.start = g 0) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : B.firstTime {g s} < B.firstTime {g t}) : s < t := by
  by_contra hn
  have mem : g s ∈ B.trace := tr ▸ mem_image_of_mem _ hs
  obtain ⟨τI, eτ⟩ := IGBlueprint.Lib.N17_2Step.firstTime_spec mem
  set τ := B.firstTime {g s} with hτ
  set Q := B.run '' Icc 0 τ with hQ
  have pc : IsPreconnected Q :=
    isPreconnected_Icc.image _ (IGBlueprint.Lib.N17_2Window.continuous_run B).continuousOn
  have sub : Q ⊆ g '' Icc 0 1 := by
    rintro _ ⟨u, hu, rfl⟩
    rw [← tr]
    exact ⟨u, ⟨hu.1, hu.2.trans τI.2⟩, rfl⟩
  have T := (pre_preconnected gc gi pc sub).1
  have z : (0 : ℝ) ∈ Icc 0 1 ∩ g ⁻¹' Q :=
    ⟨⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, τI.1⟩, st⟩
  have sT : s ∈ Icc 0 1 ∩ g ⁻¹' Q := ⟨hs, τ, ⟨τI.1, le_rfl⟩, eτ⟩
  obtain ⟨-, u, hu, eu⟩ := T.ordConnected.out z sT ⟨ht.1, not_lt.1 hn⟩
  have le : B.firstTime {g t} ≤ u := by
    refine csInf_le ⟨0, ?_⟩ (Or.inr ⟨⟨hu.1, hu.2.trans τI.2⟩, eu⟩)
    rintro x (rfl | ⟨hx, -⟩)
    · exact zero_le_one
    · exact hx.1
  exact absurd h (not_lt.2 (le.trans hu.2))

/-- A piece followed by the far segment, up or down. -/
noncomputable def arcP (p : ℝ → ℂ) (σ t : ℝ) : ℂ :=
  if t ≤ 1 then p t else p 1 + ((σ * (t - 1) : ℝ) : ℂ) * Complex.I

theorem arc_spec {p : ℝ → ℂ} {h σ ℓ : ℝ} (hp : Path m F h p) (hσ : σ = 1 ∨ σ = -1) (hℓ : 0 ≤ ℓ) :
    ContinuousOn (arcP p σ) (Icc 0 (1 + ℓ)) ∧ InjOn (arcP p σ) (Icc 0 (1 + ℓ)) ∧
      arcP p σ 0 = (F : ℂ) * Complex.I ∧
      arcP p σ (1 + ℓ) = (m : ℂ) + ((h + σ * ℓ : ℝ) : ℂ) * Complex.I ∧
      (∀ r ∈ Icc (0 : ℝ) ℓ, arcP p σ (1 + r) = (m : ℂ) + ((h + σ * r : ℝ) : ℂ) * Complex.I) := by
  have p1 : p 1 = (m : ℂ) + (h : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hp.one, hp.top]
  have lo : ∀ t : ℝ, t ≤ 1 → arcP p σ t = p t := fun t ht => if_pos ht
  have up : ∀ r : ℝ, 0 ≤ r → arcP p σ (1 + r) = (m : ℂ) + ((h + σ * r : ℝ) : ℂ) * Complex.I := by
    intro r hr
    rcases eq_or_lt_of_le hr with a | a
    · rw [← a, lo _ (by simp), mul_zero, add_zero, add_zero, p1]
    · unfold arcP
      rw [if_neg (by linarith), p1, show (1 + r - 1 : ℝ) = r by ring]
      push_cast
      ring
  have hi : ∀ t : ℝ, 1 ≤ t → arcP p σ t = (m : ℂ) + ((h + σ * (t - 1) : ℝ) : ℂ) * Complex.I := by
    intro t ht
    have := up (t - 1) (by linarith)
    rwa [show (1 + (t - 1) : ℝ) = t by ring] at this
  have σ0 : σ ≠ 0 := by rcases hσ with a | a <;> rw [a] <;> norm_num
  refine ⟨?_, ?_, ?_, up ℓ hℓ, fun r hr => up r hr.1⟩
  · have c1 : ContinuousOn (arcP p σ) (Icc 0 1) := hp.cont.congr fun t ht => lo t ht.2
    have c2 : ContinuousOn (arcP p σ) (Icc 1 (1 + ℓ)) := by
      have : Continuous fun t : ℝ => (m : ℂ) + ((h + σ * (t - 1) : ℝ) : ℂ) * Complex.I := by fun_prop
      exact this.continuousOn.congr fun t ht => hi t ht.1
    rw [← Icc_union_Icc_eq_Icc (a := (0 : ℝ)) (b := 1) (c := 1 + ℓ) zero_le_one (by linarith)]
    exact c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc
  · have mix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 1 < t → arcP p σ s ≠ arcP p σ t := by
      intro s hs t ht e
      rw [lo s hs.2, hi t ht.le] at e
      have re := congrArg Complex.re e
      simp at re
      have s1 := hp.far s hs re
      rw [s1, p1] at e
      have := congrArg Complex.im e
      simp at this
      rcases this with a | a
      · exact σ0 a
      · linarith
    intro s hs t ht e
    rcases le_or_gt s 1 with a | a <;> rcases le_or_gt t 1 with a' | a'
    · rw [lo s a, lo t a'] at e
      exact hp.inj ⟨hs.1, a⟩ ⟨ht.1, a'⟩ e
    · exact absurd e (mix s ⟨hs.1, a⟩ t a')
    · exact absurd e.symm (mix t ⟨ht.1, a'⟩ s a)
    · rw [hi s a.le, hi t a'.le] at e
      have := congrArg Complex.im e
      simp at this
      rcases this with b' | b'
      · linarith
      · exact absurd b' σ0
  · rw [lo 0 zero_le_one, hp.zero]

/-! ### The chart of a chamber -/

theorem real_mem_cl (x : ℝ) : pt (x : ℂ) ∈ closure half := by
  have : (x : ℂ) ∈ closure QuantumZipper.H := by
    have t : Tendsto (fun n : ℕ => (x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop
        (𝓝 ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
      tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto _ |>.comp
        tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at t
    refine mem_closure_of_tendsto t (Eventually.of_forall fun n => ?_)
    show 0 < ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    positivity
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, this, rfl⟩

theorem real_not_half (x : ℝ) : pt (x : ℂ) ∉ half := by
  rintro ⟨z, hz, e⟩
  have : z = (x : ℂ) := OnePoint.coe_injective e
  have hz' : 0 < z.im := hz
  rw [this] at hz'
  simp at hz'

theorem pole_mem_of_reals (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (Q : Set ℝ) (hQ : ∀ n : ℕ, σ * (n + 1) ∈ Q) :
    pole ∈ closure ((fun x : ℝ => pt (x : ℂ)) '' Q) := by
  have t : Tendsto (fun n : ℕ => ((σ * ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    have : (fun n : ℕ => ‖((σ * ((n : ℝ) + 1) : ℝ) : ℂ)‖) = fun n : ℕ => (n : ℝ) + 1 := by
      funext n
      have : |σ| = 1 := by rcases hσ with a | a <;> simp [a]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, this, one_mul, abs_of_nonneg (by positivity)]
    rw [this]
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine mem_closure_of_tendsto (OnePoint.tendsto_coe_infty.comp t) (Eventually.of_forall fun n => ?_)
  exact ⟨_, hQ n, rfl⟩

theorem real_mem_pole : pole ∈ closure half := by
  have := pole_mem_of_reals 1 (Or.inl rfl) univ (fun _ => trivial)
  refine closure_minimal ?_ isClosed_closure this
  rintro _ ⟨x, -, rfl⟩
  exact real_mem_cl x

/-- A point of the closed half plane outside the half plane is real or the pole. -/
theorem off_half {q : Sph} (hq : q ∈ closure half) (nq : q ∉ half) :
    q = pole ∨ ∃ x : ℝ, q = pt (x : ℂ) := by
  by_cases h : q = pole
  · exact Or.inl h
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  refine Or.inr ⟨z.re, ?_⟩
  have zc : z ∈ closure QuantumZipper.H := by
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
    exact hq
  have ge : 0 ≤ z.im := by
    have : closure QuantumZipper.H ⊆ {w : ℂ | 0 ≤ w.im} :=
      closure_minimal (fun w (hw : 0 < w.im) => hw.le) (isClosed_le continuous_const Complex.continuous_im)
    exact this zc
  have : z.im = 0 := le_antisymm (not_lt.1 fun p => nq ⟨z, p, rfl⟩) ge
  congr 1
  apply Complex.ext <;> simp [this]

structure Chart (f : SphereMap) (U : Set Sph) (e l : Sph) : Prop where
  cont : ContinuousOn f (closure half)
  inj : InjOn f (closure half)
  bij : BijOn f half U
  diff : ∀ z, pt z ∈ half → f (pt z) ≠ pole → DifferentiableAt ℂ (localCoord f) z
  zero : f (pt 0) = e
  top : f pole = l

theorem chart_of (ch : StripChart f U e l) : Chart f U e l :=
  ⟨ch.1.1.2, ch.2, ch.1.1.1.2.2.1, ch.1.1.1.2.2.2.2, ch.1.2.1, ch.1.2.2⟩

theorem Chart.image (k : Chart f U e l) : f '' closure half = closure U := by
  refine subset_antisymm ?_ ?_
  · rw [← k.bij.image_eq]
    exact k.cont.image_closure
  · refine closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn k.cont).isClosed
    rw [← k.bij.image_eq]
    exact image_mono subset_closure

theorem Chart.inv_cont (k : Chart f U e l) : ContinuousOn (invFunOn f (closure half)) (closure U) := by
  rw [← k.image, continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (closure half ∩ t), ((isClosed_closure.isCompact.inter_right ht).image_of_continuousOn
    (k.cont.mono inter_subset_left)).isClosed, ?_⟩
  ext v
  constructor
  · rintro ⟨hv, a, ha, rfl⟩
    rw [mem_preimage, k.inj.leftInvOn_invFunOn ha] at hv
    exact ⟨⟨a, ⟨ha, hv⟩, rfl⟩, a, ha, rfl⟩
  · rintro ⟨⟨a, ⟨ha, hat⟩, rfl⟩, h⟩
    refine ⟨?_, h⟩
    rw [mem_preimage, k.inj.leftInvOn_invFunOn ha]
    exact hat

theorem Chart.inv_spec (k : Chart f U e l) {v : Sph} (hv : v ∈ closure U) :
    invFunOn f (closure half) v ∈ closure half ∧ f (invFunOn f (closure half) v) = v := by
  rw [← k.image] at hv
  exact ⟨invFunOn_mem hv, invFunOn_eq hv⟩

theorem Chart.real_bdry (k : Chart f U e l) (x : ℝ) : f (pt (x : ℂ)) ∈ closure U ∧ f (pt (x : ℂ)) ∉ U := by
  refine ⟨k.image ▸ mem_image_of_mem _ (real_mem_cl x), fun h => ?_⟩
  rw [← k.bij.image_eq] at h
  obtain ⟨q, hq, eq⟩ := h
  exact real_not_half x (k.inj (subset_closure hq) (real_mem_cl x) eq ▸ hq)

theorem Chart.preimage_real (k : Chart f U e l) {v : Sph} (hv : v ∈ closure U) (nv : v ∉ U)
    (nl : v ≠ l) : ∃ x : ℝ, invFunOn f (closure half) v = pt (x : ℂ) ∧ f (pt (x : ℂ)) = v := by
  obtain ⟨mem, eq⟩ := k.inv_spec hv
  have nh : invFunOn f (closure half) v ∉ half := fun h =>
    nv (by rw [← eq]; exact k.bij.mapsTo h)
  rcases off_half mem nh with h | ⟨x, hx⟩
  · rw [h, k.top] at eq
    exact absurd eq.symm nl
  · exact ⟨x, hx, hx ▸ eq⟩

/-- The set of real points over the far edge is closed upwards in absolute value. -/
theorem ray_closed (k : Chart f U e l) (P : N78_LastChamber.Pocket m h0 h1 β γ U) (hm : 0 < m) (h01 : h0 < h1)
    (B : Bank m h0 β) (C : Bank m h1 γ) (ne : e ∉ pt '' {z : ℂ | z.re = m})
    (nl : l ∈ pt '' {z : ℂ | z.re = m}) {x t : ℝ}
    (hx : f (pt (x : ℂ)) ∈ pt '' {z : ℂ | z.re = m}) (ht : 1 ≤ t) :
    f (pt ((t * x : ℝ) : ℂ)) ∈ pt '' {z : ℂ | z.re = m} := by
  rcases eq_or_lt_of_le ht with a | t1
  · rwa [← a, one_mul]
  have segU := far_mem_closure P hm h01 B C
  have segm : pt '' seg m h0 h1 ⊆ pt '' {z : ℂ | z.re = m} := by
    rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
    exact ⟨_, by simp, rfl⟩
  set S := invFunOn f (closure half) '' (pt '' seg m h0 h1) with hS
  have pc : IsPreconnected S := by
    refine IsPreconnected.image ?_ _ (k.inv_cont.mono segU)
    refine (IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn)
    exact isPreconnected_Icc.image _
      (show Continuous fun y : ℝ => (m : ℂ) + (y : ℂ) * Complex.I by fun_prop).continuousOn
  have mS : ∀ q ∈ closure half, f q ∈ pt '' {z : ℂ | z.re = m} → q ∈ S := fun q hq h =>
    ⟨f q, closure_far P (k.image ▸ mem_image_of_mem _ hq) h, k.inj.leftInvOn_invFunOn hq⟩
  have Sm : ∀ q ∈ S, q ∈ closure half ∧ f q ∈ pt '' {z : ℂ | z.re = m} := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨a, b'⟩ := k.inv_spec (segU hv)
    exact ⟨a, b'.symm ▸ segm hv⟩
  have pS : pole ∈ S := mS _ real_mem_pole (k.top ▸ nl)
  have zS : pt 0 ∉ S := fun h => ne (k.zero ▸ (Sm _ h).2)
  have xS : pt (x : ℂ) ∈ S := mS _ (real_mem_cl x) hx
  have x0 : x ≠ 0 := by
    intro h
    rw [h] at xS
    exact zS xS
  by_contra hn
  have txS : pt ((t * x : ℝ) : ℂ) ∉ S := fun h => hn (Sm _ h).2
  set o : ℂ := ((t * x / 2 : ℝ) : ℂ) with ho
  set r : ℝ := |t * x| / 2 with hr
  have dist_o : ∀ y : ℝ, dist (y : ℂ) o = |y - t * x / 2| := by
    intro y
    rw [ho, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have emb : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  set U1 : Set Sph := pt '' ball o r with hU1
  set U2 : Set Sph := (pt '' closedBall o r)ᶜ with hU2
  have o1 : IsOpen U1 := emb.isOpenMap _ isOpen_ball
  have o2 : IsOpen U2 :=
    ((isCompact_closedBall o r).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have sq : ∀ y : ℝ, (|y - t * x / 2| < r ↔ 0 < y * (t * x - y)) ∧
      (|y - t * x / 2| ≤ r ↔ 0 ≤ y * (t * x - y)) := by
    intro y
    have r2 : r ^ 2 = (t * x) ^ 2 / 4 := by rw [hr, div_pow, sq_abs]; ring
    have r0 : 0 ≤ r := by rw [hr]; positivity
    have a0 : 0 ≤ |y - t * x / 2| := abs_nonneg _
    have a2 : |y - t * x / 2| ^ 2 = (y - t * x / 2) ^ 2 := sq_abs _
    have key : y * (t * x - y) = r ^ 2 - |y - t * x / 2| ^ 2 := by rw [a2, r2]; ring
    rw [key, sub_pos, sub_nonneg]
    exact ⟨(pow_lt_pow_iff_left₀ a0 r0 two_ne_zero).symm, (pow_le_pow_iff_left₀ a0 r0 two_ne_zero).symm⟩
  have cover : S ⊆ U1 ∪ U2 := by
    intro q hq
    obtain ⟨qc, qf⟩ := Sm q hq
    have nh : q ∉ half := fun h => by
      have : f q ∈ U := k.bij.mapsTo h
      obtain ⟨z, hz, ez⟩ := qf
      obtain ⟨w, hw, ew⟩ := P.strip this
      have : w = z := OnePoint.coe_injective (ew.trans ez.symm)
      rw [this] at hw
      exact absurd hw.2 (by rw [show z.re = m from hz]; exact lt_irrefl _)
    rcases off_half qc nh with a | ⟨y, a⟩
    · refine Or.inr ?_
      rintro ⟨z, -, ez⟩
      rw [a] at ez
      exact OnePoint.coe_ne_infty z ez
    by_cases h : |y - t * x / 2| < r
    · exact Or.inl ⟨y, by rw [Metric.mem_ball, dist_o]; exact h, a.symm⟩
    refine Or.inr ?_
    rintro ⟨z, hz, ez⟩
    rw [a] at ez
    rw [OnePoint.coe_injective ez, Metric.mem_closedBall, dist_o] at hz
    have p0 : 0 ≤ y * (t * x - y) := (sq y).2.1 hz
    have p1 : ¬0 < y * (t * x - y) := fun p => h ((sq y).1.2 p)
    rcases mul_eq_zero.1 (le_antisymm (not_lt.1 p1) p0) with b' | b'
    · rw [b'] at a
      simp only [Complex.ofReal_zero] at a
      exact zS (a ▸ hq)
    · have : y = t * x := by linarith
      rw [this] at a
      exact txS (a ▸ hq)
  have x1 : pt (x : ℂ) ∈ U1 := by
    refine ⟨x, ?_, rfl⟩
    rw [Metric.mem_ball, dist_o]
    refine (sq x).1.2 ?_
    have : x * (t * x - x) = (t - 1) * x ^ 2 := by ring
    rw [this]
    exact mul_pos (sub_pos.2 t1) (by positivity)
  have p2 : pole ∈ U2 := by
    rintro ⟨z, -, ez⟩
    exact OnePoint.coe_ne_infty z ez
  obtain ⟨q, -, ⟨z, hz, ez⟩, h2⟩ := pc U1 U2 o1 o2 cover ⟨_, xS, x1⟩ ⟨_, pS, p2⟩
  exact h2 ⟨z, ball_subset_closedBall hz, ez⟩

/-! ### Orientation on the far edge -/

theorem far_deriv (k : Chart f U e l) (P : N78_LastChamber.Pocket m h0 h1 β γ U) (hm : 0 < m) (h01 : h0 < h1)
    (B : Bank m h0 β) (C : Bank m h1 γ) {y0 : ℝ} (hy : y0 ∈ Ioo h0 h1)
    (ne : pt ((m : ℂ) + (y0 : ℂ) * Complex.I) ≠ l) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt
      (fun y : ℝ => (value (invFunOn f (closure half) (pt ((m : ℂ) + (y : ℂ) * Complex.I)))).re)
      d y0 := by
  set g := invFunOn f (closure half) with hg
  set w0 : ℂ := (m : ℂ) + (y0 : ℂ) * Complex.I with hw0
  have wm : w0.re = m := by simp [hw0]
  have wi : w0.im ∈ Ioo h0 h1 := by simpa [hw0] using hy
  obtain ⟨r1, hr1, hh⟩ := half_disk P hm B C wm wi (all_heights P hm h01 B C _ hy)
  have cont : Continuous fun y : ℝ => pt ((m : ℂ) + (y : ℂ) * Complex.I) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have op : IsOpen (Ioo h0 h1 ∩ {y : ℝ | pt ((m : ℂ) + (y : ℂ) * Complex.I) ≠ l}) :=
    isOpen_Ioo.inter (isOpen_ne.preimage cont)
  obtain ⟨r2, hr2, hb2⟩ := Metric.isOpen_iff.1 op y0 ⟨hy, ne⟩
  set r := min r1 r2 with hr
  have r0 : 0 < r := lt_min hr1 hr2
  set v : ℂ → ℂ := fun ζ => w0 + Complex.I * ζ with hv
  have vU : ∀ ζ ∈ ball (0 : ℂ) r ∩ QuantumZipper.H, pt (v ζ) ∈ U := by
    rintro ζ ⟨hz, zim⟩
    refine hh _ ?_ ?_
    · rw [Metric.mem_ball, dist_eq_norm, hv]
      simp only [add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul]
      exact (mem_ball_zero_iff.1 hz).trans_le (min_le_left _ _)
    · have : 0 < ζ.im := zim
      simp only [hv, Complex.add_re, Complex.I_mul_re, wm]
      linarith
  set Fc : ℂ → ℂ := localCoord f with hFc
  have ptF : ∀ z ∈ QuantumZipper.H, pt (Fc z) = f (pt z) := by
    intro z hz
    have : f (pt z) ∈ U := k.bij.mapsTo ⟨z, hz, rfl⟩
    obtain ⟨u, -, eu⟩ := P.strip this
    show pt (value (f (pt z))) = f (pt z)
    rw [← eu]
    rfl
  have oH : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  have Fd : DifferentiableOn ℂ Fc QuantumZipper.H := by
    intro z hz
    refine (k.diff z ⟨z, hz, rfl⟩ fun h => ?_).differentiableWithinAt
    rw [← ptF z hz] at h
    exact OnePoint.coe_ne_infty _ h
  have Fi : InjOn Fc QuantumZipper.H := by
    intro a ha b' hb' ab
    have e1 : f (pt a) = f (pt b') := by rw [← ptF a ha, ← ptF b' hb', ab]
    exact OnePoint.coe_injective (k.inj (subset_closure ⟨a, ha, rfl⟩) (subset_closure ⟨b', hb', rfl⟩) e1)
  set h : ℂ → ℂ := fun ζ => value (g (pt (v ζ))) with hh'
  have inv : ∀ ζ ∈ ball (0 : ℂ) r ∩ QuantumZipper.H, ∃ z ∈ QuantumZipper.H, Fc z = v ζ ∧ h ζ = z := by
    intro ζ hz
    have := vU ζ hz
    rw [← k.bij.image_eq] at this
    obtain ⟨_, ⟨z, zH, rfl⟩, ez⟩ := this
    refine ⟨z, zH, OnePoint.coe_injective ((ptF z zH).trans ez), ?_⟩
    have : g (pt (v ζ)) = pt z := by
      rw [← ez]
      exact k.inj.leftInvOn_invFunOn (subset_closure ⟨z, zH, rfl⟩)
    show value (g (pt (v ζ))) = z
    rw [this]
    rfl
  have hd : DifferentiableOn ℂ h (ball (0 : ℂ) r ∩ QuantumZipper.H) := by
    have inner : DifferentiableOn ℂ (fun ζ => invFunOn Fc QuantumZipper.H (v ζ))
        (ball (0 : ℂ) r ∩ QuantumZipper.H) := by
      refine (IGBlueprint.Lib.N27_5.exit_differentiableOn_inv oH Fd Fi).comp
        (by fun_prop : Differentiable ℂ v).differentiableOn fun ζ hz => ?_
      obtain ⟨z, zH, ez, -⟩ := inv ζ hz
      exact ⟨z, zH, ez⟩
    refine inner.congr fun ζ hz => ?_
    obtain ⟨z, zH, ez, eh⟩ := inv ζ hz
    rw [eh, ← ez]
    exact (Fi.leftInvOn_invFunOn zH).symm
  set x : ℝ → ℝ := fun y => (value (g (pt ((m : ℂ) + (y : ℂ) * Complex.I)))).re with hx
  have vreal : ∀ s : ℝ, v (s : ℂ) = (m : ℂ) + ((y0 + s : ℝ) : ℂ) * Complex.I := by
    intro s
    simp only [hv, hw0]
    push_cast
    ring
  have lim : ∀ s : ℝ, (s : ℂ) ∈ ball (0 : ℂ) r →
      Tendsto h (𝓝[QuantumZipper.H] (s : ℂ)) (𝓝 (x (y0 + s) : ℂ)) := by
    intro s hs
    have sr : |s| < r := by simpa [Complex.norm_real] using mem_ball_zero_iff.1 hs
    have mem : y0 + s ∈ ball y0 r2 := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
      exact sr.trans_le (min_le_right _ _)
    obtain ⟨sI, sl⟩ := hb2 mem
    have cl : pt (v (s : ℂ)) ∈ closure U := by
      rw [vreal]
      exact all_heights P hm h01 B C _ sI
    have nU : pt (v (s : ℂ)) ∉ U := by
      intro hu
      obtain ⟨z, hz, ez⟩ := P.strip hu
      rw [OnePoint.coe_injective ez, vreal] at hz
      simp at hz
    have nl : pt (v (s : ℂ)) ≠ l := by rw [vreal]; exact sl
    obtain ⟨a, ea, -⟩ := k.preimage_real cl nU nl
    have xa : x (y0 + s) = a := by
      show (value (g (pt ((m : ℂ) + ((y0 + s : ℝ) : ℂ) * Complex.I)))).re = a
      rw [← vreal, hg, ea]
      rfl
    have t1 : Tendsto (fun ζ => pt (v ζ)) (𝓝[QuantumZipper.H] (s : ℂ)) (𝓝[closure U] (pt (v (s : ℂ)))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((OnePoint.continuous_coe.comp (by fun_prop : Continuous v)).tendsto _).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hs)]
          with ζ a1 a2
        exact subset_closure (vU ζ ⟨a2, a1⟩)
    have t2 := (k.inv_cont _ cl).tendsto.comp t1
    rw [show invFunOn f (closure half) (pt (v (s : ℂ))) = pt (a : ℂ) from ea] at t2
    have t3 : Tendsto value (𝓝 (pt (a : ℂ))) (𝓝 (a : ℂ)) := by
      change Tendsto value (𝓝 ((a : ℂ) : OnePoint ℂ)) (𝓝 (a : ℂ))
      rw [OnePoint.nhds_coe_eq, tendsto_map'_iff]
      exact tendsto_id
    rw [xa]
    exact t3.comp t2
  have rball : ∀ s : ℝ, (s : ℂ) ∈ ball ((0 : ℝ) : ℂ) r → (s : ℂ) ∈ ball (0 : ℂ) r := by
    intro s hs
    simpa using hs
  obtain ⟨G, Gd, Ge, -⟩ := IGBlueprint.Lib.N62_4.reflection_of_im_limit (P := h) (x := 0) r0
    (by simpa using hd) (fun s hs => by
      have := (Complex.continuous_im.tendsto _).comp (lim s (rball s hs))
      simpa [Function.comp_def] using this)
  rw [Complex.ofReal_zero] at Gd Ge
  have Gx : ∀ s : ℝ, (s : ℂ) ∈ ball (0 : ℂ) r → G (s : ℂ) = (x (y0 + s) : ℂ) := by
    intro s hs
    have ne' : (𝓝[QuantumZipper.H] (s : ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
      exact real_mem_cl s
    refine tendsto_nhds_unique (f := G) (l := 𝓝[QuantumZipper.H] (s : ℂ)) ?_ ?_
    · exact ((Gd.continuousOn.continuousAt (isOpen_ball.mem_nhds hs)).tendsto).mono_left
        nhdsWithin_le_nhds
    · refine (lim s hs).congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hs)]
        with ζ a1 a2
      exact (Ge ⟨a2, a1⟩).symm
  have G0 : HasDerivAt G (deriv G 0) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact (Gd.differentiableAt (ball_mem_nhds _ r0)).hasDerivAt
  set d := (deriv G 0).re with hd'
  have near : ∀ᶠ s : ℝ in 𝓝 0, (s : ℂ) ∈ ball (0 : ℂ) r :=
    (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero) (ball_mem_nhds _ r0)
  have D1 : HasDerivAt (fun s : ℝ => x (y0 + s)) d 0 := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) G0.comp_ofReal
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [near] with s hs
    show x (y0 + s) = (G s).re
    rw [Gx s hs]
    rfl
  refine ⟨d, ?_, ?_⟩
  swap
  · have D2 : HasDerivAt (fun y : ℝ => x (y0 + (y - y0))) d y0 := by
      refine HasDerivAt.comp_sub_const y0 y0 (f := fun s => x (y0 + s)) ?_
      rwa [sub_self]
    simpa only [add_sub_cancel] using D2
  have G1 : HasDerivAt G (deriv G 0) (Complex.I * ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, mul_zero]
    exact (Gd.differentiableAt (ball_mem_nhds _ r0)).hasDerivAt
  have D3 : HasDerivAt (fun τ : ℝ => (G (Complex.I * τ)).im) d 0 := by
    have inner : HasDerivAt (fun z : ℂ => G (Complex.I * z)) (deriv G 0 * Complex.I) ((0 : ℝ) : ℂ) :=
      G1.comp _ (by simpa using (hasDerivAt_id ((0 : ℝ) : ℂ)).const_mul Complex.I)
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) inner.comp_ofReal
    have e : Complex.imCLM (deriv G 0 * Complex.I) = d := by simp [hd']
    rw [e] at this
    exact this
  have z0 : (G (Complex.I * ((0 : ℝ) : ℂ))).im = 0 := by
    rw [Complex.ofReal_zero, mul_zero]
    have := Gx 0 (by simpa using r0)
    rw [Complex.ofReal_zero] at this
    rw [this]
    exact Complex.ofReal_im _
  refine ge_of_tendsto D3.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT r0] with τ hτ
  have mem : Complex.I * (τ : ℂ) ∈ ball (0 : ℂ) r ∩ QuantumZipper.H := by
    refine ⟨?_, show 0 < (Complex.I * (τ : ℂ)).im by simpa using hτ.1⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hτ.1]
    exact hτ.2
  obtain ⟨z, zH, -, eh⟩ := inv _ mem
  have pos : 0 < (G (Complex.I * (τ : ℂ))).im := by
    rw [Ge mem, eh]
    exact zH
  rw [zero_add, z0, sub_zero]
  exact smul_nonneg (inv_nonneg.2 hτ.1.le) pos.le

/-- Over an interval of the far edge which misses the exit, the real preimage increases. -/
theorem far_mono (k : Chart f U e l) (P : N78_LastChamber.Pocket m h0 h1 β γ U) (hm : 0 < m) (h01 : h0 < h1)
    (B : Bank m h0 β) (C : Bank m h1 γ) {a b' : ℝ} (sub : Ioo a b' ⊆ Ioo h0 h1)
    (ne : ∀ y ∈ Ioo a b', pt ((m : ℂ) + (y : ℂ) * Complex.I) ≠ l) :
    MonotoneOn (fun y : ℝ => (value (invFunOn f (closure half)
      (pt ((m : ℂ) + (y : ℂ) * Complex.I)))).re) (Ioo a b') := by
  have D := fun y (hy : y ∈ Ioo a b') => far_deriv k P hm h01 B C (sub hy) (ne y hy)
  choose! d d0 dd using D
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Ioo a b')
    (fun y hy => (dd y hy).continuousAt.continuousWithinAt) (fun y hy => ?_) fun y hy => ?_
  · rw [interior_Ioo] at hy ⊢
    exact (dd y hy).hasDerivWithinAt
  · rw [interior_Ioo] at hy
    exact d0 y hy

/-- The lower piece is the image of the positive reals, the upper one of the negative reals. -/
theorem sides_of (k : Chart f U e l) (P : N78_LastChamber.Pocket m h0 h1 (extPath b) (extPath c) U) (hm : 0 < m)
    (h01 : h0 < h1) (hb : Path m F h0 b) (hc : Path m F h1 c) (ee : e = pt ((F : ℂ) * Complex.I))
    (lf : l ∈ pt '' {z : ℂ | z.re = m})
    (no : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, b s = c t → s = 0 ∧ t = 0) :
    (∀ t ∈ Icc (0 : ℝ) 1, (b t).re = 0 → ∃ x : ℝ, 0 ≤ x ∧ f (pt (x : ℂ)) = pt (b t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (c t).re = 0 → ∃ x : ℝ, x ≤ 0 ∧ f (pt (x : ℂ)) = pt (c t)) := by
  have B := hb.bank hm
  have C := hc.bank hm
  have lc : l ∈ closure U := k.top ▸ k.image ▸ mem_image_of_mem _ real_mem_pole
  obtain ⟨_, ⟨yl, yI, rfl⟩, el⟩ := closure_far P lc lf
  set L1 : ℝ := 1 + (yl - h0) with hL1
  set L2 : ℝ := 1 + (h1 - yl) with hL2
  set g1 : ℝ → Sph := fun t => pt (arcP b 1 t) with hg1
  set g2 : ℝ → Sph := fun t => pt (arcP c (-1) t) with hg2
  obtain ⟨c1, i1, z1, e1, u1⟩ := arc_spec (σ := 1) (ℓ := yl - h0) hb (Or.inl rfl) (by linarith [yI.1])
  obtain ⟨c2, i2, z2, e2, u2⟩ := arc_spec (σ := -1) (ℓ := h1 - yl) hc (Or.inr rfl) (by linarith [yI.2])
  have gc1 : ContinuousOn g1 (Icc 0 L1) := OnePoint.continuous_coe.comp_continuousOn c1
  have gc2 : ContinuousOn g2 (Icc 0 L2) := OnePoint.continuous_coe.comp_continuousOn c2
  have gi1 : InjOn g1 (Icc 0 L1) := fun s hs t ht h => i1 hs ht (OnePoint.coe_injective h)
  have gi2 : InjOn g2 (Icc 0 L2) := fun s hs t ht h => i2 hs ht (OnePoint.coe_injective h)
  have L10 : 0 ≤ L1 := by rw [hL1]; linarith [yI.1]
  have L20 : 0 ≤ L2 := by rw [hL2]; linarith [yI.2]
  have s1 : g1 0 = e := by rw [ee]; exact congrArg pt z1
  have s2 : g2 0 = e := by rw [ee]; exact congrArg pt z2
  have f1 : g1 L1 = l := by
    rw [← el]
    refine congrArg pt (e1.trans ?_)
    rw [show h0 + 1 * (yl - h0) = yl by ring]
  have f2 : g2 L2 = l := by
    rw [← el]
    refine congrArg pt (e2.trans ?_)
    rw [show h1 + -1 * (h1 - yl) = yl by ring]
  have K1c : IsClosed (g1 '' Icc 0 L1) := (isCompact_Icc.image_of_continuousOn gc1).isClosed
  have K2c : IsClosed (g2 '' Icc 0 L2) := (isCompact_Icc.image_of_continuousOn gc2).isClosed
  -- the two arcs cover the boundary
  have cover : ∀ v ∈ closure U, v ∉ U → v ∈ g1 '' Icc 0 L1 ∪ g2 '' Icc 0 L2 := by
    intro v hv nv
    obtain ⟨z, hz, rfl⟩ := boundary P hm h01 hb hc hv nv
    rcases hz with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨y, hy, rfl⟩
    · refine Or.inl ⟨t, ⟨ht.1, ht.2.trans (by rw [hL1]; linarith [yI.1])⟩, ?_⟩
      exact congrArg pt (if_pos ht.2)
    · refine Or.inr ⟨t, ⟨ht.1, ht.2.trans (by rw [hL2]; linarith [yI.2])⟩, ?_⟩
      exact congrArg pt (if_pos ht.2)
    · rcases le_total y yl with a | a
      · refine Or.inl ⟨1 + (y - h0), ⟨by linarith [hy.1], by rw [hL1]; linarith⟩, ?_⟩
        refine congrArg pt ((u1 (y - h0) ⟨by linarith [hy.1], by linarith⟩).trans ?_)
        rw [show h0 + 1 * (y - h0) = y by ring]
      · refine Or.inr ⟨1 + (h1 - y), ⟨by linarith [hy.2], by rw [hL2]; linarith⟩, ?_⟩
        refine congrArg pt ((u2 (h1 - y) ⟨by linarith [hy.2], by linarith⟩).trans ?_)
        rw [show h1 + -1 * (h1 - y) = y by ring]
  -- they meet only at the ends
  have meet : ∀ v ∈ g1 '' Icc 0 L1, v ∈ g2 '' Icc 0 L2 → v = e ∨ v = l := by
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    have h' : arcP b 1 s = arcP c (-1) t := (OnePoint.coe_injective h).symm
    rcases le_or_gt s 1 with a | a <;> rcases le_or_gt t 1 with a' | a'
    · rw [show arcP b 1 s = b s from if_pos a, show arcP c (-1) t = c t from if_pos a'] at h'
      obtain ⟨s0, -⟩ := no s ⟨hs.1, a⟩ t ⟨ht.1, a'⟩ h'
      exact Or.inl (by rw [s0, s1])
    · have v2 : arcP c (-1) t = (m : ℂ) + ((h1 + -1 * (t - 1) : ℝ) : ℂ) * Complex.I := by
        have := u2 (t - 1) ⟨by linarith, by linarith [ht.2]⟩
        rwa [show (1 + (t - 1) : ℝ) = t by ring] at this
      rw [show arcP b 1 s = b s from if_pos a, v2] at h'
      have s1' : s = 1 := hb.far s ⟨hs.1, a⟩ (by rw [h']; simp)
      have im := congrArg Complex.im h'
      rw [s1', hb.top] at im
      simp at im
      have y0 : yl = h0 := le_antisymm (by linarith [ht.2]) yI.1
      refine Or.inr ?_
      have : s = L1 := by rw [s1', hL1, y0]; ring
      rw [this, f1]
    · have v1 : arcP b 1 s = (m : ℂ) + ((h0 + 1 * (s - 1) : ℝ) : ℂ) * Complex.I := by
        have := u1 (s - 1) ⟨by linarith, by linarith [hs.2]⟩
        rwa [show (1 + (s - 1) : ℝ) = s by ring] at this
      rw [show arcP c (-1) t = c t from if_pos a', v1] at h'
      have t1 : t = 1 := hc.far t ⟨ht.1, a'⟩ (by rw [← h']; simp)
      have im := congrArg Complex.im h'
      rw [t1, hc.top] at im
      simp at im
      have y1 : yl = h1 := le_antisymm yI.2 (by linarith [hs.2])
      refine Or.inr ?_
      have : s = L1 := by rw [hL1, y1]; linarith
      rw [this, f1]
    · have v1 : arcP b 1 s = (m : ℂ) + ((h0 + 1 * (s - 1) : ℝ) : ℂ) * Complex.I := by
        have := u1 (s - 1) ⟨by linarith, by linarith [hs.2]⟩
        rwa [show (1 + (s - 1) : ℝ) = s by ring] at this
      have v2 : arcP c (-1) t = (m : ℂ) + ((h1 + -1 * (t - 1) : ℝ) : ℂ) * Complex.I := by
        have := u2 (t - 1) ⟨by linarith, by linarith [ht.2]⟩
        rwa [show (1 + (t - 1) : ℝ) = t by ring] at this
      rw [v1, v2] at h'
      have im := congrArg Complex.im h'
      simp at im
      refine Or.inr ?_
      have : s = L1 := le_antisymm hs.2 (by rw [hL1]; linarith [ht.2])
      rw [this, f1]
  -- the two halves of the real line
  have half_line : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ Q : Set ℝ, IsPreconnected Q → (∀ x ∈ Q, x ≠ 0) →
      (0 : ℝ) ∈ closure Q → (∀ n : ℕ, σ * (n + 1) ∈ Q) →
      let R := (fun x : ℝ => f (pt (x : ℂ))) '' Q
      IsPreconnected R ∧ e ∈ closure R ∧ l ∈ closure R ∧
        (R ⊆ g1 '' Icc 0 L1 ∨ R ⊆ g2 '' Icc 0 L2) := by
    intro σ hσ Q Qc Q0 Qz Qn R
    set Q' := (fun x : ℝ => pt (x : ℂ)) '' Q with hQ'
    have RQ : R = f '' Q' := by rw [hQ', image_image]
    have pt_cont : Continuous fun x : ℝ => pt (x : ℂ) :=
      OnePoint.continuous_coe.comp Complex.continuous_ofReal
    have Q'c : closure Q' ⊆ closure half := by
      refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨x, -, rfl⟩
      exact real_mem_cl x
    have img : f '' closure Q' ⊆ closure R := RQ ▸ (k.cont.mono Q'c).image_closure
    have Rc : IsPreconnected R := by
      rw [RQ]
      exact (Qc.image _ pt_cont.continuousOn).image _ (k.cont.mono (subset_closure.trans Q'c))
    have ec : e ∈ closure R := by
      refine img ⟨pt 0, ?_, k.zero⟩
      have := image_closure_subset_closure_image pt_cont (s := Q) ⟨0, Qz, rfl⟩
      simpa using this
    have lc' : l ∈ closure R := img ⟨pole, pole_mem_of_reals σ hσ Q Qn, k.top⟩
    refine ⟨Rc, ec, lc', ?_⟩
    have inR : ∀ v ∈ R, (v ∈ g1 '' Icc 0 L1 ∪ g2 '' Icc 0 L2) ∧ v ≠ e ∧ v ≠ l := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, b'⟩ := k.real_bdry x
      refine ⟨cover _ a b', fun h => ?_, fun h => ?_⟩
      · rw [← k.zero] at h
        have h' := k.inj (real_mem_cl x) (by simpa using real_mem_cl 0) h
        exact Q0 x hx (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective h'))
      · rw [← k.top] at h
        exact OnePoint.coe_ne_infty _ (k.inj (real_mem_cl x) real_mem_pole h)
    by_contra hn
    rw [not_or] at hn
    obtain ⟨v, vR, v1⟩ := not_subset.1 hn.1
    obtain ⟨w, wR, w2⟩ := not_subset.1 hn.2
    obtain ⟨u, uR, u1', u2'⟩ := isPreconnected_closed_iff.1 Rc _ _ K1c K2c (fun q hq => (inR q hq).1)
      ⟨w, wR, ((inR w wR).1).resolve_right w2⟩ ⟨v, vR, ((inR v vR).1).resolve_left v1⟩
    rcases meet u u1' u2' with h | h
    · exact (inR u uR).2.1 h
    · exact (inR u uR).2.2 h
  obtain ⟨Pc, Pe, Pl, Ps⟩ := half_line 1 (Or.inl rfl) (Ioi 0) isPreconnected_Ioi (fun x hx => hx.ne')
    (by rw [closure_Ioi]; exact self_mem_Ici) (fun n => by
      show (0 : ℝ) < 1 * ((n : ℝ) + 1)
      positivity)
  obtain ⟨Nc, Ne', Nl, Ns⟩ := half_line (-1) (Or.inr rfl) (Iio 0) isPreconnected_Iio (fun x hx => hx.ne)
    (by rw [closure_Iio]; exact self_mem_Iic) (fun n => by
      show -1 * ((n : ℝ) + 1) < 0
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith)
  set Pos := (fun x : ℝ => f (pt (x : ℂ))) '' Ioi 0 with hPos
  set Neg := (fun x : ℝ => f (pt (x : ℂ))) '' Iio 0 with hNeg
  have disj : ∀ v ∈ Pos, v ∉ Neg := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    have := Complex.ofReal_injective (OnePoint.coe_injective (k.inj (real_mem_cl y) (real_mem_cl x) h))
    rw [this] at hy
    exact lt_asymm (show (0 : ℝ) < x from hx) hy
  have L1p : 0 < L1 := by rw [hL1]; linarith [yI.1]
  have L2p : 0 < L2 := by rw [hL2]; linarith [yI.2]
  have nb1 : ¬(Pos ⊆ g1 '' Icc 0 L1 ∧ Neg ⊆ g1 '' Icc 0 L1) := by
    rintro ⟨p, n⟩
    have a := arc_fill L10 gc1 gi1 Pc p (s1.symm ▸ Pe) (f1.symm ▸ Pl)
    have b' := arc_fill L10 gc1 gi1 Nc n (s1.symm ▸ Ne') (f1.symm ▸ Nl)
    have mem : g1 (L1 / 2) ∈ g1 '' Ioo 0 L1 := ⟨_, ⟨half_pos L1p, half_lt_self L1p⟩, rfl⟩
    exact disj _ (a mem) (b' mem)
  have nb2 : ¬(Pos ⊆ g2 '' Icc 0 L2 ∧ Neg ⊆ g2 '' Icc 0 L2) := by
    rintro ⟨p, n⟩
    have a := arc_fill L20 gc2 gi2 Pc p (s2.symm ▸ Pe) (f2.symm ▸ Pl)
    have b' := arc_fill L20 gc2 gi2 Nc n (s2.symm ▸ Ne') (f2.symm ▸ Nl)
    have mem : g2 (L2 / 2) ∈ g2 '' Ioo 0 L2 := ⟨_, ⟨half_pos L2p, half_lt_self L2p⟩, rfl⟩
    exact disj _ (a mem) (b' mem)
  -- orientation
  set xx : ℝ → ℝ := fun y => (value (invFunOn f (closure half)
    (pt ((m : ℂ) + (y : ℂ) * Complex.I)))).re with hxx
  have val : ∀ (y x : ℝ), f (pt (x : ℂ)) = pt ((m : ℂ) + (y : ℂ) * Complex.I) → xx y = x := by
    intro y x h
    show (value (invFunOn f (closure half) (pt ((m : ℂ) + (y : ℂ) * Complex.I)))).re = x
    rw [← h, k.inj.leftInvOn_invFunOn (real_mem_cl x)]
    rfl
  have lne : ∀ y : ℝ, y ≠ yl → pt ((m : ℂ) + (y : ℂ) * Complex.I) ≠ l := by
    intro y hy h
    rw [← el] at h
    have := congrArg Complex.im (OnePoint.coe_injective h)
    simp at this
    exact hy this
  -- a bounded set of real preimages next to the exit is impossible
  have absurd_near : ∀ (p q : ℝ) (S : Set ℝ), yl ∈ closure S →
      (∀ y ∈ S, ∃ x ∈ Icc p q, f (pt (x : ℂ)) = pt ((m : ℂ) + (y : ℂ) * Complex.I)) → False := by
    intro p q S hS h
    have pt_cont : Continuous fun x : ℝ => pt (x : ℂ) :=
      OnePoint.continuous_coe.comp Complex.continuous_ofReal
    have cpt : IsCompact (f '' ((fun x : ℝ => pt (x : ℂ)) '' Icc p q)) := by
      refine (isCompact_Icc.image pt_cont).image_of_continuousOn (k.cont.mono ?_)
      rintro _ ⟨x, -, rfl⟩
      exact real_mem_cl x
    have cont : Continuous fun y : ℝ => pt ((m : ℂ) + (y : ℂ) * Complex.I) :=
      OnePoint.continuous_coe.comp (by fun_prop)
    have sub : S ⊆ (fun y : ℝ => pt ((m : ℂ) + (y : ℂ) * Complex.I)) ⁻¹'
        (f '' ((fun x : ℝ => pt (x : ℂ)) '' Icc p q)) := by
      intro y hy
      obtain ⟨x, hx, ex⟩ := h y hy
      exact ⟨_, ⟨x, hx, rfl⟩, ex⟩
    have := closure_minimal sub (cpt.isClosed.preimage cont) hS
    obtain ⟨_, ⟨x, -, rfl⟩, ex⟩ := this
    have : f (pt (x : ℂ)) = f pole := by rw [ex, k.top, ← el]
    exact OnePoint.coe_ne_infty _ (k.inj (real_mem_cl x) real_mem_pole this)
  have main : Pos ⊆ g1 '' Icc 0 L1 ∧ Neg ⊆ g2 '' Icc 0 L2 := by
    rcases Ps with p | p <;> rcases Ns with n | n
    · exact absurd ⟨p, n⟩ nb1
    · exact ⟨p, n⟩
    swap
    · exact absurd ⟨p, n⟩ nb2
    exfalso
    have fillP := arc_fill L20 gc2 gi2 Pc p (s2.symm ▸ Pe) (f2.symm ▸ Pl)
    have fillN := arc_fill L10 gc1 gi1 Nc n (s1.symm ▸ Ne') (f1.symm ▸ Nl)
    rcases lt_or_ge h0 yl with low | low
    · have onN : ∀ y ∈ Ioo h0 yl, ∃ x < (0 : ℝ),
          f (pt (x : ℂ)) = pt ((m : ℂ) + (y : ℂ) * Complex.I) := by
        intro y hy
        have mem : g1 (1 + (y - h0)) ∈ g1 '' Ioo 0 L1 :=
          ⟨_, ⟨by linarith [hy.1], by rw [hL1]; linarith [hy.2]⟩, rfl⟩
        obtain ⟨x, hx, ex⟩ := fillN mem
        refine ⟨x, hx, ex.trans (congrArg pt ?_)⟩
        rw [u1 (y - h0) ⟨by linarith [hy.1], by linarith [hy.2]⟩, show h0 + 1 * (y - h0) = y by ring]
      have mono := far_mono k P hm h01 B C (a := h0) (b' := yl)
        (Ioo_subset_Ioo le_rfl yI.2) (fun y hy => lne y hy.2.ne)
      set y0 := (h0 + yl) / 2 with hy0
      have y0m : y0 ∈ Ioo h0 yl := ⟨by rw [hy0]; linarith, by rw [hy0]; linarith⟩
      refine absurd_near (xx y0) 0 (Ioo y0 yl) ?_ fun y hy => ?_
      · rw [closure_Ioo y0m.2.ne]
        exact right_mem_Icc.2 y0m.2.le
      have ym : y ∈ Ioo h0 yl := ⟨y0m.1.trans hy.1, hy.2⟩
      obtain ⟨x, hx, ex⟩ := onN y ym
      refine ⟨x, ⟨?_, hx.le⟩, ex⟩
      have := mono y0m ym hy.1.le
      exact this.trans (val y x ex).le
    · have yh : yl = h0 := le_antisymm low yI.1
      have onP : ∀ y ∈ Ioo yl h1, ∃ x > (0 : ℝ),
          f (pt (x : ℂ)) = pt ((m : ℂ) + (y : ℂ) * Complex.I) := by
        intro y hy
        have mem : g2 (1 + (h1 - y)) ∈ g2 '' Ioo 0 L2 :=
          ⟨_, ⟨by linarith [hy.2], by rw [hL2]; linarith [hy.1]⟩, rfl⟩
        obtain ⟨x, hx, ex⟩ := fillP mem
        refine ⟨x, hx, ex.trans (congrArg pt ?_)⟩
        rw [u2 (h1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩,
          show h1 + -1 * (h1 - y) = y by ring]
      have mono := far_mono k P hm h01 B C (a := yl) (b' := h1)
        (Ioo_subset_Ioo yI.1 le_rfl) (fun y hy => lne y hy.1.ne')
      set y0 := (yl + h1) / 2 with hy0
      have lt : yl < h1 := by rw [yh]; exact h01
      have y0m : y0 ∈ Ioo yl h1 := ⟨by rw [hy0]; linarith, by rw [hy0]; linarith⟩
      refine absurd_near 0 (xx y0) (Ioo yl y0) ?_ fun y hy => ?_
      · rw [closure_Ioo y0m.1.ne]
        exact left_mem_Icc.2 y0m.1.le
      have ym : y ∈ Ioo yl h1 := ⟨hy.1, hy.2.trans y0m.2⟩
      obtain ⟨x, hx, ex⟩ := onP y ym
      refine ⟨x, ⟨hx.le, ?_⟩, ex⟩
      have := mono ym y0m hy.2.le
      exact (val y x ex).ge.trans this
  have fill1 := arc_fill L10 gc1 gi1 Pc main.1 (s1.symm ▸ Pe) (f1.symm ▸ Pl)
  have fill2 := arc_fill L20 gc2 gi2 Nc main.2 (s2.symm ▸ Ne') (f2.symm ▸ Nl)
  have atzero : f (pt ((0 : ℝ) : ℂ)) = pt ((F : ℂ) * Complex.I) := by
    rw [Complex.ofReal_zero, k.zero, ee]
  have lt1 : ∀ (u : ℝ → ℂ), (u 1).re = m → ∀ t ∈ Icc (0 : ℝ) 1, (u t).re = 0 → t < 1 := by
    intro u u1' t ht re
    refine lt_of_le_of_ne ht.2 fun h => ?_
    rw [h, u1'] at re
    exact hm.ne' re
  constructor
  · intro t ht re
    have t1 := lt1 b hb.one t ht re
    rcases eq_or_lt_of_le ht.1 with a | a
    · exact ⟨0, le_rfl, by rw [← a, hb.zero]; exact atzero⟩
    have mem : g1 t ∈ g1 '' Ioo 0 L1 := ⟨t, ⟨a, by rw [hL1]; linarith [yI.1]⟩, rfl⟩
    obtain ⟨x, hx, ex⟩ := fill1 mem
    exact ⟨x, le_of_lt hx, ex.trans (congrArg pt (if_pos t1.le))⟩
  · intro t ht re
    have t1 := lt1 c hc.one t ht re
    rcases eq_or_lt_of_le ht.1 with a | a
    · exact ⟨0, le_rfl, by rw [← a, hc.zero]; exact atzero⟩
    have mem : g2 t ∈ g2 '' Ioo 0 L2 := ⟨t, ⟨a, by rw [hL2]; linarith [yI.2]⟩, rfl⟩
    obtain ⟨x, hx, ex⟩ := fill2 mem
    exact ⟨x, le_of_lt hx, ex.trans (congrArg pt (if_pos t1.le))⟩

/-! ### The two pieces of a crossing -/

theorem leg_start (H y : ℝ) (Q : Curve) (hQ : Q.start = pt ((y : ℂ) * Complex.I)) :
    (((linePiece H y).map (atInfinity (fun z => z * Complex.I))).join Q).start =
      pt ((H : ℂ) * Complex.I) := by
  set g : ℝ → Sph := fun t => realPt (H + t * (y - H)) with hg
  have gc : Continuous g := OnePoint.continuous_coe.comp (by fun_prop)
  have hrot : Continuous (atInfinity (fun z => z * Complex.I)) :=
    (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero).onePointCongr.continuous
  have e : linePiece H y = Curve.ofFun g := rfl
  set a := (linePiece H y).map (atInfinity (fun z => z * Complex.I)) with ha
  have me : a = Curve.ofFun (atInfinity (fun z => z * Complex.I) ∘ (Curve.ofFun g).run) := rfl
  have rc : ContinuousOn (atInfinity (fun z => z * Complex.I) ∘ (Curve.ofFun g).run) unitInterval :=
    hrot.comp_continuousOn (IGBlueprint.Lib.N1_2.continuousOn_run _)
  have r0 : (Curve.ofFun g).run 0 = g 0 := IGBlueprint.Lib.N4_3Rep.start_ofFun gc.continuousOn
  have r1 : (Curve.ofFun g).run 1 = g 1 := fin_ofFun gc.continuousOn
  have fin : a.finish = Q.start := by
    rw [me, fin_ofFun rc, Function.comp_apply, r1, hQ]
    have : H + 1 * (y - H) = y := by ring
    show atInfinity _ (pt (((H + 1 * (y - H) : ℝ) : ℂ))) = _
    rw [this]; rfl
  rw [IGBlueprint.Lib.N1_1J.join_eq, IGBlueprint.Lib.N4_3Rep.start_ofFun
    (IGBlueprint.Lib.N1_1J.continuous_joinF fin).continuousOn]
  show IGBlueprint.Lib.N1_1J.joinF a Q 0 = _
  unfold IGBlueprint.Lib.N1_1J.joinF
  rw [if_pos (by norm_num), mul_zero]
  show a.start = _
  rw [me, IGBlueprint.Lib.N4_3Rep.start_ofFun rc, Function.comp_apply, r0]
  have : H + 0 * (y - H) = H := by ring
  show atInfinity _ (pt (((H + 0 * (y - H) : ℝ) : ℂ))) = _
  rw [this]; rfl

theorem closed_trace (d : Curve) : IsClosed d.trace :=
  (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run d)).isClosed

theorem between_start {d : Curve} {q r : Sph} (mem : q ∈ d.trace) : (d.between q r).start = q := by
  unfold Curve.between
  rw [IGBlueprint.Lib.N1_1J.part_start]
  exact (IGBlueprint.Lib.N17_2Step.firstTime_spec mem).2

theorem near_right {I : AnnularCut} {A : Curve} (sep : I.force - I.driver ∈ Ioo 0 fullTurn)
    (hA : Held I.modulus I.force A) :
    pt ((I.nearestBase A .right : ℂ) * Complex.I) ∈ (A.map (atInfinity (deck (-1)))).trace := by
  have s1 := sep.1
  have s2 := sep.2
  have turn : fullTurn = 2 * Real.pi := rfl
  have contI : Continuous fun y : ℝ => pt ((y : ℂ) * Complex.I) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have : sSup {y ∈ Icc (I.force - fullTurn) I.driver |
      pt (y * Complex.I) ∈ (A.map (atInfinity (deck (-1)))).trace} ∈
      {y ∈ Icc (I.force - fullTurn) I.driver |
      pt (y * Complex.I) ∈ (A.map (atInfinity (deck (-1)))).trace} := by
    refine IsClosed.csSup_mem (isClosed_Icc.inter ((closed_trace _).preimage contI)) ?_
      ⟨I.driver, fun y hy => hy.1.2⟩
    refine ⟨I.force - fullTurn, ⟨le_rfl, by linarith⟩, ?_⟩
    have st := hA.shift_start (-1)
    have e : I.force - fullTurn = I.force + 2 * Real.pi * ((-1 : ℤ) : ℝ) := by
      rw [turn]; push_cast; ring
    rw [e, ← st]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  exact this.2

theorem near_left {I : AnnularCut} {A : Curve} (sep : I.force - I.driver ∈ Ioo 0 fullTurn)
    (hA : Held I.modulus I.force A) :
    pt ((I.nearestBase A .left : ℂ) * Complex.I) ∈ A.trace := by
  have s1 := sep.1
  have contI : Continuous fun y : ℝ => pt ((y : ℂ) * Complex.I) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have : sInf {y ∈ Icc I.driver I.force | pt (y * Complex.I) ∈ A.trace} ∈
      {y ∈ Icc I.driver I.force | pt (y * Complex.I) ∈ A.trace} := by
    refine IsClosed.csInf_mem (isClosed_Icc.inter ((closed_trace _).preimage contI)) ?_
      ⟨I.driver, fun y hy => hy.1.1⟩
    refine ⟨I.force, ⟨by linarith, le_rfl⟩, ?_⟩
    rw [← hA.start]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  exact this.2

/-- The pocket, the two pieces and their starting point, for a chamber which reaches the far edge. -/
theorem setup (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A X : Curve) (s : Bool)
    (h : I.crossing (if s then (A, X) else (X, A))) (D : Chamber) (hD : D ∈ I.disks A s)
    (e : (closure D.U ∩ I.oneEdge).Nonempty) :
    ∃ (F h0 h1 : ℝ) (b c : ℝ → ℂ), h0 < h1 ∧ Path I.modulus F h0 b ∧ Path I.modulus F h1 c ∧
      Below (extPath b) (extPath c) ∧
      N78_LastChamber.Pocket I.modulus h0 h1 (extPath b) (extPath c) D.U ∧ D.enter ∈ closure D.U ∧
      (I.pieces A s).1.trace = pt '' (b '' Icc 0 1) ∧
      (I.pieces A s).2.trace = pt '' (c '' Icc 0 1) ∧
      (I.pieces A s).1.start = pt ((F : ℂ) * Complex.I) ∧
      (s = false → F = I.driver ∧ Held I.modulus I.force A) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have sep : I.force - I.driver ∈ Ioo 0 fullTurn := hs
  obtain ⟨comp, ⟨k, ch⟩, gap, ent⟩ : IsComp (I.strip \ ((I.pieces A s).1.trace ∪
      (I.pieces A s).2.trace)) D.U ∧ D.marked ∧ D.U ⊆ pt '' I.gap A s ∧
      D.enter ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace :=
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1⟩
  have pos : ∀ (Y : Curve) (j : ℤ),
      ((I.extendedLine Y).translate j).pos = extPath (lifted Y j) := by
    intro Y j
    have e : (I.extendedLine Y).pos = extPath (uc Y) :=
      IGBlueprint.Piece.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ Y
    funext t
    show deck j ((I.extendedLine Y).pos t) = _
    rw [e]
    simp only [deck, IGBlueprint.Piece.N77_4.extPath, lifted, fullTurn]
    push_cast
    ring
  have held : ∀ (Y : Curve) (q : Bool), I.ordered (if s then (A, X) else (X, A)) →
      (Y = if q then (if s then (A, X) else (X, A)).2 else (if s then (A, X) else (X, A)).1) →
      pole ∉ Y.trace →
      Held I.modulus (if q then I.force else I.driver) Y := by
    intro Y q o hY hp
    have p := o.1 q
    rw [← hY] at p
    obtain ⟨q1, q2, q3, q4, q5, -⟩ := p
    exact ⟨q1, q2, q3, q4, q5, hp⟩
  have poles : pole ∉ (if s then (A, X) else (X, A)).1.trace ∧
      pole ∉ (if s then (A, X) else (X, A)).2.trace := by
    have o := h.1
    exact IGBlueprint.Piece.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
      ⟨(o.1 false).1, (o.1 false).2.1, (o.1 false).2.2.1, (o.1 false).2.2.2.1⟩
      ⟨(o.1 true).1, (o.1 true).2.1, (o.1 true).2.2.1, (o.1 true).2.2.2.1⟩
      (fun j => ⟨(o.2.2 j).1, (o.2.2 j).2.1⟩)
  cases s
  · have o : I.ordered (X, A) := h.1
    have hX : Held I.modulus I.driver X := held X false h.1 rfl poles.1
    have hA : Held I.modulus I.force A := held A true h.1 rfl poles.2
    have off0 : pt ((I.driver : ℂ) * Complex.I) ∉ A.openTrace := by
      have q := (o.1 true).2.2.2.2.2 0 false
      have e : pt (deck 0 (value (I.start false))) = pt ((I.driver : ℂ) * Complex.I) := by
        show pt (deck 0 ((I.driver : ℂ) * Complex.I)) = _
        simp [deck]
      rwa [e] at q
    have off1 : pt (((I.driver + 2 * Real.pi : ℝ) : ℂ) * Complex.I) ∉ A.openTrace := by
      have q := (o.1 true).2.2.2.2.2 1 false
      have e : pt (deck 1 (value (I.start false))) =
          pt (((I.driver + 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
        show pt (deck 1 ((I.driver : ℂ) * Complex.I)) = _
        congr 1
        simp only [deck, fullTurn]
        push_cast
        ring
      rwa [e] at q
    have low : range (extPath (lifted A (-1))) ⊆ closure (downSet (extPath (uc X))) := by
      have q := (o.2.2 (-1)).2.1.2.2.1
      change range ((I.extendedLine A).translate (-1)).pos ⊆
        closure (downSet ((I.extendedLine X).translate (-1 + 1)).pos) at q
      rw [pos, pos, show (-1 + 1 : ℤ) = 0 by ring, lifted_zero X] at q
      exact q
    have high : range (extPath (uc A)) ⊆ closure (upSet (extPath (uc X))) := by
      have q := (o.2.2 0).1.2.2.2
      change range ((I.extendedLine A).translate 0).pos ⊆
        closure (upSet ((I.extendedLine X).translate 0).pos) at q
      rw [pos, pos, lifted_zero, lifted_zero] at q
      exact q
    obtain ⟨b, c, h1, Pb, Pc, P0, P1, hb, hc, tB, tC⟩ :=
      legs_first hm sep hX hA off0 off1 low high
    have eB : (I.pieces A false).1.trace = pt '' (b '' Icc 0 1) := tB
    have eC : (I.pieces A false).2.trace = pt '' (c '' Icc 0 1) := tC
    have g : D.U ⊆ pt '' (upSet (extPath (lifted A (-1))) ∩ downSet (extPath (uc A))) := by
      have eg : I.gap A false =
          upSet ((I.extendedLine A).translate (-1)).pos ∩
            downSet ((I.extendedLine A).translate 0).pos := by
        have z : (I.extendedLine A).translate 0 = I.extendedLine A := by
          show ({I.extendedLine A with pos := deck 0 ∘ (I.extendedLine A).pos} : Passage) = _
          have : deck 0 = id := by funext w; simp [deck]
          rw [this]
          rfl
        rw [z]
        rfl
      rwa [eg, pos, pos, lifted_zero] at gap
    have le : Below (extPath b) (extPath c) := by
      have B := Pb.bank hm
      have C := Pc.bank hm
      have Xl := (hX.cross hm).properLine hm
      refine ⟨?_, ?_⟩
      · exact (N29_11Fin.down_sub_of_down B.line Xl hb).trans
          (N29_11Fin.down_sub_of_up Xl C.line hc)
      · exact (N29_11Fin.up_sub Xl C.line (N29_11Fin.down_sub_of_up Xl C.line hc)).trans
          (N29_11Fin.up_sub_of_down B.line Xl hb)
    rw [eB, eC] at comp ent
    obtain ⟨P, he⟩ := pocket_of hm Pb Pc P0 P1 _ rfl comp g ch e
    refine ⟨_, _, _, b, c, by linarith [Real.pi_pos], Pb, Pc, le, P, he, eB, eC, ?_,
      fun _ => ⟨rfl, hA⟩⟩
    exact leg_start _ _ _ (between_start (near_right sep hA))
  · have o : I.ordered (A, X) := h.1
    have hA : Held I.modulus I.driver A := held A false h.1 rfl poles.1
    have hX : Held I.modulus I.force X := held X true h.1 rfl poles.2
    have low : range (extPath (uc A)) ⊆ closure (downSet (extPath (uc X))) := by
      have q := (o.2.2 0).1.2.2.1
      change range ((I.extendedLine A).translate 0).pos ⊆
        closure (downSet ((I.extendedLine X).translate 0).pos) at q
      rw [pos, pos, lifted_zero, lifted_zero] at q
      exact q
    have high : range (extPath (lifted A 1)) ⊆ closure (upSet (extPath (uc X))) := by
      have q := (o.2.2 0).2.1.2.2.2
      change range ((I.extendedLine A).translate (0 + 1)).pos ⊆
        closure (upSet ((I.extendedLine X).translate 0).pos) at q
      rw [pos, pos, show (0 + 1 : ℤ) = 1 by ring, lifted_zero X] at q
      exact q
    obtain ⟨b, c, h0, Pb, Pc, P0, P1, hb, hc, tB, tC⟩ :=
      legs_second hm sep hA hX o.2.1 low high
    have eB : (I.pieces A true).1.trace = pt '' (b '' Icc 0 1) := tB
    have eC : (I.pieces A true).2.trace = pt '' (c '' Icc 0 1) := tC
    have g : D.U ⊆ pt '' (upSet (extPath (uc A)) ∩ downSet (extPath (lifted A 1))) := by
      have eg : I.gap A true =
          upSet (I.extendedLine A).pos ∩ downSet ((I.extendedLine A).translate 1).pos := rfl
      have z : (I.extendedLine A).pos = extPath (uc A) :=
        IGBlueprint.Piece.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ A
      rwa [eg, pos, z] at gap
    have le : Below (extPath b) (extPath c) := by
      have B := Pb.bank hm
      have C := Pc.bank hm
      have Xl := (hX.cross hm).properLine hm
      refine ⟨?_, ?_⟩
      · exact (N29_11Fin.down_sub_of_down B.line Xl hb).trans
          (N29_11Fin.down_sub_of_up Xl C.line hc)
      · exact (N29_11Fin.up_sub Xl C.line (N29_11Fin.down_sub_of_up Xl C.line hc)).trans
          (N29_11Fin.up_sub_of_down B.line Xl hb)
    rw [eB, eC] at comp ent
    obtain ⟨P, he⟩ := pocket_of hm Pb Pc P0 P1 _ rfl comp g ch e
    refine ⟨_, _, _, b, c, by linarith [Real.pi_pos], Pb, Pc, le, P, he, eB, eC, ?_,
      fun h => absurd h (by simp)⟩
    exact leg_start _ _ _ hA.start

end Helpers
