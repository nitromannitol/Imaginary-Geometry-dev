import IGBlueprint.Lib.N11_4SqaPck

/-! # Node 11.4, shutting a gate: the cap and the core

`Lg.two_sides`: the middle line cuts the half plane into two parts. `Lg.pole_cap`: a gate which hides `∞` has `∞` in its cap. `Pk.exists_core`: the chart of the
part before the middle line in the new chart. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not half_cases half_conn Inv_spec)
open IGBlueprint.Lib.N14_1FinTrcLst (real_inj real_pole real_zero)
open IGBlueprint.Lib.N11_4Sqb (strip strip_sub front_pt)
open IGBlueprint.Lib.N9_3Fin (Cht)

theorem rc_eq : rCenter = ⟨0, 1/2⟩ := by apply Complex.ext <;> simp [rCenter]

theorem rc_one : 1 + rCenter = ⟨1, 1/2⟩ := by rw [rc_eq]; apply Complex.ext <;> simp

variable {far : Bool} {δ : ℝ} {d : ChordData} {g : ℂ → Sph} {G : Gate} {ψ : SphereMap} {S : Set ℝ} {h : ℝ → ℝ} {w' : Word}

theorem Lg.two_sides (L : Lg G) {q : Sph} (hq : q ∈ half \ G '' arc 0) :
    q ∈ Fr G ∨ q ∈ connectedComponentIn (half \ G '' arc 0) (G ⟨1, 1/2⟩) := by
  have : LocallyConnectedSpace Sph := inferInstance
  have hK := L.arcK four_zero
  set C := connectedComponentIn (half \ G '' arc 0) q with hC
  have oC : IsOpen C := (halfK_open hK).connectedComponentIn
  have qC : q ∈ C := mem_connectedComponentIn hq
  obtain ⟨p, hp1, hp2, hp3⟩ : ∃ p, p ∈ closure C ∧ p ∈ half ∧ p ∉ C := by
    by_contra! hcon
    have h1 : half ⊆ C := conn_half.subset_of_closure_inter_subset oC ⟨q, hq.1, qC⟩ fun p hp => hcon p hp.1 hp.2
    exact (connectedComponentIn_subset _ _ (h1 (L.up ⟨0, 1/2⟩ ⟨four_zero, by norm_num⟩))).2 (mid_arc 0)
  obtain ⟨t, ht, rfl⟩ := (comp_cl hK q ⟨hp1, hp2⟩).resolve_left hp3
  have ts := L.half_im (arc_long four_zero ht) hp2
  have tr : t ∈ rect := ⟨by rw [ht.1]; norm_num, ts.2⟩
  have oG := open_rect (L.cont.mono rect_sub_long) (L.inj.mono rect_sub_long) fun z hz => L.up z (rect_strip hz)
  obtain ⟨_, ⟨s, hs, rfl⟩, hsC⟩ := mem_closure_iff.1 hp1 _ oG ⟨t, tr, rfl⟩
  have e : C = connectedComponentIn (half \ G '' arc 0) (G s) := connectedComponentIn_eq hsC
  rcases lt_trichotomy s.re 0 with k | k | k
  · left
    have h1 := L.lo (rect_strip hs) k
    have h2 : Fr G = connectedComponentIn (half \ G '' arc 0) (G s) := connectedComponentIn_eq h1
    rw [h2, ← e]; exact qC
  · exact absurd ⟨s, ⟨k, hs.2.1.le, hs.2.2.le⟩, rfl⟩ (connectedComponentIn_subset _ _ hsC).2
  · right
    have h1 : G s ∈ connectedComponentIn (half \ G '' arc 0) (G ⟨1, 1/2⟩) :=
      (N11_4Sqa.hi_conn.image G (L.cont.mono fun _ h => strip_sub h.1)).subset_connectedComponentIn ⟨_, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, rfl⟩
        (off_arc L.inj (arc_long four_zero) (fun _ h => strip_sub h.1) (fun _ h => h.2.ne') fun _ h => L.up _ h.1) ⟨s, ⟨rect_strip hs, k⟩, rfl⟩
    rw [connectedComponentIn_eq h1, ← e]; exact qC

/-- **A gate which hides `∞` has `∞` in its cap.** -/
theorem Lg.pole_cap (L : Lg G) (hn : pole ∉ closure (Fr G)) : pole ∈ connectedComponentIn (closure half \ G '' arc 0) (G ⟨1, 1/2⟩) := by
  set C := connectedComponentIn (half \ G '' arc 0) (G ⟨1, 1/2⟩) with hC
  have hp : pole ∉ G '' arc 0 := fun h => L.pole_not (image_mono (arc_long four_zero) h)
  have m : G ⟨1, 1/2⟩ ∈ half \ G '' arc 0 := off_arc L.inj (arc_long four_zero) (B := {z ∈ strip | 0 < z.re}) (fun _ h => strip_sub h.1)
    (fun _ h => h.2.ne') (fun _ h => L.up _ h.1) ⟨_, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, rfl⟩
  have pC : pole ∈ closure C := by
    refine mem_closure_iff.2 fun O hO hpO => ?_
    obtain ⟨q, hq, hqh⟩ := mem_closure_iff.1 N4_5.pole_mem_closure_half (O ∩ ((closure (Fr G))ᶜ ∩ (G '' arc 0)ᶜ))
      (hO.inter (isClosed_closure.isOpen_compl.inter (L.arcK four_zero).isOpen_compl)) ⟨hpO, hn, hp⟩
    exact ⟨q, hq.1, (L.two_sides ⟨hqh, hq.2.2⟩).resolve_left fun k => hq.2.1 (subset_closure k)⟩
  have h1 : IsPreconnected (insert pole C) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
    (insert_subset pC subset_closure)
  refine h1.subset_connectedComponentIn (.inr (mem_connectedComponentIn m)) ?_ (.inl rfl)
  rintro q (rfl | hq)
  · exact ⟨N4_5.pole_mem_closure_half, hp⟩
  · have := connectedComponentIn_subset _ _ hq
    exact ⟨subset_closure this.1, this.2⟩

/-- **The core in the new chart.** -/
theorem Pk.exists_core (P : Pk far δ d g G ψ S h w') {a b : ℝ} (ha : G ⟨0, 0⟩ = realPt a) (hb : G ⟨0, 1⟩ = realPt b) (hF : far = false → 0 < a * b)
    (hT : far = true → a * b < 0) : ∃ χ S' h', Sd far (bk ψ G '' arc 0) (bk ψ G ⟨0, 1/2⟩) χ S' h' ∧ ψ '' (χ '' half) = Fr G ∧
      ∃ p : ℂ, ‖p‖ = 1 ∧ 0 < p.im ∧ χ (pt p) = bk ψ G ⟨-1, 1/2⟩ := by
  have L := P.L
  have al := arc_long four_zero
  have m0 : (⟨0, 0⟩ : ℂ) ∈ long := ⟨by norm_num, by norm_num⟩
  have m1 : (⟨0, 1⟩ : ℂ) ∈ long := ⟨by norm_num, by norm_num⟩
  have ne : ∀ {c : ℝ}, (⟨0, c⟩ : ℂ) ≠ ⟨4, 1/2⟩ := fun k => by have := congrArg Complex.re k; norm_num at this
  obtain ⟨a', ha'⟩ := P.bk_real m0 (.inl rfl) ne
  obtain ⟨b', hb'⟩ := P.bk_real m1 (.inr (.inl rfl)) ne
  have nz : ∀ {z : ℂ} {v : ℝ}, z ∈ long → G z = realPt v → v ≠ 0 := fun {z v} hz e k => L.zero_not ⟨z, hz, by rw [e, k, real_zero]⟩
  have sa : 0 < a' * a := P.H.sign (by rw [← ha', P.bk_eq m0, ha]) (nz m0 ha)
  have sb : 0 < b' * b := P.H.sign (by rw [← hb', P.bk_eq m1, hb]) (nz m1 hb)
  have sab : 0 < (a' * b') * (a * b) := by nlinarith [mul_pos sa sb]
  have cK : IsClosed (bk ψ G '' arc 0) := arc_closed (P.bk_cont.mono al)
  obtain ⟨χ, S', h', H'⟩ := side_arc (far := far) (P.bk_cont.mono al) (P.bk_inj.mono al) (fun t ht => P.bk_up ⟨by norm_num, ht⟩) ha' hb'
    (fun e => pos_of_mul_pos_left sab (hF e).le) fun e => by
      have := hT e
      by_contra k
      nlinarith [mul_nonneg (not_lt.1 k) (neg_nonneg.2 this.le)]
  -- the part before the middle line in the new chart
  have inv := Inv_spec P.H.cht
  have hsub : Fr G ⊆ ψ '' half := by rw [P.wide]; exact subset_union_left
  have back : ∀ q ∈ Fr G, InverseOn ψ (closure half) q ∈ half \ bk ψ G '' arc 0 := fun q hq => by
    obtain ⟨p, hp, e⟩ := hsub hq
    have h1 := inv.2 q ⟨p, subset_closure hp, e⟩
    refine ⟨by rw [P.H.cht.inj h1.1 (subset_closure hp) (h1.2.trans e.symm)]; exact hp, ?_⟩
    rintro ⟨t, ht, k⟩
    have h2 : G t = q := by rw [← P.bk_eq (al ht), k, h1.2]
    exact (connectedComponentIn_subset _ _ hq).2 ⟨t, ht, h2⟩
  have z0 : pt 0 ∉ bk ψ G '' arc 0 := by
    rintro ⟨t, ht, k⟩
    exact L.zero_not ⟨t, al ht, by rw [← P.bk_eq (al ht), k, P.H.zero]⟩
  have zi : InverseOn ψ (closure half) (pt 0) = pt 0 := by
    have h1 := inv.2 (pt 0) ⟨pt 0, zero_mem_closure_half, P.H.zero⟩
    exact P.H.cht.inj h1.1 zero_mem_closure_half (h1.2.trans P.H.zero.symm)
  have cinv : ContinuousOn (InverseOn ψ (closure half)) (Fr G) := inv.1.mono (hsub.trans (image_mono subset_closure))
  have hF' : InverseOn ψ (closure half) '' Fr G ⊆ χ '' half := by
    refine H'.touch (mid_arc 0) cK z0 (isPreconnected_connectedComponentIn.image _ cinv) (by rintro _ ⟨q, hq, rfl⟩; exact back q hq) ?_
    have h1 : ContinuousWithinAt (InverseOn ψ (closure half)) (Fr G) (pt 0) :=
      (inv.1 (pt 0) ⟨pt 0, zero_mem_closure_half, P.H.zero⟩).mono (hsub.trans (image_mono subset_closure))
    have h2 := h1.mem_closure_image P.near
    rwa [zi] at h2
  have m2 : bk ψ G ⟨-1, 1/2⟩ ∈ χ '' half := hF' ⟨_, mem_connectedComponentIn L.start, rfl⟩
  have key : ψ '' (χ '' half) = Fr G := by
    refine Subset.antisymm ?_ fun q hq => ⟨_, hF' ⟨q, hq, rfl⟩, (inv.2 q (image_mono subset_closure (hsub hq))).2⟩
    refine ((img_conn H'.cht).image ψ (P.H.cht.cont.mono (H'.cht.up.image_subset.trans subset_closure))).subset_connectedComponentIn
      ⟨_, m2, P.bk_eq (strip_sub front_pt)⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    have ph : p ∈ half := H'.cht.up.image_subset hp
    refine ⟨P.H.cht.up ph, ?_⟩
    rintro ⟨t, ht, k⟩
    have h1 : bk ψ G t = p := P.H.cht.inj (P.bk_cl (al ht)) (subset_closure ph) (by rw [P.bk_eq (al ht), k])
    exact disjoint_left.1 H'.off hp ⟨t, ht, h1⟩
  obtain ⟨χ', h'', H'', e1, p, p1, p2, p3⟩ := H'.norm m2
  exact ⟨χ', S', h'', H'', by rw [e1]; exact key, p, p1, p2, p3⟩

end IGBlueprint.Lib.N11_4Sqa
