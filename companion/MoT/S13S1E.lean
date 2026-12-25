import MoT.S13S1C
import MoT.S13S1D

/-!
# 13.S1, part E: the two sectors at the ray `y` in the components of the ray `c`

`c`, `y` are two rays, `y` on the side `s` of `c`. `nested_near`: the sector between `c` and `y`. `nested_far`: the sector between `y` and the real ray `s`.
That a component of such a sector lies in a component of `c` on the side `s` and not on the other one: else its whole boundary would be
on the simple arc `c`, which does not separate the sphere (`no_region`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good clk entry_eq exit_eq contact_order left_contacts)
open IGBlueprint.Lib.N6_6Region (closed_cases dom_in dom_region dom_closed half_near base_closure region_eq)

namespace MoT.S13S1

open MoT.Sk13 MoT.S13C0 MoT.S12E1 MoT.S13C1

variable {c y : Curve} {s : Side} {P Q : Piece} {A : Side → Curve} {A' : Piece → Side → Curve}

theorem side_cases (s σ : Side) : σ = s ∨ σ = s.opp := by cases s <;> cases σ <;> simp [Side.opp]

theorem opp_ne (s : Side) : s.opp ≠ s := by cases s <;> simp [Side.opp]

theorem mem_walls {z : Sph} (s : Side) : z ∈ (A .left).trace ∪ (A .right).trace ↔ z ∈ (A s).trace ∨ z ∈ (A s.opp).trace := by
  cases s
  · exact Iff.rfl
  · exact or_comm

/-- A region of the half-plane has a boundary point off a given simple arc. -/
theorem no_region (hc : Good c) {U : Region} (hU : IsRegion U) (hh : U ⊆ half) (hd : Disjoint U c.trace) (hf : frontier U ⊆ c.trace) :
    False := by
  obtain ⟨z, hz, e⟩ := N30_1DiskFiber.isComp_compl_of_frontier_subset hU hd hf
  have h0 : IsPreconnected (c.trace)ᶜ := (N74_1Full.isConnected_compl_trace hc.1).isPreconnected
  replace e : U = (c.trace)ᶜ :=
    e.trans ((connectedComponentIn_subset _ _).antisymm (h0.subset_connectedComponentIn hz Subset.rfl))
  have ho : IsOpen (pt '' {w : ℂ | w.im < 0}) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
  have hd2 : Disjoint half (pt '' {w : ℂ | w.im < 0}) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e'⟩
    obtain rfl := OnePoint.coe_injective e'
    exact lt_asymm (show 0 < w'.im from hw) hw'
  have hm : pt (-Complex.I) ∈ pt '' {w : ℂ | w.im < 0} := ⟨_, by simp, rfl⟩
  have h1 : pt (-Complex.I) ∈ U := e ▸ fun h => disjoint_left.1 (hd2.closure_left ho) (hc.2.2.2 h) hm
  exact disjoint_left.1 hd2 (hh h1) hm

/-- A curve on the side `s` meets the closed components on the other side only on `c`. -/
theorem wrong_side (hc : Good c) (h : Pasted c y s) {q : Pocket} (hq : q.ofChord c) (hne : q.side ≠ s) {z : Sph} (hz : z ∈ y.trace)
    (hcl : z ∈ closure (onSphere q.dom)) : z ∈ c.trace := by
  by_contra hn
  obtain ⟨U, ho, hzU, hsub⟩ : ∃ U : Region, IsOpen U ∧ z ∈ U ∧ U ∩ half ⊆ onSphere q.dom := by
    rcases closed_cases hq hcl with h | h | ⟨t, -, rfl⟩
    · exact ⟨_, (dom_region hq).1, h, inter_subset_left⟩
    · obtain ⟨t, -, rfl⟩ := hq.2.2.2.2.2.1 h
      exact half_near (dom_region hq).1 (dom_closed hq) hn hcl ((dom_in hq).trans sdiff_subset)
    · exact (hn (N9_8.run_mem_trace c t)).elim
  obtain ⟨w, hwU, hw⟩ := mem_closure_iff.1 (h.2.2.2.2.2 hz) U ho hzU
  obtain ⟨r, hr, hw⟩ := mem_iUnion₂.1 hw
  obtain ⟨a, haU, ha⟩ := mem_closure_iff.1 ((h.2.2.2.1 r hr.1 hr.2).2 hw) U ho hwU
  have hd := region_eq (dom_region hq) (dom_region hr.1) (dom_in hq) (dom_in hr.1) (dom_closed hq) (dom_closed hr.1)
    ⟨a, hsub ⟨haU, (dom_in hr.1 ha).1⟩, ha⟩
  exact hne ((S12G.same_pocket hc hq hr.1
    (SetLike.coe_injective (OnePoint.coe_injective.image_injective hd))).1.trans hr.2)

/-- The real ray `s` meets the closed components on the other side only on `c`. -/
theorem ray_side (hc : Good c) {q : Pocket} (hq : q.ofChord c) (hne : q.side ≠ s) {z : Sph} (hz : z ∈ (rayCurve s).trace)
    (hcl : z ∈ closure (onSphere q.dom)) : z ∈ c.trace := by
  obtain ⟨t, ht, rfl⟩ := hz
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [ray_zero, ← hc.2.1]; exact N9_8.run_mem_trace c 0
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [ray_one, ← hc.2.2.1]; exact N9_8.run_mem_trace c 1
  obtain ⟨x, hx, e⟩ : (rayCurve s).run t ∈ s.physicalRay := ray_open s ▸ mem_image_of_mem _ ⟨h0, h1⟩
  rcases closed_cases hq hcl with h | h | ⟨r, -, h⟩
  · exact (S12G.shore_not_half (ray_mem_shore s ht) (dom_in hq h).1).elim
  · obtain ⟨x', hx', e'⟩ := hq.2.2.2.2.2.1 h
    have : x' = x := N4_5D.realPt_inj (e'.trans e.symm)
    exact (hne (N14_1.side_eq_of_ray (this ▸ hx') hx)).elim
  · rw [← h]; exact N9_8.run_mem_trace c r

/-- A region off `c`, bounded by `c`, by a curve on the side `s` and by the real ray `s`, lies in a component on the side `s`. -/
theorem inside (hc : Good c) (h : Pasted c y s) {U : Region} (hU : IsRegion U) (hh : U ⊆ half) (hd : Disjoint U c.trace)
    (hf : ∀ z ∈ frontier U, z ∈ c.trace ∨ z ∈ y.trace ∨ z ∈ (rayCurve s).trace) : ∃ P, Host c s P ∧ U ⊆ P.U := by
  obtain ⟨z, hz⟩ := hU.2.nonempty
  have hsub : U ⊆ connectedComponentIn (half \ c.trace) z :=
    hU.2.isPreconnected.subset_connectedComponentIn hz fun w hw => ⟨hh hw, disjoint_left.1 hd hw⟩
  obtain ⟨σ, ⟨P, hP, e⟩, -⟩ := comp_side hc ⟨z, ⟨hh hz, disjoint_left.1 hd hz⟩, rfl⟩
  rw [← e] at hsub
  rcases side_cases s σ with rfl | rfl
  · exact ⟨P, hP, hsub⟩
  · exfalso
    obtain ⟨q, hq, hs, e1, -⟩ := piece_pocket_times hc hP
    have hne : q.side ≠ s := hs ▸ opp_ne s
    refine no_region hc hU hh hd fun w hw => ?_
    have hcl : w ∈ closure (onSphere q.dom) := closure_mono (e1 ▸ hsub) (frontier_subset_closure hw)
    rcases hf w hw with h1 | h1 | h1
    exacts [h1, wrong_side hc h hq hne h1 hcl, ray_side hc hq hne h1 hcl]

/-- The marks of `P` as marks of a pocket. -/
theorem Host.pocket (hc : Good c) (hP : Host c s P) : ∃ q : Pocket, q.ofChord c ∧ q.side = s ∧ onSphere q.dom = P.U ∧
    q.first = P.a s.opp ∧ q.last = P.b s.opp ∧ P.F (pt 0) = q.entry ∧ P.F pole = q.exit := by
  obtain ⟨q, hq, hs, hU, h1, h2⟩ := piece_pocket_times hc hP
  exact ⟨q, hq, hs, hU, h1, h2, by rw [entry_eq hq, h1]; exact hP.on_chord.1.2.1, by rw [exit_eq hq, h2]; exact hP.on_chord.1.2.2⟩

theorem Host.apart (hc : Good c) (hP : Host c s P) (hQ : Host c s Q) (h : P.U ≠ Q.U) : P.b s.opp ≤ Q.a s.opp ∨ Q.b s.opp ≤ P.a s.opp := by
  obtain ⟨q, hq, hs, hU, h1, h2, -⟩ := hP.pocket hc
  obtain ⟨q', hq', hs', hU', h1', h2', -⟩ := hQ.pocket hc
  have := S12G.apart_pockets hc hq hq' (hs.trans hs'.symm) fun e => h (by rw [← hU, ← hU', e])
  rwa [h1, h2, h1', h2'] at this

/-- Earlier on `c` is earlier on the real ray `s`. -/
theorem Host.gap_ray (hc : Good c) (hP : Host c s P) (hQ : Host c s Q) (h : P.b s.opp ≤ Q.a s.opp) : P.b s ≤ Q.a s := by
  obtain ⟨q, hq, hs, -, -, h2, -⟩ := hP.pocket hc
  obtain ⟨q', hq', hs', -, h1', -⟩ := hQ.pocket hc
  have := (contact_order hc).monotoneOn (left_contacts hq hs).2 (left_contacts hq' hs').1 (by rw [h2, h1']; exact h)
  simp only [Function.comp_apply] at this
  rw [h2, h1', ← hP.ends.2, ← hQ.ends.1] at this
  exact ((ray_height s).le_iff_le (hP.times s).2.1 (hQ.times s).1).1 this

theorem Host.gap (hc : Good c) (hP : Host c s P) (hQ : Host c s Q) (h : P.b s.opp ≤ Q.a s.opp) (σ : Side) : P.b σ ≤ Q.a σ := by
  rcases side_cases s σ with rfl | rfl
  exacts [hP.gap_ray hc hQ h, h]

theorem Host.gap_branch (hc : Good c) (hy : Pasted c y s) (hP : Host c s P) (hQ : Host c s Q) (h : P.b s.opp ≤ Q.a s.opp) :
    clk y (P.F pole) ≤ clk y (Q.F (pt 0)) := by
  obtain ⟨q, hq, hs, -, -, h2, -, e⟩ := hP.pocket hc
  obtain ⟨q', hq', hs', -, h1', -, e', -⟩ := hQ.pocket hc
  rw [e, e']
  exact (hy.2.2.2.2.1 q q' hq hs hq' hs' (by rw [h2, h1']; exact h)).2.2

theorem nested_of (hc : Good c) (lo hi : Piece → Side → ℝ)
    (arcs : ∀ P, Host c s P → ∀ σ, Arc P.F P.U (A' P σ) (A σ) (lo P σ) (hi P σ))
    (gap : ∀ P Q, Host c s P → Host c s Q → P.b s.opp ≤ Q.a s.opp → ∀ σ, hi P σ ≤ lo Q σ)
    (hin : ∀ p, IsPiece half A p → ∃ P, Host c s P ∧ p.U ⊆ P.U) : Nested (walls (sideOf s) fun _ : Fin 1 => c) A A' where
  inside := hin
  inj P hP := (Host.strip hc hP).2
  up P p' hP hp' := up (Host.strip hc hP) (piece_sub hP) (arcs P hP) hp'
  down P hP := by
    obtain ⟨D, h1, h2⟩ := exists_down (Host.strip hc hP) (piece_sub hP) (arcs P hP)
    exact ⟨D, fun p hp hU => ⟨(h1 p hp hU).1, (h1 p hp hU).2.1, (h1 p hp hU).2.2.1⟩, fun p p' hp hp' hU hU' => h2 p p' hp hp' hU hU' .left⟩
  order P Q p r hP hQ hp hr hU hU' hne := by
    have key : ∀ {P p}, Host c s P → IsPiece half A p → p.U ⊆ P.U → p.a .left ∈ Ico (lo P .left) (hi P .left) := fun {P p} hP hp hU => by
      obtain ⟨D, h1, -⟩ := exists_down (Host.strip hc hP) (piece_sub hP) (arcs P hP)
      exact (h1 p hp hU).2.2.2 .left
    have k1 := key hP hp hU
    have k2 := key hQ hr hU'
    rcases Host.apart hc hP hQ hne with h | h
    · exact iff_of_true (k1.2.trans_le ((gap P Q hP hQ h .left).trans k2.1))
        ((Host.times hP .left).2.2.trans_le (Host.gap hc hP hQ h .left))
    · exact iff_of_false (k2.2.trans_le ((gap Q P hQ hP h .left).trans k1.1)).not_gt
        ((Host.times hQ .left).2.2.trans_le (Host.gap hc hQ hP h .left)).not_gt

theorem piece_region {p : Piece} (hp : IsPiece half A p) : IsRegion p.U := (hp.2 .left).1.1.1.2.1

theorem piece_off {p : Piece} (hp : IsPiece half A p) (σ : Side) : Disjoint p.U (A σ).trace := by
  refine disjoint_left.2 fun z hz h => ?_
  obtain ⟨w, -, e⟩ := hp.1
  have := (connectedComponentIn_subset _ _ (e ▸ hz)).2
  cases σ
  exacts [this (Or.inl h), this (Or.inr h)]

/-- **The sector between the two rays.** -/
theorem nested_near (hc : Good c) (hy : Pasted c y s) (h1 : A s = y) (h2 : A s.opp = c) (h3 : ∀ P, A' P s = Piece.branch P y)
    (h4 : ∀ P, A' P s.opp = rayCurve s.opp) : Nested (walls (sideOf s) fun _ : Fin 1 => c) A A' := by
  refine nested_of hc (fun P σ => if σ = s then clk y (P.F (pt 0)) else P.a σ) (fun P σ => if σ = s then clk y (P.F pole) else P.b σ)
    (fun P hP σ => ?_) (fun P Q hP hQ h σ => ?_) fun p hp => ?_
  · rcases side_cases s σ with rfl | rfl
    · simp only [ite_true, h1, h3]; exact hP.arc_branch hc hy
    · simp only [ite_eq_right (opp_ne s), h2, h4]; exact hP.arc_chord hc
  · rcases side_cases s σ with rfl | rfl
    · simp only [ite_true]; exact hP.gap_branch hc hy hQ h
    · simp only [ite_eq_right (opp_ne s)]; exact h
  · refine inside hc hy (piece_region hp) (piece_sub hp) (h2 ▸ piece_off hp s.opp) fun z hz => ?_
    have := (mem_walls s).1 (frontier_piece hp hz)
    rw [h1, h2] at this
    tauto

/-- **The sector beyond the ray `y`.** -/
theorem nested_far (hc : Good c) (hy : Pasted c y s) (hc' : Pasted y c s.opp) (h1 : A s = rayCurve s) (h2 : A s.opp = y)
    (h3 : ∀ P, A' P s = rayCurve s) (h4 : ∀ P, A' P s.opp = Piece.branch P y) : Nested (walls (sideOf s) fun _ : Fin 1 => c) A A' := by
  refine nested_of hc (fun P σ => if σ = s then P.a σ else clk y (P.F (pt 0))) (fun P σ => if σ = s then P.b σ else clk y (P.F pole))
    (fun P hP σ => ?_) (fun P Q hP hQ h σ => ?_) fun p hp => ?_
  · rcases side_cases s σ with rfl | rfl
    · simp only [ite_true, h1, h3]; exact hP.arc_ray hc
    · simp only [ite_eq_right (opp_ne s), h2, h4]; exact hP.arc_branch hc hy
  · rcases side_cases s σ with rfl | rfl
    · simp only [ite_true]; exact hP.gap_ray hc hQ h
    · simp only [ite_eq_right (opp_ne s)]; exact hP.gap_branch hc hy hQ h
  · have hyg := N5_3Fin.good_pasted hy
    have e : A = walls (sideOf s) fun _ : Fin 1 => y := funext fun σ => by
      rcases side_cases s σ with rfl | rfl
      · rw [h1, wall_out]
      · rw [h2, wall_in]
    have hp' : Host y s p := by rw [e] at hp; exact hp
    obtain ⟨q, hq, hs, hU, -⟩ := piece_pocket_times hyg hp'
    refine inside hc hy (piece_region hp) (piece_sub hp) ?_ fun z hz => ?_
    · refine disjoint_left.2 fun z hz h => ?_
      rw [← hU] at hz
      exact (dom_in hq hz).2 (wrong_side hyg hc' hq (hs ▸ (opp_ne s).symm) h (subset_closure hz))
    · have := (mem_walls s).1 (frontier_piece hp hz)
      rw [h1, h2] at this
      tauto

end MoT.S13S1
