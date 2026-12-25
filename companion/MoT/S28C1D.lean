import IGBlueprint.Lib.N77_3FinChart
import MoT.S28C1C

/-!
# Piece 28.C1, D: every piece between the walls of the text is a gap between the library walls

`chart_factor`: two extended charts of one region differ by a homeomorphism of the sphere if one of them is a strip chart.
`piece_gap`: the converse of `gap_piece`, with the ends of the piece. `comp_cases`: a component off the walls is outer or a piece.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal

namespace MoT.S28C1

open MoT.For
open IGBlueprint.Lib.N17_3Fin (onSide right_iff left_iff homeo_comp between_iff)
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N17_1Fin (Front)
open IGBlueprint.Lib.N19_4Fin (wal_of)

theorem chart_factor {F G : SphereMap} {U : Region} {x y : Sph} (hF : Extended F half U) (hG : StripChart G U x y)
    (hU : U ⊆ half) : ∃ S : Sph ≃ₜ Sph, MapsTo S (closure half) (closure half) ∧ ∀ z ∈ closure half, F z = G (S z) := by
  obtain ⟨⟨-, hUr, hb, hFc, hFd⟩, hFcl⟩ := id hF
  have hUV : U = pt '' (pt ⁻¹' U) := by
    rw [image_preimage_eq_of_subset]; intro z hz; obtain ⟨w, -, rfl⟩ := hU hz; exact ⟨w, rfl⟩
  have hv : ∀ z ∈ QuantumZipper.H, pt (localCoord F z) = F (pt z) := fun z hz => by
    obtain ⟨w, -, e⟩ := hU (hb.mapsTo ⟨z, hz, rfl⟩)
    show pt (value (F (pt z))) = _
    rw [← e]; rfl
  have hne : ∀ z ∈ QuantumZipper.H, F (pt z) ≠ pole := fun z hz => by rw [← hv z hz]; exact OnePoint.coe_ne_infty _
  have hd : DifferentiableOn ℂ (localCoord F) QuantumZipper.H := fun z hz => (hFd z ⟨z, hz, rfl⟩ (hne z hz)).differentiableWithinAt
  have hbb : BijOn (localCoord F) QuantumZipper.H (pt ⁻¹' U) := by
    refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun w hw => ?_⟩
    · show pt _ ∈ U; rw [hv z hz]; exact hb.mapsTo ⟨z, hz, rfl⟩
    · refine OnePoint.coe_injective (hb.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ ?_)
      show F (pt z) = F (pt w)
      rw [← hv z hz, ← hv w hw, h]
    · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hb.surjOn hw
      exact ⟨z, hz, OnePoint.coe_injective ((hv z hz).trans e)⟩
  obtain ⟨a, b, c, d, hdet, hM⟩ := N17_1Fin.exists_mobius (hUV ▸ hG) hd hbb
  obtain ⟨S, hS⟩ := N25_6Land.mob_homeo hdet
  have hSh : MapsTo S half half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hS z hz]; exact ⟨_, QuantumZipper.CA.realMobius_mem_H hdet hz, rfl⟩
  have hSc : MapsTo S (closure half) (closure half) := hSh.closure S.continuous
  refine ⟨S, hSc, fun z hz => ?_⟩
  have hcl : EqOn F (G ∘ S) (closure half) := by
    refine EqOn.of_subset_closure (s := half) ?_ hFcl (hG.1.1.2.comp S.continuous.continuousOn hSc) subset_closure subset_rfl
    rintro _ ⟨w, hw, rfl⟩
    show F (pt w) = G (S (pt w))
    rw [hS w hw, ← hM w hw, hv w hw]
  exact hcl hz

theorem chart_inj {F G : SphereMap} {U : Region} {x y : Sph} (hF : Extended F half U) (hG : StripChart G U x y)
    (hU : U ⊆ half) : InjOn F (closure half) := by
  obtain ⟨S, h1, h2⟩ := chart_factor hF hG hU
  intro z hz w hw h
  rw [h2 z hz, h2 w hw] at h
  exact S.injective (hG.2 (h1 hz) (h1 hw) h)

variable {L R c : Curve} {C : Chamber} {p : Piece}

theorem swap_union (L R : Curve) : (pair (swap L R) .left).trace ∪ (pair (swap L R) .right).trace = exH '' (R.trace ∪ L.trace) := by
  rw [image_union]
  exact congrArg₂ _ (N6_6Pocket.trace_changeEnds R) (N6_6Pocket.trace_changeEnds L)

/-- A real point of the closure of a piece is on one of the walls. -/
theorem piece_real {A : Side → Curve} (hp : IsPiece half A p) {x : ℝ} (hx : realPt x ∈ closure p.U) :
    realPt x ∈ (A .left).trace ∪ (A .right).trace := by
  have hsub : p.U ⊆ half := by
    obtain ⟨⟨z, -, e⟩, -⟩ := hp; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hn : realPt x ∉ p.U := fun h => (N4_5B.realPt_mem_frontier x).2 (hsub h)
  obtain ⟨⟨-, hF0, hF1⟩, h0, h1, h2, -⟩ := hp.2 .left
  obtain ⟨q, hq, h | ⟨t, rfl⟩⟩ := N77_3Fin.over_real (hp.2 .left).1.1 ⟨hx, hn⟩
  · refine Or.inl ⟨p.b .left, ⟨h0.trans h1.le, h2⟩, ?_⟩
    rw [← hF1, ← h, hq]
  · rcases eq_or_ne t 0 with rfl | ht
    · refine Or.inl ⟨p.a .left, ⟨h0, h1.le.trans h2⟩, ?_⟩
      rw [← hF0, N17_1Fin.pt_zero_real, hq]
    · obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or ht
      obtain ⟨r, hr, rfl⟩ := N47_2Fin.ray_sign hs
      obtain ⟨a0, a1, a2, -, -, a3, a4⟩ := (hp.2 s).2
      have h5 : p.u s r ∈ Ioo (p.a s) (p.b s) := a3 ▸ mem_image_of_mem _ hr
      have h6 : realPt x ∈ (A s).trace := ⟨p.u s r, ⟨a0.trans h5.1.le, h5.2.le.trans a2⟩, by rw [← a4 r hr, hq]⟩
      cases s
      · exact Or.inl h6
      · exact Or.inr h6

theorem inner_comp (h : Front L R c) {J : Set ℝ} {W : Curve} (_ : W.trace ⊆ c.trace) (hs : onSide J c.trace = onSide J W.trace)
    {q : Sph} (hq : q ∈ onSide J W.trace) (hWs : W.trace ⊆ R.trace ∪ L.trace) :
    connectedComponentIn (half \ W.trace) q = connectedComponentIn (half \ (R.trace ∪ L.trace)) q := by
  have hw := wal_of h
  refine Subset.antisymm ?_ (connectedComponentIn_mono _ (sdiff_subset_sdiff_right hWs))
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hq.1) fun r hr => ?_
  have h1 : r ∈ onSide J c.trace := hs ▸ side_comp hq hr
  exact ⟨h1.1.1, fun h2 => h1.1.2 (h2.elim (fun h => hw.right.sub h) fun h => hw.left.sub h)⟩

theorem side_right (h : Front L R c) : onSide (Ioi 0) c.trace = onSide (Ioi 0) R.trace := by
  ext q
  by_cases hq : q ∈ half
  · obtain ⟨z, -, rfl⟩ := hq
    exact right_iff.symm.trans ((Set.ext_iff.1 h.sideR z).trans right_iff)
  · exact iff_of_false (fun h => hq h.1.1) fun h => hq h.1.1

theorem side_left (h : Front L R c) : onSide (Iio 0) c.trace = onSide (Iio 0) L.trace := by
  ext q
  by_cases hq : q ∈ half
  · obtain ⟨z, -, rfl⟩ := hq
    exact left_iff.symm.trans ((Set.ext_iff.1 h.sideL z).trans left_iff)
  · exact iff_of_false (fun h => hq h.1.1) fun h => hq h.1.1

/-- The points of a piece are not outside the walls. -/
theorem piece_mid (h : Front L R c) (hp : IsPiece half (pair (swap L R)) p) :
    ∃ q ∈ half \ (R.trace ∪ L.trace), q ∉ onSide (Ioi 0) R.trace ∧ q ∉ onSide (Iio 0) L.trace ∧
      p.U = exH '' connectedComponentIn (half \ (R.trace ∪ L.trace)) q := by
  have hw := wal_of h
  obtain ⟨⟨z, hz, hU⟩, -⟩ := id hp
  rw [swap_union, ← exH_diff] at hz hU
  obtain ⟨q, hq, rfl⟩ := hz
  have hU' : p.U = exH '' connectedComponentIn (half \ (R.trace ∪ L.trace)) q := by rw [hU, homeo_comp exH hq]
  have key : ∀ {J : Set ℝ} {W : Curve}, (∀ x ∈ J, x ≠ 0) → (∀ x ∈ J, realPt x ∈ W.trace ↔ realPt x ∈ c.trace) → W.trace ⊆ c.trace →
      onSide J c.trace = onSide J W.trace → W.trace ⊆ R.trace ∪ L.trace → q ∉ onSide J W.trace := by
    intro J W hJ hfl hW hs hWs hn
    have e := inner_comp h hW hs hn hWs
    obtain ⟨-, x, hx, hxW, hxc⟩ := hn
    rw [e] at hxc
    have h1 : exH (realPt x) ∈ closure p.U := by rw [hU', ← exH.image_closure]; exact mem_image_of_mem _ hxc
    have h2 : exH (realPt x) = realPt (-x⁻¹) := N6_5.exchange_realPt (hJ x hx)
    rw [h2] at h1
    have h3 := piece_real hp h1
    rw [swap_union, ← h2] at h3
    refine hxW ((hfl x hx).2 ?_)
    exact (exH.injective.mem_set_image.1 h3).elim (fun h => hw.right.sub h) fun h => hw.left.sub h
  exact ⟨q, hq, key (fun x hx => ne_of_gt hx) hw.right.floor hw.right.sub (side_right h) subset_union_left,
    key (fun x hx => ne_of_lt hx) hw.left.floor hw.left.sub (side_left h) subset_union_right, hU'⟩

/-- A gap with given region. -/
theorem gap_of_mid (h : frontierOrder L R c) {q : Sph} (hq : q ∈ half \ (R.trace ∪ L.trace)) (h1 : q ∉ onSide (Ioi 0) R.trace)
    (h2 : q ∉ onSide (Iio 0) L.trace) : ∃ C : Chamber, C.gap L R ∧ C.U = connectedComponentIn (half \ (R.trace ∪ L.trace)) q := by
  obtain ⟨V, hV, e⟩ := between_iff.2 ⟨q, hq, h1, h2, rfl⟩
  obtain ⟨C, ⟨hC, hCU⟩, -⟩ := h.2.2.2.2.2.2.1 V hV
  exact ⟨C, hC, hCU.trans e.symm⟩

/-- **A piece of the text is a gap of the library**, run from the entrance to the exit. -/
theorem piece_gap (h : Front L R c) (hp : IsPiece half (pair (swap L R)) p) : ∃ C : Chamber, C.gap L R ∧ p.U = exH '' C.U ∧
    StripChart p.F p.U (exH C.enter) (exH C.leave) ∧ ∀ s, p.a s = (pair (swap L R) s).firstTime {exH C.enter} ∧
      p.b s = (pair (swap L R) s).firstTime {exH C.leave} := by
  obtain ⟨q, hq, h1, h2, hU⟩ := piece_mid h hp
  obtain ⟨C, hC, hCU⟩ := gap_of_mid h.order hq h1 h2
  have hpU : p.U = exH '' C.U := by rw [hU, hCU]
  obtain ⟨G, hG, -⟩ := gap_chart h.order hC
  have hin : InjOn p.F (closure half) := chart_inj (hp.2 .left).1.1 (hpU ▸ hG) (by
    rw [hpU]; rintro _ ⟨z, hz, rfl⟩; exact N17_2Raw.mapsTo_exchange_half (gap_half hC hz))
  have hne := gap_ne hC
  have hgood : ∀ s, (pair (swap L R) s).Simple := fun s => by
    rw [pair_swap]; exact (N6_5Fin.good_changeEnds (orig_good h.order s)).1
  -- the ends of the piece are common points of the walls
  have hend : ∀ z ∈ closure half, z ∉ half → (∀ s, p.F z ∈ (pair (swap L R) s).trace) → p.F z = exH C.enter ∨ p.F z = exH C.leave := by
    intro z hz hzn hw
    have hfr : p.F z ∈ frontier p.U := by
      rw [(N38_1Fin.frontier_strip ⟨⟨(hp.2 .left).1.1, rfl, rfl⟩, hin⟩).1]
      exact mem_image_of_mem _ ⟨hz, fun h => hzn (interior_subset h)⟩
    rw [hpU, ← exH.image_frontier] at hfr
    obtain ⟨w, hw', e⟩ := hfr
    have hwL : w ∈ L.trace := by
      have := hw .right
      rw [show (pair (swap L R) .right).trace = exH '' L.trace from N6_6Pocket.trace_changeEnds L, ← e] at this
      exact exH.injective.mem_set_image.1 this
    have hwR : w ∈ R.trace := by
      have := hw .left
      rw [show (pair (swap L R) .left).trace = exH '' R.trace from N6_6Pocket.trace_changeEnds R, ← e] at this
      exact exH.injective.mem_set_image.1 this
    rw [← e]
    exact (N47_2Fin.gap_contact h.order hC hne hw' hwL hwR).symm.imp (congrArg _) (congrArg _)
  have ha : ∀ s, p.a s ∈ unitInterval := fun s => by
    obtain ⟨-, a0, a1, a2, -⟩ := hp.2 s; exact ⟨a0, a1.le.trans a2⟩
  have hb : ∀ s, p.b s ∈ unitInterval := fun s => by
    obtain ⟨-, a0, a1, a2, -⟩ := hp.2 s; exact ⟨a0.trans a1.le, a2⟩
  have hz0 : pt 0 ∉ half := by rw [N17_1Fin.pt_zero_real]; exact (N4_5B.realPt_mem_frontier 0).2
  have h0 := hend (pt 0) N17_2Chart.pt_zero_mem hz0 fun s => ⟨p.a s, ha s, (hp.2 s).1.2.1.symm⟩
  have h1' := hend pole N17_2Chart.pole_mem N17_2Comp.pole_not_mem_half fun s => ⟨p.b s, hb s, (hp.2 s).1.2.2.symm⟩
  have hdiff : p.F (pt 0) ≠ p.F pole := fun e =>
    OnePoint.coe_ne_infty (0 : ℂ) (hin N17_2Chart.pt_zero_mem N17_2Chart.pole_mem e)
  have hpr := fun s => (arc_ex (orig_good h.order s) (orig_prec hC s) hne).1
  have hrun : ∀ s {t : ℝ} {z : Sph}, t ∈ unitInterval → (pair (swap L R) s).run t = z → t = (pair (swap L R) s).firstTime {z} :=
    fun s t z ht e => by rw [← e, N15_1.firstTime_run (hgood s) ht]
  have hord : p.F (pt 0) = exH C.enter ∧ p.F pole = exH C.leave := by
    rcases h0 with h0 | h0
    · exact ⟨h0, h1'.resolve_left fun e => hdiff (h0.trans e.symm)⟩
    · exfalso
      have h3 := h1'.resolve_right fun e => hdiff (h0.trans e.symm)
      have h4 := hpr .left
      rw [← pair_swap] at h4
      have h5 := hrun .left (ha .left) ((hp.2 .left).1.2.1.symm.trans h0)
      have h6 := hrun .left (hb .left) ((hp.2 .left).1.2.2.symm.trans h3)
      have h7 := (hp.2 .left).2.2.1
      rw [h5, h6] at h7
      exact absurd h4.2.2 (not_le.2 h7)
  refine ⟨C, hC, hpU, ⟨⟨(hp.2 .left).1.1, hord⟩, hin⟩, fun s => ⟨?_, ?_⟩⟩
  · exact hrun s (ha s) ((hp.2 s).1.2.1.symm.trans hord.1)
  · exact hrun s (hb s) ((hp.2 s).1.2.2.symm.trans hord.2)

/-- **A component off the walls lies outside one of them, or it is a piece.** -/
theorem comp_cases (h : Front L R (c.map exchange)) {U : Region}
    (hU : IsComp (half \ ((pair (swap L R) .left).trace ∪ (pair (swap L R) .right).trace)) U) :
    (∃ s, Outer c s U) ∨ ∃ p, IsPiece half (pair (swap L R)) p ∧ p.U = U := by
  have hw := wal_of h
  obtain ⟨z, hz, hU⟩ := hU
  rw [swap_union, ← exH_diff] at hz hU
  obtain ⟨q, hq, rfl⟩ := hz
  have hU' : U = exH '' connectedComponentIn (half \ (R.trace ∪ L.trace)) q := by rw [hU, homeo_comp exH hq]
  have key : ∀ (s : Side) (W : Curve), IsWall c s (changeEnds W) → W.trace ⊆ (c.map exchange).trace →
      onSide s.opp.ray (c.map exchange).trace = onSide s.opp.ray W.trace → W.trace ⊆ R.trace ∪ L.trace →
      q ∈ onSide s.opp.ray W.trace → Outer c s U := by
    intro s W h1 h2 h3 h4 h5
    rw [← h1.2.2.2 U, outer_iff]
    have h6 := side_ex h5
    rw [opp_opp] at h6
    have h7 : (changeEnds W).trace = exH '' W.trace := N6_6Pocket.trace_changeEnds W
    refine ⟨exH q, by rw [h7]; exact h6, ?_⟩
    rw [h7, ← exH_diff, ← homeo_comp exH h5.1, inner_comp h h2 h3 h5 h4, hU']
  by_cases h1 : q ∈ onSide (Ioi 0) R.trace
  · refine Or.inl ⟨.left, key .left R (isWall_left h) hw.right.sub ?_ subset_union_left ?_⟩
    · show onSide Side.right.ray _ = onSide Side.right.ray _
      rw [ray_right]; exact side_right h
    · show q ∈ onSide Side.right.ray _
      rw [ray_right]; exact h1
  by_cases h2 : q ∈ onSide (Iio 0) L.trace
  · refine Or.inl ⟨.right, key .right L (isWall_right h) hw.left.sub ?_ subset_union_right ?_⟩
    · show onSide Side.left.ray _ = onSide Side.left.ray _
      rw [ray_left]; exact side_left h
    · show q ∈ onSide Side.left.ray _
      rw [ray_left]; exact h2
  obtain ⟨C, hC, hCU⟩ := gap_of_mid h.order hq h1 h2
  obtain ⟨p, hp, hpU⟩ := gap_piece h.order hC
  exact Or.inr ⟨p, hp, by rw [hpU, hCU, hU']⟩

end MoT.S28C1
