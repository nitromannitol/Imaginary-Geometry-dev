import IGBlueprint.Lib.N11_4LrsAlg
import IGBlueprint.Lib.N11_4LrsExi

/-!
# Node 11.4, the room clause for the labels: one side

`Skin e o X K`: the central arcs `K` and the patches of the label `X` but the last, moved by `o`; with the box it hugs the chord which uses the label.
`side_room`: a face of the middle box is joined to the far levels off the levels beyond `7L`, the skin of the middle, and a closed set `Z` which the chord
and the box of the middle miss.  Janiszewski's theorem for the skin of the middle and `Z`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Lrs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA IGBlueprint.Lib.N11_4Geo

/-- The central arcs and the patches but the last. -/
def Skin (e : End) (o : ℝ) (X : ArcLabel) (K : Set Curve) : Set Sph :=
  movedArcs e o K ∪ ⋃ k ∈ Iio (X.broad.n - 1), patchAt e o X.broad k

theorem movedArcs_eq (e : End) (o : ℝ) (K : Set Curve) : movedArcs e o K = dilation (Real.exp (e.sign * o)) '' spread K := by
  unfold movedArcs spread
  rw [image_iUnion₂]
  exact iUnion₂_congr fun x _ => trace_movedTo e o x

/-- The box and the skin hug the chord which uses the label. -/
theorem hugs_skin {ρ L D o : ℝ} {e : End} {X : ArcLabel} {F : BoxData} {K : Set Curve} {c : Curve} (ht : TightOne ρ L e X F K {X.broad})
    (hu : Uses X e (moveHeight (e.sign * (D + o)) c)) :
    Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + o)) c (closure (boxAt e o X.B ∪ Skin e o X K)) := by
  obtain ⟨h1, h2, h3⟩ := held ht hu
  have fr : e.sign * D + e.sign * o = e.sign * (D + o) := (mul_add _ _ _).symm
  refine Hugs.closure ?_
  rintro z (hz | hz | hz)
  · exact h2.frame _ _ fr z hz
  · obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 hz
    rw [trace_movedTo] at hz
    exact (h1 x hx).frame _ _ fr z hz
  · obtain ⟨k, hk, hz⟩ := mem_iUnion₂.1 hz
    have hk' : k < X.broad.n - 1 := hk
    exact ((h3 _ rfl k (by omega)).mono subset_closure).frame _ _ fr z hz

/-- What hugs a chord does not reach the far levels. -/
theorem hugs_low {ρ L D o : ℝ} {e : End} {c : Curve} {S : Set Sph} (hL : 1 ≤ L) (o0 : 0 ≤ o)
    (h : Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + o)) c S) : ∀ q ∈ S, ¬ high (32 * L) (e.turn q) := by
  intro q hq hh
  obtain ⟨w, w', h1, h2, h3, -⟩ := h q hq
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, q = pt z := by
    refine exists_pt fun h4 => ?_
    rw [h4] at h1
    exact OnePoint.infty_ne_coe _ h1
  have e1 : (Real.exp (e.sign * D) : ℂ) * z = w := OnePoint.coe_injective h1
  have z0 : z ≠ 0 := fun h4 => h2 (by rw [← e1, h4, mul_zero])
  rw [← e1, log_dil z0] at h3
  obtain ⟨h5, h6⟩ := abs_le.1 h3
  cases e
  · rcases hh with h7 | ⟨-, h7⟩
    · exact OnePoint.coe_ne_infty _ h7
    · change 32 * L < Real.log ‖z‖ at h7
      simp only [End.sign] at h5 h6; linarith
  · have h7 := N10_8Fin.high_exch.1 hh
    rcases h7 with h7 | ⟨-, h7⟩
    · exact z0 (OnePoint.coe_injective h7)
    · change Real.log ‖z‖ < -(32 * L) at h7
      simp only [End.sign] at h5 h6; linarith

theorem near_conn (e : End) (d : ℝ) : IsPreconnected (e.near d) := by
  have h : e.near d = e.turn '' {q | low (-d) q} := by
    ext q
    constructor
    · intro hq
      exact ⟨e.turn q, hq, N11_4Md.turn_turn e q⟩
    · rintro ⟨p, hp, rfl⟩
      change low _ (e.turn (e.turn p))
      rwa [N11_4Md.turn_turn]
  rw [h, N14_1.low_eq_disk]
  exact ((convex_ball _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn).image _ (N11_4Md.turn_cont e).continuousOn

/-- The outside of the half plane with the levels beyond `d`. -/
theorem outside_conn (e : End) (d : ℝ) : IsPreconnected (halfᶜ ∪ closure (e.near d)) := by
  refine N15_3Acc.isConnected_compl_half.isPreconnected.union (e.turn (pt 0)) ?_ (subset_closure ?_) (near_conn e d).closure
  · rintro ⟨z, hz, h⟩
    have h0 : e.turn (pt 0) = pt 0 ∨ e.turn (pt 0) = pole := by
      cases e
      exacts [Or.inl rfl, Or.inr N17_2Ends.exchange_pt_zero]
    rcases h0 with h1 | h1
    · have h2 : z = 0 := OnePoint.coe_injective (h.trans h1)
      rw [h2] at hz
      exact lt_irrefl (0 : ℝ) hz
    · exact OnePoint.coe_ne_infty _ (h.trans h1)
  · change low _ (e.turn (e.turn (pt 0)))
    rw [N11_4Md.turn_turn]
    exact Or.inl rfl

/-- The closed skin, and the closed last patch, lie where they should. -/
theorem patches_sub {e : End} {o L n : ℝ} {X : ArcLabel} {K : Set Curve} (hn : X.broad.patch (X.broad.n - 1) = e.near (n * L)) :
    closedPatches e o X.broad ⊆ closure (e.near (n * L + o)) ∪ closure (Skin e o X K) := by
  intro q hq
  obtain ⟨k, hk, hq⟩ := mem_iUnion₂.1 hq
  have hk' : k < X.broad.n := hk
  by_cases h : k < X.broad.n - 1
  · exact Or.inr (closure_mono (fun z hz => Or.inr (mem_iUnion₂.2 ⟨k, h, hz⟩)) hq)
  · obtain rfl : k = X.broad.n - 1 := by omega
    refine Or.inl (closure_mono ?_ hq)
    rintro _ ⟨z, hz, rfl⟩
    rw [hn] at hz
    exact (dil_near e o _ z).2 hz

theorem dil_farOut {e : End} {L o c : ℝ} (o1 : o ≤ L) {q : Sph} (h : high c (e.turn q)) :
    high (c - L) (e.turn (dilation (Real.exp (e.sign * o)) q)) := by
  have key : ∀ (t : ℝ) (z : ℂ), z ≠ 0 → level (dilation (Real.exp t) (pt z)) = t + level (pt z) := fun t z hz => log_dil hz
  cases e
  · rcases h with h | ⟨h0, h⟩
    · rw [show q = pole from h]; exact Or.inl rfl
    · change c < level q at h
      by_cases hp : q = pole
      · rw [hp]; exact Or.inl rfl
      obtain ⟨z, rfl⟩ := exists_pt hp
      have z0 : z ≠ 0 := fun h1 => h0 (congrArg pt h1)
      refine Or.inr ⟨fun h1 => dil_ne z0 (OnePoint.coe_injective h1), ?_⟩
      change c - L < level (dilation _ (pt z))
      rw [key _ z z0]
      simp only [End.sign]; linarith
  · refine N10_8Fin.high_exch.2 ?_
    rcases N10_8Fin.high_exch.1 h with h | ⟨h0, h⟩
    · rw [h]; exact Or.inl (congrArg pt (mul_zero _))
    · obtain ⟨z, rfl⟩ := exists_pt h0
      by_cases z0 : z = 0
      · rw [z0]; exact Or.inl (congrArg pt (mul_zero _))
      refine Or.inr ⟨OnePoint.coe_ne_infty _, ?_⟩
      rw [key _ z z0]
      simp only [End.sign]; linarith

/-- **One side of the middle box.** -/
theorem side_room {X : ArcLabel} {K : Set Curve} {e : End} {L D o : ℝ} (hL : 1 ≤ L) (hB : X.B.valid) (hb : X.B.area ⊆ band 0 (L / 2))
    (hchk : X.checkArc = checkArc e L K) {c : Curve} (hu : Uses X e (moveHeight (e.sign * (D + o)) c)) (o0 : 0 ≤ o) (o1 : o ≤ L)
    (hE : Exits e L X K) {Z : Set Sph} (hZ : IsClosed Z) (hZb : Disjoint (boxAt e o X.B) Z)
    (hZc : ∀ q ∈ Z, dilation (Real.exp (e.sign * D)) q ∉ c.trace) (hZf : ∀ q ∈ Z, ¬ high (32 * L) (e.turn q))
    (hZS : Disjoint (closure (Skin e o X K)) Z) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ E : Set Sph, IsPreconnected E ∧ E ⊆ half ∧ dilation (Real.exp (e.sign * o)) (X.B.F (door σ)) ∈ E ∧ (E ∩ farOut e (32 * L)).Nonempty ∧
      Disjoint E ((closure (e.near (7 * L + o)) ∪ closure (Skin e o X K)) ∪ Z) := by
  obtain ⟨Q, cQ, hQ, pQ, ⟨f, fQ, hf⟩, dN, dP, dA⟩ := hE σ hσ
  set δ := dilation (Real.exp (e.sign * o)) with hδ
  set N := closure (e.near (7 * L + o)) with hN
  have cδ : Continuous δ := dil_cont _
  have iδ : Function.Injective δ := dil_inj _
  have Qhalf : δ '' Q ⊆ half := by
    rintro _ ⟨q, hq, rfl⟩
    exact dil_open_half (hQ hq)
  have QN : Disjoint (δ '' Q) N := by
    have h1 : N = δ '' closure (e.near (7 * L)) := by
      rw [hN, ← dil_closure]
      congr 1
      ext q
      constructor
      · intro hq
        refine ⟨dilation (Real.exp (-(e.sign * o))) q, ?_, N11_4GeoA.dil_cancel' _ _⟩
        rw [← dil_near e o, N11_4GeoA.dil_cancel']; exact hq
      · rintro ⟨p, hp, rfl⟩
        exact (dil_near e o _ p).2 hp
    rw [h1, disjoint_image_iff iδ, disjoint_left]
    intro q hq h
    have h2 : closure (e.near (7 * L)) ⊆ {q | ¬ high (-(7 * L)) (e.turn q)} :=
      closure_minimal (fun p hp h3 => high_low le_rfl h3 hp) (((N14_1.isOpen_high _).preimage (N11_4Md.turn_cont e)).isClosed_compl)
    exact h2 h (dN q hq)
  have QS : Disjoint (δ '' Q) (closure (Skin e o X K)) := by
    have h1 : closure (Skin e o X K) ⊆ δ '' closure (spread K) ∪ ⋃ k ∈ Iio (X.broad.n - 1), δ '' closure (X.broad.patch k) := by
      rw [Skin, closure_union, (finite_Iio _).closure_biUnion, movedArcs_eq, dil_closure]
      refine union_subset_union_right _ (iUnion₂_mono fun k _ => ?_)
      rw [closure_patchAt]
    refine Disjoint.mono_right h1 (Disjoint.union_right ((disjoint_image_iff iδ).2 dA) ?_)
    rw [disjoint_iUnion₂_right]
    intro k hk
    have hk' : k < X.broad.n - 1 := hk
    exact (disjoint_image_iff iδ).2 (dP k (by omega))
  obtain ⟨E, cE, hEh, hEb, hEf, dE⟩ := along hL hB hb hchk hu o1 hZ hZb hZc hZf
  have hsub : N ⊆ closure (e.near (7 * L)) := closure_mono (N11_4Md.near_mono (by linarith))
  have fr : door σ ∈ EndBox.frame := by
    refine ⟨⟨by norm_num [door], by norm_num [door]⟩, ?_⟩
    rcases hσ with rfl | rfl <;> norm_num [door, abs_of_pos, abs_of_neg]
  have hff : δ f ∈ farOut e (32 * L) := ⟨Qhalf ⟨f, fQ, rfl⟩, N11_4Fam.high_mono (by linarith) (dil_farOut o1 hf)⟩
  have hint : ((halfᶜ ∪ N) ∪ closure (Skin e o X K)) ∩ ((halfᶜ ∪ N) ∪ Z) = halfᶜ ∪ N := by
    rw [← union_inter_distrib_left, hZS.inter_eq, union_empty]
  have hh : ∀ {A : Set Sph}, A ⊆ half → Disjoint A halfᶜ := fun h => disjoint_compl_right_iff_subset.2 h
  obtain ⟨E', cE', pE', fE', dE'⟩ := N11_4Rba.jan_join ((isOpen_half.isClosed_compl.union isClosed_closure).union isClosed_closure)
    ((isOpen_half.isClosed_compl.union isClosed_closure).union hZ) (by rw [hint]; exact outside_conn e (7 * L + o)) (cQ.image δ cδ.continuousOn) cE
    (((hh Qhalf).union_right QN).union_right QS)
    (((hh hEh).union_right (dE.mono_right (hsub.trans subset_union_left))).union_right (dE.mono_right subset_union_right))
    ⟨_, pQ, rfl⟩ ⟨f, fQ, rfl⟩ (hEb ⟨_, ⟨_, fr, rfl⟩, rfl⟩) (hEf hff)
  refine ⟨E', cE', fun q hq => ?_, pE', ⟨δ f, fE', hff⟩, dE'.mono_right ?_⟩
  · by_contra hn
    exact disjoint_left.1 dE' hq (Or.inl (Or.inl (Or.inl hn)))
  · rintro q ((h | h) | h)
    exacts [Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h), Or.inr (Or.inr h)]

end IGBlueprint.Lib.N11_4Lrs
