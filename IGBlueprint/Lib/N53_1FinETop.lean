import IGBlueprint.Lib.N53_1FinEFil

/-!
# Node 53.1, `EraseStep`: the parts cut off inside one cell

`pocket`: for a chord `b` of the half-plane which visits both rays in order, a point off the past which is not in the open rest at the closing point
lies in an open connected set whose boundary is in the past. `real_same`: a filling and its projection have visited the same points of the line.
`cut_off`: so a point visited by the filling and not by the chord lies in such a set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N48_4Fin (Chd)

variable {A b : Curve} {Q : ℝ → ℝ} {ζ : Sph}

theorem closure_half_cases (h : ζ ∈ closure half) : ζ ∈ half ∨ ζ = pole ∨ ∃ x : ℝ, ζ = realPt x := by
  induction ζ using OnePoint.rec with
  | infty => exact .inr (.inl rfl)
  | coe w =>
    have h1 : w ∈ closure H := by
      have h2 := OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image (H : Set ℂ)
      rw [h2]; exact h
    have h3 : 0 ≤ w.im := N29_7Fin.mem_clH.1 h1
    rcases h3.eq_or_lt with h4 | h4
    · exact .inr (.inr ⟨w.re, congrArg pt (Complex.ext rfl (by simpa using h4.symm))⟩)
    · exact .inl ⟨w, h4, rfl⟩

/-- Off the past at a real point, the points of the half-plane near it are in the open rest. -/
theorem near_real (hb : Chd b) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (hq1 : pole ∉ Past b q) {x : ℝ} (hx : realPt x ∉ Past b q) :
    ∃ O ∈ 𝓝 (realPt x), O ∩ half ⊆ Sv (Past b q) pole := by
  have x0 : x ≠ 0 := by
    rintro rfl; exact hx ⟨0, ⟨le_rfl, hq.1⟩, hb.st⟩
  obtain ⟨ε, ε0, hε⟩ := free_ray (isClosed_past b q) hq1 (σ := SignType.sign x) (x := x) (by
    rcases x0.lt_or_gt with h | h <;> simp [h]) fun t ht h => by
      rcases ht.eq_or_lt with rfl | ht
      · rw [zero_mul, add_zero] at h; exact hx h
      refine hx (hb.order q hq _ x ?_ h)
      rcases x0.lt_or_gt with h' | h'
      · right; rw [sign_neg h', SignType.coe_neg_one]; exact ⟨by linarith, h'⟩
      · left; rw [sign_pos h', SignType.coe_one]; exact ⟨h', by linarith⟩
  refine ⟨pt '' Metric.ball (x : ℂ) ε, (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨x, Metric.mem_ball_self ε0, rfl⟩, ?_⟩
  rintro _ ⟨⟨w, hw, rfl⟩, hw'⟩
  exact hε w (half_mem.1 hw') (by rwa [Metric.mem_ball, dist_eq_norm] at hw)

/-- **A part which is cut off.** -/
theorem pocket (hb : Chd b) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (hζ : ζ ∈ half) (h1 : ζ ∉ Past b q) (h2 : ζ ∉ Sv (Past b q) pole) :
    ∃ D : Set Sph, IsOpen D ∧ IsConnected D ∧ ζ ∈ D ∧ D ⊆ half ∧ Disjoint D (Past b q) ∧ closure D ⊆ D ∪ Past b q := by
  set P := Past b q with hP
  have hPc : IsClosed P := isClosed_past b q
  have hU : IsOpen (half \ P) := isOpen_half.sdiff hPc
  have hz : ζ ∈ half \ P := ⟨hζ, h1⟩
  set D := connectedComponentIn (half \ P) ζ with hD
  have hDs : D ⊆ half \ P := connectedComponentIn_subset _ _
  have hDc : IsPreconnected D := isPreconnected_connectedComponentIn
  have hzD : ζ ∈ D := mem_connectedComponentIn hz
  have hDo : IsOpen D := by
    have : LocallyConnectedSpace Sph := inferInstance
    exact hU.connectedComponentIn
  have hsv : ∀ {y}, y ∈ D → y ∈ Sv P pole → False := fun {y} hy h => by
    refine h2 ?_
    unfold Sv activeRegion at h ⊢
    by_cases hp : pole ∈ P
    · rw [ite_eq_left hp] at h; exact h.elim
    · rw [ite_eq_right hp] at h ⊢
      refine ⟨hz, ?_⟩
      have := h.2
      rwa [← connectedComponentIn_eq hy] at this
  refine ⟨D, hDo, ⟨⟨ζ, hzD⟩, hDc⟩, hzD, hDs.trans sdiff_subset, disjoint_left.2 fun y hy => (hDs hy).2, fun y hy => ?_⟩
  by_contra hn
  rw [mem_union, not_or] at hn
  obtain ⟨n1, n2⟩ := hn
  rcases closure_half_cases (closure_mono (hDs.trans sdiff_subset) hy) with h | rfl | ⟨x, rfl⟩
  · refine n1 ?_
    have h3 : IsPreconnected (insert y D) := hDc.subset_closure (subset_insert _ _) (insert_subset hy subset_closure)
    have h4 : insert y D ⊆ half \ P := insert_subset (show y ∈ half \ P from ⟨h, n2⟩) hDs
    exact h3.subset_connectedComponentIn (mem_insert_of_mem _ hzD) h4 (mem_insert _ _)
  · refine h2 ?_
    unfold Sv activeRegion
    rw [ite_eq_right n2]; exact ⟨hz, hy⟩
  · have hq1 : pole ∉ P := by
      rintro ⟨s, hs, e⟩
      have : s = 1 := by
        by_contra h; exact hb.fn' s ⟨hs.1, lt_of_le_of_ne (hs.2.trans hq.2) h⟩ e
      have hq' : q = 1 := le_antisymm hq.2 (this ▸ hs.2)
      refine n2 ?_
      rw [hP, hq']; exact hb.real x
    obtain ⟨O, hO, hO'⟩ := near_real hb hq hq1 n2
    obtain ⟨y, hyO, hyD⟩ := mem_closure_iff_nhds.1 hy O hO
    exact hsv hyD (hO' ⟨hyO, (hDs hyD).1⟩)

/-- The open rest misses the past. -/
theorem sv_off {C : Set Sph} {x : Sph} (h : ζ ∈ Sv C x) : ζ ∈ half ∧ ζ ∉ C := by
  unfold Sv activeRegion at h
  split_ifs at h with h1
  · exact h.elim
  · exact h.1

/-- **The filling and the chord have visited the same points of the line.** -/
theorem real_same (hb : Chd b) (P : Prj A b pole 1 Q) (h4 : ∀ a b : unitInterval, a < b → ∃ t, a < t ∧ t < b ∧ A.run t ∈ half) (hA0 : A.run 0 = pt 0)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {x : ℝ} (hx : realPt x ∈ Past A s) : realPt x ∈ Past b (Q s) := by
  by_contra hn
  have x0 : x ≠ 0 := by rintro rfl; exact hn ⟨0, ⟨le_rfl, (P.mapsQ hs).1⟩, hb.st⟩
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun e => hn (by
    have h1 : Q 1 = 1 := by
      have h0 : pole ∈ Past A 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, P.at_⟩
      by_contra h
      have h5 : pole ∉ Past b (Q 1) := by
        rintro ⟨t, ht, e⟩
        exact hb.fn' t ⟨ht.1, ht.2.trans_lt (lt_of_le_of_ne (P.mapsQ ⟨zero_le_one, le_rfl⟩).2 h)⟩ e
      have h6 := exists_cell (isClosed_past b (Q 1)) N1_1.pole_mem_closure_half h5
      rw [← P.sv 1 ⟨zero_le_one, le_rfl⟩, sv_empty h0] at h6
      exact not_nonempty_empty h6.nonempty
    rw [e, h1]; exact hb.real x)
  have hpA : pole ∉ Past A s := P.not_mem hs1
  have hpb : pole ∉ Past b (Q s) := fun h => hpA (P.past_sub hs h)
  obtain ⟨O, hO, hO'⟩ := near_real hb (P.mapsQ hs) hpb hn
  obtain ⟨q, hq, e⟩ := hx
  have q0 : 0 < q := lt_of_le_of_ne hq.1 fun e' => by
    subst e'
    exact x0 (Complex.ofReal_injective (OnePoint.coe_injective (e.symm.trans hA0)))
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ((N36_2Fin.cont A).continuousAt.eventually_mem (e ▸ hO : O ∈ 𝓝 (A.run q)))
  obtain ⟨t, t1, t2, t3⟩ := h4 ⟨max 0 (q - δ), le_max_left _ _, max_le zero_le_one (by linarith [hq.2, hs.2])⟩ ⟨q, hq.1, hq.2.trans hs.2⟩
    (Subtype.mk_lt_mk.2 (max_lt q0 (by linarith)))
  have t1' : max 0 (q - δ) < (t:ℝ) := t1
  have t2' : (t:ℝ) < q := t2
  have h5 : A.run t ∈ O := hδ (y := (t:ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right 0 (q-δ)])
  have h7 := hO' ⟨h5, t3⟩
  rw [← P.sv s hs] at h7
  exact (sv_off h7).2 ⟨t, ⟨t.2.1, (t2'.trans_le hq.2).le⟩, rfl⟩

/-- **A point visited by the filling and not by the chord is cut off.** -/
theorem cut_off (hb : Chd b) (P : Prj A b pole 1 Q) (h4 : ∀ a b : unitInterval, a < b → ∃ t, a < t ∧ t < b ∧ A.run t ∈ half) (hA0 : A.run 0 = pt 0)
    (hA : A.trace ⊆ closure half) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (h : ζ ∈ Past A s) (hn : ζ ∉ Past b (Q s)) :
    ζ ∈ half ∧ ζ ∉ Sv (Past b (Q s)) pole := by
  have hm : ζ ∈ closure half := hA (by obtain ⟨t, ht, e⟩ := h; exact ⟨t, ⟨ht.1, ht.2.trans hs.2⟩, e⟩)
  refine ⟨?_, fun h' => (sv_off (P.sv s hs ▸ h' : ζ ∈ Sv (Past A s) pole)).2 h⟩
  rcases closure_half_cases hm with h1 | rfl | ⟨x, rfl⟩
  · exact h1
  · refine absurd (?_ : pole ∈ Past b (Q s)) hn
    by_contra h5
    have h6 := exists_cell (isClosed_past b (Q s)) N1_1.pole_mem_closure_half h5
    rw [← P.sv s hs, sv_empty h] at h6
    exact not_nonempty_empty h6.nonempty
  · exact absurd (real_same hb P h4 hA0 hs h) hn

end IGBlueprint.Lib.N53_1Fin
