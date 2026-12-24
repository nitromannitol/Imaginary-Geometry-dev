import IGBlueprint.Lib.N11_4LrwCor

/-!
# Node 11.4, the short curve at a label: each wall has its own face

`Across.sided`: off the whole arc and off the closed first patch of the box, in the slit ring, the point below each wall is joined to one face of the box, and the two
walls to the two different faces: there is one sign `τ`.  `Across.apart`: a connecting set off the crossing does not hold points below both walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib
open N11_4Md
open IGBlueprint.Lib.N11_4Lrs (door door_ball patchRect rect_ball rect_closed rect_compl_conn)

local notation "I" => unitInterval

/-- The closed first patch of a box in the chart `H`. -/
def firstPatch (H : ℂ ≃ₜ ℂ) : Set Sph := (fun z => pt (H z)) '' patchRect

theorem firstPatch_closed (H : ℂ ≃ₜ ℂ) : IsClosed (firstPatch H) :=
  (rect_closed.image (OnePoint.continuous_coe.comp H.continuous)).isClosed

namespace Across
variable {μ : Curve} {H : ℂ ≃ₜ ℂ} {θ : ℝ → ℝ} {r r' R' R a b : ℝ} (A : Across μ H θ r r' R' R a b)
include A

omit A in
theorem run_closed {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) : IsClosed (μ.run '' Icc u v) :=
  (isCompact_Icc.image_of_continuousOn ((N11_3Fin.run_cont μ).mono fun _ hs => ⟨hu.trans hs.1, hs.2.trans hv⟩)).isClosed

/-- The two outer pieces of the arc. -/
theorem off_arc {E : Set Sph} (hE : IsPreconnected E) (hEd : E ⊆ pt '' dom r R) (hd : Disjoint E (μ.run '' Icc a b)) {z w : ℂ} (hz : pt z ∈ E)
    (hw : pt w ∈ E) (hz' : z ∈ dom r' R') (hw' : w ∈ dom r' R') :
    ∃ E', IsPreconnected E' ∧ pt z ∈ E' ∧ pt w ∈ E' ∧ Disjoint E' (frame r R ∪ μ.trace) := by
  have cF := frame_closed r R
  have cM := run_closed (μ := μ) A.a0 A.b1
  have cL := run_closed (μ := μ) le_rfl (A.ab.le.trans A.b1)
  have cH := run_closed (μ := μ) (A.a0.trans A.ab.le) le_rfl
  have aI : a ∈ I := ⟨A.a0, A.ab.le.trans A.b1⟩
  have bI : b ∈ I := ⟨A.a0.trans A.ab.le, A.b1⟩
  have aF : μ.run a ∈ frame r R := by
    obtain ⟨x, hx, h⟩ := A.enter
    rw [hx]; exact mem_frame.2 fun h' => h'.1.ne h.symm
  have bF : μ.run b ∈ frame r R := by
    obtain ⟨x, hx, h⟩ := A.leave
    rw [hx]; exact mem_frame.2 fun h' => h'.2.1.ne h
  have dF : ∀ {S : Set ℂ}, S ⊆ dom r R → Disjoint (pt '' S) (frame r R) := fun h => (disjoint_compl_right (a := pt '' dom r R)).mono_left (image_mono h)
  have c1 : IsPreconnected (frame r R) := frame_conn A.R0
  -- before the crossing
  have i1 : (frame r R ∪ μ.run '' Icc a b) ∩ (frame r R ∪ μ.run '' Icc 0 a) = frame r R := by
    rw [← union_inter_distrib_left]
    refine union_eq_self_of_subset_right ?_
    rintro _ ⟨⟨t, ht, rfl⟩, u, hu, e⟩
    have := A.simple ⟨hu.1, hu.2.trans aI.2⟩ (A.time ht) e
    rw [show t = a from le_antisymm (this ▸ hu.2) ht.1]; exact aF
  obtain ⟨E₁, k1, p1, f1, d1⟩ := N11_4Rba.jan_join (cF.union cM) (cF.union cL) (by rw [i1]; exact c1) hE
    ((dom_conn (R := R) (A.r0.trans A.r1)).image _ OnePoint.continuous_coe.continuousOn)
    (((disjoint_compl_right (a := pt '' dom r R)).mono_left hEd).union_right hd)
    ((dF (dom_mono A.r1.le le_rfl)).union_right (by
      rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨u, hu, e⟩
      obtain ⟨y, hy, h⟩ := A.before u hu
      rw [← OnePoint.coe_injective (e.symm.trans hy)] at h
      exact absurd hx.1 (not_lt.2 h)))
    hz hw ⟨_, dom_mono le_rfl A.R1.le hz', rfl⟩ ⟨_, dom_mono le_rfl A.R1.le hw', rfl⟩
  -- after the crossing
  have i2 : ((frame r R ∪ μ.run '' Icc a b) ∪ (frame r R ∪ μ.run '' Icc 0 a)) ∩ (frame r R ∪ μ.run '' Icc b 1) = frame r R := by
    refine Subset.antisymm ?_ fun q hq => ⟨Or.inl (Or.inl hq), Or.inl hq⟩
    rintro q ⟨h, h' | ⟨u, hu, rfl⟩⟩
    · exact h'
    have key : ∀ t, t ∈ I → t ≤ b → μ.run t = μ.run u → μ.run u ∈ frame r R := fun t ht htb e => by
      have := A.simple ht ⟨bI.1.trans hu.1, hu.2⟩ e
      rw [show u = b from le_antisymm (this ▸ htb) hu.1]; exact bF
    rcases h with (h | ⟨t, ht, e⟩) | (h | ⟨t, ht, e⟩)
    exacts [h, key t (A.time ht) ht.2 e, h, key t ⟨ht.1, ht.2.trans aI.2⟩ (ht.2.trans A.ab.le) e]
  obtain ⟨E₂, k2, p2, f2, d2⟩ := N11_4Rba.jan_join ((cF.union cM).union (cF.union cL)) (cF.union cH) (by rw [i2]; exact c1) k1
    ((dom_conn (R := R') A.r0).image _ OnePoint.continuous_coe.continuousOn) d1
    ((dF (dom_mono le_rfl A.R1.le)).union_right (by
      rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨u, hu, e⟩
      exact absurd hx.2.1 (not_lt.2 (A.after u hu x e))))
    p1 f1 ⟨_, dom_mono A.r1.le le_rfl hz', rfl⟩ ⟨_, dom_mono A.r1.le le_rfl hw', rfl⟩
  refine ⟨E₂, k2, p2, f2, d2.mono_right (union_subset (fun q hq => Or.inl (Or.inl (Or.inl hq))) ?_)⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases le_total t a with h | h
  · exact Or.inl (Or.inr (Or.inr ⟨t, ⟨ht.1, h⟩, rfl⟩))
  rcases le_total t b with h' | h'
  · exact Or.inl (Or.inl (Or.inr ⟨t, ⟨h, h'⟩, rfl⟩))
  · exact Or.inr (Or.inr ⟨t, ⟨h', ht.2⟩, rfl⟩)

/-- The closed first patch does not separate more. -/
theorem off_patch {E : Set Sph} (hE : IsPreconnected E) (hd : Disjoint E (frame r R ∪ μ.trace)) {z w : ℂ} (hz : pt z ∈ E) (hw : pt w ∈ E)
    (hz' : H.symm z ∉ patchRect) (hw' : H.symm w ∉ patchRect) :
    ∃ E', IsPreconnected E' ∧ pt z ∈ E' ∧ pt w ∈ E' ∧ Disjoint E' ((frame r R ∪ μ.trace) ∪ firstPatch H) := by
  have cH : Continuous fun z => pt (H z) := OnePoint.continuous_coe.comp H.continuous
  have hC := A.chart
  have int₂ : (frame r R ∪ μ.trace) ∩ firstPatch H = (fun x : ℝ => pt (H (x : ℂ))) '' Icc (-2) (1 / 2) := by
    ext q
    constructor
    · rintro ⟨q1, ⟨z, hzr, rfl⟩⟩
      rcases q1 with q1 | ⟨s, hs, e⟩
      · exact absurd (dom_mono A.r1.le A.R1.le (A.box_dom (rect_ball hzr))) (mem_frame.1 q1)
      · obtain ⟨x, -, -, rfl⟩ := hC.only s hs _ (rect_ball hzr) e
        exact ⟨x, hzr.1, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have h10 : x ∈ Icc (-10 : ℝ) 10 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact ⟨Or.inr ⟨θ x, Ioo_subset_Icc_self (hC.maps h10), hC.on x h10⟩, _, ⟨hx, by norm_num, by norm_num⟩, rfl⟩
  refine N11_4Rba.jan_join ((frame_closed r R).union (N19_2.isCompact_trace μ).isClosed) (firstPatch_closed H) (by
      rw [int₂]; exact isPreconnected_Icc.image _ (cH.comp Complex.continuous_ofReal).continuousOn) hE
    (rect_compl_conn.image _ cH.continuousOn) hd ?_ hz hw ⟨_, hz', by change pt (H (H.symm z)) = _; rw [H.apply_symm_apply]⟩
    ⟨_, hw', by change pt (H (H.symm w)) = _; rw [H.apply_symm_apply]⟩
  rw [disjoint_left]
  rintro _ ⟨z, hz1, rfl⟩ ⟨z', hz2, e⟩
  exact hz1 (H.injective (OnePoint.coe_injective e) ▸ hz2)

/-- From below one wall to a face, off everything. -/
theorem reach_all (s : Side) {ρ : ℝ} (hρ : ρ ∈ Ioo r' R') :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ E, IsPreconnected E ∧ pt (under s ρ) ∈ E ∧ pt (H (door σ)) ∈ E ∧
      Disjoint E ((frame r R ∪ μ.trace) ∪ firstPatch H) := by
  obtain ⟨σ, hσ, E, kE, Ed, dE, pE, fE⟩ := A.reach s (ρ := ρ) ⟨A.r1.trans hρ.1, hρ.2.trans A.R1⟩
  have hu := under_lowq s (A.r0.trans A.r1) hρ
  obtain ⟨E', k', p', f', d'⟩ := A.off_arc kE Ed dE pE fE (lowq_dom _ _ _ hu) (A.box_dom (door_ball hσ))
  refine ⟨σ, hσ, A.off_patch k' d' p' f' (fun h => ?_) (fun h => ?_)⟩
  · have h1 := A.chart.im _ (rect_ball h)
    rw [H.apply_symm_apply] at h1
    exact lt_asymm h1 hu.2.2.1
  · rw [H.symm_apply_apply] at h
    have := h.1.2; norm_num [door] at this

omit A in
theorem in_dom {E X : Set Sph} (hd : Disjoint E ((frame r R ∪ μ.trace) ∪ X)) : E ⊆ pt '' dom r R := fun _ hq => by
  by_contra hn
  exact disjoint_left.1 hd hq (Or.inl (Or.inl hn))

/-- The points below the two walls are not joined off the crossing. -/
theorem apart {ρ : ℝ} (hρ : ρ ∈ Ioo r R) (s : Side) {E : Set Sph} (hE : IsPreconnected E) (hEd : E ⊆ pt '' dom r R) (hd : Disjoint E μ.trace)
    (h0 : pt (under s ρ) ∈ E) (h1 : pt (under s.opp ρ) ∈ E) : False := by
  have h : Disjoint E (μ.run '' Icc a b) := hd.mono_right (image_mono fun s hs => A.time hs)
  cases s
  · exact A.no_way hρ hE hEd h h1 h0
  · exact A.no_way hρ hE hEd h h0 h1

/-- **Each wall has its own face.** -/
theorem sided {ρ : ℝ} (hρ : ρ ∈ Ioo r' R') :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ s : Side, ∃ E, IsPreconnected E ∧ pt (under s ρ) ∈ E ∧ pt (H (door (τ * s.sign))) ∈ E ∧
      Disjoint E ((frame r R ∪ μ.trace) ∪ firstPatch H) := by
  obtain ⟨σ, hσ, E, kE, pE, fE, dE⟩ := A.reach_all .right hρ
  obtain ⟨σ', hσ', E', kE', pE', fE', dE'⟩ := A.reach_all .left hρ
  have hρ' : ρ ∈ Ioo r R := ⟨A.r1.trans hρ.1, hρ.2.trans A.R1⟩
  have ne : σ' ≠ σ := by
    rintro rfl
    exact A.apart hρ' .right (kE.union _ fE fE' kE') (union_subset (in_dom dE) (in_dom dE'))
      ((dE.mono_right (subset_union_right.trans subset_union_left)).union_left (dE'.mono_right (subset_union_right.trans subset_union_left)))
      (Or.inl pE) (Or.inr pE')
  have h' : σ' = -σ := by
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> first | exact absurd rfl ne | norm_num
  refine ⟨σ, hσ, fun s => ?_⟩
  cases s
  · exact ⟨E', kE', pE', by rw [show σ * Side.left.sign = σ' by rw [h']; simp [Side.sign]]; exact fE', dE'⟩
  · exact ⟨E, kE, pE, by rw [show σ * Side.right.sign = σ by simp [Side.sign]]; exact fE, dE⟩

end Across
end IGBlueprint.Lib.N11_4Lrw
