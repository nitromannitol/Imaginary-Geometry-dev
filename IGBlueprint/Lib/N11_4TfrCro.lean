import IGBlueprint.Lib.N11_4TfrCom

/-! # Node 11.4, the middle comparison: the three gates of the alternative chart

`Cfg.cross`: every lift of the third gate has its rails on the line, misses the two first gates, and the three gates cut off one common part. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfr
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfg

theorem real_of {p : Sph} (h : p ∈ closure half) (h' : p ∉ half) (hp : p ≠ pole) : ∃ y : ℝ, p = realPt y := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  have h1 : 0 ≤ z.im := N10_8Fin.mem_closed.1 h
  have h2 : z.im = 0 := le_antisymm (not_lt.1 fun k => h' ⟨z, k, rfl⟩) h1
  exact ⟨z.re, congrArg pt (Complex.ext (by simp) (by simpa using h2))⟩

theorem on_ray {y : ℝ} (h : y ≠ 0) : ∃ s : Side, y ∈ s.ray := by
  rcases lt_or_gt_of_ne h with k | k
  · exact ⟨.left, by simpa [Side.ray, Side.sign] using k⟩
  · exact ⟨.right, by simpa [Side.ray, Side.sign] using k⟩

theorem trio_arcs {g : Fin 2 → Gate} {γ : Gate} {p : Sph} :
    p ∈ ⋃ i, trio g γ i '' transverse ↔ (∃ i, p ∈ g i '' transverse) ∨ p ∈ γ '' transverse := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, h⟩
    fin_cases i
    · exact Or.inl ⟨0, h⟩
    · exact Or.inl ⟨1, h⟩
    · exact Or.inr h
  · rintro (⟨i, h⟩ | h)
    · fin_cases i
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · exact ⟨2, h⟩

theorem trio_iff {α : Type*} {g : Fin 2 → α} {a : α} {p : α → Prop} (h : ∀ i, p (g i)) (ha : p a) : ∀ i, p (trio g a i) := by
  intro i; fin_cases i
  · exact h 0
  · exact h 1
  · exact ha

namespace Cfg
variable {R R' : Set Sph} {f : SphereMap} {P g : Fin 2 → Gate} {G : Gate} {S H W : Set Sph} {γ : Gate}

theorem lift (C : Cfg R R' f P g G S H W) : ∃ γ, Lifts f G γ := exists_lift C.hf C.hR' C.Gc C.gate_in

/-- The lift of what lies before the arcs. -/
theorem bef_comm (C : Cfg R R' f P g G S H W) (h : Lifts f G γ) : half ∩ f ⁻¹' bef R P G ⊆ commOf (trio g γ) := by
  have hs := C.bef_prt.trans C.prt_R'
  refine (ret_conn C.hf C.hR' isPreconnected_connectedComponentIn hs).subset_connectedComponentIn ⟨C.gm 0 mid_lo.1, ?_⟩ fun p hp => ⟨hp.1, fun k => ?_⟩
  · have : f (g 0 ⟨-2, 1/2⟩) = bas P := C.place 0 (rect_sub mid_lo.1)
    show f (g 0 ⟨-2, 1/2⟩) ∈ bef R P G
    rw [this]; exact C.bas_bef
  · have h1 := connectedComponentIn_subset _ _ hp.2
    rcases trio_arcs.1 k with ⟨i, w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact (fore_sub R P h1.1).2 (mem_iUnion.2 ⟨i, w, hw, (C.place i (trans_sub hw)).symm⟩)
    · exact h1.2 ⟨w, hw, (h.eq (trans_sub hw)).symm⟩

theorem lift_rail (C : Cfg R R' f P g G S H W) (h : Lifts f G γ) {z : ℂ} (hz : z ∈ withRails \ rect) :
    ∃ s : Side, ∃ y ∈ s.ray, γ z = realPt y := by
  have e : f (γ z) = G z := h.eq hz.1
  obtain ⟨y, hy⟩ := real_of (lifts_closure h hz.1) (fun k => C.rail_out hz (e ▸ C.hf.1.2.2.1.mapsTo k)) fun k => by
    rw [k] at e; exact C.GH z hz.1 (e ▸ C.goal)
  have h0 : y ≠ 0 := by
    rintro rfl
    rw [hy] at e
    exact C.tip (subset_closure (show f (pt 0) ∈ W by
      have : realPt 0 = pt 0 := by simp [realPt]
      rw [← this, e]; exact C.GW z hz.1))
  obtain ⟨s, hs⟩ := on_ray h0
  exact ⟨s, y, hs, hy⟩

theorem lift_inj (C : Cfg R R' f P g G S H W) (h : Lifts f G γ) : InjOn γ withRails := fun z hz w hw e =>
  C.Gi hz hw (by rw [← h.eq hz, ← h.eq hw]; exact congrArg f e)

theorem lift_disj (C : Cfg R R' f P g G S H W) (h : Lifts f G γ) (i : Fin 2) : Disjoint (g i '' withRails) (γ '' withRails) := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  have h1 : f (γ w) = G w := h.eq hw
  have h2 : f (g i z) = P i z := C.place i hz
  rw [e, h2] at h1
  exact C.away i z hz (h1 ▸ C.GW w hw)

/-- **The common part lies in the part of the two first gates.** -/
theorem comm_fore (C : Cfg R R' f P g G S H W) (h : Lifts f G γ) : f '' commOf (trio g γ) ⊆ fore R' P := by
  have hs : commOf (trio g γ) ⊆ half \ ⋃ i, trio g γ i '' transverse := connectedComponentIn_subset _ _
  have hb : g 0 ⟨-2, 1/2⟩ ∈ commOf (trio g γ) := by
    refine C.bef_comm h ⟨C.gm 0 mid_lo.1, ?_⟩
    show f (g 0 ⟨-2, 1/2⟩) ∈ bef R P G
    rw [show f (g 0 ⟨-2, 1/2⟩) = bas P from C.place 0 (rect_sub mid_lo.1)]; exact C.bas_bef
  have hc : IsPreconnected (f '' commOf (trio g γ)) :=
    isPreconnected_connectedComponentIn.image _ (C.hf.2.mono fun p hp => subset_closure (hs hp).1)
  refine hc.subset_connectedComponentIn ⟨_, hb, C.place 0 (rect_sub mid_lo.1)⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  have h1 := hs hp
  have hR := C.hf.1.2.2.1.mapsTo h1.1
  refine ⟨hR, fun k => ?_⟩
  obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 k
  have hw' : w ∈ rect := by_contra fun k => C.Prail i ⟨trans_sub hw, k⟩ (e ▸ hR)
  refine h1.2 (trio_arcs.2 (Or.inl ⟨i, w, hw, C.hf.1.2.2.1.injOn (C.gm i hw') h1.1 ?_⟩))
  exact (C.place i (trans_sub hw)).trans e

/-- **The three gates of the alternative chart.** -/
theorem cross (C : Cfg R R' f P g G S H W) (h : Lifts f G γ) : Cross3 (trio g γ) := by
  have hsub : commOf (trio g γ) ⊆ half \ ⋃ i, trio g γ i '' transverse := connectedComponentIn_subset _ _
  have gal := C.lift_inj h
  have near : ∀ᶠ w in 𝓝[half] (pt 0), w ∈ commOf (trio g γ) := by
    have h1 : Tendsto f (𝓝[half] (pt 0)) (𝓝 (f (pt 0))) := (C.hf.2 _ zero_mem_closure_half).mono subset_closure
    filter_upwards [C.near, self_mem_nhdsWithin, h1 (isClosed_closure.isOpen_compl.mem_nhds C.tip)] with w h2 h3 h4
    exact C.bef_comm h ⟨h3, C.off_bef (C.prt_fore h2) fun k => h4 (subset_closure k)⟩
  refine ⟨trio_iff (p := fun q : Gate => ContinuousOn q withRails) C.gc h.cont, trio_iff (p := fun q : Gate => InjOn q withRails) C.gi gal,
    trio_iff (p := fun q : Gate => MapsTo q rect half) C.gm h.maps, trio_iff (p := fun q : Gate => ∀ z ∈ withRails \ rect, ∃ s : Side, ∃ y ∈ s.ray, q z = realPt y)
    C.gr fun z hz => C.lift_rail h hz, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact C.gd 0 1 (by decide)
    · exact C.lift_disj h 0
    · exact C.gd 1 0 (by decide)
    · exact absurd rfl hij
    · exact C.lift_disj h 1
    · exact (C.lift_disj h 0).symm
    · exact (C.lift_disj h 1).symm
    · exact absurd rfl hij
  · refine trio_iff (p := fun q : Gate => ∀ z ∈ rect, q z ∈ commOf (trio g γ) ↔ z.re < 0) (fun i z hz => ⟨fun k => ?_, fun k => ?_⟩) fun z hz => ⟨fun k => ?_, fun k => ?_⟩
    · have h1 := C.comm_fore h ⟨_, k, rfl⟩
      rw [show f (g i z) = P i z from C.place i (rect_sub hz)] at h1
      exact (C.pV i z hz).1 h1
    · refine C.bef_comm h ⟨C.gm i hz, ?_⟩
      show f (g i z) ∈ bef R P G
      rw [show f (g i z) = P i z from C.place i (rect_sub hz)]
      exact C.first_bef i ⟨z, ⟨hz, k⟩, rfl⟩
    · rcases rect_cases hz with h1 | h1 | h1
      · exact h1.2
      · exact absurd (trio_arcs.2 (Or.inr ⟨z, h1, rfl⟩)) (hsub k).2
      · exfalso
        have h2 : γ ⟨-2, 1/2⟩ ∈ commOf (trio g γ) := by
          refine C.bef_comm h ⟨h.maps mid_lo.1, ?_⟩
          show f (γ ⟨-2, 1/2⟩) ∈ bef R P G
          rw [show f (γ ⟨-2, 1/2⟩) = G ⟨-2, 1/2⟩ from h.eq (rect_sub mid_lo.1)]
          exact C.lo_bef ⟨_, mid_lo, rfl⟩
        exact cross_sep h.cont gal h.maps (fun w hw => (C.lift_rail h hw).elim fun _ ⟨y, _, e⟩ => ⟨y, e⟩)
          (isPreconnected_connectedComponentIn (F := half \ ⋃ i, trio g γ i '' transverse) (x := trio g γ 0 ⟨-2, 1/2⟩))
          (fun p hp => ⟨(hsub hp).1, fun k => (hsub hp).2 (trio_arcs.2 (Or.inr k))⟩) mid_lo h1 h2 k
    · refine C.bef_comm h ⟨h.maps hz, ?_⟩
      show f (γ z) ∈ bef R P G
      rw [show f (γ z) = G z from h.eq (rect_sub hz)]
      exact C.lo_bef ⟨z, ⟨hz, k⟩, rfl⟩
  · have : (𝓝[half] (pt 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 zero_mem_closure_half
    refine mem_closure_iff_nhds.2 fun t ht => ?_
    obtain ⟨p, h1, h2⟩ := (near.and (mem_nhdsWithin_of_mem_nhds ht)).exists
    exact ⟨p, h2, h1⟩

end Cfg
end IGBlueprint.Lib.N11_4Tfr
