import IGBlueprint.Lib.N11_4TfeSet

/-! # Node 11.4, the third gate, `ReadStep`: the picture of the gate between the two flanks

`Setup.pic`: the flanks, read towards the end by `turn`, the chart and the gate form a `Pic`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfe
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfa

/-- The flank on the side `s` of the chart, read towards the end. -/
def fl (J : Junction) (F : Side → ℝ → Sph) (s : Side) (u : ℝ) : Sph := J.e.turn (F (departSide J.e s) u)

theorem turn_half {e : End} {p : Sph} : e.turn p ∈ half ↔ p ∈ half := N11_4F.turn_mem_half _ _

theorem mem_turn {e : End} {A : Set Sph} {p : Sph} : e.turn p ∈ e.turn '' A ↔ p ∈ A := (N11_4Tfa.turn_inj e).mem_set_image

theorem turn_open (e : End) {A : Set Sph} (h : IsOpen A) : IsOpen (e.turn '' A) := (N11_4F.turnHomeo e).isOpenMap _ h

theorem outArc_closed (J : Junction) (s : Side) (p : Sph) : IsClosed (outArc J s p) := by
  set w := value (J.e.turn p) with hw
  have hK : IsCompact {z : ℂ | 0 ≤ z.im ∧ ‖z‖ = ‖w‖ ∧ s.sign * w.re ≤ s.sign * z.re} := by
    refine (isCompact_closedBall (0 : ℂ) ‖w‖).of_isClosed_subset ?_ fun z hz => mem_closedBall_zero_iff.2 hz.2.1.le
    exact (isClosed_le continuous_const Complex.continuous_im).inter ((isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re)))
  by_cases hp : J.e.turn p = pole
  · have : outArc J s p = ∅ := by
      ext q
      refine ⟨?_, fun h => h.elim⟩
      rintro ⟨z, v, -, e, -⟩
      rw [e, turn_turn] at hp
      exact absurd hp (OnePoint.coe_ne_infty _)
    rw [this]; exact isClosed_empty
  · have e : outArc J s p = (fun z => J.e.turn (pt z)) '' {z : ℂ | 0 ≤ z.im ∧ ‖z‖ = ‖w‖ ∧ s.sign * w.re ≤ s.sign * z.re} := by
      have h0 : J.e.turn p = pt w := (N17_2Chart.pt_value hp).symm
      ext q; constructor
      · rintro ⟨z, v, rfl, e, h1, h2, h3⟩
        have : w = v := by rw [hw, e, turn_turn]; rfl
        subst this
        exact ⟨z, ⟨h1, h2, h3⟩, rfl⟩
      · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨z, w, rfl, by rw [← h0, turn_turn], h1, h2, h3⟩
    rw [e]
    exact (hK.image ((N11_4Rfl.turn_cont J.e).comp OnePoint.continuous_coe)).isClosed

theorem cut_closed {J : Junction} {N : Set Sph} (g : Side → Curve) (hN : IsClosed N) : IsClosed (cut J N g) := by
  refine (N15_3Acc.isClosed_compl_half.union hN).union (isClosed_iUnion_of_finite fun s => IsClosed.union ?_ (outArc_closed J s _))
  exact (isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont _)).isClosed

namespace Setup
variable {J : Junction} {N : Set Sph} {Q : Side → Set Sph} {ε : ℝ} {g : Side → Curve} {F : Side → ℝ → Sph} {τ : Side → ℝ} {f : SphereMap}
  {p q : Side → ℝ} {δ H : ℝ} {γ : Gate} {a b : ℝ → ℝ} (S : Setup J N Q ε g F τ f p q δ H γ a b)

omit S in
theorem dom_cut {M : Set Sph} {z : Sph} (h : z ∈ dom J M g) : z ∉ cut J M g := connectedComponentIn_subset _ _ h

omit S in
theorem dom_half {M : Set Sph} : dom J M g ⊆ half := fun z h => by
  by_contra k; exact dom_cut h (Or.inl (Or.inl k))

omit S in
theorem dom_trace {M : Set Sph} {z : Sph} (h : z ∈ dom J M g) (t : Side) : z ∉ (g t).trace := fun k => by
  obtain ⟨s, e⟩ : ∃ s, g t = on J g s := (on_cases J g .left t).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  exact dom_cut h (Or.inr (mem_iUnion.2 ⟨s, Or.inl (e ▸ k)⟩))

omit S in
theorem dom_sub {M : Set Sph} : dom J M g ⊆ dom J ∅ g := by
  refine connectedComponentIn_mono _ (compl_subset_compl.2 ?_)
  exact union_subset_union_left _ (union_subset (fun _ h => Or.inl h) (empty_subset _) |>.trans fun _ h => Or.inl (h.elim id fun h => h))

omit S in
theorem dom_cl {M : Set Sph} (hM : IsClosed M) {z : Sph} (h : z ∈ closure (dom J M g)) (k : z ∉ cut J M g) : z ∈ dom J M g :=
  N11_4Tff.comp_closed (cut_closed g hM).isOpen_compl h k

include S

/-- **Near the end the line outside the gate is off the half plane and is not the end.** -/
theorem small {y : ℝ} (hy : y ≤ a 0 ∨ b 0 ≤ y) (h : f (realPt y) ∈ lev J 6) : f (realPt y) ∉ half ∧ f (realPt y) ≠ endPt J := by
  have hc := S.cht.normal.1
  have ho : ∃ η > ε, ∀ q ∈ core J N g, η ≤ rdist J (f (realPt y)) q := by
    rcases S.line_cases hy with k | ⟨t, k⟩
    · rcases k with k | k
      · exact absurd (subset_closure (lev_mono S.L (by norm_num) h)) k
      · exact k
    · exact absurd h (S.front_lev k)
  obtain ⟨η, hη, hd⟩ := ho
  have hno : f (realPt y) ∉ core J N g := fun k => by
    have := hd _ k
    rw [rdist, sub_self, norm_zero] at this
    linarith [S.eps]
  refine ⟨fun hh => ?_, fun e => hno (Or.inl (e ▸ S.fat.base))⟩
  have hcl : realPt y ∈ closure half := N2_9.realPt_mem_closure_half y
  have h1 : f (realPt y) ∈ closure (dom J N g) := by
    have := hc.2.image_closure ⟨_, hcl, rfl⟩
    rwa [hc.1.2.2.1.image_eq] at this
  have h2 : f (realPt y) ∉ dom J N g := fun k => N14_2Fin.boundary_notMem (fun k => N17_2Comp.pole_not_mem_half (dom_half k)) hc
    (fun e => N17_2Comp.pole_not_mem_half (dom_half (e ▸ k))) k
  have h3 : f (realPt y) ∈ cut J N g := by by_contra k; exact h2 (dom_cl S.fat.closed h1 k)
  rcases h3 with (k | k) | k
  · exact k hh
  · exact hno (Or.inl k)
  obtain ⟨s, k | k⟩ := mem_iUnion.1 k
  · obtain ⟨u, hu, e⟩ := k
    by_cases h8 : ∀ v ∈ Ico 0 u, (on J g s).run v ∈ lev J 8
    · exact hno (Or.inr (mem_iUnion.2 ⟨departSide J.e s, u, hu, e, h8⟩))
    · push Not at h8
      obtain ⟨v, hv, h8⟩ := h8
      exact (S.flk.late (departSide J.e s) v ⟨hv.1, hv.2.le.trans hu.2⟩ u hu hv.2.le h8).2 (show (on J g s).run u ∈ _ from e.symm ▸ h)
  · obtain ⟨z, w, e1, e2, -, e3, -⟩ := k
    have k1 := ((mem_level J).1 (S.flk.finish (departSide J.e s))).2
    have k2 : rad J (on J g s).finish = ‖w‖ := by rw [rad, e2, turn_turn]; rfl
    have k3 : rad J (f (realPt y)) = ‖z‖ := by rw [rad, e1, turn_turn]; rfl
    have k4 := ((mem_lev J).1 h).2
    rw [k3, e3, ← k2, show rad J (on J g s).finish = _ from k1] at k4
    exact absurd k4 (not_lt.2 (Real.exp_le_exp.2 (by nlinarith [S.L])))

/-! ### The gate -/

theorem γ_cl {z : ℂ} (hz : z ∈ full) : γ z ∈ closure half := by
  rcases hz.2.1.eq_or_lt with h | h
  · rw [show z = ⟨z.re, 0⟩ from Complex.ext rfl h.symm, S.arch.left _ (abs_le.1 hz.1)]; exact N2_9.realPt_mem_closure_half _
  rcases hz.2.2.eq_or_lt with h' | h'
  · rw [show z = ⟨z.re, 1⟩ from Complex.ext rfl h', S.arch.right _ (abs_le.1 hz.1)]; exact N2_9.realPt_mem_closure_half _
  · exact subset_closure (S.arch.maps z hz ⟨h, h'⟩)

/-- A point of the gate is in the domain or on a front. -/
theorem γ_or {z : ℂ} (hz : z ∈ full) : (z.im ∈ Ioo (0 : ℝ) 1 ∧ f (γ z) ∈ dom J N g) ∨ ∃ t, f (γ z) ∈ front J (g t) := by
  rcases hz.2.1.eq_or_lt with h | h
  · rw [show z = ⟨z.re, 0⟩ from Complex.ext rfl h.symm, S.arch.left _ (abs_le.1 hz.1)]; exact Or.inr ⟨_, S.test.railL _ (abs_le.1 hz.1)⟩
  rcases hz.2.2.eq_or_lt with h' | h'
  · rw [show z = ⟨z.re, 1⟩ from Complex.ext rfl h', S.arch.right _ (abs_le.1 hz.1)]; exact Or.inr ⟨_, S.test.railR _ (abs_le.1 hz.1)⟩
  · exact Or.inl ⟨⟨h, h'⟩, S.cht.normal.1.1.2.2.1.mapsTo (S.arch.maps z hz ⟨h, h'⟩)⟩

theorem rail_front {z : ℂ} (hz : z ∈ withRails \ rect) : ∃ t, f (γ z) ∈ front J (g t) :=
  (S.γ_or (rails_full hz.1)).resolve_left fun h => hz.2 ⟨hz.1.1, h.1⟩

theorem gate_dom {z : ℂ} (hz : z ∈ rect) : f (γ z) ∈ dom J N g :=
  S.cht.normal.1.1.2.2.1.mapsTo (S.arch.maps z (rails_full (rect_rails hz)) hz.2)

theorem gate_cap {z : ℂ} (hz : z ∈ full) : f (γ z) ∈ cap J 11 := clev_cap (S.test.near z hz)

theorem no_str {z : ℂ} (hz : z ∈ full) : f (γ z) ∉ str J N ε g := fun h => S.test.clear z hz (S.cht.stray _ (S.γ_cl hz) h)

theorem gate_N {z : ℂ} (hz : z ∈ full) : f (γ z) ∉ N := by
  rcases S.γ_or hz with ⟨-, h⟩ | ⟨t, h⟩
  · exact fun k => dom_cut h (Or.inl (Or.inr k))
  · exact S.front_N h

theorem gate_inj : InjOn (f ∘ γ) full := by
  intro z hz w hw e
  refine S.arch.inj hz hw ?_
  have e : f (γ z) = f (γ w) := e
  rcases S.γ_or hz with ⟨h, -⟩ | ⟨t, h⟩
  · rcases S.γ_or hw with ⟨k, -⟩ | ⟨t, k⟩
    · exact S.cht.normal.1.1.2.2.1.injOn (S.arch.maps z hz h) (S.arch.maps w hw k) e
    · exact S.cht.inj t _ (S.γ_cl hw) _ (S.γ_cl hz) k e
  · exact (S.cht.inj t _ (S.γ_cl hz) _ (S.γ_cl hw) h e.symm).symm

theorem gate_cont : ContinuousOn (f ∘ γ) full := S.cht.normal.1.2.comp S.arch.cont fun _ hz => S.γ_cl hz

/-- The open gate misses the whole flanks. -/
theorem gate_off {z : ℂ} (hz : z ∈ rect) (t : Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : f (γ z) ≠ F t u := by
  intro e
  have hf : z ∈ full := rails_full (rect_rails hz)
  have h := S.back t u hu (e ▸ cap_lev S.L (by norm_num) (S.gate_cap hf))
  rw [← e] at h
  exact h.elim (dom_trace (S.gate_dom hz) t) fun h => S.no_str hf h.1

end Setup

end IGBlueprint.Lib.N11_4Tfe
