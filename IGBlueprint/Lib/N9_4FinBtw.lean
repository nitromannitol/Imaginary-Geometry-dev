import IGBlueprint.Lib.N9_4FinLim

/-!
# Node 9.4: the region between two shields contains the middle path, and its boundary loop

`mid_sub`: the open middle path lies in the region between its shields. `loop`: the boundary of the
region as a loop, in disk coordinates.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- `f` is a chart of the region between `L` and `R`. -/
structure Btw (L R : Curve) (f : SphereMap) : Prop where
  emb : Emb f
  zero : f (pt 0) = pt 0
  left : bank f .left = L.openTrace
  right : bank f .right = R.openTrace

theorem opp_opp' (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem middle_opp {M : Curve} (hM : Middle M) (s : Side) : Side1 s.opp M (incident M s.sign) := by
  have := middle_side1 hM s.opp
  rwa [opp_opp'] at this

/-- **The open middle path lies between its shields.** -/
theorem mid_sub {M L R : Curve} {f : SphereMap} (hM : Middle M) (hL : Shield .left M L)
    (hR : Shield .right M R) (hf : Btw L R f) : M.openTrace ⊆ f '' half := by
  have hstrip := hf.emb.strip hf.zero
  have ho : IsOpen (f '' half) := hstrip.1.1.1.2.1.1
  have hcl : closure (f '' half) ⊆ f '' closure half := closure_minimal (image_mono subset_closure)
    (isClosed_closure.isCompact.image_of_continuousOn hf.emb.cont).isClosed
  have hbk : ∀ s : Side, bank f s = (s.select L R).openTrace := by
    intro s; cases s
    · exact hf.left
    · exact hf.right
  have hsh : ∀ s : Side, Shield s M (s.select L R) := by
    intro s; cases s
    · exact hL
    · exact hR
  have hconn : IsPreconnected M.openTrace :=
    (isPreconnected_Ioo.image _ (N17_2Window.continuous_run M).continuousOn)
  -- the frontier is off the middle path
  have hmiss : ∀ p ∈ M.openTrace, p ∈ closure (f '' half) → p ∈ f '' half := by
    intro p hp hc
    obtain ⟨q, hq, rfl⟩ := hcl hc
    have hp' := openTrace_simple hM.2.1 ▸ hp
    have side : ∀ s : Side, q ∈ s.physicalRay → False := fun s h => by
      have h1 : f q ∈ (s.select L R).openTrace := hbk s ▸ mem_image_of_mem f h
      exact disjoint_left.1 (hsh s).disj (image_mono Ioo_subset_Icc_self h1) hp
    rcases closed_cases hq with h | rfl | ⟨x, rfl⟩
    · exact ⟨q, h, rfl⟩
    · exact (hp'.2 (Or.inr (by rw [hf.emb.inf]; exact hM.1.2.1.symm))).elim
    · rcases lt_trichotomy x 0 with h | h | h
      · exact (side .left ⟨x, by simpa [Side.ray, Side.sign] using h, rfl⟩).elim
      · subst h
        exact (hp'.2 (Or.inl (by rw [realPt_zero, hf.zero]; exact hM.1.1.symm))).elim
      · exact (side .right ⟨x, by simpa [Side.ray, Side.sign] using h, rfl⟩).elim
  have hmeet : (M.openTrace ∩ f '' half).Nonempty := by
    by_contra hno
    have hdis : ∀ p ∈ f '' half, p ∉ M.trace := by
      intro p hp hm
      obtain ⟨q, hq, rfl⟩ := hp
      rcases trace_split M hm with h | h | h
      · exact hno ⟨_, h, ⟨q, hq, rfl⟩⟩
      · rw [hM.1.1, ← hf.zero] at h
        have := hf.emb.inj (subset_closure hq) N17_2Chart.pt_zero_mem h
        subst this
        exact realPt_not_half 0 (realPt_zero ▸ hq)
      · rw [hM.1.2.1, ← hf.emb.inf] at h
        have := hf.emb.inj (subset_closure hq) N17_2Chart.pole_mem h
        subst this
        obtain ⟨z, -, hz⟩ := hq
        exact OnePoint.coe_ne_infty _ hz
    have hall : ∀ s : Side, f '' half ⊆ onSphere (incident M s.sign).dom := by
      intro s
      have hN := middle_opp hM s
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ ∈ s.ray := ⟨s.sign, by
        show 0 < s.sign * s.sign; rw [sign_sq]; exact one_pos⟩
      have ha1 : f (realPt x₀) ∈ (s.select L R).openTrace := hbk s ▸ ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩
      have ha2 : f (realPt x₀) ∈ closure (f '' half) :=
        hf.emb.cont.image_closure ⟨_, realPt_mem x₀, rfl⟩
      have hat : f (realPt x₀) ∈ (s.select L R).trace := image_mono Ioo_subset_Icc_self ha1
      have haM : f (realPt x₀) ∉ M.trace := by
        intro h
        have ha1' := openTrace_simple (hsh s).simple ▸ ha1
        rcases trace_split M h with h | h | h
        · exact disjoint_left.1 (hsh s).disj hat h
        · exact ha1'.2 (Or.inl (h.trans (hM.1.1.trans (hsh s).chord.1.symm)))
        · exact ha1'.2 (Or.inr (h.trans (hM.1.2.1.trans (hsh s).chord.2.1.symm)))
      -- the region meets the pocket
      obtain ⟨p, hp1, hp2⟩ : (f '' half ∩ onSphere (incident M s.sign).dom).Nonempty := by
        rcases S1.closure_cases hN ((hsh s).sub hat) with h | h | h
        · have hoN : IsOpen (onSphere (incident M s.sign).dom) :=
            (hN.chord.2.2.2.2.1.1.1.1.2.1.1)
          obtain ⟨p, h1, h2⟩ := mem_closure_iff.1 ha2 _ hoN h
          exact ⟨p, h2, h1⟩
        · rw [opp_opp'] at h
          obtain ⟨v, hv, hve⟩ := h
          have hv' : s.opp.sign * v < 0 := by
            have : 0 < s.sign * v := hv
            rw [sign_opp]; linarith
          obtain ⟨ε, hε, h1⟩ := S1.near hN hv'
          have h2 : IsOpen (pt '' ball (v : ℂ) ε) := OnePoint.isOpenMap_coe _ isOpen_ball
          obtain ⟨p, ⟨z, hz, rfl⟩, h4⟩ := mem_closure_iff.1 ha2 _ h2
            (hve ▸ ⟨(v : ℂ), mem_ball_self hε, rfl⟩)
          exact ⟨pt z, h4, z, h1 ⟨hz, N17_2Chart.mem_half.1 (hf.emb.up.image_subset h4)⟩, rfl⟩
        · exact (haM h).elim
      obtain ⟨z, hz, rfl⟩ := hp2
      obtain ⟨z₀, -, e⟩ := hN.chord.2.2.2.1
      have h3 : IsPreconnected (pt ⁻¹' (f '' half)) := by
        rw [hf.emb.pre.image_half,
          show pt ⁻¹' (pt '' (localCoord f '' H)) = localCoord f '' H from
            preimage_image_eq _ OnePoint.coe_injective]
        exact (convex_halfSpace_im_gt 0).isPreconnected.image _ hf.emb.diff.continuousOn
      have h4 : pt ⁻¹' (f '' half) ⊆ H \ M.finiteTrace := fun w hw =>
        ⟨N17_2Chart.mem_half.1 (hf.emb.up.image_subset hw), hdis _ hw⟩
      have h5 := h3.subset_connectedComponentIn (show z ∈ pt ⁻¹' (f '' half) from hp1) h4
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨w, -, hw⟩ := hf.emb.up hq
      refine ⟨w, ?_, hw⟩
      rw [e] at hz ⊢
      rw [connectedComponentIn_eq hz]
      exact h5 (show pt w ∈ f '' half from hw ▸ ⟨q, hq, rfl⟩)
    have hi : pt Complex.I ∈ half := ⟨Complex.I, by show 0 < Complex.I.im; simp, rfl⟩
    have h1 : f (pt Complex.I) ∈ f '' half := ⟨_, hi, rfl⟩
    exact hdis _ h1 (pockets_meet hM .left (subset_closure (hall .left h1))
      (subset_closure (hall .right h1)))
  refine hconn.subset_left_of_subset_union ho isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun p hp => ?_) hmeet
  by_contra h
  rw [mem_union, not_or, notMem_compl_iff] at h
  exact h.1 (hmiss p hp h.2)

/-- The boundary of the half-plane. -/
theorem rim_eq : closure half \ half =
    {pt 0, pole} ∪ (Side.physicalRay .left ∪ Side.physicalRay .right) := by
  ext q
  constructor
  · rintro ⟨h1, h2⟩
    rcases closed_cases h1 with h | rfl | ⟨x, rfl⟩
    · exact (h2 h).elim
    · exact Or.inl (Or.inr rfl)
    · rcases lt_trichotomy x 0 with h | h | h
      · exact Or.inr (Or.inl ⟨x, by simpa [Side.ray, Side.sign] using h, rfl⟩)
      · subst h; exact Or.inl (Or.inl realPt_zero)
      · exact Or.inr (Or.inr ⟨x, by simpa [Side.ray, Side.sign] using h, rfl⟩)
  · have hr : ∀ x : ℝ, realPt x ∈ closure half \ half := fun x => ⟨realPt_mem x, realPt_not_half x⟩
    rintro ((rfl | rfl) | (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩))
    · exact realPt_zero ▸ hr 0
    · refine ⟨N17_2Chart.pole_mem, ?_⟩
      rintro ⟨z, -, hz⟩
      exact OnePoint.coe_ne_infty _ hz
    · exact hr x
    · exact hr x

theorem Btw.rim {L R : Curve} {f : SphereMap} (h : Btw L R f) (hL : halfChord L) (hR : halfChord R)
    : f '' (closure half \ half) = L.trace ∪ R.trace := by
  have ht : ∀ {c : Curve}, halfChord c → c.trace = {pt 0, pole} ∪ c.openTrace := fun {c} hc => by
    ext p
    constructor
    · intro hp
      rcases trace_split c hp with h | h | h
      · exact Or.inr h
      · exact Or.inl (Or.inl (h.trans hc.1))
      · exact Or.inl (Or.inr (h.trans hc.2.1))
    · rintro ((h | h) | h)
      · rw [h, ← hc.1]; exact start_mem c
      · rw [show p = pole from h, ← hc.2.1]; exact finish_mem c
      · exact image_mono Ioo_subset_Icc_self h
  have h1 := h.left
  have h2 := h.right
  unfold bank at h1 h2
  rw [rim_eq, image_union, image_union, h1, h2, image_pair, h.zero, h.emb.inf, ht hL, ht hR]
  ext p
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  tauto

end IGBlueprint.Lib.N9_4Fin
