import IGBlueprint.Lib.N14_1FinTrcRfiTst

/-!
# Completions of a record, part 4: the tip of a record, and measurable completions

`tip_facts`: the tip of the record is on the line `v`, near the axis; the rest of the record is in the box to the right of `v`, or
after `w`. `cont_ofFun`: curves which depend continuously on a parameter. `glued`, `measurable_glued`, `glued_eq`: the completed
curve as a measurable function of the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N11_3Fin
open IGBlueprint.Lib.N14_1FinTrcInn (Cross pic tm oth)
open IGBlueprint.Lib.N1_1J (joinC measurable_joinC joinC_eq_join)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {n : ℕ} {G : End → EndBox} {U : End → Region} {x : Curve}

/-- The record in a picture, near its tip and after it. -/
structure Tip (G : EndBox) (R : Curve) : Prop where
  start : ∃ z ∈ EndBox.frame, z.re = 0 ∧ |z.im| ≤ 1 / 2 ∧ R.start = G.F z
  rest : ∀ p ∈ R.trace, p = R.start ∨ (∃ z ∈ EndBox.frame, 0 < z.re ∧ |z.im| ≤ 1 / 2 ∧ p = G.F z) ∨
    (p ∈ (G.fromW R).trace ∧ p ∉ G.F '' {z ∈ EndBox.frame | z.re ≤ 3 / 2 ∧ |z.im| ≤ 2})
  simple : R.Simple
  half : R.trace ⊆ closure half

theorem toP_closure (n : ℕ) (e : End) (hc : halfChord x) : ∀ p ∈ x.trace, toP n e p ∈ closure half := by
  intro p hp
  have h2 : pt 0 ∈ closure half := hc.1 ▸ hc.2.2 ⟨0, I0, rfl⟩
  have h3 : pole ∈ closure half := hc.2.1 ▸ hc.2.2 ⟨1, I1, rfl⟩
  have h0 := toP_ends n
  rcases point_cases p with rfl | rfl | ⟨ζ, rfl⟩
  · cases e
    · rw [h0.1]; exact h2
    · rw [h0.2.2.1]; exact h3
  · cases e
    · rw [h0.2.1]; exact h3
    · rw [h0.2.2.2]; exact h2
  · have h1 : 0 ≤ (Complex.exp ζ).im := N6_3Fin.closure_half_coe (hc.2.2 hp)
    rw [Complex.exp_im] at h1
    have h4 : 0 ≤ Real.sin ζ.im := by
      by_contra h; exact absurd h1 (not_le.2 (mul_neg_of_pos_of_neg (Real.exp_pos _) (not_le.1 h)))
    cases e
    · rw [(toP_log n ζ).1]
      refine N6_1.pt_mem_closure_half' ?_
      rw [Complex.exp_im]; simpa using mul_nonneg (Real.exp_pos _).le h4
    · rw [(toP_log n ζ).2]
      refine N6_1.pt_mem_closure_half' ?_
      rw [Complex.exp_im]; simpa using mul_nonneg (Real.exp_pos _).le h4

theorem tip_facts (hG : ∀ e, (G e).valid) (hA : ∀ e, ∀ p ∈ (G e).area, ¬ high n p) (hU : ∀ e, ∀ p ∈ U e, low n p)
    (hc : halfChord x) (hs : x.Simple) (hx : ∀ e, Pass (G e) (U e) (cen n e x)) (e : End) :
    Tip (G e) (cen n e (reading n G x)) := by
  obtain ⟨S, T, ht⟩ := exists_times hG hA hU hc hx
  have c := N17_2Window.continuous_run x
  have pc : ContinuousOn (pic n e x) I := by rw [pic_eq]; exact (picF_cont c).continuousOn
  have q := ht.cr e
  have o := ht.ord e
  have mT : T e ∈ I := ⟨q.S0.trans q.ST, q.T1⟩
  have mS : S e ∈ I := ⟨q.S0, q.ST.trans q.T1⟩
  have mS' : 1 - S (oth e) ∈ I := ⟨by linarith [mT.1], by linarith [ht.Spos (oth e)]⟩
  have hP := hx e
  rw [N14_1FinTrcInn.cen_eq] at hP
  obtain ⟨-, x2, x3, x4, -⟩ := q.pieces (hG e) pc le_rfl q.S0 q.T1 le_rfl
  obtain ⟨-, -, -, y4, -⟩ := q.pieces (hG e) pc q.S0 le_rfl (b := 1 - S (oth e)) (by linarith) mS'.2
  have hmid := hP.mid
  have hin := hP.inn.2
  rw [x2, seg_trace pc mS mT, uIcc_of_le q.ST] at hmid
  rw [x4, seg_trace pc mT I1, uIcc_of_le q.T1] at hin
  rw [ht.record hG e]
  have e1 : (seg (pic n e x) (S e) (1 - S (oth e))).start = pic n e x (S e) := (seg_ends pc mS mS').1
  have vz : ∀ z ∈ EndBox.frame, z.re = 0 → (G e).F z ∈ (G e).v := fun z hz h0 => ⟨z, ⟨hz, h0⟩, rfl⟩
  have inj : ∀ s ∈ I, ∀ t ∈ I, pic n e x s = pic n e x t → s = t := fun s hs' t ht' he => by
    rw [pic_eq] at he
    have h1 := congrArg (ofP n e) he
    unfold picF at h1
    rw [ofP_toP, ofP_toP] at h1
    have h2 := hs (tm_mem e hs') (tm_mem e ht') h1
    cases e
    · exact h2
    · simp only [tm] at h2; linarith
  refine ⟨?_, fun p hp => ?_, ?_, ?_⟩
  · obtain ⟨z, ⟨hz, h1, h2⟩, h3⟩ := hmid ⟨S e, ⟨le_rfl, q.ST⟩, rfl⟩
    obtain ⟨z', ⟨hz', h4⟩, h5⟩ := q.v
    have := (hG e).2.1 hz hz' (h3.trans h5.symm)
    exact ⟨z, hz, by rw [this, h4], h1, by rw [e1, h3]⟩
  · rw [e1]
    rw [seg_trace pc mS mS', uIcc_of_le (by linarith [q.ST])] at hp
    obtain ⟨s, h1, rfl⟩ := hp
    rcases h1.1.eq_or_lt with h2 | h2
    · exact Or.inl (by rw [h2])
    rcases le_total s (T e) with h3 | h3
    · right; left
      obtain ⟨z, ⟨hz, h4, h5⟩, h6⟩ := hmid ⟨s, ⟨h1.1, h3⟩, rfl⟩
      refine ⟨z, hz, h5.1.lt_of_ne fun h => ?_, h4, h6.symm⟩
      exact q.v_off s ⟨h2, h3⟩ (h6 ▸ vz z hz h.symm)
    · right; right
      refine ⟨?_, fun h4 => disjoint_left.1 hin ⟨s, ⟨h3, h1.2.trans mS'.2⟩, rfl⟩ h4⟩
      rw [y4, seg_trace pc mT mS', uIcc_of_le (by linarith)]
      exact ⟨s, ⟨h3, h1.2⟩, rfl⟩
  · unfold seg
    refine simple_ofFun (seg_cont pc mS mS') fun u hu v hv he => ?_
    have h1 := inj _ (mid_mem mS mS' hu) _ (mid_mem mS mS' hv) he
    have h2 : S e < 1 - S (oth e) := by
      refine lt_of_le_of_ne (by linarith [q.ST]) fun h => ?_
      have h3 : S e = T e := le_antisymm q.ST (by linarith)
      exact disjoint_left.1 (vw_disjoint (hG e)) q.v (h3 ▸ q.w)
    have h3 : (1 - S (oth e) - S e) * (u - v) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h <;> linarith
  · rw [seg_trace pc mS mS']
    rintro _ ⟨s, hs', rfl⟩
    rw [pic_eq]
    exact toP_closure n e hc _ ⟨_, tm_mem e ((convex_Icc (0 : ℝ) 1).ordConnected.uIcc_subset mS mS' hs'), rfl⟩

/-! ### Measurable completions -/

/-- Curves which depend continuously on a parameter. -/
theorem cont_ofFun {X : Type*} [TopologicalSpace X] {A : Set X} {Φ : X → ℝ → Sph}
    (h : ContinuousOn (fun q : X × ℝ => Φ q.1 q.2) (A ×ˢ I)) : ContinuousOn (fun p => Curve.ofFun (Φ p)) A := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun q : A × unitInterval => Φ q.1 q.2 :=
    h.comp_continuous (f := fun q : A × unitInterval => ((q.1 : X), (q.2 : ℝ))) (by fun_prop) fun q => ⟨q.1.2, q.2.2⟩
  let g : A → RawCurve := fun p => ⟨fun u => Φ p u, h1.comp (by fun_prop : Continuous fun u : unitInterval => (p, u))⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ h1
  have e : A.domRestrict (fun p => Curve.ofFun (Φ p)) = Curve.ofRaw ∘ g := by
    funext p; exact N1_2.ofFun_eq_ofRaw fun u => rfl
  rw [e]
  exact CurveBorel.continuous_ofRaw.comp hg

/-- The completed curve, with the measurable join. -/
def glued (n : ℕ) (E : Curve → End → Curve) (r : Curve) : Curve :=
  joinC (unc n .bottom (E r .bottom), joinC (r, unc n .top (E r .top)))

theorem measurable_glued {E : Curve → End → Curve} (h : ∀ e, Measurable fun r => E r e) : Measurable (glued n E) :=
  measurable_joinC.comp (((measurable_unc n _).comp (h _)).prodMk
    (measurable_joinC.comp (measurable_id.prodMk ((measurable_unc n _).comp (h _)))))

theorem glued_eq {E : Curve → End → Curve} {r : Curve} (h : ∀ e, (E r e).finish = (cen n e r).start) :
    glued n E r = comp n (E r) r := by
  have c : ∀ y : Curve, Continuous y.run := N17_2Window.continuous_run
  have h1 : ∀ e, (E r e).run 1 = toP n e (r.run (tm e 0)) := fun e => by
    refine (h e).trans ?_
    conv_lhs => rw [seg_run r, cen_seg (c r)]
    exact (seg_ends (picF_cont (c r)).continuousOn I0 I1).1
  have hb : (unc n .bottom (E r .bottom)).finish = r.start := by
    conv_lhs => rw [seg_run (E r .bottom), unc_seg_b (c _) I0 I1]
    rw [(seg_ends ((ofP_cont n _).comp (c _)).continuousOn I0 I1).2]
    show ofP n .bottom ((E r .bottom).run 1) = _
    rw [h1, ofP_toP]; rfl
  have ht : r.finish = (unc n .top (E r .top)).start := by
    conv_rhs => rw [seg_run (E r .top), unc_seg_t (c _) I0 I1]
    rw [(seg_ends ((ofP_cont n _).comp (c _)).continuousOn I1 I0).1]
    show _ = ofP n .top ((E r .top).run 1)
    rw [h1, ofP_toP]; simp only [tm, sub_zero]; rfl
  unfold glued comp
  rw [joinC_eq_join ht, joinC_eq_join]
  rw [hb, N42_1Fin.start_join ht]

end IGBlueprint.Lib.N14_1FinTrc
