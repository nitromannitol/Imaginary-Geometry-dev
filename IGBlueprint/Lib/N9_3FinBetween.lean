import IGBlueprint.Lib.N9_3FinOrient
import IGBlueprint.Lib.N7_3FinLast
import IGBlueprint.Lib.ChartChoice
import IGBlueprint.Updates

/-!
# Node 9.3: the chart between two shields

Two shields on the two sides of a middle path have an injective chart of the region between them which
stays in the half-plane (`between_exists`), and the redraw is the adjacent law read in this chart
(`redraw_eq`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N9_3Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin

/-! ### Curves under charts of a compact set -/

theorem map_facts' {K : Set Sph} (hK : IsCompact K) {c : Curve} {f : SphereMap} (hc : c.trace ⊆ K)
    (hf : ContinuousOn f K) : (c.map f).start = f c.start ∧ (c.map f).finish = f c.finish ∧
      (c.map f).trace = f '' c.trace := by
  rw [N17_2Chart.map_eq hK hc hf]
  refine ⟨?_, ?_, ?_⟩
  · rw [N4_3Rep.start_ofRaw, N17_2Chart.comp_apply, ← N17_2Chart.run_coe]
    rfl
  · rw [N4_3Rep.finish_ofRaw, N17_2Chart.comp_apply, ← N17_2Chart.run_coe]
    rfl
  · rw [N19_2.trace_ofRaw, N19_2.trace_eq_range]
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨c.rep u, ⟨u, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩

theorem simple_map' {K : Set Sph} (hK : IsCompact K) {c : Curve} {f : SphereMap} (hs : c.Simple)
    (hc : c.trace ⊆ K) (hf : ContinuousOn f K) (hi : InjOn f K) : (c.map f).Simple := by
  rw [N17_2Chart.map_eq hK hc hf]
  refine N4_5B.simple_ofRaw fun u v huv => ?_
  rw [N17_2Chart.comp_apply, N17_2Chart.comp_apply] at huv
  have h := hi (hc (N17_2Chart.rep_mem_trace c u)) (hc (N17_2Chart.rep_mem_trace c v)) huv
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at h
  exact Subtype.ext (hs u.2 v.2 h)

theorem openTrace_simple {c : Curve} (hs : c.Simple) :
    c.openTrace = c.trace \ {c.start, c.finish} := by
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, ?_⟩
    rintro (h | h)
    · exact ht.1.ne' (hs ⟨ht.1.le, ht.2.le⟩ h0 h)
    · exact ht.2.ne (hs ⟨ht.1.le, ht.2.le⟩ h1 h)
  · rintro ⟨⟨t, ht, rfl⟩, hn⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => hn (Or.inl ?_),
      lt_of_le_of_ne ht.2 fun e => hn (Or.inr ?_)⟩, rfl⟩
    · rw [← e]; rfl
    · rw [e]; rfl

theorem trace_split (c : Curve) {p : Sph} (hp : p ∈ c.trace) :
    p ∈ c.openTrace ∨ p = c.start ∨ p = c.finish := by
  obtain ⟨t, ht, rfl⟩ := hp
  rcases ht.1.eq_or_lt with h | h
  · exact Or.inr (Or.inl (by rw [← h]; rfl))
  rcases ht.2.eq_or_lt with h' | h'
  · exact Or.inr (Or.inr (by rw [h']; rfl))
  · exact Or.inl ⟨t, ⟨h, h'⟩, rfl⟩

/-! ### Injective charts -/

/-- An injective chart fixing the origin is a strip chart of its range. -/
theorem _root_.IGBlueprint.Lib.N7_3Fin.Emb.strip {f : SphereMap} (h : Emb f) (h0 : f (pt 0) = pt 0) :
    StripChart f (f '' half) (pt 0) pole := by
  have ho : IsOpen (f '' half) := by
    rw [h.pre.image_half]
    exact OnePoint.isOpenMap_coe _ (N3_2.open_upper_image h.diff h.injH)
  have hc : IsConnected (f '' half) := N1_2.isRegion_half.2.image _ (h.cont.mono subset_closure)
  refine ⟨⟨⟨⟨N1_2.isRegion_half, ⟨ho, hc⟩, (h.inj.mono subset_closure).bijOn_image,
    h.cont.mono subset_closure, fun z hz _ => ?_⟩, h.cont⟩, h0, h.inf⟩, h.inj⟩
  exact h.diff.differentiableAt (N1_1.isOpen_H.mem_nhds (N17_2Chart.mem_half.1 hz))

namespace S1

variable {s : Side} {A : Curve} {r : Pocket}

theorem closure_dom (h : Side1 s A r) : closure (onSphere r.dom) = r.chart '' closure half := by
  rw [← h.image]
  refine Subset.antisymm (closure_minimal (image_mono subset_closure)
    (isClosed_closure.isCompact.image_of_continuousOn h.emb.cont).isClosed) h.emb.cont.image_closure

theorem closure_cases (h : Side1 s A r) {p : Sph} (hp : p ∈ closure (onSphere r.dom)) :
    p ∈ onSphere r.dom ∨ p ∈ s.opp.physicalRay ∨ p ∈ A.trace := by
  rw [closure_dom h] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rcases closed_cases hq with h1 | rfl | ⟨x, rfl⟩
  · exact Or.inl (h.image ▸ ⟨q, h1, rfl⟩)
  · exact Or.inr (Or.inr (by rw [h.ends.2, ← h.fin]; exact finish_mem A))
  · rcases lt_or_ge (s.sign * x) 0 with hx | hx
    · refine Or.inr (Or.inl ?_)
      rw [← h.base, Pocket.base, bank, h.side]
      exact ⟨_, mem_opp.2 hx, rfl⟩
    · exact Or.inr (Or.inr (h.right hx))

theorem bank_opp (h : Side1 s A r) : bank r.chart s = A.openTrace := by
  have h1 := N14_1.first_last h.simple h.walk.start h.fin h.chord (by rw [h.side]; exact h.off)
  have h2 := h.chord.2.2.2.2.2.2.2.1
  rw [h.side, Pocket.arc, h1.1, h1.2, N1_1.part_zero_one] at h2
  cases s <;> exact h2

/-- Near a point of the avoided ray the upper half of a ball is in the pocket. -/
theorem near (h : Side1 s A r) {v : ℝ} (hv : s.sign * v < 0) :
    ∃ ε > 0, Metric.ball (v : ℂ) ε ∩ H ⊆ points r.dom := by
  have hvA : realPt v ∉ A.trace := fun hm => disjoint_left.1 h.walk.off hm (mem_opp.2 hv)
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 (N9_8.isClosed_finiteTrace A).isOpen_compl (v : ℂ) hvA
  have hvb : realPt v ∈ r.base := by rw [h.base]; exact mem_opp.2 hv
  obtain ⟨z₀, hz₀, hz₀i, hz₀d⟩ := N14_1.pocket_near_base h.chord hvb ε hε
  refine ⟨ε, hε, ?_⟩
  obtain ⟨z, -, e⟩ := h.chord.2.2.2.1
  have h6 : IsPreconnected (Metric.ball (v : ℂ) ε ∩ H) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have h7 := h6.subset_connectedComponentIn (F := H \ A.finiteTrace) ⟨hz₀, hz₀i⟩
    fun w hw => ⟨hw.2, hεA hw.1⟩
  rw [e] at hz₀d ⊢
  rwa [← connectedComponentIn_eq hz₀d] at h7

end S1

/-- A shield on the side `s` of the middle path `M`. -/
structure Shield (s : Side) (M A : Curve) : Prop where
  chord : halfChord A
  simple : A.Simple
  disj : Disjoint A.trace M.openTrace
  sub : A.trace ⊆ closure (onSphere (incident M s.sign).dom)

theorem middle_side1 {M : Curve} (hM : Middle M) (s : Side) :
    Side1 s M (incident M s.opp.sign) := by
  refine (side1_incident (s := s) ⟨hM.1.1, hM.1.2.2, ?_⟩ hM.2.1 hM.1.2.1).2
  refine disjoint_left.2 ?_
  rintro p hp ⟨x, hx, rfl⟩
  rcases trace_split M hp with h | h | h
  · exact realPt_not_half x (hM.2.2 h)
  · rw [hM.1.1, ← realPt_zero] at h
    rw [realPt_inj h] at hx
    simp [Side.ray] at hx
  · rw [hM.1.2.1] at h
    exact OnePoint.coe_ne_infty _ h

theorem ray_not_middle {M : Curve} (hM : Middle M) (s : Side) {p : Sph} (hp : p ∈ s.physicalRay) :
    p ∉ M.trace := fun h => by
  have h1 := (middle_side1 hM s.opp).walk.off
  have e : s.opp.opp = s := by cases s <;> rfl
  rw [e] at h1
  exact disjoint_left.1 h1 h hp

theorem disj_rays (s : Side) {p : Sph} (h : p ∈ s.physicalRay) (h' : p ∈ s.opp.physicalRay) :
    False := by
  obtain ⟨x, hx, rfl⟩ := h
  have h1 := mem_opp.1 h'
  have h2 : 0 < s.sign * x := hx
  linarith

/-- The closures of the two pockets of a middle path meet on it. -/
theorem pockets_meet {M : Curve} (hM : Middle M) (s : Side) {p : Sph}
    (h1 : p ∈ closure (onSphere (incident M s.sign).dom))
    (h2 : p ∈ closure (onSphere (incident M s.opp.sign).dom)) : p ∈ M.trace := by
  have e : s.opp.opp = s := by cases s <;> rfl
  have a := middle_side1 hM s.opp
  rw [e] at a
  have b := middle_side1 hM s
  have hbo := b.chord.2.2.2.2.1.1.1.1.2.1.1
  have hao := a.chord.2.2.2.2.1.1.1.1.2.1.1
  have hnray : ∀ {t : Side} {r : Pocket}, Side1 t M r → ∀ q ∈ t.physicalRay,
      q ∉ closure (onSphere r.dom) := by
    intro t r hr q hq hc
    rcases S1.closure_cases hr hc with h | h | h
    · obtain ⟨z, hz, e⟩ := h
      obtain ⟨x, -, rfl⟩ := hq
      exact realPt_not_half x ⟨z, (hr.dom_sub hz).1, e⟩
    · exact disj_rays t hq h
    · exact ray_not_middle hM t hq h
  have hdis : Disjoint (points (incident M s.sign).dom) (points (incident M s.opp.sign).dom) := by
    refine disjoint_left.2 fun w hw hw' => ?_
    have h3 := ChartChoice.comp_eq a.chord.2.2.2.1 b.chord.2.2.2.1 hw hw'
    have h4 : realPt s.sign ∈ closure (onSphere (incident M s.sign).dom) := by
      rw [S1.closure_dom a]
      have h5 : realPt s.sign ∈ (incident M s.sign).base := by
        rw [a.base, e]
        exact ⟨_, by show 0 < s.sign * s.sign; rw [sign_sq]; exact one_pos, rfl⟩
      obtain ⟨_, ⟨y, -, rfl⟩, h6⟩ := h5
      exact ⟨_, realPt_mem y, h6⟩
    have h7 : onSphere (incident M s.sign).dom = onSphere (incident M s.opp.sign).dom :=
      congrArg (fun S => pt '' S) h3
    rw [h7] at h4
    exact hnray b _ ⟨_, by show 0 < s.sign * s.sign; rw [sign_sq]; exact one_pos, rfl⟩ h4
  have hdis' : Disjoint (onSphere (incident M s.sign).dom) (onSphere (incident M s.opp.sign).dom) :=
    disjoint_image_of_injective OnePoint.coe_injective hdis
  rcases S1.closure_cases a h1 with h | h | h
  · exact (disjoint_left.1 (hdis'.closure_right hao) h h2).elim
  · rw [e] at h
    exact (hnray b p h h2).elim
  · exact h

theorem Shield.meet {s : Side} {M A B : Curve} (hM : Middle M) (hA : Shield s M A)
    (hB : Shield s.opp M B) {p : Sph} (h1 : p ∈ A.trace) (h2 : p ∈ B.trace) :
    p = pt 0 ∨ p = pole := by
  have h3 := pockets_meet hM s (hA.sub h1) (hB.sub h2)
  rcases trace_split M h3 with h | h | h
  · exact (disjoint_left.1 hA.disj h1 h).elim
  · exact Or.inl (h.trans hM.1.1)
  · exact Or.inr (h.trans hM.1.2.1)

theorem Shield.walk {s : Side} {M A : Curve} (hM : Middle M) (hA : Shield s M A) : Walk s A := by
  have e : s.opp.opp = s := by cases s <;> rfl
  have a := middle_side1 hM s.opp
  rw [e] at a
  refine ⟨hA.chord.1, hA.chord.2.2, disjoint_left.2 fun p hp hs => ?_⟩
  rcases S1.closure_cases a (hA.sub hp) with h | h | h
  · obtain ⟨z, hz, e⟩ := h
    obtain ⟨x, -, rfl⟩ := hs
    exact realPt_not_half x ⟨z, (a.dom_sub hz).1, e⟩
  · rw [e] at h
    exact disj_rays s h hs
  · exact ray_not_middle hM s.opp hs h

/-- The far pocket of a shield contains the opposite pocket of the middle path. -/
theorem Shield.far {s : Side} {M A : Curve} (hM : Middle M) (hA : Shield s M A) {p : Pocket}
    (hp : Side1 s A p) :
    closure (onSphere (incident M s.opp.sign).dom) ⊆ closure (onSphere p.dom) := by
  have b := middle_side1 hM s
  have hbo := b.chord.2.2.2.2.1.1.1.1.2.1
  refine closure_mono (image_mono ?_)
  have hv : s.sign * s.opp.sign < 0 := by rw [sign_opp, mul_neg, sign_sq]; norm_num
  obtain ⟨ε, hε, h1⟩ := S1.near b hv
  obtain ⟨δ, hδ, h2⟩ := S1.near hp hv
  set w : ℂ := (s.opp.sign : ℂ) + (min ε δ / 2 : ℝ) * Complex.I with hw
  have hpos : 0 < min ε δ / 2 := by positivity
  have hwH : w ∈ H := by
    show 0 < w.im
    simp [hw, hε, hδ]
  have hwn : dist w (s.opp.sign : ℂ) = min ε δ / 2 := by
    rw [dist_eq_norm, hw, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  have w1 : w ∈ points (incident M s.opp.sign).dom := h1 ⟨by
    rw [Metric.mem_ball, hwn]
    linarith [min_le_left ε δ], hwH⟩
  have w2 : w ∈ points p.dom := h2 ⟨by
    rw [Metric.mem_ball, hwn]
    linarith [min_le_right ε δ], hwH⟩
  obtain ⟨z, -, e⟩ := hp.chord.2.2.2.1
  rw [e] at w2 ⊢
  rw [connectedComponentIn_eq w2]
  obtain ⟨z', -, e'⟩ := b.chord.2.2.2.1
  have hc : IsPreconnected (points (incident M s.opp.sign).dom) := by
    rw [e']
    exact isPreconnected_connectedComponentIn
  refine hc.subset_connectedComponentIn w1 fun q hq => ⟨(b.dom_sub hq).1, fun hqA => ?_⟩
  have h3 := pockets_meet hM s (hA.sub hqA) (subset_closure ⟨q, hq, rfl⟩)
  exact (b.dom_sub hq).2 h3

/-- **The chart between two shields.** -/
theorem between_exists {s : Side} {M A B : Curve} (hM : Middle M) (hA : Shield s M A)
    (hB : Shield s.opp M B) : ∃ f : SphereMap, Emb f ∧ f (pt 0) = pt 0 ∧ bank f s = A.openTrace ∧
      bank f s.opp = B.openTrace := by
  have e : s.opp.opp = s := by cases s <;> rfl
  have hp := (side1_incident (hA.walk hM) hA.simple hA.chord.2.1).2
  set p := incident A s.opp.sign
  set g := p.chart
  have hg := hp.emb
  set K := g '' closure half with hK
  have hKc : IsCompact K := isClosed_closure.isCompact.image_of_continuousOn hg.cont
  have hBK : B.trace ⊆ K := by
    rw [hK, ← S1.closure_dom hp]
    exact hB.sub.trans (hA.far hM hp)
  set j := InverseOn g (closure half) with hj
  have hjc : ContinuousOn j K :=
    N14_1.continuousOn_inverseOn isClosed_closure.isCompact hg.cont hg.inj
  have hjs : ∀ q ∈ K, j q ∈ closure half ∧ g (j q) = q := fun q hq => N14_1.inverseOn_spec hq
  have hjg : ∀ q ∈ closure half, j (g q) = q := fun q hq =>
    hg.inj (hjs _ ⟨q, hq, rfl⟩).1 hq (hjs _ ⟨q, hq, rfl⟩).2
  have hji : InjOn j K := fun a ha b hb h => by rw [← (hjs a ha).2, ← (hjs b hb).2, h]
  obtain ⟨m1, m2, m3⟩ := map_facts' hKc hBK hjc
  set B' := B.map j with hB'
  have hs' : B'.Simple := simple_map' hKc hB.simple hBK hjc hji
  have hst : B'.start = pt 0 := by
    rw [m1, hB.chord.1]
    conv_lhs => rw [← hp.ends.1]
    exact hjg _ N17_2Chart.pt_zero_mem
  have hfi : B'.finish = pole := by
    rw [m2, hB.chord.2.1]
    conv_lhs => rw [← hp.ends.2]
    exact hjg _ N17_2Chart.pole_mem
  have hsub : B'.trace ⊆ closure half := by
    rw [m3]
    rintro _ ⟨q, hq, rfl⟩
    exact (hjs q (hBK hq)).1
  have hoff : Disjoint B'.trace s.opp.opp.physicalRay := by
    rw [e]
    refine disjoint_left.2 ?_
    rintro _ hq ⟨x, hx, rfl⟩
    rw [m3] at hq
    obtain ⟨b, hb, hbq⟩ := hq
    have h1 : g (realPt x) = b := by rw [← hbq]; exact (hjs b (hBK hb)).2
    have h2 : g (realPt x) ∈ A.trace := hp.right (le_of_lt hx)
    have h3 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hx
    rcases hA.meet hM hB (h1 ▸ h2) hb with h | h
    · rw [← h1, ← hp.ends.1, ← realPt_zero] at h
      exact h3 (realPt_inj (hg.inj (realPt_mem x) (realPt_mem 0) h))
    · rw [← h1, ← hp.ends.2] at h
      exact OnePoint.coe_ne_infty _ (hg.inj (realPt_mem x) N17_2Chart.pole_mem h)
  have hq := (side1_incident (s := s.opp) ⟨hst, hsub, hoff⟩ hs' hfi).2
  set q := incident B' s.opp.opp.sign
  refine ⟨g ∘ q.chart, hg.comp hq.emb, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, hq.ends.1]
    exact hp.ends.1
  · rw [bank, image_comp]
    have h1 := hq.base
    rw [Pocket.base, bank, hq.side, e] at h1
    rw [h1]
    exact S1.bank_opp hp
  · rw [bank, image_comp]
    have h1 := S1.bank_opp hq
    rw [bank] at h1
    rw [h1, openTrace_simple hs', openTrace_simple hB.simple]
    ext y
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      rw [m3] at hz
      obtain ⟨b, hb, rfl⟩ := hz
      rw [(hjs b (hBK hb)).2]
      refine ⟨hb, fun hn => hz' ?_⟩
      rcases hn with rfl | rfl
      · exact Or.inl m1.symm
      · exact Or.inr m2.symm
    · rintro ⟨hy, hy'⟩
      refine ⟨j y, ⟨by rw [m3]; exact ⟨y, hy, rfl⟩, fun hn => hy' ?_⟩, (hjs y (hBK hy)).2⟩
      rcases hn with h | h
      · exact Or.inl (hji (hBK hy) (hBK (start_mem B)) (h.trans m1))
      · exact Or.inr (hji (hBK hy) (hBK (finish_mem B)) (h.trans m2))

/-- **The redraw between two shields, in a chart that stays in the half-plane.** -/
theorem betweenLaw_shields {k : ℝ} (hk : ordinary k) {M L R : Curve} (hM : Middle M)
    (hL : Shield .left M L) (hR : Shield .right M R) (l r : ℝ)
    (htr : ∀ᵐ c ∂adjLaw k l r, c.trace ⊆ closure half) :
    ∃ f : SphereMap, Emb f ∧ f (pt 0) = pt 0 ∧ bank f .left = L.openTrace ∧
      bank f .right = R.openTrace ∧ betweenLaw L R (adjLaw k l r) = inChart f (adjLaw k l r) := by
  obtain ⟨f, hf, h0, h1, h2⟩ := between_exists hM hL hR
  refine ⟨f, hf, h0, h1, h2, ?_⟩
  have hbet : IsBetween L R (f '' half) f := by
    refine ⟨?_, ?_, ?_, h1, h2⟩
    · rw [hL.chord.1, hL.chord.2.1]
      exact hf.strip h0
    · rw [hR.chord.1, hL.chord.1]
    · rw [hR.chord.2.1, hL.chord.2.1]
  refine ChartChoice.betweenLaw_eq hbet hL.chord.2.1 (fun U' g hg => ?_)
    (ChartChoice.adjLaw_dil hk.1 l r) htr
  have hs := hg.1
  rw [hL.chord.1, hL.chord.2.1] at hs
  refine region_unique hs (hf.strip h0) fun s => ?_
  cases s
  · rw [hg.2.2.2.1, h1]
  · exact hg.2.2.2.2.trans h2.symm

end IGBlueprint.Lib.N9_3Fin
