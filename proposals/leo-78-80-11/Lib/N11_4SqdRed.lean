import IGBlueprint.Lib.N11_4SqdTop

/-! # Node 11.4, the middle of a walk: the readings of the new chord

`Top.reads`: at a point `x` of the line the new chord reads what the old one reads at `h x`, if this is on the line, and what the rail of the same half reads, if
`h x` is on the end of the gate. Finitely many points are left out. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw

variable {far : Bool} {N : ℕ} {B δ : ℝ} {g : ℂ → Sph} {E : Comparison 1} {L : ℂ → Sph} {h : SphereMap}

/-- The rail `b` beyond the middle line, and the half of the end next to it. -/
def bend (b : Bool) : Set ℂ := {p | p ∈ long ∧ p.im = (if b then 1 else 0) ∧ 0 ≤ p.re} ∪ {p | p ∈ long ∧ p.re = 4 ∧ (if b then 1/2 < p.im else p.im < 1/2)}

/-- The inner points of a half of the end. -/
def half4 (b : Bool) : Set ℂ := {p | p.re = 4 ∧ (if b then p.im ∈ Ioo (1/2 : ℝ) 1 else p.im ∈ Ioo (0 : ℝ) (1/2))}

/-- The corner of the middle line on the rail `b`. -/
def foot (b : Bool) : ℂ := ⟨0, if b then 1 else 0⟩

theorem bend_long (b : Bool) : bend b ⊆ long := by rintro p (h | h) <;> exact h.1

theorem half4_bend (b : Bool) : half4 b ⊆ bend b := by
  rintro p ⟨h1, h2⟩
  refine Or.inr ⟨⟨by rw [h1]; norm_num, ?_⟩, h1, ?_⟩
  · cases b
    · exact ⟨(show p.im ∈ Ioo (0 : ℝ) (1/2) from h2).1.le, by linarith [(show p.im ∈ Ioo (0 : ℝ) (1/2) from h2).2]⟩
    · exact ⟨by linarith [(show p.im ∈ Ioo (1/2 : ℝ) 1 from h2).1], (show p.im ∈ Ioo (1/2 : ℝ) 1 from h2).2.le⟩
  · cases b
    · exact (show p.im ∈ Ioo (0 : ℝ) (1/2) from h2).2
    · exact (show p.im ∈ Ioo (1/2 : ℝ) 1 from h2).1

theorem foot_bend (b : Bool) : foot b ∈ bend b := by
  refine Or.inl ⟨⟨by simp [foot], ?_⟩, rfl, le_rfl⟩
  cases b <;> simp [foot]

theorem foot_rail (b : Bool) : foot b ∈ withRails \ rect := by
  refine ⟨⟨by simp [foot], ?_⟩, fun k => ?_⟩
  · cases b <;> simp [foot]
  · have := k.2
    cases b <;> simp [foot] at this

theorem long_convex : Convex ℝ long := by
  rw [long_eq]; exact ((convex_Icc _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)

theorem bend_conn (b : Bool) : IsPreconnected (bend b) := by
  have c1 : Convex ℝ {p : ℂ | p ∈ long ∧ p.im = (if b then 1 else 0) ∧ 0 ≤ p.re} :=
    long_convex.inter ((convex_hyperplane (f := Complex.imLm.toFun) Complex.imLm.isLinear _).inter (convex_halfSpace_re_ge 0))
  have c2 : Convex ℝ {p : ℂ | p ∈ long ∧ p.re = 4 ∧ (if b then 1/2 < p.im else p.im < 1/2)} := by
    refine long_convex.inter ((convex_hyperplane (f := Complex.reLm.toFun) Complex.reLm.isLinear 4).inter ?_)
    cases b
    · exact convex_halfSpace_im_lt _
    · exact convex_halfSpace_im_gt _
  refine IsPreconnected.union (⟨4, if b then 1 else 0⟩ : ℂ) ⟨⟨by norm_num, ?_⟩, rfl, by norm_num⟩ ⟨⟨by norm_num, ?_⟩, rfl, ?_⟩ c1.isPreconnected c2.isPreconnected <;>
    cases b <;> norm_num

section
variable (hv : Comparison.validW E N B δ) (hs : Shut far δ g E) (hL : Low E g L) (hT : Top E L h)
include hv hs hL hT

theorem Top.pole_eq : h pole = pole ∨ h pole = L ⟨4, 1/2⟩ := by
  cases hf : far
  · exact Or.inl (hT.near hv hs hf)
  · exact Or.inr (hT.away hv hs hL hf)

/-- A point over the bend lies on the line, off `0`. -/
theorem Top.over_bend {b : Bool} {p : ℂ} (hp : p ∈ bend b) {u : Sph} (hu : u ∈ closure half) (e : h u = L p) : ∃ v : ℝ, v ≠ 0 ∧ u = realPt v := by
  have hpl := bend_long b hp
  have h1 : u ∉ half := fun k => by
    have k1 : L p ∈ cutPart E L := by rw [← e, ← hT.image]; exact mem_image_of_mem h k
    rcases hp with hp | hp
    · have := ((hL.half_iff hs hpl).1 (hL.cut_half hv hs k1)).2
      rw [hp.2.1] at this
      cases b <;> simp at this
    · exact (hL.cut_off hv hs k1).2 ⟨p, ⟨hpl, hp.2.1⟩, rfl⟩
  have h2 : u ≠ pole := by
    rintro rfl
    rcases hT.pole_eq hv hs hL with k | k
    · exact hL.ne_pole hs hpl (e.symm.trans k)
    · have := hL.inj hs hpl (⟨by norm_num, by norm_num⟩ : (⟨4, 1/2⟩ : ℂ) ∈ long) (e.symm.trans k)
      rw [this] at hp
      rcases hp with hp | hp
      · have := hp.2.1; cases b <;> norm_num at this
      · have := hp.2.2; cases b <;> norm_num at this
  have h3 : u ≠ pt 0 := by
    rintro rfl
    exact hL.ne_zero hs hpl (e.symm.trans (hT.zero hv))
  induction u using OnePoint.rec with
  | infty => exact absurd rfl h2
  | coe z =>
    have h4 : z.im = 0 := le_antisymm (not_lt.1 fun k' => h1 ⟨z, k', rfl⟩) (N1_1.mem_closure_half hu)
    have hz : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h4])
    exact ⟨z.re, fun k => h3 (by show pt z = pt 0; rw [hz, k]; rfl), congrArg pt hz⟩

/-- **The half of the end and the rail next to it lie on one side of `0`.** -/
theorem Top.one_side {b : Bool} {p q : ℂ} (hp : p ∈ bend b) (hq : q ∈ bend b) {u v : ℝ} (eu : h (realPt u) = L p) (ev : h (realPt v) = L q) : 0 < u * v := by
  have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hc : Continuous fun x : closure half => h x := hT.ext.2.domRestrict
  have hi : Function.Injective fun x : closure half => h x := fun x y e => Subtype.ext (hT.inj x.2 y.2 e)
  have hemb := hc.isClosedEmbedding hi
  have hran : L '' bend b ⊆ range fun x : closure half => h x := by
    have h1 : closure (cutPart E L) ⊆ h '' closure half := by
      rw [← hT.image]
      exact closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn hT.ext.2).isClosed
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨u, hu, e⟩ := h1 (hL.long_sub hv hs ⟨p, bend_long b hp, rfl⟩)
    exact ⟨⟨u, hu⟩, e⟩
  set S : Set (closure half) := (fun x : closure half => h x) ⁻¹' (L '' bend b) with hS
  have cS : IsPreconnected S := by
    refine hemb.isInducing.isPreconnected_image.1 ?_
    rw [hS, image_preimage_eq_of_subset hran]
    exact (bend_conn b).image _ (hL.cont.mono (bend_long b))
  have key : ∀ x ∈ S, ∃ v : ℝ, v ≠ 0 ∧ (x : Sph) = realPt v := by
    rintro x ⟨p, hp, e⟩
    exact hT.over_bend hv hs hL hp x.2 e.symm
  have cr : ContinuousOn (fun x : closure half => (value x).re) S := by
    refine Complex.continuous_re.comp_continuousOn ((N10_8Fin.Wc.value_cont (K := {p | p ≠ pole}) (fun h => h rfl)).comp continuous_subtype_val.continuousOn fun x hx => ?_)
    obtain ⟨v, -, e⟩ := key x hx
    show (x : Sph) ≠ pole
    rw [e]; exact OnePoint.coe_ne_infty _
  have cI := (cS.image _ cr).ordConnected
  have m1 : u ∈ (fun x : closure half => (value x).re) '' S := ⟨⟨realPt u, N2_9.realPt_mem_closure_half u⟩, ⟨p, hp, eu.symm⟩, rfl⟩
  have m2 : v ∈ (fun x : closure half => (value x).re) '' S := ⟨⟨realPt v, N2_9.realPt_mem_closure_half v⟩, ⟨q, hq, ev.symm⟩, rfl⟩
  have m0 : (0 : ℝ) ∉ (fun x : closure half => (value x).re) '' S := by
    rintro ⟨x, hx, e⟩
    obtain ⟨w, hw, e'⟩ := key x hx
    have e : (value x).re = 0 := e
    rw [e'] at e; exact hw e
  by_contra hn
  rcases mul_nonpos_iff.1 (not_lt.1 hn) with k | k
  · exact m0 (cI.out m2 m1 ⟨k.2, k.1⟩)
  · exact m0 (cI.out m1 m2 ⟨k.1, k.2⟩)

/-- The gate in the two charts. -/
theorem Top.gate {p : ℂ} (hp : p ∈ withRails) : h (E.alt.gate 0 p) = L p := by
  obtain ⟨-, -, hc, -⟩ := hv.2.2.2.1 true
  have h1 := (hc 0).1
  have h2 := (hc 0).2.2.1
  have hcl : MapsTo ((E.A true).gate 0) withRails (closure half) := fun q hq =>
    ((h1 q hq).mono N11_4Tfr.rect_sub).mem_closure (withRails_closure hq) h2
  refine EqOn.of_subset_closure (s := rect) (f := h ∘ (E.A true).gate 0) (g := L) (fun q hq => ?_) (hT.ext.2.comp h1 hcl) (hL.cont.mono withRails_sub_long)
    N11_4Tfr.rect_sub withRails_closure hp
  have k1 : h ((E.A true).gate 0 q) ∈ half := hL.cut_half hv hs (hT.image ▸ mem_image_of_mem h (h2 hq))
  refine inj_f hv false k1 (hL.maps (rect_inn hq)) ?_
  exact ((hT.pic (subset_closure (h2 hq))).trans (hs.place true (N11_4Tfr.rect_sub hq))).trans (hL.pic (rect_sub_long hq)).symm

end

/-- The points which are left out. -/
def bad (L : ℂ → Sph) : Fin 6 → Sph := ![L ⟨-4, 0⟩, L ⟨-4, 1⟩, L ⟨4, 0⟩, L ⟨4, 1⟩, L ⟨4, 1/2⟩, pole]

theorem ray_eq {s s' : Side} {x : ℝ} (h : x ∈ s.ray) (h' : x ∈ s'.ray) : s = s' := by
  have h : 0 < s.sign * x := h
  have h' : 0 < s'.sign * x := h'
  cases s <;> cases s' <;> simp only [Side.sign] at h h' <;> first | rfl | (exfalso; linarith)

theorem ray_mul {s : Side} {x y : ℝ} (h : x ∈ s.ray) (h' : 0 < x * y) : y ∈ s.ray := by
  have h : 0 < s.sign * x := h
  show 0 < s.sign * y
  cases s <;> simp only [Side.sign] at h ⊢
  · have : x < 0 := by linarith
    nlinarith
  · have : 0 < x := by linarith
    nlinarith

theorem realPt_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := Complex.ofReal_injective (OnePoint.coe_injective h)

theorem reading_ray {a b : ChordData} {u : Sph} {s : Side} {x : ℝ} (hx : x ∈ s.ray) (h : a.sameReading b u (realPt x)) :
    ∃ y ∈ s.ray, u = realPt y ∧ b.w.cum s |x| = a.w.cum s |y| := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨s', y, hy, z, hz, e1, e2, e3⟩
  · exact absurd h (OnePoint.coe_ne_infty _)
  · have : x = 0 := realPt_inj h
    have hx : 0 < s.sign * x := hx
    rw [this, mul_zero] at hx; exact absurd hx (lt_irrefl _)
  · obtain rfl := realPt_inj e2
    obtain rfl := ray_eq hx hz
    exact ⟨y, hy, e1, e3.symm⟩

section
variable (hv : Comparison.validW E N B δ) (hs : Shut far δ g E) (hL : Low E g L) (hT : Top E L h)
include hv hs hL hT

/-- **The readings on the line.** -/
theorem Top.read_line {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hb : ∀ i, h (realPt x) ≠ bad L i) (hn : h (realPt x) ∉ L '' fin) :
    ∃ y ∈ s.ray, h (realPt x) = realPt y ∧ E.alt.d.w.cum s |x| = E.before.d.w.cum s |y| := by
  have hu : realPt x ∈ closure half := N2_9.realPt_mem_closure_half x
  have hr : realPt x ∉ half := N11_4Tfr.real_off x
  have hcl := hT.closed hu
  have hh : h (realPt x) ∉ half := fun k => hr (hT.in_half hu (hL.cut_closed hv hs hcl k hn))
  have key : ∀ p ∈ long, h (realPt x) = L p → ∃ y ∈ s.ray, h (realPt x) = realPt y ∧ E.alt.d.w.cum s |x| = E.before.d.w.cum s |y| := by
    intro p hp e
    have hi : p.im = 0 ∨ p.im = 1 := by
      by_contra k
      rw [not_or] at k
      exact hh (e ▸ hL.maps ⟨hp, lt_of_le_of_ne hp.2.1 (Ne.symm k.1), lt_of_le_of_ne hp.2.2 k.2⟩)
    have h4 : |p.re| < 4 := by
      refine lt_of_le_of_ne hp.1 fun k => ?_
      rcases abs_choice p.re with k' | k'
      · rw [k'] at k
        exact hn ⟨p, ⟨hp, k⟩, e.symm⟩
      · rw [k'] at k
        rcases hi with hi | hi
        · exact hb 0 (e.trans (congrArg L (Complex.ext (by show p.re = -4; linarith) hi)))
        · exact hb 1 (e.trans (congrArg L (Complex.ext (by show p.re = -4; linarith) hi)))
    have hw : p ∈ withRails := ⟨h4, hp.2⟩
    have hq : p ∈ withRails \ rect := ⟨hw, fun k => by rcases hi with hi | hi <;> have := k.2 <;> rw [hi] at this <;> norm_num at this⟩
    have e1 : E.alt.gate 0 p = realPt x := by
      refine hT.inj ?_ hu ((hT.gate hv hs hL hw).trans e.symm)
      have hc := ((hv.2.2.2.1 true).2.2.1 0)
      exact ((hc.1 p hw).mono N11_4Tfr.rect_sub).mem_closure (withRails_closure hw) hc.2.2.1
    have r := hv.2.2.2.2.2 0 p hq
    rw [e1, hL.gate hv hs hw] at r
    obtain ⟨y, h1, h2, h3⟩ := reading_ray hx r
    exact ⟨y, h1, e.trans h2, h3⟩
  rcases hL.cut_closure hv hs hcl with k | ⟨p, hp, e⟩
  · obtain ⟨c0, m0, n0, i0, -, -⟩ := core_facts hv false
    obtain ⟨-, m1, n1, -, -, -⟩ := core_facts hv true
    have h1 : closure E.before.common ⊆ E.before.core '' closure half :=
      closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn c0).isClosed
    obtain ⟨z, hz, e⟩ := h1 k
    have hzh : z ∉ half := fun k' => hh (e ▸ m0 k')
    have e1 : E.alt.core z = realPt x := hT.inj (n1 hz) hu ((hT.core hz).trans e)
    by_cases hw : E.before.core z ∈ E.before.wall
    · rw [hL.wall_eq hv hs, e] at hw
      obtain ⟨p, hp, ep⟩ := hw
      exact key p (N11_4Scw.trans_long hp) ep.symm
    · have r := hv.2.2.1.2.1 z ⟨hz, hzh⟩ hw
      rw [e1, e] at r
      obtain ⟨y, h1, h2, h3⟩ := reading_ray hx r
      exact ⟨y, h1, h2, h3⟩
  · exact key p hp e.symm

/-- **The readings on the end of the gate.** -/
theorem Top.read_end {s : Side} {x : ℝ} (hx : x ∈ s.ray) {b : Bool} {p : ℂ} (hp : p ∈ half4 b) (e : h (realPt x) = L p) :
    ∃ y ∈ s.ray, L (foot b) = realPt y ∧ E.alt.d.w.cum s |x| = E.before.d.w.cum s |y| := by
  have hu : realPt x ∈ closure half := N2_9.realPt_mem_closure_half x
  have hpl := bend_long b (half4_bend b hp)
  have hr := foot_rail b
  have hg := hT.gate hv hs hL hr.1
  have hcl : E.alt.gate 0 (foot b) ∈ closure half := by
    have hc := ((hv.2.2.2.1 true).2.2.1 0)
    exact ((hc.1 _ hr.1).mono N11_4Tfr.rect_sub).mem_closure (withRails_closure hr.1) hc.2.2.1
  obtain ⟨v, -, ev⟩ := hT.over_bend hv hs hL (foot_bend b) hcl hg
  have hvs : v ∈ s.ray := ray_mul hx (hT.one_side hv hs hL (half4_bend b hp) (foot_bend b) e (ev ▸ hg))
  have r := hv.2.2.2.2.2 0 _ hr
  rw [ev, hL.gate hv hs hr.1] at r
  obtain ⟨y, h1, h2, h3⟩ := reading_ray hvs r
  refine ⟨y, h1, h2, Eq.trans ?_ h3⟩
  have hf : E.alt.d.f (realPt x) = g p := (hT.pic hu).symm.trans ((congrArg E.before.d.f e).trans (hL.pic hpl))
  have py : p = ⟨4, p.im⟩ := Complex.ext hp.1 rfl
  have him : p.im ∈ Ioo (0 : ℝ) 1 ∧ p.im ≠ 1/2 ∧ ((if p.im < 1/2 then (0 : ℝ) else 1) = if b then 1 else 0) := by
    have := hp.2
    cases b
    · have this : p.im ∈ Ioo (0 : ℝ) (1/2) := this
      exact ⟨⟨this.1, by linarith [this.2]⟩, this.2.ne, by rw [ite_eq_left this.2]; rfl⟩
    · have this : p.im ∈ Ioo (1/2 : ℝ) 1 := this
      exact ⟨⟨by linarith [this.1], this.2⟩, this.1.ne', by rw [ite_eq_right (not_lt.2 this.1.le)]; rfl⟩
  refine hs.ends s x hx (fun hm => ?_) p.im him.1 him.2.1 (hf.trans (congrArg g py)) v ?_
  · have hx0 : x ≠ 0 := by rintro rfl; exact absurd (show (0 : ℝ) < s.sign * 0 from hx) (by simp)
    rcases hs.marks x hm hx0 with k | ⟨u, h1, -, h2⟩
    · have := hs.cuts.inj hpl (⟨by norm_num, by norm_num⟩ : (⟨4, 1/2⟩ : ℂ) ∈ long) (hf.symm.trans k)
      exact him.2.1 (by rw [this])
    · exact hs.cuts.marks u h1 ⟨p, hpl, hf.symm.trans h2⟩
  · have k := him.2.2
    rw [show (⟨0, if p.im < 1/2 then 0 else 1⟩ : ℂ) = foot b from Complex.ext rfl k]
    exact ev

end

end IGBlueprint.Lib.N11_4Sqd
