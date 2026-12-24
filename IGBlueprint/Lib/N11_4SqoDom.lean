import IGBlueprint.Lib.N11_4SqoSta

/-! # Node 11.4, the middle of a walk: a gate between the arcs lies in the domain

`pic`: what is used of the gate in the picture; `dom_mid` (gates `1`, `2`: one rail on the middle), `dom_wall` (gate `0`: one rail on the visible strand of the wall). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqg IGBlueprint.Lib.N11_4Sqn
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Sqq (Sit up_inj up_half)
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero)

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ H δ : ℝ} {z : Pt} {j : Fin 3} {N C N' C' : Set Sph} {a b : Curve} {g : ℂ → Sph}

theorem up_ct (Φ : Strand A) (e : End) : Continuous (up Φ e) := N17_2Rev.continuous_dilation (Real.exp_pos _)

theorem up_pt (Φ : Strand A) (e : End) (w : ℂ) : up Φ e (pt w) = pt ((Real.exp (e.sign * Φ.h e) : ℝ) * w) := rfl

theorem up_pole (Φ : Strand A) (e : End) : up Φ e pole = pole := rfl

theorem up_real (Φ : Strand A) (e : End) (r : ℝ) : up Φ e (realPt r) = realPt (Real.exp (e.sign * Φ.h e) * r) := by
  show pt _ = pt _; rw [Complex.ofReal_mul]

theorem up_cl (Φ : Strand A) (e : End) {p : Sph} (hp : p ∈ closure half) : up Φ e p ∈ closure half :=
  map_mem_closure (up_ct Φ e) hp fun _ h => up_half Φ e h

theorem up_val (Φ : Strand A) (e : End) {p : Sph} (hp : p ≠ pole) : value (up Φ e p) = (Real.exp (e.sign * Φ.h e) : ℝ) * value p := by
  rw [← N17_2Chart.pt_value hp, up_pt]; rfl

/-- What is used of the gate in the picture: `q` is the gate, `S` the site. -/
structure Pic (Φ : Strand A) (z : Pt) (j : Fin 3) (C' : Set Sph) (q : ℂ → Sph) : Prop where
  cont : ContinuousOn q long
  inj : InjOn q long
  top : ∀ p ∈ N11_4Scw.inner, q p ∈ half
  offC : ∀ p ∈ long, q p ∉ up Φ (gEnd Φ j) '' C'
  off : ∀ p ∈ N11_4Scw.inner, q p ∉ (if j = 0 then ∅ else z.x.trace) ∪ wal Φ z.y ∪ z.P.trace
  goal : ∀ p ∈ long, q p ≠ z.d.goal
  one : ∀ x ∈ Icc (-4 : ℝ) 4, q (rl (!orient Φ j) x) ∈ bk₁ Φ j z
  two : ∀ x ∈ Icc (-4 : ℝ) 4, q (rl (orient Φ j) x) ∈ bk₂ Φ j z
  win : ∀ p ∈ long, q p ∈ wnd Φ (gEnd Φ j)

theorem long_half (gc : ContinuousOn g long) (hi : ∀ p ∈ N11_4Scw.inner, g p ∈ half) : ∀ p ∈ long, g p ∈ closure half := fun p hp =>
  closure_mono (by rintro _ ⟨p, hp, rfl⟩; exact hi p hp) (im_cl gc hp)

theorem rl_cases (o : Bool) {p : ℂ} (h : p.im = 0 ∨ p.im = 1) : p = rl (!o) p.re ∨ p = rl o p.re := by
  cases o <;> rcases h with h | h
  exacts [Or.inr (on_rail h), Or.inl (on_rail h), Or.inl (on_rail h), Or.inr (on_rail h)]

theorem inner_or {p : ℂ} (hp : p ∈ long) : p ∈ N11_4Scw.inner ∨ p.im = 0 ∨ p.im = 1 := by
  rcases hp.2.1.eq_or_lt with h | h
  · exact Or.inr (Or.inl h.symm)
  · rcases hp.2.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inr h')
    · exact Or.inl ⟨hp, h, h'⟩

section good
set_option linter.unusedSectionVars false
variable (S : N11_4Sqg.Site Φ H z j N C a b) (hN : N ⊆ N') (hC : C ⊆ C') (G : Good N' C' (lft (orient Φ j) a b) (rgt (orient Φ j) a b) δ g)
include S hN hC G

theorem cut_lr : cutOf N' C' (lft (orient Φ j) a b) (rgt (orient Φ j) a b) = halfᶜ ∪ N' ∪ C' ∪ (a.trace ∪ b.trace) := by
  unfold cutOf lft rgt
  cases orient Φ j
  · simp only [Bool.false_eq_true, ite_false]; rw [union_assoc, union_comm b.trace]
  · simp only [ite_true]; rw [union_assoc]

theorem g_in : ∀ p ∈ N11_4Scw.inner, g p ∈ half ∧ g p ∉ N' ∪ C' ∧ g p ∉ a.trace ∪ b.trace := fun p hp => by
  have h := G.inside p hp.1 hp.2
  rw [cut_lr S hN hC G] at h
  exact ⟨by_contra fun k => h (Or.inl (Or.inl (Or.inl k))), fun k => h (Or.inl (k.elim (fun k => Or.inl (Or.inr k)) Or.inr)), fun k => h (Or.inr k)⟩

theorem g_rail : ∀ p ∈ long, p.im = 0 ∨ p.im = 1 → g p ∈ a.trace ∪ b.trace ∧ g p ∉ N' ∪ C' := fun p hp h => by
  obtain ⟨⟨s₀, s₁, A, α, -, a2, a3⟩, t₀, t₁, B, β, -, b2, b3⟩ := rails_split G.rails
  have hx := abs_le.1 hp.1
  rcases rl_cases (orient Φ j) h with k | k
  · rw [k, a3 _ hx]
    have := a2 hx
    exact ⟨Or.inl ⟨_, ⟨A.lo.trans this.1.le, this.2.le.trans A.hi⟩, rfl⟩, A.off _ this⟩
  · rw [k, b3 _ hx]
    have := b2 hx
    exact ⟨Or.inr ⟨_, ⟨B.lo.trans this.1.le, this.2.le.trans B.hi⟩, rfl⟩, B.off _ this⟩

theorem g_off : ∀ p ∈ long, g p ∉ N' ∪ C' := fun p hp => (inner_or hp).elim (fun h => (g_in S hN hC G p h).2.1) fun h => (g_rail S hN hC G p hp h).2

theorem g_off' : ∀ p ∈ long, up Φ (gEnd Φ j) (g p) ∉ up Φ (gEnd Φ j) '' (N ∪ C) := fun p hp ⟨_, h, e⟩ =>
  g_off S hN hC G p hp (up_inj Φ _ e ▸ union_subset_union hN hC h)

theorem pic : Pic Φ z j C' (up Φ (gEnd Φ j) ∘ g) where
  cont := (up_ct Φ _).comp_continuousOn G.cont
  inj := fun x hx y hy e => G.inj hx hy (up_inj Φ _ e)
  top := fun p hp => up_half Φ _ (g_in S hN hC G p hp).1
  offC := fun p hp ⟨_, h, e⟩ => g_off S hN hC G p hp (Or.inr (up_inj Φ _ e ▸ h))
  off := fun p hp k => by
    obtain ⟨h1, h2, h3⟩ := g_in S hN hC G p hp
    obtain ⟨w, hw, e⟩ := S.cover ⟨up_half Φ _ h1, k⟩
    rw [up_inj Φ _ e] at hw
    rcases hw with (hw | hw) | hw
    exacts [h2 (union_subset_union hN hC hw), h3 (Or.inl hw), h3 (Or.inr hw)]
  goal := fun p hp e => by
    have := S.goal
    rw [← e] at this
    refine g_off' S hN hC G p hp (image_mono ?_ this)
    split_ifs
    exacts [subset_union_left, subset_union_right]
  one := fun x hx => by
    obtain ⟨⟨s₀, s₁, A, α, -, a2, a3⟩, -⟩ := rails_split G.rails
    have := a2 hx
    refine S.rail₁ ⟨_, ⟨?_, fun k => A.off _ this (union_subset_union hN hC k)⟩, congrArg _ (a3 x hx).symm⟩
    exact ⟨_, ⟨A.lo.trans this.1.le, this.2.le.trans A.hi⟩, rfl⟩
  two := fun x hx => by
    obtain ⟨-, s₀, s₁, A, α, -, a2, a3⟩ := rails_split G.rails
    have := a2 hx
    refine S.rail₂ ⟨_, ⟨?_, fun k => A.off _ this (union_subset_union hN hC k)⟩, congrArg _ (a3 x hx).symm⟩
    exact ⟨_, ⟨A.lo.trans this.1.le, this.2.le.trans A.hi⟩, rfl⟩
  win := fun p hp => (S.near _ (up_cl Φ _ (long_half G.cont (fun p hp => (g_in S hN hC G p hp).1) p hp)) (g_off' S hN hC G p hp)).2

end good

/-! ### The gate lies in the domain -/

theorem two_sub (h : Ready Φ N₀ B₀ z) : bk₂ Φ j z ⊆ wal Φ z.y ∪ z.P.trace := by
  unfold bk₂
  split_ifs with h1 h2
  · exact fun p hp => Or.inl hp.1
  · exact fun p hp => Or.inr (u_P h h2 hp)
  · exact fun p hp => Or.inl hp.2

theorem dom_mid (h : Ready Φ N₀ B₀ z) (hg : z.d.goal ∉ z.P.trace) (hj : j ≠ 0) {q : ℂ → Sph} (Q : Pic Φ z j C' q) : ∀ p ∈ N11_4Scw.inner, q p ∈ z.d.region := by
  obtain ⟨φ, V, L, hw, hr⟩ := h.lane
  have S := sit L h hg hw hr
  obtain ⟨e0, e1, e2⟩ := ends_out L
  have hop : ∀ r : ℝ, (cs Φ).sign * r < 0 → φ (realPt r) ∈ z.x.openTrace := fun r hr => by
    rw [← L.bank_mid]; exact mem_image_of_mem φ ⟨r, (opp_ray _ _).2 hr, rfl⟩
  have eg : φ pole = z.d.goal := by rw [L.goal, h.goal, N11_4Ssn.ends_turn]
  have hi : ∀ p ∈ N11_4Scw.inner, q p ∈ half \ (wal Φ z.y ∪ z.x.trace ∪ z.P.trace) := fun p hp => ⟨Q.top p hp, fun k => Q.off p hp (by
    rw [ite_eq_right hj]
    rcases k with (k | k) | k
    exacts [Or.inl (Or.inr k), Or.inl (Or.inl k), Or.inr k])⟩
  refine in_mid S (fun r hr => L.mid.2.2 (hop r hr)) (fun r hr k => ?_) e2 e0 e1 Q.cont Q.inj hi (fun p hp => eg ▸ Q.goal p hp) ?_
    (!orient Φ j) (fun x hx => ?_) (fun x hx => ?_)
  · rcases k with k | k
    · exact disjoint_left.1 L.apart (N11_4Sha.flk_wal (Φ := Φ) z.x z.y ▸ k) (hop r hr)
    · exact disjoint_left.1 h.way.off (P_way z k) (hop r hr)
  · refine union_subset ?_ S.img
    rw [N11_4Sqq.wal_img L, N10_7Fin.rim_trace]
    exact image_mono (N9_3Fin.rim_sub _)
  · have := Q.one x hx
    unfold bk₁ at this
    rw [ite_eq_right hj] at this
    exact of_mid L this
  · rw [Bool.not_not]; exact two_sub h (Q.two x hx)

theorem dom_wall (h : Ready Φ N₀ B₀ z) (hg : z.d.goal ∉ z.P.trace) (hb : Boxed Φ.i Φ.a Φ.u) (S : N11_4Sqg.Site Φ H z 0 N C a b) (hP : Pair N' C') (hN : N ⊆ N') (hC : C ⊆ C') (hδ : 0 < δ)
    (G : Good N' C' (lft (orient Φ 0) a b) (rgt (orient Φ 0) a b) δ g) : ∀ p ∈ N11_4Scw.inner, up Φ (gEnd Φ 0) (g p) ∈ z.d.region := by
  have Q := pic S hN hC G
  obtain ⟨φ, V, L, hw, hr⟩ := h.lane
  have T := sit L h hg hw hr
  obtain ⟨e0, e1, e2⟩ := ends_out L
  have eg : φ pole = z.d.goal := by rw [L.goal, h.goal, N11_4Ssn.ends_turn]
  have es : φ (pt 0) ∈ z.P.trace := T.zero
  have m0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have hl := rl_long (!orient Φ 0) m0
  have w0 : up Φ (gEnd Φ 0) (g (rl (!orient Φ 0) 0)) ∈ wal Φ z.y \ z.P.trace := Q.one 0 m0
  have flat : wal Φ z.y ∩ wnd Φ Φ.a = closure Φ.s.physicalRay ∩ wnd Φ Φ.a := N11_4Sha.ray_wal h.around.first (N11_4Sqq.boxed_le hb)
  have ngoal : z.d.goal ∈ up Φ (gEnd Φ 0) '' C := S.goal
  -- the rail lies on the visible strand
  obtain ⟨s₁, s₂, ρ₁, ρ₂, aN, bN, Ls, D, Dc, Dh, DC, D0, Da, Db, Dp⟩ := S.order
  rw [ite_eq_right (by decide)] at Ls
  obtain ⟨L1, -, -, -⟩ := Ls
  obtain ⟨⟨u₀, u₁, A, α, a1, a2, a3⟩, -⟩ := rails_split G.rails
  obtain ⟨e, he, hd, -⟩ := G.conf
  have he' : e ∈ Ioc (0 : ℝ) 1 := ⟨(lt_min hδ one_pos).trans_le he.1, he.2⟩
  have hφ : Extended (ch Φ z (gEnd Φ 0)) half (dn Φ (gEnd Φ 0) '' z.d.region) := (mob_dn Φ _).post h.good.2.2 h.good.2.1
  have hU : dn Φ (gEnd Φ 0) '' z.d.region ⊆ half := by rintro _ ⟨p, hp, rfl⟩; exact (mob_dn Φ _).half.mapsTo (h.good.2.2 hp)
  have eb : (if sideOf Φ 0 = .right then true else !true) = !orient Φ 0 := by
    unfold orient; cases sideOf Φ 0 <;> simp
  have P := see L1
  rw [eb] at P
  have hv := vis hP S.arc₁.simple S.arc₁.sub (by
      have h1 : z.d.goal = pt 0 ∨ z.d.goal = pole := by rw [h.goal]; exact N11_4Ssn.end_two _
      obtain ⟨w, hw, ew⟩ := ngoal
      rcases h1 with k | k
      · refine Or.inl (hC ?_)
        have : up Φ (gEnd Φ 0) (pt 0) = pt 0 := by rw [up_pt, mul_zero]
        rwa [up_inj Φ _ (this.trans (k.symm.trans ew.symm))]
      · refine Or.inr (hC ?_)
        rwa [up_inj Φ _ ((up_pole Φ _).trans (k.symm.trans ew.symm))]) Φ.s (fun r hr hn => by
      have hn' : a.run r ∉ N ∪ C := fun k => hn (union_subset_union hN hC k)
      have k1 : up Φ (gEnd Φ 0) (a.run r) ∈ wal Φ z.y \ z.P.trace := S.rail₁ ⟨_, ⟨⟨r, hr, rfl⟩, hn'⟩, rfl⟩
      have k2 := (S.near _ (up_cl Φ _ (S.arc₁.sub ⟨r, hr, rfl⟩)) fun ⟨_, h, e⟩ => hn' (up_inj Φ _ e ▸ h)).2
      have k3 : up Φ (gEnd Φ 0) (a.run r) ∈ closure Φ.s.physicalRay := (flat.subset ⟨k1.1, k2⟩).1
      rw [N10_7Fin.closure_ray] at k3
      rcases N9_3Fin.rim_cases k3 with k | ⟨v, hv, k⟩
      · exfalso
        rcases e2 with k' | k'
        · obtain ⟨_, h, e⟩ := ngoal
          exact hn' (Or.inr (up_inj Φ _ (e.trans (eg.symm.trans (k'.symm.trans k.symm))) ▸ h))
        · exact k1.2 (k ▸ k' ▸ es)
      · have c0 := Real.exp_pos ((gEnd Φ 0).sign * Φ.h (gEnd Φ 0))
        refine ⟨(Real.exp ((gEnd Φ 0).sign * Φ.h (gEnd Φ 0)))⁻¹ * v, ?_, up_inj Φ (gEnd Φ 0) ?_⟩
        · rw [mul_left_comm]; exact mul_nonneg (inv_nonneg.2 c0.le) hv
        · rw [k, up_real, mul_inv_cancel_left₀ c0.ne'])
    hφ hU P (hN aN) (hC S.arc₁.finish) G.cont G.inj (fun p hp => (g_in S hN hC G p hp).1) he' hd A a1 a2 a3 0 m0
  have wcl : up Φ (gEnd Φ 0) (g (rl (!orient Φ 0) 0)) ∈ closure z.d.region := by
    rw [a3 0 m0, ← L1.eq _ hv]
    exact ((h.good.2.1.2 _ (realPt_mem _)).mono subset_closure).mem_closure (realPt_mem _) h.good.2.1.1.2.2.1.mapsTo
  have n0 : up Φ (gEnd Φ 0) (g (rl (!orient Φ 0) 0)) ≠ φ (pt 0) := fun k => w0.2 (k ▸ es)
  have n1 : up Φ (gEnd Φ 0) (g (rl (!orient Φ 0) 0)) ≠ φ pole := eg ▸ Q.goal _ hl
  have wX : up Φ (gEnd Φ 0) (g (rl (!orient Φ 0) 0)) ∉ z.x.trace := fun k => by
    rcases x_ends L k with k | k | k
    exacts [n0 k, n1 k, disjoint_left.1 L.apart (N11_4Sha.flk_wal (Φ := Φ) z.x z.y ▸ w0.1) k]
  have xcl : IsClosed z.x.trace := N9_8.isClosed_trace _
  -- a half disc there lies in the domain
  have near : z.d.region ∈ 𝓝[half] (up Φ (gEnd Φ 0) (g (rl (!orient Φ 0) 0))) := by
    have hO : IsOpen (wnd Φ Φ.a ∩ (z.x.traceᶜ ∩ z.P.traceᶜ)) := (N10_9Fin.isOpen_near _ _).inter (xcl.isOpen_compl.inter T.closed.isOpen_compl)
    obtain ⟨K, hK, hK', kc, kh⟩ := N11_4.half_local (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds ⟨Q.win _ hl, wX, w0.2⟩))
    refine mem_of_superset hK' ?_
    obtain ⟨O, hO, hO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hK'
    obtain ⟨p, hp, hp'⟩ := mem_closure_iff_nhds.1 wcl O hO
    refine N11_4Ssn.comp_max T.region kc (fun p hp => ⟨kh hp, ?_⟩) ⟨p, hO' ⟨hp, h.good.2.2 hp'⟩, hp'⟩
    rintro ((k | k) | k)
    · exact N11_4Sqq.ray_flat (flat.subset ⟨k, (hK hp).1⟩).1 (kh hp)
    · exact (hK hp).2.1 k
    · exact (hK hp).2.2 k
  obtain ⟨r₀, h₀, er⟩ := of_wal L w0.1 n0 n1
  have Df : z.d.f '' D ⊆ closure V := by
    rintro _ ⟨p, hp, rfl⟩
    exact closure_mono hr (((h.good.2.1.2 _ (Dh hp)).mono subset_closure).mem_closure (Dh hp) h.good.2.1.1.2.2.1.mapsTo)
  exact in_wall T (Dc.image _ (h.good.2.1.2.mono Dh)) Df (eg ▸ ⟨pole, Dp (by decide), rfl⟩) ⟨z.d.launch, launch_P h, pt 0, D0, rfl⟩ Q.cont
    (fun p hp => ⟨Q.top p hp, fun k => Q.off p hp (k.elim (fun k => Or.inl (Or.inr k)) Or.inr)⟩) (fun p hp k => Q.offC p hp (image_mono hC (DC k))) xcl
    (fun p hp hh => by
      rcases x_ends L hp with k | k | k
      exacts [absurd (k ▸ hh) e0, absurd (k ▸ hh) e1, of_mid L k]) hl h₀ er w0.2 wX near

end IGBlueprint.Lib.N11_4Sqo
