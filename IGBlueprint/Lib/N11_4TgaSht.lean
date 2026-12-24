import IGBlueprint.Lib.N11_4TgaLft

/-! # Node 11.4, `TrimGateStmt`: two gates cut the hull off (T2)

`Two`: the two gates in the chart. The part `T` of the half plane off the transverses beside the tip holds the lower halves of both gates and is near the goal (`T_near`),
and no point of the line between the rails of one gate is near it (`cap_out`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tga
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfr
open IGBlueprint.Lib.N11_4Sqg (Pair Arc RefGate lft rgt)
open IGBlueprint.Lib.N11_4Scw (long)
open IGBlueprint.Lib.N11_4Sqo (rl rl_long adj unlink cl_of_nhds real_cont real_inj real_fin)
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero)

theorem tv_conn : IsPreconnected transverse := by
  have e : transverse = (fun s : ℝ => (s : ℂ) * Complex.I) '' Icc 0 1 := by
    ext w
    constructor
    · rintro ⟨hw, h0⟩
      exact ⟨w.im, hw.2, Complex.ext (by simpa using h0.symm) (by simp)⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨by simp, by simpa using hs⟩, by simp⟩
  rw [e]; exact isPreconnected_Icc.image _ (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * Complex.I).continuousOn

/-- A component of the region off a set, in the chart. -/
theorem img_comp {f : SphereMap} {R : Region} (hf : Extended f half R) (hR : R ⊆ half) {V K : Set Sph} (hV : ∀ p ∈ half, p ∈ K ↔ f p ∈ V) {x : Sph} (hx : x ∈ half) (hx' : x ∉ K) :
    connectedComponentIn (R \ V) (f x) = f '' connectedComponentIn (half \ K) x := by
  have hs := connectedComponentIn_subset (half \ K) x
  have ht := connectedComponentIn_subset (R \ V) (f x)
  apply Subset.antisymm
  · intro p hp
    have h1 := ret_conn hf hR (K := connectedComponentIn (R \ V) (f x)) isPreconnected_connectedComponentIn fun p hp => (ht hp).1
    have h2 : half ∩ f ⁻¹' connectedComponentIn (R \ V) (f x) ⊆ connectedComponentIn (half \ K) x :=
      h1.subset_connectedComponentIn ⟨hx, mem_connectedComponentIn ⟨hf.1.2.2.1.mapsTo hx, fun k => hx' ((hV x hx).2 k)⟩⟩ fun u hu => ⟨hu.1, fun k => (ht hu.2).2 ((hV u hu.1).1 k)⟩
    obtain ⟨u, hu, rfl⟩ := hf.1.2.2.1.surjOn (ht hp).1
    exact ⟨u, h2 ⟨hu, hp⟩, rfl⟩
  · refine (isPreconnected_connectedComponentIn.image f (hf.2.mono fun p hp => subset_closure (hs hp).1)).subset_connectedComponentIn ⟨x, mem_connectedComponentIn ⟨hx, hx'⟩, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hf.1.2.2.1.mapsTo (hs hu).1, fun k => (hs hu).2 ((hV u (hs hu).1).2 k)⟩

/-- A foot is near what lies above it. -/
theorem foot_cl {G : ℂ → Sph} (hc : ContinuousOn G long) {t : ℝ} (ht : t ∈ Icc (-4 : ℝ) 4) {S : Set ℂ} (hS : S ⊆ long) (h : ∀ y ∈ Ioo (0 : ℝ) 1, (⟨t, y⟩ : ℂ) ∈ S) (b : Bool) :
    G (rl b t) ∈ closure (G '' S) := by
  have hy0 : (if b then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
  have k1 : Continuous fun y : ℝ => (⟨t, y⟩ : ℂ) := by
    have : (fun y : ℝ => (⟨t, y⟩ : ℂ)) = fun y : ℝ => (t : ℂ) + y * Complex.I := by funext y; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have k : ContinuousWithinAt (fun y : ℝ => G ⟨t, y⟩) (Ioo 0 1) (if b then 1 else 0 : ℝ) :=
    ContinuousWithinAt.comp (t := long) (f := fun y : ℝ => (⟨t, y⟩ : ℂ)) (hc _ (rl_long b ht)) k1.continuousWithinAt fun y hy => hS (h y hy)
  exact k.mem_closure (by rw [closure_Ioo (by norm_num)]; exact hy0) fun y hy => ⟨_, h y hy, rfl⟩

namespace Lf
variable {d : ChordData} {c : ℝ} {N₀ : Set Sph} {A : Curve} {s : Side} {q G : ℂ → Sph} {u v : ℝ → ℝ} (L : Lf d c N₀ A s q G u v)
include L

theorem vpos {t : ℝ} (ht : t ∈ Icc (-4 : ℝ) 4) : 0 < v t := (L.pos t ht).trans (L.lt t ht t ht)

/-- The transverse meets the line in its two feet only. -/
theorem J_real {r : ℝ} (h : realPt r ∈ G '' transverse) : r = s.sign * u 0 ∨ r = s.sign * v 0 := by
  obtain ⟨z, hz, e⟩ := h
  have hl := N11_4Scw.trans_long hz
  have m0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have h0 : z.re = 0 := hz.2
  rcases N11_4Sqo.inner_or hl with k | k
  · have := L.up z k
    rw [e] at this
    exact absurd this (N15_1.pt_notMem_half (Complex.ofReal_im r))
  · rcases N11_4Sqo.rl_cases (ori s) k with k | k
    · rw [k, h0, L.fa 0 m0] at e; exact Or.inl (real_inj e.symm)
    · rw [k, h0, L.fb 0 m0] at e; exact Or.inr (real_inj e.symm)

theorem fin {z : ℂ} (hz : z ∈ long) : G z ≠ pole := by
  rcases N11_4Sqo.inner_or hz with k | k
  · exact half_fin (L.up z k)
  · rcases N11_4Sqo.rl_cases (ori s) k with k | k
    · rw [k, L.fa _ (abs_le.1 hz.1)]; exact real_fin _
    · rw [k, L.fb _ (abs_le.1 hz.1)]; exact real_fin _

theorem Jcl : IsClosed (G '' transverse) := N11_4Sqb.closed_trans L.cont

theorem Jconn : IsPreconnected (G '' transverse) := tv_conn.image _ (L.cont.mono N11_4Scw.trans_long)

theorem Jh : G '' transverse ⊆ closure half := by rintro _ ⟨z, hz, rfl⟩; exact L.cl z (N11_4Scw.trans_long hz)

omit L in
theorem foot (G : ℂ → Sph) (b : Bool) : G (rl b 0) ∈ G '' transverse :=
  ⟨_, ⟨⟨by simp [rl], by cases b <;> simp [rl]⟩, rfl⟩, rfl⟩

/-- **Between the feet**: a connected set off the transverse which holds the pole does not come there. -/
theorem no_cap {K : Set Sph} (cK : IsPreconnected K) (sK : K ⊆ closure half) (hd : Disjoint K (G '' transverse)) (hp : pole ∈ K) {y : ℝ} (hy : y ∈ Ioo (u 0) (v 0)) :
    realPt (s.sign * y) ∉ K := fun hx => by
  have m0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have h1 := L.fa 0 m0 ▸ foot G (!ori s)
  have h2 := L.fb 0 m0 ▸ foot G (ori s)
  cases s <;> simp only [Side.sign] at h1 h2 hx
  · exact unlink L.Jcl L.Jconn L.Jh cK sK hd (by linarith [hy.2]) (by linarith [hy.1]) h2 h1 hx hp
  · exact unlink L.Jcl L.Jconn L.Jh cK sK hd (by linarith [hy.1]) (by linarith [hy.2]) h1 h2 hx hp

theorem J_iff {p : Sph} (hf : Extended d.f half d.region) (hp : p ∈ half) : p ∈ G '' transverse ↔ d.f p ∈ q '' transverse := by
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (L.pic z (N11_4Scw.trans_long hz)).symm⟩
  · rintro ⟨z, hz, e⟩
    have hl := N11_4Scw.trans_long hz
    refine ⟨z, hz, ?_⟩
    rw [← L.pic z hl] at e
    by_cases k : G z ∈ half
    · exact hf.1.2.2.1.injOn k hp e
    · exact absurd (e ▸ hf.1.2.2.1.mapsTo hp) (N77_3Fin.Sup.ext_out hf (L.cl z hl) k)

end Lf

/-- **The two gates in the chart.** -/
structure Two (d : ChordData) (c : ℝ) (N₀ : Set Sph) (A : Curve) (q G : Side → ℂ → Sph) (u v : Side → ℝ → ℝ) : Prop where
  lf : ∀ s, Lf d c N₀ A s (q s) (G s) (u s) (v s)
  ext : Extended d.f half d.region
  sub : d.region ⊆ half
  disj : ∀ p ∈ long, ∀ p' ∈ long, q .left p ≠ q .right p'

namespace Two
variable {d : ChordData} {c : ℝ} {N₀ : Set Sph} {A : Curve} {q G : Side → ℂ → Sph} {u v : Side → ℝ → ℝ} (W : Two d c N₀ A q G u v)

/-- Both transverses. -/
def J (G : Side → ℂ → Sph) : Set Sph := G .left '' transverse ∪ G .right '' transverse

/-- The part beside the tip. -/
def T (G : Side → ℂ → Sph) : Set Sph := connectedComponentIn (half \ J G) (G .left ⟨-2, 1/2⟩)

theorem J_of (s : Side) : G s '' transverse ⊆ J G := by cases s; exacts [subset_union_left, subset_union_right]

theorem J_or {p : Sph} (h : p ∈ J G) : ∃ s, p ∈ G s '' transverse := h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩

theorem T_sub : T G ⊆ half \ J G := connectedComponentIn_subset _ _

include W

theorem Jcl : IsClosed (J G) := (W.lf .left).Jcl.union (W.lf .right).Jcl

theorem dj (s s' : Side) (h : s ≠ s') {p p' : ℂ} (hp : p ∈ long) (hp' : p' ∈ long) : G s p ≠ G s' p' := fun e => by
  have e : q s p = q s' p' := by rw [← (W.lf s).pic p hp, ← (W.lf s').pic p' hp', e]
  cases s <;> cases s'
  exacts [h rfl, W.disj p hp p' hp' e, W.disj p' hp' p hp e.symm, h rfl]

theorem To' : IsOpen (T G) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have h1 := N11_4Tff.comp_nhds W.Jcl (subset_closure hp) (T_sub hp).2
  rwa [(N11_4Sqo.half_o).nhdsWithin_eq (T_sub hp).1] at h1

/-- What lies beside the transverse in a gate is off both. -/
theorem off {s : Side} {z : ℂ} (hz : z ∈ long) (h : z.re ≠ 0) : G s z ∉ J G := fun k => by
  obtain ⟨s', z', hz', e⟩ := J_or k
  by_cases hs : s' = s
  · subst hs
    exact h ((W.lf s').inj (N11_4Scw.trans_long hz') hz e ▸ hz'.2)
  · exact W.dj s' s hs (N11_4Scw.trans_long hz') hz e

theorem J_real {r : ℝ} (h : realPt r ∈ J G) : ∃ s : Side, r = s.sign * u s 0 ∨ r = s.sign * v s 0 := by
  obtain ⟨s, h⟩ := J_or h; exact ⟨s, (W.lf s).J_real h⟩

/-- The line between the inner feet, and outside the outer feet, is off both transverses. -/
theorem line_off : Disjoint ((fun r : ℝ => realPt r) '' Ioo (-u .left 0) (u .right 0)) (J G) ∧
    Disjoint (insert pole (realPt '' {r | r < -v .left 0} ∪ realPt '' {r | v .right 0 < r})) (J G) := by
  have m0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have pl := (W.lf .left).pos 0 m0
  have pr := (W.lf .right).pos 0 m0
  have ql := (W.lf .left).lt 0 m0 0 m0
  have qr := (W.lf .right).lt 0 m0 0 m0
  constructor
  · refine disjoint_left.2 ?_
    rintro _ ⟨r, hr, rfl⟩ k
    obtain ⟨h1, h2⟩ := hr
    obtain ⟨s, k⟩ := W.J_real k
    cases s <;> simp only [Side.sign] at k <;> rcases k with k | k <;> linarith
  · refine disjoint_left.2 ?_
    rintro _ (rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) k
    · obtain ⟨s, z, hz, e⟩ := J_or k
      exact (W.lf s).fin (N11_4Scw.trans_long hz) e
    all_goals
      simp only [mem_ofPred_eq] at hr
      obtain ⟨s, k⟩ := W.J_real k
      cases s <;> simp only [Side.sign] at k <;> rcases k with k | k <;> linarith

/-- The lower halves of both gates lie in the part beside the tip. **The tip is joined to the goal** through them: they come to the line inside and outside the feet. -/
theorem T_near : (∀ s, G s '' Lo ⊆ T G) ∧ T G ∈ 𝓝[half] (pt 0) ∧ T G ∈ 𝓝[half] pole := by
  obtain ⟨J1, J2⟩ := W.line_off
  have m1 : (-1 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have m0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have lo : ∀ s, G s '' Lo ⊆ connectedComponentIn (half \ J G) (G s ⟨-2, 1/2⟩) := fun s =>
    (lo_conn.image _ ((W.lf s).cont.mono (lo_sub.trans N11_4Scw.rect_sub_long))).subset_connectedComponentIn ⟨_, mid_lo, rfl⟩ (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨(W.lf s).up z (N11_4Scw.rect_inner hz.1), W.off (N11_4Scw.rect_sub_long hz.1) hz.2.ne⟩)
  have ft : ∀ s b, G s (rl b (-1)) ∈ closure (connectedComponentIn (half \ J G) (G s ⟨-2, 1/2⟩)) := fun s b =>
    closure_mono (lo s) (foot_cl (W.lf s).cont m1 (lo_sub.trans N11_4Scw.rect_sub_long) (fun y hy => ⟨⟨by norm_num, hy⟩, by norm_num⟩) b)
  have pl := (W.lf .left).pos 0 m0
  have pr := (W.lf .right).pos 0 m0
  have near0 : ∀ s, connectedComponentIn (half \ J G) (G s ⟨-2, 1/2⟩) ∈ 𝓝[half] (pt 0) := fun s => by
    have h1 := ft s (!ori s)
    rw [(W.lf s).fa _ m1] at h1
    have h2 := (W.lf s).pos _ m1
    have h3 := (W.lf s).um m1 m0 (by norm_num)
    refine adj W.Jcl (isPreconnected_Ioo.image _ real_cont.continuousOn) (by rintro _ ⟨r, -, rfl⟩; exact realPt_mem r) J1 ⟨_, ?_, rfl⟩ h1 ⟨0, ⟨by linarith, pr⟩, realPt_zero⟩
    cases s <;> simp only [Side.sign] <;> constructor <;> linarith
  have nearp : ∀ s, connectedComponentIn (half \ J G) (G s ⟨-2, 1/2⟩) ∈ 𝓝[half] pole := fun s => by
    have h1 := ft s (ori s)
    rw [(W.lf s).fb _ m1] at h1
    have h3 := (W.lf s).vm m1 m0 (by norm_num)
    refine adj W.Jcl (N11_4Sqo.Lr.out_conn _ _) ?_ J2 (Or.inr ?_) h1 (Or.inl rfl)
    · rintro _ (rfl | ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩)
      exacts [N17_2Chart.pole_mem, realPt_mem r, realPt_mem r]
    · cases s
      · exact Or.inl ⟨_, by simp only [Side.sign, mem_ofPred_eq]; linarith, rfl⟩
      · exact Or.inr ⟨_, by simp only [Side.sign, mem_ofPred_eq]; linarith, rfl⟩
  have eq : ∀ s, connectedComponentIn (half \ J G) (G s ⟨-2, 1/2⟩) = T G := fun s => by
    have : (𝓝[half] pole).NeBot := mem_closure_iff_nhdsWithin_neBot.1 N17_2Chart.pole_mem
    obtain ⟨p, hp, hp'⟩ := Filter.nonempty_of_mem (inter_mem (nearp s) (nearp .left))
    exact (connectedComponentIn_eq hp).trans (connectedComponentIn_eq hp').symm
  exact ⟨fun s => eq s ▸ lo s, near0 .left, nearp .left⟩

/-- **No point between the feet of one gate is near the part beside the tip.** -/
theorem cap_out {s : Side} {y : ℝ} (hy : y ∈ Ioo (u s 0) (v s 0)) : realPt (s.sign * y) ∉ closure (T G) := fun k => by
  have m0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have hpT : pole ∈ closure (T G) := cl_of_nhds N17_2Chart.pole_mem W.T_near.2.2
  have h1 : IsPreconnected (T G ∪ {realPt (s.sign * y), pole}) := isPreconnected_connectedComponentIn.subset_closure subset_union_left
    (union_subset subset_closure (by rintro _ (rfl | rfl); exacts [k, hpT]))
  refine (W.lf s).no_cap h1 (union_subset (fun p hp => subset_closure (T_sub hp).1) (by rintro _ (rfl | rfl); exacts [realPt_mem _, N17_2Chart.pole_mem]))
    (disjoint_left.2 ?_) (Or.inr (Or.inr rfl)) hy (Or.inr (Or.inl rfl))
  rintro _ (hp | rfl | rfl) hJ
  · exact (T_sub hp).2 (J_of s hJ)
  · have h0 := (W.lf s).J_real hJ
    cases s <;> simp only [Side.sign] at h0 <;> rcases h0 with h0 | h0 <;> linarith [hy.1, hy.2]
  · obtain ⟨z, hz, e⟩ := hJ
    exact (W.lf s).fin (N11_4Scw.trans_long hz) e

/-- **The sides of the gates.** -/
theorem sides (s : Side) {w : ℂ} (hw : w ∈ rect) : G s w ∈ T G ↔ w.re < 0 := by
  refine ⟨fun h => ?_, fun h => W.T_near.1 s ⟨w, ⟨hw, h⟩, rfl⟩⟩
  by_contra k
  rcases (not_lt.1 k).eq_or_lt with k | k
  · exact (T_sub h).2 (J_of s ⟨w, ⟨rect_sub hw, k.symm⟩, rfl⟩)
  have m1 : (1 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have m0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have hi : G s '' Hi ⊆ T G := by
    unfold T at h ⊢
    rw [connectedComponentIn_eq h]
    refine (hi_conn.image _ ((W.lf s).cont.mono (hi_sub.trans N11_4Scw.rect_sub_long))).subset_connectedComponentIn ⟨w, ⟨hw, k⟩, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(W.lf s).up z (N11_4Scw.rect_inner hz.1), W.off (N11_4Scw.rect_sub_long hz.1) (show (0:ℝ) < _ from hz.2).ne'⟩
  have h1 := foot_cl (W.lf s).cont m1 (hi_sub.trans N11_4Scw.rect_sub_long) (fun y hy => ⟨⟨by norm_num, hy⟩, by show (0:ℝ) < 1; norm_num⟩) (!ori s)
  rw [(W.lf s).fa _ m1] at h1
  exact W.cap_out ⟨(W.lf s).um m0 m1 (by norm_num), (W.lf s).lt _ m1 _ m0⟩ (closure_mono hi h1)

/-- Both transverses in the picture. -/
theorem J_iff {p : Sph} (hp : p ∈ half) : p ∈ J G ↔ d.f p ∈ q .left '' transverse ∪ q .right '' transverse :=
  or_congr ((W.lf .left).J_iff W.ext hp) ((W.lf .right).J_iff W.ext hp)

theorem base : G .left ⟨-2, 1/2⟩ ∈ half ∧ G .left ⟨-2, 1/2⟩ ∉ J G ∧ d.f (G .left ⟨-2, 1/2⟩) = q .left ⟨-2, 1/2⟩ :=
  ⟨(W.lf .left).up _ (N11_4Scw.rect_inner mid_lo.1), W.off (N11_4Scw.rect_sub_long mid_lo.1) mid_lo.2.ne, (W.lf .left).pic _ (N11_4Scw.rect_sub_long mid_lo.1)⟩

theorem tip_eq : connectedComponentIn (d.region \ (q .left '' transverse ∪ q .right '' transverse)) (q .left ⟨-2, 1/2⟩) = d.f '' T G := by
  obtain ⟨h1, h2, h3⟩ := W.base
  rw [← h3]
  exact img_comp W.ext W.sub (fun p hp => W.J_iff hp) h1 h2

/-- **The hull is not seen from the tip.** -/
theorem shut (hN : IsPreconnected N₀) (hl : ∃ p ∈ N₀, p ∉ half) (hc : 0 < c) (hq : ∀ s, ∀ p ∈ long, q s p ∉ dilation c '' N₀) (hp : d.f pole ∉ dilation c '' N₀) :
    Disjoint (closure (d.f '' T G)) (dilation c '' N₀) := by
  have Tc : closure (T G) ⊆ closure half := closure_mono fun p hp => (T_sub hp).1
  have ec : closure (d.f '' T G) ⊆ d.f '' closure (T G) :=
    closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (W.ext.2.mono Tc)).isClosed
  have key : ∀ p ∈ dilation c '' N₀, p ∈ closure (d.f '' T G) → p ∈ d.f '' T G := by
    intro p hpN hpT
    obtain ⟨w, hw, rfl⟩ := ec hpT
    refine ⟨w, ?_, rfl⟩
    by_cases k : w ∈ half
    · have hJ : w ∉ J G := fun h => by
        obtain ⟨s, z, hz, e⟩ := J_or h
        exact hq s z (N11_4Scw.trans_long hz) (by rw [← (W.lf s).pic z (N11_4Scw.trans_long hz), e]; exact hpN)
      exact mem_of_mem_nhdsWithin k (N11_4Tff.comp_nhds W.Jcl hw hJ)
    · exfalso
      rcases N11_4Sqq.two_cases (Tc hw) k with rfl | ⟨r, rfl⟩
      · exact hp hpN
      · obtain ⟨s, hs⟩ : ∃ s : Side, 0 ≤ s.sign * r := by
          rcases le_total 0 r with h | h
          · exact ⟨.right, by simpa [Side.sign] using h⟩
          · exact ⟨.left, by simpa [Side.sign] using h⟩
        have e : r = s.sign * (s.sign * r) := (sgn_sq s r).symm
        have := (W.lf s).cap _ hs (by rw [← e]; exact hpN)
        exact W.cap_out this (by rw [← e]; exact hw)
  have To : IsOpen (d.f '' T G) := chart_open W.ext W.sub (fun p hp => (T_sub hp).1) (To' W)
  rw [disjoint_iff_inter_eq_empty]
  by_contra hne
  obtain ⟨p, hp1, hp2⟩ := nonempty_iff_ne_empty.2 hne
  have cS : IsPreconnected (dilation c '' N₀) := hN.image _ (dl_cont hc).continuousOn
  have hsub : dilation c '' N₀ ⊆ d.f '' T G := by
    by_contra hn
    obtain ⟨x, hx, hx'⟩ := not_subset.1 hn
    obtain ⟨y, hy, h1, h2⟩ := cS _ _ To isClosed_closure.isOpen_compl
      (fun y hy => (em (y ∈ closure (d.f '' T G))).imp (key y hy) id) ⟨p, hp2, key p hp2 hp1⟩ ⟨x, hx, fun k => hx' (key x hx k)⟩
    exact h2 (subset_closure h1)
  obtain ⟨m, hm, hm'⟩ := hl
  obtain ⟨w, hw, e⟩ := hsub ⟨m, hm, rfl⟩
  have h1 : dilation c m ∈ half := e ▸ W.sub (W.ext.1.2.2.1.mapsTo (T_sub hw).1)
  refine hm' ?_
  have h2 := (N16_1Fin.mob_dilation (inv_pos.2 hc)).half.mapsTo h1
  have h3 := N16_1Fin.dilation_cancel (inv_ne_zero hc.ne') m
  rw [inv_inv] at h3
  rwa [h3] at h2

/-- **The tip is seen from the gate along the crossing.** -/
theorem near {Z : Set Sph} (hZ : IsClosed Z) (hG : ∀ s, Disjoint Z (q s '' withRails)) (hA : Disjoint Z (dilation c '' A.trace)) :
    ∀ᶠ w in 𝓝[half] (pt 0), d.f w ∈ connectedComponentIn (d.region \ (q .left '' transverse ∪ q .right '' transverse ∪ Z)) (q .left ⟨-2, 1/2⟩) := by
  obtain ⟨h1, h2, h3⟩ := W.base
  set K : Set Sph := J G ∪ (closure half ∩ d.f ⁻¹' Z) with hK
  have Kcl : IsClosed K := W.Jcl.union (W.ext.2.preimage_isClosed_of_isClosed isClosed_closure hZ)
  have m2 : (-2 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have m0 : (0 : ℝ) ∈ Icc (-4 : ℝ) 4 := by norm_num
  have offZ : ∀ z ∈ withRails, d.f (G .left z) ∉ Z := fun z hz k =>
    disjoint_left.1 (hG .left) k ⟨z, hz, ((W.lf .left).pic z (N11_4Scw.withRails_sub_long hz)).symm⟩
  have h4 : G .left ⟨-2, 1/2⟩ ∉ K := fun k => k.elim h2 fun k => offZ _ (rect_sub mid_lo.1) k.2
  have e : connectedComponentIn (d.region \ (q .left '' transverse ∪ q .right '' transverse ∪ Z)) (q .left ⟨-2, 1/2⟩) = d.f '' connectedComponentIn (half \ K) (G .left ⟨-2, 1/2⟩) := by
    rw [← h3]
    exact img_comp W.ext W.sub (fun p hp => or_congr (W.J_iff hp) ⟨fun h => h.2, fun h => ⟨subset_closure hp, h⟩⟩) h1 h4
  rw [e]
  have u2 := (W.lf .left).pos _ m2
  have u0 := (W.lf .left).um m2 m0 (by norm_num)
  set E : Set Sph := (fun r : ℝ => realPt r) '' Icc (-u .left (-2)) 0 with hE
  have EK : Disjoint E K := disjoint_left.2 (by
    rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩ (k | k)
    · have pr := (W.lf .right).pos 0 m0
      have ql := (W.lf .left).lt 0 m0 0 m0
      have qr := (W.lf .right).lt 0 m0 0 m0
      obtain ⟨s, k⟩ := W.J_real k
      cases s <;> simp only [Side.sign] at k <;> rcases k with k | k <;> linarith
    · refine disjoint_left.1 hA k.2 ?_
      have := (W.lf .left).seg _ m2 (-r) ⟨by linarith, by linarith⟩
      simpa [Side.sign] using this)
  set V : Set ℂ := {z | z.re = -2 ∧ z.im ∈ Ioo (0 : ℝ) 1} with hV
  have VL : V ⊆ rect := fun z hz => ⟨by rw [hz.1]; norm_num, hz.2⟩
  have Vc : IsPreconnected V := by
    have : V = Complex.reLm ⁻¹' {-2} ∩ Complex.imLm ⁻¹' Ioo 0 1 := by ext z; simp [hV]
    rw [this]; exact (((convex_singleton _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)).isPreconnected
  have hv : G .left '' V ⊆ connectedComponentIn (half \ K) (G .left ⟨-2, 1/2⟩) :=
    (Vc.image _ ((W.lf .left).cont.mono (VL.trans N11_4Scw.rect_sub_long))).subset_connectedComponentIn ⟨_, ⟨rfl, by norm_num⟩, rfl⟩ (by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨(W.lf .left).up z (N11_4Scw.rect_inner (VL hz)), fun k => k.elim (W.off (N11_4Scw.rect_sub_long (VL hz)) (by rw [hz.1]; norm_num)) fun k => offZ _ (rect_sub (VL hz)) k.2⟩)
  have ft := foot_cl (W.lf .left).cont m2 (VL.trans N11_4Scw.rect_sub_long) (fun y hy => ⟨rfl, hy⟩) (!ori .left)
  rw [(W.lf .left).fa _ m2] at ft
  have := adj Kcl (isPreconnected_Icc.image _ real_cont.continuousOn) (by rintro _ ⟨r, -, rfl⟩; exact realPt_mem r) EK
    (show realPt (Side.left.sign * u .left (-2)) ∈ E from ⟨_, ⟨by simp [Side.sign], by simp only [Side.sign]; linarith⟩, rfl⟩) (closure_mono hv ft)
    (e' := pt 0) ⟨0, ⟨by linarith, le_rfl⟩, realPt_zero⟩
  exact mem_of_superset this fun w hw => ⟨w, hw, rfl⟩

end Two

end IGBlueprint.Lib.N11_4Tga
