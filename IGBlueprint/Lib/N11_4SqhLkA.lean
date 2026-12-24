import IGBlueprint.Lib.N11_4SqhRdb

/-! # Node 11.4, the middle of a walk: the readings after a part of the path

`Cg`: the change of charts `ψ` after a part of the path. `Cg.heq`: an old point of the new line has the height it had. `Cg.mark`: if a mark of the old line is dropped,
the reading does not jump there. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Sqd (Low Top cutPart Inn)
open IGBlueprint.Lib.N11_4Sqa (Lg Fr Sd arc)

variable {far : Bool} {N : ℕ} {B δ : ℝ} {g : ℂ → Sph} {E : Comparison 1} {Λ : ℂ → Sph} {h : SphereMap} {P : Set Sph} {Z : SphereMap} {u : Word}
  {P' : Set Sph} {Z' : SphereMap} {u' : Word} {ψ : SphereMap}

namespace Stg
variable {w : Word} (S : Stg w P Z u)
include S

/-- Off the path all of the half plane near a point of the line is left. -/
theorem nbr_off {p : Sph} (hp : p ∈ closure half) (hn : Z p ∉ P) : Z '' half ∈ 𝓝[half] Z p := by
  obtain ⟨W, hW, hWn, hWc, hWh⟩ := half_local (q := Z p) (s := Pᶜ) (nhdsWithin_le_nhds (S.clos.isOpen_compl.mem_nhds hn))
  refine mem_of_superset hWn (S.absorb W hWc (fun w hw => ⟨hWh hw, hW hw⟩) ?_)
  have h1 : Z p ∈ closure (Z '' half) := S.ext.2.image_closure ⟨p, hp, rfl⟩
  have h2 : (𝓝[Z '' half] Z p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1
  exact h2.nonempty_of_mem (inter_mem (nhdsWithin_mono _ S.upH hWn) self_mem_nhdsWithin)

/-- Off the path the chart is injective, also on the line. -/
theorem inj_off {p q : Sph} (hp : p ∈ closure half) (hq : q ∈ closure half) (hn : Z p ∉ P) (e : Z p = Z q) : p = q := by
  refine fibre_unique_of_local S.ext S.upH (p := Z p) (fun s hs => ?_) hp hq rfl e.symm
  have hh : s ∩ Z '' half ∈ 𝓝[half] Z p := by
    refine inter_mem ?_ (S.nbr_off hp hn)
    obtain ⟨O, hO, hpO, hs⟩ := mem_nhdsWithin.1 hs
    filter_upwards [S.nbr_off hp hn, nhdsWithin_le_nhds (hO.mem_nhds hpO)] with z h1 h2 using hs ⟨h2, h1⟩
  obtain ⟨W, h1, h2, h3, -⟩ := half_local hh
  exact ⟨W, h1.trans inter_subset_left, nhdsWithin_mono _ S.upH h2, h3⟩

theorem cont_line : Continuous fun v : ℝ => Z (realPt v) := S.ext.2.comp_continuous rp_emb.continuous real_cl

/-- The points of the line which are not on the path, or come from the path as inner points, are dense. -/
theorem dense {x : ℝ} {A : Set ℝ} (hA : A ∈ 𝓝 x) : ∃ x' ∈ A, Z (realPt x') ∈ half ∨ Z (realPt x') ∉ P := by
  by_contra k
  push Not at k
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hA
  have hI : Icc (x - ε/2) (x + ε/2) ⊆ A := fun v hv => hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2])
  -- the values are real
  have hr : ∀ v ∈ Icc (x - ε/2) (x + ε/2), ∃ y, Z (realPt v) = realPt y := fun v hv => by
    obtain ⟨k1, k2⟩ := k v (hI hv)
    rcases N7_3Fin.closed_cases (S.clm (real_cl v)) with h | h | h
    · exact absurd h k1
    · exact absurd (S.top1 _ (real_cl v) h) (OnePoint.coe_ne_infty _)
    · exact h
  set C : Set ℝ := {y | ∃ v ∈ Icc (x - ε/2) (x + ε/2), Z (realPt v) = realPt y} with hC
  have hCo : C.OrdConnected := by
    have e : realPt '' C = (fun v : ℝ => Z (realPt v)) '' Icc (x - ε/2) (x + ε/2) := by
      apply subset_antisymm
      · rintro _ ⟨y, ⟨v, hv, e⟩, rfl⟩; exact ⟨v, hv, e⟩
      · rintro _ ⟨v, hv, rfl⟩
        obtain ⟨y, hy⟩ := hr v hv
        exact ⟨y, ⟨v, hv, hy⟩, hy.symm⟩
    exact (rp_emb.isInducing.isPreconnected_image.1 (e ▸ isPreconnected_Icc.image _ S.cont_line.continuousOn)).ordConnected
  have hP : ∀ y ∈ C, realPt y ∈ P := by
    rintro y ⟨v, hv, e⟩
    exact e ▸ (k v (hI hv)).2
  have hs : C.Subsingleton := by
    intro y hy y' hy'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · obtain ⟨z, hz, hz'⟩ := S.thin _ _ hl; exact hz' (hP z (hCo.out hy hy' hz))
    · obtain ⟨z, hz, hz'⟩ := S.thin _ _ hl; exact hz' (hP z (hCo.out hy' hy hz))
  have m1 : x - ε/2 ∈ Icc (x - ε/2) (x + ε/2) := ⟨le_rfl, by linarith⟩
  have m2 : x + ε/2 ∈ Icc (x - ε/2) (x + ε/2) := ⟨by linarith, le_rfl⟩
  obtain ⟨y, hy⟩ := hr _ m1
  have h1 := fibre_subsingleton S.ext S.upH (p := realPt y) (isPreconnected_Icc.image realPt rp_emb.continuous.continuousOn)
    (by rintro _ ⟨v, -, rfl⟩; exact real_cl v) (T := realPt '' Icc (x - ε/2) (x + ε/2)) (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨y', hy'⟩ := hr v hv
      rw [hy', hs ⟨v, hv, hy'⟩ ⟨_, m1, hy⟩])
  have := rp_inj (h1 ⟨_, m1, rfl⟩ ⟨_, m2, rfl⟩)
  linarith

end Stg

/-- The change of charts. -/
structure Cg (Λ : ℂ → Sph) (h : SphereMap) (P : Set Sph) (Z Z' ψ : SphereMap) : Prop where
  cont : ContinuousOn ψ (closure half)
  inj : InjOn ψ (closure half)
  maps : MapsTo ψ half half
  zero : ψ (pt 0) = pt 0
  pic : EqOn (Z ∘ ψ) (h ∘ Z') (closure half)
  ord : ∀ v w x y : ℝ, ψ (realPt v) = realPt x → ψ (realPt w) = realPt y → v < w → x < y
  off : ∀ v x : ℝ, Old ψ v x → Z (realPt x) ∉ P → Z (realPt x) ∉ Λ '' arc 4

namespace Cg
variable (C : Cg Λ h P Z Z' ψ)
include C

/-- All points of the old line near `x` come from points of the new line near `v`. -/
theorem near {v x : ℝ} (h : Old ψ v x) {V : Set ℝ} (hV : V ∈ 𝓝 v) : ∀ᶠ x' in 𝓝 x, ∃ v' ∈ V, Old ψ v' x' := by
  have h1 : ∀ᶠ v' in 𝓝 v, v' ∈ V ∧ ∃ x', Old ψ v' x' := by
    filter_upwards [hV, h.2.eventually_nhds] with v' a b
    obtain ⟨x', hx'⟩ := b.self_of_nhds
    exact ⟨a, x', hx', b⟩
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hI : ∀ v' ∈ Icc (v - ε/2) (v + ε/2), v' ∈ V ∧ ∃ x', Old ψ v' x' := fun v' hv' => hb v' (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hv'.1, hv'.2])
  let A : Set ℝ := {x' | ∃ v' ∈ Icc (v - ε/2) (v + ε/2), ψ (realPt v') = realPt x'}
  have hA : A.OrdConnected := by
    have e : realPt '' A = (ψ ∘ realPt) '' Icc (v - ε/2) (v + ε/2) := by
      apply subset_antisymm
      · rintro _ ⟨x', ⟨v', hv', e⟩, rfl⟩; exact ⟨v', hv', e⟩
      · rintro _ ⟨v', hv', rfl⟩
        obtain ⟨-, x', hx'⟩ := hI v' hv'
        exact ⟨x', ⟨v', hv', hx'.1.1⟩, hx'.1.1.symm⟩
    refine (rp_emb.isInducing.isPreconnected_image.1 (e ▸ isPreconnected_Icc.image _ ?_)).ordConnected
    exact C.cont.comp rp_emb.continuous.continuousOn fun v' _ => real_cl v'
  obtain ⟨-, x₁, h₁⟩ := hI (v - ε/2) ⟨le_rfl, by linarith⟩
  obtain ⟨-, x₂, h₂⟩ := hI (v + ε/2) ⟨by linarith, le_rfl⟩
  have l1 : x₁ < x := C.ord _ _ _ _ h₁.1.1 h.1.1 (by linarith)
  have l2 : x < x₂ := C.ord _ _ _ _ h.1.1 h₂.1.1 (by linarith)
  filter_upwards [Ioo_mem_nhds l1 l2] with x' hx'
  obtain ⟨v', hv', e⟩ := hA.out ⟨_, ⟨le_rfl, by linarith⟩, h₁.1.1⟩ ⟨_, ⟨by linarith, le_rfl⟩, h₂.1.1⟩ ⟨hx'.1.le, hx'.2.le⟩
  obtain ⟨hV', x'', hx''⟩ := hI v' hv'
  exact ⟨v', hV', by rwa [rp_inj (e.symm.trans hx''.1.1)]⟩

/-- The sides are kept. -/
theorem side {v x : ℝ} (e : ψ (realPt v) = realPt x) {s : Side} (hs : v ∈ s.ray) : x ∈ s.ray := by
  have h0 : ψ (realPt 0) = realPt 0 := by rw [← zero_real]; exact C.zero
  have hs' : 0 < s.sign * v := hs
  show 0 < s.sign * x
  cases s
  · simp only [Side.sign] at hs' ⊢
    have := C.ord _ _ _ _ e h0 (by linarith); linarith
  · simp only [Side.sign] at hs' ⊢
    have := C.ord _ _ _ _ h0 e (by linarith); linarith

variable (H : Bs far N B δ g E Λ h P Z u P' Z' u')
include H

omit H in
theorem img {v x : ℝ} (e : ψ (realPt v) = realPt x) : h (Z' (realPt v)) = Z (realPt x) := by
  rw [← e]; exact (C.pic (real_cl v)).symm

/-- At a point which is not on the path one reads what one read. -/
theorem rdB {v x : ℝ} (ho : Old ψ v x) (hn : Z (realPt x) ∉ P) (h0 : v ≠ 0) : Rc u' u v x := by
  have e := C.img ho.1.1
  obtain ⟨s, hs⟩ := ray_or h0
  have hx := C.side ho.1.1 hs
  obtain ⟨y, hy, ey, c1, -, -⟩ := H.S.rd s x hx hn
  have hn' : Z' (realPt v) ∉ P' := fun k => hn (e ▸ (H.mem_iff (H.S'.clm (real_cl v))).2 k)
  obtain ⟨y', hy', ey', c2, -, -⟩ := H.S'.rd s v hs hn'
  obtain ⟨M, W⟩ := exists_new H.hv H.hs H.hL H.hT
  have key := base_rd H.hv H.hs H.hL H.hT W (y := y) (y' := y') (by rw [← ey', e, ey]) (ray_ne hy) (ey ▸ C.off v x ho hn)
  exact (Rc.trans ⟨s, hs, hy', c2⟩ key).trans (Rc.symm ⟨s, hx, hy, c1⟩)

/-- At a point which comes from an inner point of the path one reads nothing. -/
theorem rdA {v x : ℝ} (ho : Old ψ v x) (hi : Z (realPt x) ∈ half) (h0 : v ≠ 0) : Rc u' u v x := by
  have e := C.img ho.1.1
  obtain ⟨s, hs⟩ := ray_or h0
  have hx := C.side ho.1.1 hs
  refine ⟨s, hs, hx, ?_⟩
  rw [H.S.zero s x hx hi]
  refine H.S'.zero s v hs ?_
  by_contra k
  obtain ⟨M, W⟩ := exists_new H.hv H.hs H.hL H.hT
  have h1 := W.ovr _ (H.S'.clm (real_cl v)) k (by rw [e]; exact hi)
  rw [e] at h1
  have h2 : Z (realPt x) ∈ P := by
    by_contra k'
    obtain ⟨y, -, ey, -⟩ := H.S.rd s x hx k'
    exact N7_3Fin.realPt_not_half y (ey ▸ hi)
  exact disjoint_left.1 H.off h2 (image_mono (N11_4Sqa.arc_long N11_4Sqa.four_four) h1)

/-- **An old point has the height it had.** -/
theorem heq (k : ℝ) {v x : ℝ} (ho : Old ψ v x) (hv : v ∉ u'.marks) (hx : x ∉ u.marks) : u'.heights k v = u.heights k x := by
  have v0 : v ≠ 0 := fun e => hv (e ▸ marks_zero u')
  have h1 : ∀ᶠ v' in 𝓝 v, v' ∉ u'.marks ∧ v' ≠ 0 ∧ u'.heights k v' = u'.heights k v :=
    Filter.Eventually.and ((N4_5J.marks_fin u').isClosed.isOpen_compl.mem_nhds hv) (Filter.Eventually.and (isOpen_ne.mem_nhds v0) (N42_1Fin.heights_near k _ hv))
  have h2 : ∀ᶠ x' in 𝓝 x, x' ∉ u.marks ∧ u.heights k x' = u.heights k x :=
    Filter.Eventually.and ((N4_5J.marks_fin u).isClosed.isOpen_compl.mem_nhds hx) (N42_1Fin.heights_near k _ hx)
  obtain ⟨x', ⟨⟨v', ⟨a1, a2, a3⟩, ho'⟩, b1, b2⟩, d⟩ := H.S.dense ((C.near ho h1).and h2)
  rw [← a3, ← b2]
  exact (d.elim (fun d => C.rdA H ho' d a2) fun d => C.rdB H ho' d a2).hgt H.S'.word H.S.word a1 b1 k

/-- **If a mark of the old line is dropped, the reading does not jump there.** -/
theorem mark {v x : ℝ} (ho : Old ψ v x) (hv : v ∉ u'.marks) (hx : x ∈ u.marks) (hn : Z (realPt x) ∉ P) :
    ∃ s : Side, ∃ y ∈ s.ray, y ∈ E.before.d.w.marks ∧ Z (realPt x) = realPt y ∧ ∀ᶠ r in 𝓝 |y|, E.before.d.w.cum s r = E.before.d.w.cum s |y| := by
  have v0 : v ≠ 0 := fun e => hv (e ▸ marks_zero u')
  obtain ⟨s, hs⟩ := ray_or v0
  have hxs := C.side ho.1.1 hs
  obtain ⟨y, hy, ey, c1, -, tr⟩ := H.S.rd s x hxs hn
  obtain ⟨y₁, hy₁, ey₁⟩ := H.S.mark x hx hn
  obtain rfl := rp_inj (ey₁.symm.trans ey)
  have R0 : Rc u' E.before.d.w v y₁ := (C.rdB H ho hn v0).trans ⟨s, hxs, hy, c1⟩
  have h1 : ∀ᶠ v' in 𝓝 v, Rc u' u' v' v := Rc.near H.S'.word hv
  have h2 : ∀ᶠ x' in 𝓝 x, Z (realPt x') ∉ P := H.S.cont_line.continuousAt.eventually (H.S.clos.isOpen_compl.mem_nhds hn)
  have h3 := tr (fun p => ∀ r, p = realPt r → Rc E.before.d.w E.before.d.w r y₁) (by
    filter_upwards [C.near ho h1, h2] with x' ⟨v', a, ho'⟩ b r er
    obtain ⟨s', a1, a2, a3⟩ := a
    have hx' := C.side ho'.1.1 a1
    obtain ⟨y', hy', ey', c', -, -⟩ := H.S.rd s' x' hx' b
    obtain rfl := rp_inj (ey'.symm.trans er)
    exact (Rc.symm ⟨s', hx', hy', c'⟩).trans (((C.rdB H ho' b (ray_ne a1)).symm.trans ⟨s', a1, a2, a3⟩).trans R0))
  refine ⟨s, y₁, hy, hy₁, ey, ?_⟩
  have hy' : 0 < s.sign * y₁ := hy
  have e1 : s.sign * |y₁| = y₁ := by
    cases s
    · simp only [Side.sign] at hy' ⊢; rw [abs_of_neg (by linarith)]; ring
    · simp only [Side.sign] at hy' ⊢; rw [abs_of_pos (by linarith)]; ring
  have h4 : Tendsto (fun r : ℝ => s.sign * r) (𝓝 |y₁|) (𝓝 y₁) := by
    have : Continuous fun r : ℝ => s.sign * r := continuous_const.mul continuous_id
    have h := this.tendsto |y₁|
    rwa [e1] at h
  filter_upwards [h4 h3, lt_mem_nhds (abs_pos.2 (ray_ne hy))] with r hr h0
  obtain ⟨s', b1, b2, b3⟩ := hr _ rfl
  obtain rfl := ray_uniq hy b2
  rwa [show |s.sign * r| = r by cases s <;> simp [Side.sign, abs_of_pos h0]] at b3

end Cg
end IGBlueprint.Lib.N11_4Sqh
