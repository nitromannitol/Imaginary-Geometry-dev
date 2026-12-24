import IGBlueprint.Lib.N11_4SqhBck

/-! # Node 11.4, the middle of a walk: the readings of the chord with the gate shut

`Rc w w' x y`: the word `w` reads at `x` what `w'` reads at `y`, on the same side. `base_rd`: at a point of the line of the new chord off the end of the gate one reads
what the old chord reads there. `end_rd`: on the end one reads what the old chord reads at the rail next to it. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Sqd (Low Top cutPart Inn core_facts common_half)
open IGBlueprint.Lib.N11_4Sqa (Lg Fr Sd arc bk cum_const)

/-- One reads the same, on the same side. -/
def Rc (w w' : Word) (x y : ℝ) : Prop := ∃ s : Side, x ∈ s.ray ∧ y ∈ s.ray ∧ w.cum s |x| = w'.cum s |y|

section
variable {w w' w'' : Word} {x y z : ℝ}

theorem ray_uniq {s s' : Side} (h : x ∈ s.ray) (h' : x ∈ s'.ray) : s = s' := by
  have h1 : 0 < s.sign * x := h
  have h2 : 0 < s'.sign * x := h'
  cases s <;> cases s' <;> first
    | rfl
    | (exfalso; simp only [Side.sign] at h1 h2; linarith)

theorem Rc.symm (h : Rc w w' x y) : Rc w' w y x := by obtain ⟨s, h1, h2, h3⟩ := h; exact ⟨s, h2, h1, h3.symm⟩

theorem Rc.trans (h : Rc w w' x y) (h' : Rc w' w'' y z) : Rc w w'' x z := by
  obtain ⟨s, h1, h2, h3⟩ := h
  obtain ⟨s', k1, k2, k3⟩ := h'
  obtain rfl := ray_uniq h2 k1
  exact ⟨s, h1, k2, h3.trans k3⟩

theorem Rc.hgt (h : Rc w w' x y) (hw : w.ordered) (hw' : w'.ordered) (hx : x ∉ w.marks) (hy : y ∉ w'.marks) (k : ℝ) : w.heights k x = w'.heights k y := by
  obtain ⟨s, h1, h2, h3⟩ := h
  rw [N7_3Pocket.heights_of_unmarked_cum hw k hx, N7_3Pocket.heights_of_unmarked_cum hw' k hy]
  have h1' : 0 < s.sign * x := h1
  have h2' : 0 < s.sign * y := h2
  cases s
  · simp only [Side.sign] at h1' h2'
    rw [ite_eq_left (show x < 0 by linarith), ite_eq_left (show y < 0 by linarith), h3]
  · simp only [Side.sign] at h1' h2'
    rw [ite_eq_right (show ¬ x < 0 by linarith), ite_eq_right (show ¬ y < 0 by linarith), h3]

theorem marks_zero (w : Word) : (0 : ℝ) ∈ w.marks := N11_4Sqa.mem_marks'.2 (.inl rfl)

theorem Rc.near (hw : w.ordered) (hx : x ∉ w.marks) : ∀ᶠ x' in 𝓝 x, Rc w w x' x := by
  have h1 : ∀ᶠ x' in 𝓝 x, x' ∉ w.marks := (N4_5J.marks_fin w).isClosed.isOpen_compl.mem_nhds hx
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Metric.ball_mem_nhds x hε] with x' hx'
  have h0 : x ≠ 0 := fun e => hx (e ▸ marks_zero w)
  obtain ⟨s, hs⟩ := ray_or h0
  obtain ⟨h3, h4⟩ := cum_const hw (b := x') hs fun v hv => h2 v
    ((convex_ball x ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hx' hv)
  exact ⟨s, h3, hs, h4.symm⟩

theorem Rc.of_same {a b : ChordData} (h : a.sameReading b (realPt x) (realPt y)) (hx : x ≠ 0) : Rc a.w b.w x y := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨s, x', hx', y', hy', e, e', h⟩
  · exact absurd h (OnePoint.coe_ne_infty _)
  · exact absurd (rp_inj (h.trans zero_real)) hx
  · rw [← rp_inj e, ← rp_inj e'] at h
    exact ⟨s, rp_inj e ▸ hx', rp_inj e' ▸ hy', h⟩

end

variable {far : Bool} {N : ℕ} {B δ : ℝ} {g : ℂ → Sph} {E : Comparison 1} {Λ : ℂ → Sph} {h : SphereMap}

/-- The gate in the chart of the new chord. -/
structure Nw (far : Bool) (E : Comparison 1) (Λ : ℂ → Sph) (h : SphereMap) (M : ℂ → Sph) : Prop where
  cont : ContinuousOn M long
  cl : MapsTo M long (closure half)
  pic : EqOn (h ∘ M) Λ long
  up : MapsTo M rect half
  real : ∀ z ∈ long, z.im = 0 ∨ z.im = 1 ∨ z.re = 4 → (far = true → z ≠ ⟨4, 1/2⟩) → ∃ v : ℝ, v ≠ 0 ∧ M z = realPt v
  ovr : ∀ p ∈ closure half, p ∉ half → h p ∈ half → h p ∈ Λ '' arc 4

section
variable (hv : Comparison.validW E N B δ) (hs : Shut far δ g E) (hL : Low E g Λ) (hT : Top E Λ h)
include hv hs hL hT

theorem base_bs : Bs far N B δ g E Λ h {pt 0} id E.before.d.w {pt 0} id E.alt.d.w where
  hv := hv
  hs := hs
  hL := hL
  hT := hT
  S := stg_id (good_of hv false).1.1
  S' := stg_id (good_of hv true).1.1
  pic := by rw [image_singleton, hT.zero hv]
  tip := hT.zero hv
  cl := by
    rintro _ rfl
    refine closure_mono ?_ hs.cuts.front
    rintro q ⟨hq, k⟩
    rw [mem_preimage, ← hs.front false] at k
    obtain ⟨p, hp, k⟩ := k
    rw [← N11_4Sqd.inj_f hv false (common_half hv hp) hq k]; exact hp
  off := by
    rw [disjoint_singleton_left]
    rintro ⟨z, hz, e⟩
    exact hL.ne_zero hs hz e
  go := fun p hp _ => hT.image ▸ Or.inl hp

theorem exists_new : ∃ M, Nw far E Λ h M := by
  have H := base_bs hv hs hL hT
  obtain ⟨G, ψ, S, κ, L, hG, Q, hψ, im⟩ := psi_in H (by rw [image_id]; rintro _ ⟨z, hz, rfl⟩; exact hL.maps hz)
  have eG : EqOn G Λ long := hG
  have eh : EqOn ψ h (closure half) := hψ
  refine ⟨bk ψ G, bk_cont L Q im, fun z hz => bk_cl L Q im hz, fun z hz => ?_, bk_up L Q im, fun z hz hi hn => bk_real L Q im hz hi hn, fun p hp hn hh => ?_⟩
  · rw [Function.comp_apply, ← eh (bk_cl L Q im hz), ← eG hz]; exact bk_eq L Q im hz
  · rw [← eh hp] at hh ⊢
    rw [← image_congr fun z hz => eG (N11_4Sqa.arc_long N11_4Sqa.four_four hz)]
    exact Q.bdry (N11_4Sqa.mid_arc 4) p hp hn hh

variable {M : ℂ → Sph} (W : Nw far E Λ h M)
include W

theorem Nw.gate : EqOn (E.alt.gate 0) M withRails := by
  obtain ⟨hd, -, hc, -⟩ := hv.2.2.2.1 true
  refine LiftOf.eq hd (g := g) ⟨(hc 0).1, (hc 0).2.2.1, hs.place true⟩ ⟨W.cont.mono withRails_sub_long, W.up, fun p hp => ?_⟩
  have hl := withRails_sub_long hp
  show E.alt.d.f (M p) = g p
  rw [← hT.pic (W.cl hl), ← hL.pic hl]
  exact congrArg E.before.d.f (W.pic hl)

omit hv in
/-- No mark of the new word sits on the gate but at the middle of its end. -/
theorem Nw.free {z : ℂ} (hz : z ∈ long) {v : ℝ} (e : M z = realPt v) (h0 : v ≠ 0) (hm : v ∈ E.alt.d.w.marks) : z = ⟨4, 1/2⟩ := by
  have e1 : E.alt.d.f (realPt v) = g z := by
    rw [← e, ← hT.pic (W.cl hz), ← hL.pic hz]
    exact congrArg E.before.d.f (W.pic hz)
  rcases hs.marks v hm h0 with k | ⟨u, hu, -, k⟩
  · exact hs.cuts.inj hz ⟨by norm_num, by norm_num⟩ (e1.symm.trans k)
  · exact absurd ⟨z, hz, e1.symm.trans k⟩ (hs.cuts.marks u hu)

theorem rail_rd {z : ℂ} (hz : z ∈ withRails \ rect) {r r' : ℝ} (e : Λ z = realPt r) (e' : M z = realPt r') : Rc E.alt.d.w E.before.d.w r' r := by
  have h1 := hv.2.2.2.2.2 0 z hz
  rw [hL.gate hv hs hz.1, Nw.gate hv hs hL hT W hz.1, e, e'] at h1
  refine (Rc.of_same h1 ?_).symm
  rintro rfl
  exact hL.ne_zero hs (withRails_sub_long hz.1) (e.trans zero_real.symm)

omit hv hs hL hT W in
theorem half_rl {y : ℝ} (hy : y ≠ 1/2) : (1/2 : ℝ) ∉ uIcc (rl y) y := by
  unfold rl
  split_ifs with h1
  · intro h2
    rcases mem_uIcc.1 h2 with h3 | h3
    · exact hy (le_antisymm h1 h3.2)
    · linarith [h3.1, h3.2]
  · intro h2
    push Not at h1
    rcases mem_uIcc.1 h2 with h3 | h3 <;> linarith [h3.1, h3.2]

/-- **On the end** one reads what one reads at the rail next to it. -/
theorem end_new {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hn : y ≠ 1/2) {v r : ℝ} (e : M ⟨4, y⟩ = realPt v) (e' : M ⟨0, rl y⟩ = realPt r) :
    Rc E.alt.d.w E.alt.d.w v r := by
  have hi : rl y ∈ Icc (0 : ℝ) 1 := by rcases rl_or y with k | k <;> rw [k] <;> norm_num
  have hA : ∀ z ∈ arm 0 (rl y) y, z ∈ long ∧ z ≠ ⟨4, 1/2⟩ ∧ (z.im = 0 ∨ z.im = 1 ∨ z.re = 4) := by
    intro z hz
    refine ⟨arm_long (by norm_num) hi hy hz, ?_, ?_⟩
    · rintro rfl
      rcases hz with ⟨s, -, k⟩ | ⟨s, hs', k⟩
      · have : rl y = 1/2 := congrArg Complex.im k
        rcases rl_or y with k | k <;> rw [k] at this <;> norm_num at this
      · have : s = 1/2 := congrArg Complex.im k
        exact half_rl hn (this ▸ hs')
    · rcases hz with ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩
      · exact (rl_or y).elim .inl fun k => .inr (.inl k)
      · exact .inr (.inr rfl)
  have hr : ∀ z ∈ arm 0 (rl y) y, ∃ v : ℝ, v ≠ 0 ∧ M z = realPt v := fun z hz => W.real z (hA z hz).1 (hA z hz).2.2 fun _ => (hA z hz).2.1
  have O := spot_conn (W.cont.mono fun z hz => (hA z hz).1) (arm_conn (by norm_num) (rl y) y) fun z hz => (hr z hz).imp fun _ h => h.2
  have k1 : v ∈ spot M (arm 0 (rl y) y) := ⟨_, arm_snd _ _ _, e⟩
  have k2 : r ∈ spot M (arm 0 (rl y) y) := ⟨_, arm_fst (by norm_num) _ _, e'⟩
  obtain ⟨v', h0, k⟩ := hr _ (arm_snd 0 (rl y) y)
  rw [← rp_inj (e.symm.trans k)] at h0
  obtain ⟨s, hs'⟩ := ray_or h0
  obtain ⟨h1, h2⟩ := cum_const (good_of hv true).1.1 (b := r) hs' fun u hu hm => by
    obtain ⟨z, hz, k⟩ := O.uIcc_subset k1 k2 hu
    obtain ⟨u', h0', k'⟩ := hr z hz
    rw [← rp_inj (k.symm.trans k')] at h0'
    exact (hA z hz).2.1 (Nw.free hs hL hT W (hA z hz).1 k h0' hm)
  exact ⟨s, hs', h1, h2⟩

theorem end_rd {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hn : y ≠ 1/2) {v r : ℝ} (e : M ⟨4, y⟩ = realPt v) (e' : Λ ⟨0, rl y⟩ = realPt r) : Rc E.alt.d.w E.before.d.w v r := by
  have hi := rl_or y
  have hz : (⟨0, rl y⟩ : ℂ) ∈ withRails \ rect := by
    refine ⟨⟨by norm_num, ?_⟩, fun k => ?_⟩
    · show rl y ∈ Icc (0 : ℝ) 1
      rcases hi with k | k <;> rw [k] <;> norm_num
    · have : rl y ∈ Ioo (0 : ℝ) 1 := k.2
      rcases hi with k | k <;> rw [k] at this <;> norm_num at this
  obtain ⟨r', -, k⟩ := W.real _ (withRails_sub_long hz.1) (hi.elim .inl fun k => .inr (.inl k)) fun _ k => by
    have := congrArg Complex.re k; norm_num at this
  exact (end_new hv hs hL hT W hy hn e k).trans (rail_rd hv hs hL hT W hz e' k)

omit W in
/-- **Off the end** one reads what the old chord reads. -/
theorem core_rd {y y' : ℝ} (e : h (realPt y') = realPt y) (h0 : y ≠ 0) (hc : realPt y ∈ closure E.before.common) (hn : realPt y ∉ Λ '' transverse) :
    Rc E.alt.d.w E.before.d.w y' y := by
  obtain ⟨c1, c2, -, -, -, c6⟩ := core_facts hv false
  obtain ⟨-, -, d3, -, -, -⟩ := core_facts hv true
  have hcl : closure E.before.common ⊆ E.before.core '' closure half := by
    rw [← show E.before.core '' half = E.before.common from c6.1.2.2.1.image_eq]
    exact closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn c1).isClosed
  obtain ⟨z, hz, k⟩ := hcl hc
  have hz' : z ∉ half := fun k' => N7_3Fin.realPt_not_half y (k ▸ c2 k')
  have k' : E.alt.core z = realPt y' := hT.inj (d3 hz) (real_cl y') ((hT.core hz).trans (k.trans e.symm))
  have h1 := hv.2.2.1.2.1 z ⟨hz, hz'⟩ (by rw [hL.wall_eq hv hs, k]; exact hn)
  rw [k, k'] at h1
  exact (Rc.of_same h1 h0).symm

theorem base_rd {y y' : ℝ} (e : h (realPt y') = realPt y) (h0 : y ≠ 0) (hn : realPt y ∉ Λ '' arc 4) : Rc E.alt.d.w E.before.d.w y' y := by
  have hcl : realPt y ∈ closure (cutPart E Λ) := e ▸ hT.closed (real_cl y')
  by_cases hl : realPt y ∈ Λ '' long
  · obtain ⟨p, hp, k⟩ := hl
    have hi : p.im = 0 ∨ p.im = 1 := by
      by_contra hi
      push Not at hi
      exact N7_3Fin.realPt_not_half y (k ▸ hL.maps ⟨hp, lt_of_le_of_ne hp.2.1 (Ne.symm hi.1), lt_of_le_of_ne hp.2.2 hi.2⟩)
    have hr : p.re ≠ 4 := fun k' => hn ⟨p, ⟨k', hp.2⟩, k⟩
    have hrc : p ∉ rect := fun k' => by rcases hi with h | h <;> have := k'.2 <;> rw [h] at this <;> norm_num at this
    by_cases hr' : p.re = -4
    · refine core_rd hv hs hL hT e h0 ?_ ?_
      · have h1 : p ∈ closure (rect ∩ {z | z.re < 0}) := N11_4Sqd.long_closure (m := ⟨-1, 1/2⟩) ⟨by norm_num, by norm_num⟩ hp fun t h1 h2 => by
          show (p + t • ((⟨-1, 1/2⟩ : ℂ) - p)).re < 0
          have : (p + t • ((⟨-1, 1/2⟩ : ℂ) - p)).re = p.re + t * (-1 - p.re) := by simp
          rw [this, hr']; linarith
        have h2 := ((hL.cont p hp).mono (inter_subset_left.trans N11_4Scw.rect_sub_long)).mem_closure_image h1
        rw [k] at h2
        refine closure_mono ?_ h2
        rintro _ ⟨z, hz, rfl⟩
        exact (hL.side hv hs hz.1).2 hz.2
      · rintro ⟨q, hq, k'⟩
        have := hL.inj hs (withRails_sub_long hq.1) hp (k'.trans k.symm)
        have h3 := hq.2
        rw [this, hr'] at h3; norm_num at h3
    · have hw : p ∈ withRails := ⟨abs_lt.2 ⟨lt_of_le_of_ne (abs_le.1 hp.1).1 (Ne.symm hr'), lt_of_le_of_ne (abs_le.1 hp.1).2 hr⟩, hp.2⟩
      refine rail_rd hv hs hL hT W ⟨hw, hrc⟩ k (hT.inj (W.cl hp) (real_cl y') ((W.pic hp).trans (k.trans e.symm)))
  · refine core_rd hv hs hL hT e h0 ?_ fun k => hl (image_mono N11_4Scw.trans_long k)
    rw [cutPart, closure_union] at hcl
    exact hcl.resolve_right fun k => hl (closure_minimal (image_mono N11_4Scw.rect_sub_long) hL.closed_long k)

end
end IGBlueprint.Lib.N11_4Sqh
