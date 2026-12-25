import IGBlueprint.Lib.PrintedP16CutoffNorm

/-!
# Components cut off by the path: tools for the closing end

Good points (`good_of_ne_tip`, `exists_good_angle`), the normalized chart map (`hmap_props`), its
image (`image_conn`: a connected part of the disk which misses the rest of the path and meets the
image lies in it), preimages of points near a place where the map is close to the identity
(`near_preimage`), and a compactness step (`eventually_compact`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (hull_trace ray_spec mapOf_trace)

theorem cis_period : Function.Periodic cis fullTurn := fun u => by
  unfold cis fullTurn
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem k6_fullTurn_pos : 0 < fullTurn := by unfold fullTurn; positivity

/-- A point of the circle which `F` does not send to the tip at the cut time is good. -/
theorem AtCut.good_of_ne_tip {e : PlaneRay} {F : ℂ → ℂ} {S : ℝ} (h : AtCut e F S) {Z : ℂ}
    (hZ : Z ∈ circle) (hne : F Z ≠ e.η S) : ∃ t < S, Z ∈ good e F S t := by
  have hc : ContinuousWithinAt e.η (Iic S) S := h.1.2.2.1 S self_mem_Iic
  obtain ⟨d, hd, hdb⟩ := Metric.mem_nhdsWithin_iff.1 (hc (isOpen_ne.mem_nhds hne.symm))
  refine ⟨S - d / 2, by linarith, (k2 e F S (S - d / 2) h (by linarith)).2.2.2.2 Z hZ ?_⟩
  rintro ⟨s, hs, hsZ⟩
  refine hdb ⟨?_, hs.2⟩ hsZ
  rw [mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
  linarith [hs.1]

/-- Every interval of angles contains the angle of a good point. -/
theorem exists_good_angle (h4 : K4) {e : PlaneRay} {F : ℂ → ℂ} {S : ℝ} (h : AtCut e F S)
    {α β : ℝ} (hαβ : α < β) : ∃ v ∈ Ioo α β, ∃ t < S, cis v ∈ good e F S t := by
  have hT := k6_fullTurn_pos
  have hm := toIcoMod_mem_Ico hT 0 α
  rw [zero_add] at hm
  set α' := toIcoMod hT 0 α with hα'
  set b := min (α' + (β - α)) fullTurn with hb'
  have hb : α' < b := lt_min (by linarith) hm.2
  have hpos : (0 : ℝ≥0∞) < volume (Ioo α' b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hb)
  have hev := (h4 e F S h).2.eventually_lt_const hpos
  obtain ⟨t, ht, htS⟩ := (hev.and self_mem_nhdsWithin).exists
  have hns : ¬ Ioo α' b ⊆ {u ∈ Ico 0 fullTurn | cis u ∉ good e F S t} :=
    fun hs => (measure_mono hs).not_gt ht
  obtain ⟨v, hv, hvn⟩ := not_subset.1 hns
  have hvI : v ∈ Ico 0 fullTurn := ⟨hm.1.trans hv.1.le, hv.2.trans_le (min_le_right _ _)⟩
  have hg : cis v ∈ good e F S t := by_contra fun hc => hvn ⟨hvI, hc⟩
  refine ⟨v + (α - α'), ⟨by linarith [hv.1], by linarith [hv.2.trans_le (min_le_left _ _)]⟩,
    t, htS, ?_⟩
  have hd : α - α' = toIcoDiv hT 0 α • fullTurn := self_sub_toIcoMod hT 0 α
  rw [hd, (cis_period.zsmul _) v]
  exact hg

/-- The normalized chart map is a conformal map of the disk into itself. -/
theorem AtCut.hmap_props {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S) :
    DifferentiableOn ℂ (hmap e F t) D ∧ InjOn (hmap e F t) D ∧ MapsTo (hmap e F t) D D := by
  obtain ⟨o, a, ho, ha, -, hna⟩ := h.norm_aut ht
  have he : hmap e F t = fun x => aut o a (psi e F t x) := by
    funext x; rw [hmap, hna]
  have hm : ∀ x ∈ D, ‖psi e F t x‖ < 1 := fun x hx => (h.psi_mem ht hx).1.1
  rw [he]
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx => mem_D.2 (aut_lt ho ha (hm x hx))⟩
  · exact (aut_differentiableAt ha (hm x hx).le).comp_differentiableWithinAt x (h.psi_diff ht x hx)
  · exact h.psi_inj ht hx hy (aut_injOn ho ha (mem_closedBall_zero_iff.2 (hm x hx).le)
      (mem_closedBall_zero_iff.2 (hm y hy).le) hxy)

/-- A limit of values of the chart map which lies in the disk, off the rest of the path, is a
value of the chart map. -/
theorem AtCut.psi_closed {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S)
    {x : ℕ → ℂ} (hx : ∀ n, x n ∈ D) {p : ℂ} (hp : p ∈ D) (hpr : p ∉ rest e t S)
    (hlim : Tendsto (fun n => psi e F t (x n)) atTop (𝓝 p)) : p ∈ psi e F t '' D := by
  obtain ⟨z, hz1, φ, hφ, hz⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (x := x) fun n => mem_closedBall_zero_iff.2 (mem_D.1 (hx n)).le
  have hK := hull_trace h.1 ht.le
  have hΦc : ContinuousOn (fun y => e.inv t (pt y)) (closedBall 0 1) := by
    refine (ray_spec h.1 ht.le).1.2.comp OnePoint.continuous_coe.continuousOn fun y hy => ?_
    rw [← N24_3Fin.closure_D] at hy
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨y, hy, rfl⟩
  have hΦ : Tendsto (fun n => e.inv t (pt (psi e F t (x (φ n))))) atTop (𝓝 (e.inv t (pt p))) :=
    (hΦc p (ball_subset_closedBall hp)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim.comp hφ.tendsto_atTop, Eventually.of_forall fun n =>
        mem_closedBall_zero_iff.2 (h.psi_mem ht (hx _)).1.1.le⟩)
  have heq : ∀ n, e.inv t (pt (psi e F t (x n))) = pt (F (x n)) := fun n => by
    have h1 := h.psi_mem ht (hx n)
    rw [← mapOf_trace h.1 ht.le, hK.mapOf_eq h1.1.1.le h1.1.2, h1.2]
  have hFc : ContinuousOn F (closure D) := by
    obtain ⟨-, V, -, hF, -⟩ := h
    exact hF.1
  have hzc : z ∈ closure D := by rw [N24_3Fin.closure_D]; exact hz1
  have hF : Tendsto (fun n => pt (F (x (φ n)))) atTop (𝓝 (pt (F z))) :=
    (OnePoint.continuous_coe.tendsto (F z)).comp ((hFc z hzc).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hz, Eventually.of_forall fun n => subset_closure (hx _)⟩))
  have he : e.inv t (pt p) = pt (F z) :=
    tendsto_nhds_unique (hΦ.congr fun n => heq _) hF
  have hFz : F z ∉ e.trace S := fun hm =>
    hpr (((k2 e F S t h ht).2.2.2.1 p hp).2 (he ▸ mem_image_of_mem pt hm))
  have hzD : z ∈ D := by
    rcases (mem_closedBall_zero_iff.1 hz1).lt_or_eq with hl | hq
    · exact mem_D.2 hl
    · exact absurd (h.boundary (mem_sphere_zero_iff_norm.2 hq)) hFz
  exact ⟨z, hzD, tendsto_nhds_unique
    (((h.psi_diff ht).continuousOn.continuousAt (N24_3Fin.isOpen_D.mem_nhds hzD)).tendsto.comp hz)
    (hlim.comp hφ.tendsto_atTop)⟩

/-- A connected part of the disk which misses the normalized rest of the path and meets the image
of the normalized chart map lies in that image. -/
theorem AtCut.image_conn {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S)
    {C : Set ℂ} (hC : IsPreconnected C) (hCD : C ⊆ D)
    (hCK : ∀ y ∈ C, y ∉ norm e F t '' rest e t S) (hne : (C ∩ hmap e F t '' D).Nonempty) :
    C ⊆ hmap e F t '' D := by
  obtain ⟨hd, hi, -⟩ := h.hmap_props ht
  obtain ⟨o, a, ho, ha, -, hna⟩ := h.norm_aut ht
  refine hC.subset_of_closure_inter_subset
    (N24_3Fin.isOpen_image N24_3Fin.isOpen_D hd hi) hne ?_
  rintro y ⟨hy, hyC⟩
  obtain ⟨w, hw, hwl⟩ := mem_closure_iff_seq_limit.1 hy
  choose x hx hxw using hw
  obtain ⟨p, hp1, φ, hφ, hp⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (x := fun n => psi e F t (x n)) fun n => mem_closedBall_zero_iff.2 (h.psi_mem ht (hx n)).1.1.le
  have hp1' := mem_closedBall_zero_iff.1 hp1
  have hay : aut o a p = y := by
    refine tendsto_nhds_unique
      ((aut_differentiableAt (o := o) ha hp1').continuousAt.tendsto.comp hp)
      ((hwl.comp hφ.tendsto_atTop).congr fun n => ?_)
    simp only [Function.comp_apply, ← hxw, hmap, hna]
  have hpD : p ∈ D := by
    rcases hp1'.lt_or_eq with hl | hq
    · exact mem_D.2 hl
    · have h1 := mem_D.1 (hCD hyC)
      rw [← hay, aut_one ho ha hq] at h1
      exact absurd h1 (lt_irrefl _)
  have hpr : p ∉ rest e t S := fun hr => hCK y hyC ⟨p, hr, by rw [hna]; exact hay⟩
  obtain ⟨z, hz, hzp⟩ := h.psi_closed ht (x := fun n => x (φ n)) (fun n => hx _) hpD hpr hp
  exact ⟨z, hz, by rw [hmap, hzp, hna]; exact hay⟩

/-- Where a conformal map of the disk is close to the identity, the preimage of a point is close
to it. -/
theorem near_preimage {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g D) (hi : InjOn g D)
    (hm : MapsTo g D D) {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : ‖c‖ ≤ 1)
    (hclose : ∀ x ∈ ball c r ∩ D, ‖g x - x‖ < r / 4) (hsurj : ball c r ∩ D ⊆ g '' D) :
    ∀ y ∈ ball c (r / 2) ∩ D, ∃ x ∈ D, g x = y ∧ ‖x - y‖ ≤ r / 4 := by
  have hB : IsPreconnected (ball c (r / 2) ∩ D) :=
    ((convex_ball c (r / 2)).inter (convex_ball (0 : ℂ) 1)).isPreconnected
  have hcont : ContinuousOn (fun x => ‖x - g x‖) D :=
    (continuousOn_id.sub hd.continuousOn).norm
  have hopen : ∀ I : Set ℝ, IsOpen I → IsOpen (g '' (D ∩ (fun x => ‖x - g x‖) ⁻¹' I)) :=
    fun I hI => N24_3Fin.isOpen_image (hcont.isOpen_inter_preimage N24_3Fin.isOpen_D hI)
      (hd.mono inter_subset_left) (hi.mono inter_subset_left)
  have key : ball c (r / 2) ∩ D ⊆ g '' (D ∩ (fun x => ‖x - g x‖) ⁻¹' Iio (r / 4)) := by
    refine hB.subset_left_of_subset_union (hopen _ isOpen_Iio) (hopen (Ioi (r / 4)) isOpen_Ioi)
      ?_ ?_ ?_
    · refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
      have h1 : ‖x - g x‖ < r / 4 := hx.2
      have h2 : r / 4 < ‖x' - g x'‖ := hx'.2
      rw [hi hx'.1 hx.1 he] at h2
      exact lt_asymm h1 h2
    · rintro y ⟨hy, hyD⟩
      obtain ⟨x, hx, rfl⟩ := hsurj ⟨ball_subset_ball (by linarith) hy, hyD⟩
      rcases lt_trichotomy ‖x - g x‖ (r / 4) with h1 | h1 | h1
      · exact Or.inl ⟨x, ⟨hx, h1⟩, rfl⟩
      · have hxc : x ∈ ball c r := by
          rw [mem_ball] at hy ⊢
          have h2 := dist_triangle x (g x) c
          rw [dist_eq_norm x (g x), h1] at h2
          linarith
        have h3 := hclose x ⟨hxc, hx⟩
        rw [norm_sub_rev, h1] at h3
        exact absurd h3 (lt_irrefl _)
      · exact Or.inr ⟨x, ⟨hx, h1⟩, rfl⟩
    · have hcD : c ∈ closure D := by
        rw [N24_3Fin.closure_D]; exact mem_closedBall_zero_iff.2 hc
      obtain ⟨x, hxD, hxc⟩ := Metric.mem_closure_iff.1 hcD (r / 4) (by positivity)
      rw [dist_comm] at hxc
      have h1 := hclose x ⟨mem_ball.2 (by linarith), hxD⟩
      have h2 : g x ∈ ball c (r / 2) := by
        rw [mem_ball]
        have h3 := dist_triangle (g x) x c
        rw [dist_eq_norm (g x) x] at h3
        linarith
      rw [norm_sub_rev] at h1
      exact ⟨g x, ⟨h2, hm hxD⟩, x, ⟨hxD, h1⟩, rfl⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := key hy
  exact ⟨x, hx.1, rfl, le_of_lt hx.2⟩

theorem eventually_compact {S : ℝ} {M : Set ℂ} (hM : IsCompact M) (Q : ℝ → ℂ → Prop)
    (hloc : ∀ c ∈ M, ∃ N ∈ 𝓝 c, ∀ᶠ t in 𝓝[<] S, ∀ y ∈ N, Q t y) :
    ∀ᶠ t in 𝓝[<] S, ∀ y ∈ M, Q t y := by
  refine hM.induction_on (p := fun s => ∀ᶠ t in 𝓝[<] S, ∀ y ∈ s, Q t y)
    (Eventually.of_forall fun _ _ hy => hy.elim)
    (fun s s' hs h => h.mono fun t ht y hy => ht y (hs hy))
    (fun s s' h h' => (h.and h').mono fun t ht y hy => hy.elim (ht.1 y) (ht.2 y))
    fun c hc => ?_
  obtain ⟨N, hN, hev⟩ := hloc c hc
  exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, hev⟩

end IGBlueprint.PrintedIV.Cutoff
