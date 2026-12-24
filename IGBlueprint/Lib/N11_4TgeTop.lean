import IGBlueprint.Lib.N11_4TgeOne

/-! # Node 11.4, `HullStep`: the assembly

`KB`: the arcs of a flank after the hull. `hull_at`: all clauses of `Hull` at one key. `hullStep`: **`HullStep .redraw`**, with the corrected clause `turns` (`N11_4TgeTxt`). -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tge
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rfl IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
open IGBlueprint.Lib.N11_4Tga (farC tailOf Goes cutB flankB crossA slim Fits)
open IGBlueprint.Lib.N11_4Sqg (Pair Arc Lies Setup Ini)
open IGBlueprint.Lib.N11_4Tfa (flank_some flank_none farPt endPt rad)

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

variable {J : Junction} {t : Side}

/-- The arcs of the flank `t` after the hull. -/
def KB (J : Junction) (t : Side) : Set Curve :=
  {b | (Act J t ∧ b ∈ tails (KY J t) (Hu J)) ∨ (¬ Act J t ∧ ∃ k, Fits J .redraw k ∧ arcB J .redraw k t = b)}

theorem ky_tail (hJ : J.OK) (ht : Act J t) : ∀ c ∈ KY J t, c.Simple ∧ c.trace ⊆ closure half ∧ c.finish ∉ Hu J := fun c hc => by
  have hL := hJ.pos
  obtain ⟨m0, m1⟩ := mm_mem hJ
  obtain ⟨k1, k2⟩ := ky_mem hJ ht c hc
  refine ⟨k1, k2, fun h => ?_⟩
  obtain ⟨y, ⟨-, -, hy⟩, rfl⟩ := hc
  have h1 := N11_4Sra.not_bey (r' := -(5 * J.L)) (by linarith) (back_cup hJ h).2
  rw [moved_finish] at h1
  exact hy (N11_4Rdn.near_mono (by linarith) (dl_near.1 h1))

theorem wall_fit (hJ : J.OK) (ht : ¬ Act J t) {k : Key} (hk : Fits J .redraw k) :
    ArcFit J k t ∧ (flankB J k t).trace ⊆ closure t.physicalRay ∧ (arcB J .redraw k t).trace ⊆ (flankB J k t).trace ∧
      (flankB J k t).trace ⊆ Hu J ∪ (arcB J .redraw k t).trace ∧ (arcB J .redraw k t).trace = dl J.e (mm J) '' wallSet J t ∧
      ∃ p ∈ closure t.physicalRay, p ≠ farPt J ∧ rad J p = r0 J ∧ (arcB J .redraw k t).start = dl J.e (mm J) p := by
  obtain ⟨c, D, h1, h2, h3, h4⟩ := hk.2 t
  exact flk_wall hJ ht h1 h2 h3 h4

theorem kb_compact (hJ : J.OK) (t : Side) : compactCurves (KB J t) := by
  by_cases ht : Act J t
  · have e : KB J t = tails (KY J t) (Hu J) := ext fun b => ⟨fun h => h.elim (fun h => h.2) fun h => absurd ht h.1, fun h => Or.inl ⟨ht, h⟩⟩
    rw [e]; exact tails_compact (ky_compact hJ ht) (fun c hc => (ky_mem hJ ht c hc).1) (hu_closed J)
  · refine N10_9Fin.compact_curves (Set.Subsingleton.isCompact ?_)
    rintro b (h | ⟨-, k, hk, rfl⟩) b' (h' | ⟨-, k', hk', rfl⟩)
    · exact absurd h.1 ht
    · exact absurd h.1 ht
    · exact absurd h'.1 ht
    · obtain ⟨f, -, -, -, e, s⟩ := wall_fit hJ ht hk
      obtain ⟨f', -, -, -, e', s'⟩ := wall_fit hJ ht hk'
      exact wall_one f.simple f'.simple (e.trans e'.symm) s s'

theorem kb_mem (hJ : J.OK) {b : Curve} (hb : b ∈ KB J t) : b.Simple ∧ b.trace ⊆ closure half ∧
    ((Act J t ∧ ∃ y ∈ J.edgeK J.h t, b.trace ⊆ dl J.e (mm J) '' y.trace) ∨ b.trace ⊆ closure t.physicalRay) := by
  rcases hb with ⟨ht, h⟩ | ⟨ht, k, hk, rfl⟩
  · obtain ⟨h1, h2, _, ⟨y, ⟨hy, -⟩, rfl⟩, h3⟩ := tail_simple (ky_tail hJ ht) h
    rw [N11_4Sra.moved_trace] at h3
    exact ⟨h1, h2, Or.inl ⟨ht, y, hy, h3⟩⟩
  · obtain ⟨f, h1, h2, -⟩ := wall_fit hJ ht hk
    exact ⟨f.simple, f.sub, Or.inr (h2.trans h1)⟩

theorem lies (hJ : J.OK) {N C : Set Sph} (hN : closure half ∩ J.e.near (6 * J.L) ⊆ N) (hC : farC J ⊆ C) : ∃ R, Lies N C R := by
  have hL := hJ.pos
  refine ⟨14 * J.L, fun p hp h => N11_4Sra.lies_of (fun k => h (Or.inl (hN ⟨hp, N11_4Rdn.near_mono (by linarith) k⟩))) ?_⟩
  by_contra k
  exact h (Or.inr (hC ⟨hp, k⟩))

/-- **The pairs serve the gates.** -/
theorem setup_of (hJ : J.OK) (S : Some' J) {N C : Set Sph} (hP : Pair N C) (hN : Hu J ⊆ N) (hC : farC J ⊆ C) (t : Side) : Setup N C (KA J) (KB J t) := by
  refine ⟨hP, lies hJ (fun q hq => hN (subset_closure (Or.inl (Or.inl (Or.inl hq))))) hC, ka_compact hJ, kb_compact hJ t, fun c hc => ?_, fun c hc => ?_, fun c hc c' hc' q hq => ?_⟩
  · have := ka_mem hJ S.edge hc; exact ⟨this.1, this.2.1⟩
  · have := kb_mem hJ hc; exact ⟨this.1, this.2.1⟩
  · exfalso
    obtain ⟨-, -, a, ha, h1⟩ := ka_mem hJ S.edge hc
    rcases (kb_mem hJ hc').2.2 with ⟨ht, y, hy, h2⟩ | h2
    · obtain ⟨p, hp, e⟩ := h2 hq.2
      exact ca_edge hJ S.mid ht ha hy hp (e ▸ h1 hq.1)
    · exact (ray_line (h2 hq.2)).2 (ca_half hJ ha (h1 hq.1))

/-! ### One key -/

theorem ray_cases {s : Side} {p : Sph} (h : p ∈ closure s.physicalRay) : p = pt 0 ∨ p = pole ∨ p ∈ s.physicalRay := by
  rcases N14_1.closure_physicalRay s h with rfl | ⟨x, hx, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · have hx : 0 ≤ s.sign * x := hx
    rcases hx.eq_or_lt with h0 | h0
    · left
      have : x = 0 := by
        rcases mul_eq_zero.1 h0.symm with k | k
        · cases s <;> norm_num [Side.sign] at k
        · exact k
      subst this; simp [realPt]
    · exact Or.inr (Or.inr ⟨x, h0, rfl⟩)

/-- A point of a shield arc on the line lies on its own ray. -/
theorem edge_ray (hJ : J.OK) (ht : Act J t) {y : Curve} (hy : y ∈ J.edgeK J.h t) {p : Sph} (hp : p ∈ y.trace) (hn : p ∉ bey J.e (-(20 * J.L)))
    {s : Side} (hs : p ∈ closure s.physicalRay) : s = t := by
  have hL := hJ.pos
  have K := (hJ.central.edgeCompact J.h t ht).2 y hy
  have hne : p ≠ endPt J := fun h => disjoint_left.1 K.2.2.2.1.1 hp (subset_closure (h ▸ end_near J.e _))
  have hnf : p ≠ farPt J := fun h => N11_4Rfl.other_not_near J.e (-(21 * J.L)) (show farPt J ∈ _ from h ▸ N11_4Sra.not_bey (by linarith) hn)
  have hs' : p ∈ s.physicalRay := by
    rcases ray_cases hs with h | h | h
    · exfalso; subst h
      cases h : J.e
      · exact hne (by unfold endPt; rw [h]; rfl)
      · exact hnf (by unfold farPt; rw [h]; exact N33_1Fin.exchange_pole.symm)
    · exfalso; subst h
      cases h : J.e
      · exact hnf (by unfold farPt; rw [h]; rfl)
      · exact hne (by unfold endPt; rw [h]; exact N33_1Fin.exchange_zero.symm)
    · exact h
  have hw := K.2.1
  unfold WallShape at hw
  by_contra q
  have q' : s = t.opp := by cases s <;> cases t <;> first | exact absurd rfl q | rfl
  split_ifs at hw
  · exact N10_9Fin.rays_disj (hw hp) (q' ▸ hs')
  · exact disjoint_left.1 hw.1 hp (q' ▸ hs')

/-- The corners of the line lie in the hull or in the far levels. -/
theorem corner_in {q : Sph} (h : q = pole ∨ q = pt 0) : q ∈ Hu J ∨ q ∈ farC J := by
  have h1 : endPt J ∈ Hu J := end_hu J
  have h2 : farPt J ∈ farC J := far_mem J
  unfold endPt at h1; unfold farPt at h2
  rcases h with rfl | rfl <;> cases h : J.e <;> rw [h] at h1 h2
  · exact Or.inr h2
  · exact Or.inl (N33_1Fin.exchange_zero ▸ h1)
  · exact Or.inl h1
  · exact Or.inr (N33_1Fin.exchange_pole ▸ h2)

variable {z : ℂ} {c : Curve} {v : ℝ}

/-- What the two kinds of flanks have in common. -/
theorem flank_fit (hJ : J.OK) {k : Key} (hk : Fits J .redraw k) (t : Side) : ArcFit J k t ∧ Ini (KB J t) (arcB J .redraw k t) ∧
    (flankB J k t).trace ⊆ (Hu J ∪ EB J t (cutB J .redraw k t)) ∪ (arcB J .redraw k t).trace ∧
    ((Act J t ∧ cutB J .redraw k t ∈ KH J t ∧ (∀ q ∈ (arcB J .redraw k t).trace, OnY J t q) ∧ ∀ q ∈ (flankB J k t).trace, OnW J t q ∨ OnY J t q) ∨
      (¬ Act J t ∧ (flankB J k t).trace ⊆ closure t.physicalRay ∧ (arcB J .redraw k t).trace ⊆ (flankB J k t).trace)) := by
  by_cases ht : Act J t
  · obtain ⟨c, D, h1, h2, h3, h4⟩ := hk.2 t
    obtain ⟨f, k1, k2, k3, ⟨b, hb, hb'⟩, k5⟩ := flk_act hJ ht h1 h2 h3 h4
    refine ⟨f, ⟨b, Or.inl ⟨ht, hb⟩, hb'⟩, fun q hq => ?_, Or.inl ⟨ht, k5, k1, k2⟩⟩
    rcases k3 hq with (h | h) | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr ⟨ht, h⟩), Or.inr h]
  · obtain ⟨f, k1, k2, k3, -, -⟩ := wall_fit hJ ht hk
    exact ⟨f, ⟨_, Or.inr ⟨ht, k, hk, rfl⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one _⟩⟩, fun q hq => (k3 hq).imp Or.inl id, Or.inr ⟨ht, k1, k2⟩⟩

theorem apart_of (hJ : J.OK) (S : Some' J) {k : Key} (hk : Fits J .redraw k) (t : Side) : Disjoint (ca J k.2).trace (flankB J k t).trace := by
  have hL := hJ.pos
  rw [disjoint_left]
  intro q hq hq'
  have ha : k.2 ∈ (J.mid J.i).K := hk.1
  rcases (flank_fit hJ hk t).2.2.2 with ⟨ht, -, -, h⟩ | ⟨-, h, -⟩
  · rcases h q hq' with ⟨-, p, hp, rfl⟩ | ⟨y, hy, -, p, hp, -, rfl⟩
    · have h1 := cross_area (mid_cross hJ ha) (ca_trace.1 hq)
      rw [bf_sh, (hJ.models.midBox J.i).box] at h1
      rcases hp with hp | hp
      · exact shield_box hJ ht (Or.inl hp) h1
      · have h2 := near_shift hJ (subset_closure (N11_4Rdn.near_mono (r' := 5 * J.L) (by linarith) hp))
        exact near_bey (N11_4Rfl.closure_near_sub (r' := 4 * J.L) (by linarith) h2) (N11_4Rfl.band_bey (by linarith) ((hJ.valid.1 J.i).2.1 h1))
    · exact ca_edge hJ S.mid ht ha hy hp hq
  · exact (ray_line (h hq')).2 (ca_half hJ ha hq)

theorem sides_of (hJ : J.OK) {k : Key} (hk : Fits J .redraw k) (t : Side) {N C : Set Sph} (hN : Hu J ⊆ N) (hC : farC J ⊆ C) :
    Disjoint ((arcB J .redraw k t).trace \ (N ∪ C)) (flankB J k t.opp).trace := by
  rw [disjoint_left]
  rintro q ⟨hq, hn⟩ hq'
  have hto : t ≠ t.opp := by cases t <;> exact fun h => by cases h
  have h1 := (flank_fit hJ hk t).2.2.2
  have h2 := (flank_fit hJ hk t.opp).2.2.2
  have ray : ∀ {s s' : Side} {y : Curve} {p : Sph}, Act J s → y ∈ J.edgeK J.h s → p ∈ y.trace → p ∉ bey J.e (-(20 * J.L)) → dl J.e (mm J) p ∈ closure s'.physicalRay → s' = s :=
    fun {s s' y p} hs hy hp hb h => edge_ray hJ hs hy hp hb (by have := dl_ray J.e (-mm J) h; rwa [neg_dl] at this)
  rcases h2 with ⟨ht', -, -, h2⟩ | ⟨-, h2, -⟩
  · rcases h2 q hq' with h | ⟨y', hy', -, p', hp', hb', rfl⟩
    · exact hn (Or.inl (hN h.1))
    · rcases h1 with ⟨ht, -, h1, -⟩ | ⟨-, h1, h3⟩
      · obtain ⟨y, hy, hc, p, hp, hb, e⟩ := h1 _ hq
        have : p = p' := by simpa only [neg_dl] using congrArg (dl J.e (-mm J)) e
        subst this
        exact arcs_off hJ hto ht ht' hy hy' hc hp hp' hb
      · exact hto (ray ht' hy' hp' hb' (h1 (h3 hq)))
  · rcases h1 with ⟨ht, -, h1, -⟩ | ⟨-, h1, h3⟩
    · obtain ⟨y, hy, hc, p, hp, hb, rfl⟩ := h1 _ hq
      exact hto (ray ht hy hp hb (h2 hq')).symm
    · have k1 := h1 (h3 hq)
      have k2 := h2 hq'
      have k1 := ray_cases k1
      have k2 := ray_cases k2
      have key : q = pole ∨ q = pt 0 → False := fun h => hn ((corner_in h).imp (fun h => hN h) fun h => hC h)
      rcases k1 with h | h | h
      · exact key (Or.inr h)
      · exact key (Or.inl h)
      · rcases k2 with h' | h' | h'
        · exact key (Or.inr h')
        · exact key (Or.inl h')
        · exact N10_9Fin.rays_disj h h'

/-- **All clauses at one key.** -/
theorem hull_at (hJ : J.OK) (S : Some' J) (H : FarPt J z c v) {k : Key} (hk : Fits J .redraw k) {N C : Set Sph} (hN : RR J (nrm J (slim J .redraw k)) ⊆ N)
    (hC : TT J z c v (nrm J (slim J .redraw k)) ⊆ C) : Hull J .redraw k N C (KA J) (KB J) := by
  have hL := hJ.pos
  have ha : k.2 ∈ (J.mid J.i).K := hk.1
  have ff := flank_fit hJ hk
  have hNu : Hu J ⊆ N := fun q hq => hN (Or.inl (Or.inl hq))
  have hCf : farC J ⊆ C := fun q hq => hC (Or.inl (Or.inl hq))
  have hNa : early (Hu J) (ca J k.2) ⊆ N := fun q hq => hN (Or.inl (Or.inr hq))
  have hCm : dl J.e (J.a * J.L) '' midFar J z c v k.2 ⊆ C := fun q hq => hC (Or.inl (Or.inr hq))
  have en : ∀ t, Act J t → (nrm J (slim J .redraw k)).2 t = cutB J .redraw k t := fun t ht => ite_eq_left ht
  have hNb : ∀ t, EB J t (cutB J .redraw k t) ⊆ N := fun t q hq => by
    rw [← en t hq.1] at hq
    cases t
    exacts [hN (Or.inr (Or.inl hq)), hN (Or.inr (Or.inr hq))]
  have hCb : ∀ t, LB J t (cutB J .redraw k t) ⊆ C := fun t q hq => by
    rw [← en t hq.1] at hq
    cases t
    exacts [hC (Or.inr (Or.inl hq)), hC (Or.inr (Or.inr hq))]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := cross_arc hJ S.edge ha
  have tipC : (ca J k.2).finish ∈ C := hCm (by
    rw [show (ca J k.2).finish = _ from moved_finish _ _ _]
    exact mem_image_of_mem _ (Or.inl (Or.inl (tip_lnk (mid_valid hJ) (mid_cross hJ ha)))))
  refine ⟨hNu, S.conn, hCf, b7, fun t => (ff t).2.1, ⟨b1, b2, hNu b3, ?_⟩, fun t => ⟨(ff t).1.simple, (ff t).1.sub, hNu (ff t).1.start, hCf (ff t).1.finish⟩, b5,
    fun t => (ff t).1.leave, fun q hq => (b6 hq).imp (fun h => hNa h) id, fun t q hq => ?_, fun t => apart_of hJ S hk t, fun t => sides_of hJ hk t hNu hCf, fun m g q hq => ?_, ?_, ?_⟩
  · show (tailOf (Hu J) (ca J k.2)).finish ∈ C
    rw [b4]; exact tipC
  · rcases (ff t).2.2.1 hq with (h | h) | h
    exacts [Or.inl (hNu h), Or.inl (hNb t h), Or.inr h]
  · exact (goes_in (z := z) (c := c) (v := v) hJ ha g hq).elim (fun h => hCf h) fun h => hCm h
  · obtain ⟨q, q1, q2, q3, q4⟩ := exit_of hJ H ha
    have qt : ∀ p ∈ q.trace, bf J p ∈ tgt J := fun p hp => mid_tgt hJ H ha (mem_bf.1 (q2 p hp).2)
    refine ⟨q, q1, fun p hp => ⟨(q2 p hp).1, hCm (q2 p hp).2⟩, q3, q4, disjoint_left.2 fun p hp h => hu_tgt hJ S.edge h (qt p hp), fun t => disjoint_left.2 fun p hp h => ?_⟩
    rcases (ff t).2.2.2 with ⟨ht, -, -, h'⟩ | ⟨-, h', -⟩
    · rcases h' p h with h | ⟨y, hy, -, x, hx, hb, rfl⟩
      · exact hu_tgt hJ S.edge h.1 (qt p hp)
      · have := qt _ hp
        rw [bf_sh] at this
        exact arc_tgt hJ S.mid ht hy hx hb this
    · exact (ray_line (h' h)).2 (q2 p hp).1
  · intro t Q hQ y hy hh r hr e
    by_cases ht : Act J t
    · rw [flank_some ht] at hQ
      obtain rfl := Option.some_injective _ hQ
      exact (turns_in ht hy hh hr e).trans (hCb t)
    · rw [flank_none (not_not.1 ht)] at hQ
      exact absurd hQ (Option.some_ne_none Q).symm

/-- **L1. The sets.** -/
theorem hullStep : HullStep .redraw := by
  intro J hJ hR
  have hL := hJ.pos
  by_cases hk : ∃ k, Fits J .redraw k
  · obtain ⟨k₀, hk₀⟩ := hk
    have go : ∀ t, Act J t → N11_4Tfa.Go J t ∧ (J.edgeK J.h t).Nonempty := fun t ht => by
      obtain ⟨c, D, h1, h2, h3, -⟩ := hk₀.2 t
      have := N11_4Tfa.use_go hJ ht h1 h2 h3
      exact ⟨this.1, this.2.1⟩
    have hEK : ∀ t, Act J t → ((J.edge J.h t).K).Nonempty := fun t ht => by
      obtain ⟨c, D, h1, h2, h3, -⟩ := hk₀.2 t
      rw [flank_some ht] at h3
      obtain ⟨⟨u1, u2, u3⟩, -⟩ := h3
      exact ⟨_, (hJ.models.edgeBox J.h t ht).crossing _ u1 u2 u3⟩
    have S : Some' J := ⟨hR.1, fun t ht => (go t ht).2, hull_conn hJ hk₀.1 hEK fun t ht => (go t ht).1⟩
    obtain ⟨z, c, v, H⟩ := exists_far hJ hR.1
    have mem : ∀ k, Fits J .redraw k → nrm J (slim J .redraw k) ∈ keys J := fun k hk => nrm_mem hk.1 fun t ht => by
      rcases (flank_fit hJ hk t).2.2.2 with h | h
      · exact h.2.1
      · exact absurd ht h.1
    obtain ⟨n, N, C, ix, h1, h2, h3⟩ := pairs hJ S H ⟨_, mem k₀ hk₀⟩
    refine ⟨n, N, C, KA J, KB J, fun s => ix (nrm J s), h1.comp (nrm_meas J), fun i t => setup_of hJ S (h2 i).1 (h2 i).2.1 (h2 i).2.2 t, fun k hk => ?_⟩
    exact hull_at hJ S H hk (h3 _ (mem k hk)).1 (h3 _ (mem k hk)).2
  · have ce : compactCurves (∅ : Set Curve) := N10_9Fin.compact_curves isCompact_empty
    obtain ⟨n, N, C, ix, h1, h2, -⟩ := cover (X := Curve) (K := {cst}) isCompact_singleton (singleton_nonempty _) (usc_const (N11_4Sra.cup_closed J.e (6 * J.L)))
      (usc_const (N11_4Sra.cap_closed J.e (-(14 * J.L)))) (fun _ _ => N11_4Sra.cup_conn _ _) (fun _ _ => N11_4Sra.cap_conn _ _) (fun _ _ _ h => h.1) (fun _ _ _ h => h.1)
      (fun _ _ => disjoint_left.2 fun q h h' => h'.2 (N11_4Sra.not_bey (by linarith) h.2)) (fun _ _ => ⟨_, N11_4Sra.end_cup _ _, N11_4Sra.end_off _⟩)
      fun _ _ => ⟨_, N11_4Sra.other_cap _ _, N11_4Sra.other_off _⟩
    refine ⟨n, N, C, ∅, fun _ => ∅, fun _ => ix cst, measurable_const, fun i t => ?_, fun k h => absurd ⟨k, h⟩ hk⟩
    obtain ⟨hP, a, -, k1, k2⟩ := h2 i
    exact ⟨hP, lies hJ (fun q hq => k1 ⟨hq.1, N11_4Sra.near_cup le_rfl hq.2⟩) k2, ce, ce, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩

end IGBlueprint.Lib.N11_4Tge
