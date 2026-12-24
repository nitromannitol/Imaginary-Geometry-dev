import IGBlueprint.Lib.N12_2FinOscGeo
import IGBlueprint.Lib.N12_2FinMid

/-!
# Node 12.2: the records of walks near the ends

`sub_part`: a part of a part. `out_rec`: a record read from an end. `rec_same`, `rec_pre`: clauses about the visits of a neighbourhood of an
end pass from a path to its record. `rec_unint`: the records of tested walks are uninterrupted at the same depth.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin.Osc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N12_2Fin
open IGBlueprint.Lib.N6_5Fin (Par par_rev par_part share Share part_ext)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

/-- The two parts of a part. -/
theorem sub_part {c : Curve} (hc : c.Simple) {s t m : ℝ} (hs : 0 ≤ s) (hsm : s < m) (hm : m ≤ t) (ht : t ≤ 1) :
    ∃ q ∈ I, (c.part s t).part 0 q = c.part s m ∧ ((c.part s t).part q 1).trace = c.run '' Icc m t := by
  have hst := hsm.trans_le hm
  have hd := sub_pos.2 hst
  obtain ⟨φ, hφ⟩ := par_part hc hs hst ht
  have hr : (m - s) / (t - s) ∈ I := ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have hr0 : 0 < (m - s) / (t - s) := div_pos (by linarith) hd
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hq := hφ.mem _ hr
  have hq0 : 0 < φ ((m - s) / (t - s)) := by have := hφ.mono h0 hr hr0; rwa [hφ.zero] at this
  have em : s + (t - s) * ((m - s) / (t - s)) = m := by rw [mul_div_cancel₀ _ hd.ne']; ring
  have back : ∀ u ∈ Icc s t, (u - s) / (t - s) ∈ I ∧ s + (t - s) * ((u - s) / (t - s)) = u := fun u hu =>
    ⟨⟨div_nonneg (by linarith [hu.1]) hd.le, (div_le_one hd).2 (by linarith [hu.2])⟩, by rw [mul_div_cancel₀ _ hd.ne']; ring⟩
  refine ⟨φ ((m - s) / (t - s)), hq, ?_, ?_⟩
  · refine part_ext hφ.simple hc le_rfl hq0 hq.2 hs hsm (hm.trans ht) ?_ ?_ ?_
    · ext z; constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨u, hu, rfl⟩ := hφ.surj v ⟨hv.1, hv.2.trans hq.2⟩
        have h1 := (hφ.mono.le_iff_le hu hr).1 hv.2
        rw [hφ.run u hu]
        refine mem_image_of_mem _ ⟨by nlinarith [hu.1], ?_⟩
        calc s + (t - s) * u ≤ s + (t - s) * ((m - s) / (t - s)) := by nlinarith
          _ = m := em
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨b1, b2⟩ := back u ⟨hu.1, hu.2.trans hm⟩
        refine ⟨φ ((u - s) / (t - s)), ⟨(hφ.mem _ b1).1, hφ.mono.monotoneOn b1 hr (div_le_div_of_nonneg_right (by linarith [hu.2]) hd.le)⟩, ?_⟩
        rw [hφ.run _ b1, b2]
    · exact N1_1J.part_start c s t
    · rw [hφ.run _ hr, em]
  · rw [N15_1.trace_part _ hq.1 hq.2 le_rfl]
    ext z; constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hφ.surj v ⟨hq.1.trans hv.1, hv.2⟩
      have h1 := (hφ.mono.le_iff_le hr hu).1 hv.1
      rw [hφ.run u hu]
      refine mem_image_of_mem _ ⟨?_, by nlinarith [hu.2]⟩
      calc m = s + (t - s) * ((m - s) / (t - s)) := em.symm
        _ ≤ s + (t - s) * u := by nlinarith
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨b1, b2⟩ := back u ⟨hsm.le.trans hu.1, hu.2⟩
      refine ⟨φ ((u - s) / (t - s)), ⟨hφ.mono.monotoneOn hr b1 (div_le_div_of_nonneg_right (by linarith [hu.1]) hd.le), (hφ.mem _ b1).2⟩, ?_⟩
      rw [hφ.run _ b1, b2]

/-- A record of a simple path, read from an end. -/
structure Rcd (e : End) (a r : Curve) (Z : Set Sph) (D τ σ : ℝ) : Prop where
  pos : 0 < τ
  lt : τ < σ
  one : σ < 1
  eq : r = a.part τ σ
  lst : Lst a Z τ
  far : ∀ u ∈ Icc σ 1, a.run u ∉ e.near D

/-- **The record of an arc, read from an end.** -/
theorem out_rec {c : Curve} (hc : c.Simple) {g : PairOfCuts} {D D' s t : ℝ} (hm : Mid c g D s t) (hD : -D ≤ D') (e : End) :
    ∃ τ σ, Rcd e (e.outward c) (e.outward (c.betweenCuts g)) (g e) D' τ σ := by
  rw [hm.mid]
  cases e
  · exact ⟨s, t, hm.pos, hm.lt, hm.one, rfl, ⟨⟨hm.pos.le, (hm.lt.trans hm.one).le⟩, hm.hs, hm.ls⟩, fun u hu h =>
      disjoint_left.1 (near_disj (by linarith)) h (hm.high (mem_image_of_mem _ hu))⟩
  · obtain ⟨φ, hφ⟩ := par_rev hc
    have hs1 := hm.lt.trans hm.one
    have ht0 := hm.pos.trans hm.lt
    have i1 : 1 - t ∈ I := ⟨by linarith [hm.one], by linarith⟩
    have i2 : 1 - s ∈ I := ⟨by linarith, by linarith [hm.pos]⟩
    have i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    have i3 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
    have h1 : 0 < φ (1 - t) := by have := hφ.mono i0 i1 (by linarith [hm.one]); rwa [hφ.zero] at this
    have h2 : φ (1 - t) < φ (1 - s) := hφ.mono i1 i2 (by linarith [hm.lt])
    have h3 : φ (1 - s) < 1 := by have := hφ.mono i2 i3 (by linarith [hm.pos]); rwa [hφ.one] at this
    have rn : ∀ u ∈ I, c.rev.run (φ (1 - u)) = c.run u := fun u hu => by
      have := hφ.run (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simpa only [sub_sub_cancel] using this
    have it : t ∈ I := ⟨ht0.le, hm.one.le⟩
    have is : s ∈ I := ⟨hm.pos.le, hs1.le⟩
    refine ⟨φ (1 - t), φ (1 - s), h1, h2, h3, ?_, ⟨hφ.mem _ i1, ?_, fun u hu hlt => ?_⟩, fun u hu => ?_⟩
    · show (c.part s t).rev = c.rev.part _ _
      have hp := N4_5B.simple_part hc hm.pos.le hm.lt hm.one.le
      rw [← StrongMarkov.part_zero_one' (c.part s t).rev]
      refine part_ext (N14_1.simple_rev hp) (N14_1.simple_rev hc) le_rfl one_pos le_rfl h1.le h2 h3.le ?_ ?_ ?_
      · change (c.part s t).rev.trace = _
        rw [N14_1.trace_rev_eq, N15_1.trace_part _ hm.pos.le hm.lt.le hm.one.le]
        ext z; constructor
        · rintro ⟨u, hu, rfl⟩
          have iu : u ∈ I := ⟨hm.pos.le.trans hu.1, hu.2.trans hm.one.le⟩
          have iu' : 1 - u ∈ I := ⟨by linarith [iu.2], by linarith [iu.1]⟩
          exact ⟨φ (1 - u), ⟨hφ.mono.monotoneOn i1 iu' (by linarith [hu.2]), hφ.mono.monotoneOn iu' i2 (by linarith [hu.1])⟩, rn u iu⟩
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨u, hu, rfl⟩ := hφ.surj v ⟨h1.le.trans hv.1, hv.2.trans h3.le⟩
          rw [hφ.run u hu]
          have b1 := (hφ.mono.le_iff_le i1 hu).1 hv.1
          have b2 := (hφ.mono.le_iff_le hu i2).1 hv.2
          exact mem_image_of_mem _ ⟨by linarith, by linarith⟩
      · change (c.part s t).rev.start = _
        rw [N31_6.start_rev, N1_1J.part_finish, rn t it]
      · change (c.part s t).rev.finish = _
        rw [N31_6.finish_rev, N1_1J.part_start, rn s is]
    · show c.rev.run _ ∈ _
      rw [rn t it]; exact hm.ht
    · obtain ⟨v, hv, rfl⟩ := hφ.surj u hu
      show c.rev.run _ ∉ _
      rw [hφ.run v hv]
      have := (hφ.mono.lt_iff_lt i1 hv).1 hlt
      exact hm.lt' (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩ (by linarith)
    · obtain ⟨v, hv, rfl⟩ := hφ.surj u ⟨(h1.trans h2).le.trans hu.1, hu.2⟩
      show c.rev.run _ ∉ _
      rw [hφ.run v hv]
      have := (hφ.mono.le_iff_le i2 hv).1 hu.1
      exact fun h => disjoint_left.1 (near_disj (by linarith)) (hm.low (mem_image_of_mem _ ⟨by linarith [hv.2], by linarith⟩)) h

variable {e : End} {a b r r' : Curve} {Z : Set Sph} {D τ σ τ' σ' : ℝ}

/-- The part of a prefix in a record. -/
theorem rec_pre (ha : a.Simple) (h : Rcd e a r Z D τ σ) (hZ : Z ⊆ e.near D) {t : ℝ} (ht : t ∈ I) (hσ : t ≤ σ)
    (hn : ∀ u ∈ Icc t 1, a.run u ∉ e.near D) : τ < t ∧ ∃ q ∈ I, r.part 0 q = a.part τ t ∧ Disjoint (r.after (a.part τ t)).trace (e.near D) := by
  have h1 : τ < t := by
    by_contra h1
    exact hn τ ⟨not_lt.1 h1, h.lst.mem.2⟩ (hZ h.lst.hit)
  obtain ⟨q, hq, e1, e2⟩ := sub_part ha h.pos.le h1 hσ h.one.le
  refine ⟨h1, q, hq, by rw [h.eq]; exact e1, ?_⟩
  rw [h.eq, ← e1, after_part (N4_5B.simple_part ha h.pos.le h.lt h.one.le) hq, e2, disjoint_left]
  rintro _ ⟨u, hu, rfl⟩
  exact hn u ⟨hu.1, hu.2.trans h.one.le⟩

/-- A prefix with a property. -/
theorem rec_prefix (ha : a.Simple) (h : Rcd e a r Z D τ σ) (hZ : Z ⊆ e.near D) {Q : Curve → Prop}
    (hQ : ∀ c d : Curve, c.trace ⊆ d.trace → Q d → Q c) (hd : ∃ d, d.Prefix a ∧ Q d ∧ Disjoint (a.after d).trace (e.near D)) :
    ∃ d, d.Prefix r ∧ Q d ∧ Disjoint (r.after d).trace (e.near D) := by
  obtain ⟨_, ⟨t, ht, rfl⟩, h1, h2⟩ := hd
  rw [after_part ha ht, N15_1.trace_part a ht.1 ht.2 le_rfl] at h2
  have hσ : σ ∈ I := ⟨(h.pos.trans h.lt).le, h.one.le⟩
  have hm : min t σ ∈ I := ⟨le_min ht.1 hσ.1, (min_le_left _ _).trans ht.2⟩
  have hn : ∀ u ∈ Icc (min t σ) 1, a.run u ∉ e.near D := fun u hu => by
    rcases le_total t σ with h3 | h3
    · rw [min_eq_left h3] at hu; exact fun hD => disjoint_left.1 h2 (mem_image_of_mem _ hu) hD
    · rw [min_eq_right h3] at hu; exact h.far u hu
  obtain ⟨h4, q, hq, h5, h6⟩ := rec_pre ha h hZ hm (min_le_right _ _) hn
  refine ⟨_, ⟨q, hq, h5⟩, hQ _ _ ?_ h1, h6⟩
  rw [N15_1.trace_part a h.pos.le h4.le hm.2, N15_1.trace_part a le_rfl ht.1 ht.2]
  exact image_mono (Icc_subset_Icc h.pos.le (min_le_left _ _))

/-- **Common visits of the records.** -/
theorem rec_same (ha : a.Simple) (hb : b.Simple) (h : Rcd e a r Z D τ σ) (h' : Rcd e b r' Z D τ' σ') (hZ : Z ⊆ e.near D)
    (a0 : a.start ∈ e.near D) (b0 : b.start ∈ e.near D) (hs : SameEndVisits (e.near D) a b) : SameEndVisits (e.near D) r r' := by
  obtain ⟨s', s0, s1, hL, he⟩ := lst_share ha hb hs a0 b0 hZ h.lst h.pos (h.lt.trans h.one)
  have es : s' = τ' := hL.unique h'.lst
  subst es
  obtain ⟨t, ht, t', ht', e1, h1, h2⟩ := same_split ha hb hs a0 b0
  obtain ⟨θ, hθ⟩ := share ha hb le_rfl ht.1 ht.2 le_rfl ht'.1 ht'.2 e1
  -- a common time before the ends of the records
  have key : ∃ m ∈ Icc 0 t, 0 < m ∧ m ≤ σ ∧ θ m ≤ σ' ∧ (∀ u ∈ Icc m 1, a.run u ∉ e.near D) ∧ ∀ u ∈ Icc (θ m) 1, b.run u ∉ e.near D := by
    have it : t ∈ Icc 0 t := ⟨ht.1.le, le_rfl⟩
    have down : ∀ m ∈ Icc 0 t, (∀ u ∈ Icc m 1, a.run u ∉ e.near D) → ∀ u ∈ Icc (θ m) 1, b.run u ∉ e.near D := fun m hm hn u hu => by
      rcases le_total u t' with h3 | h3
      · obtain ⟨v, hv, rfl⟩ := hθ.surj u ⟨(hθ.mem m hm).1.trans hu.1, h3⟩
        rw [hθ.run v hv]
        exact hn v ⟨(hθ.mono.le_iff_le hm hv).1 hu.1, hv.2.trans ht.2⟩
      · exact h2 u ⟨h3, hu.2⟩
    have up : ∀ m ∈ Icc 0 t, (∀ u ∈ Icc (θ m) 1, b.run u ∉ e.near D) → ∀ u ∈ Icc m 1, a.run u ∉ e.near D := fun m hm hn u hu => by
      rcases le_total u t with h3 | h3
      · have hv : u ∈ Icc 0 t := ⟨hm.1.trans hu.1, h3⟩
        rw [← hθ.run u hv]
        exact hn _ ⟨hθ.mono.monotoneOn hm hv hu.1, (hθ.mem u hv).2.trans ht'.2⟩
      · exact h1 u ⟨h3, hu.2⟩
    have hσ0 := h.pos.trans h.lt
    obtain ⟨m, hm, hmσ, hn⟩ : ∃ m ∈ Icc 0 t, m ≤ σ ∧ ∀ u ∈ Icc m 1, a.run u ∉ e.near D := by
      rcases le_total t σ with h3 | h3
      · exact ⟨t, it, h3, h1⟩
      · exact ⟨σ, ⟨hσ0.le, h3⟩, le_rfl, h.far⟩
    have pos : ∀ m, (∀ u ∈ Icc m 1, a.run u ∉ e.near D) → 0 < m := fun m hn => by
      by_contra h4
      exact hn 0 ⟨not_lt.1 h4, zero_le_one⟩ a0
    rcases le_total (θ m) σ' with h3 | h3
    · exact ⟨m, hm, pos m hn, hmσ, h3, hn, down m hm hn⟩
    · obtain ⟨m', hm', e3⟩ := hθ.surj σ' ⟨(h'.pos.trans h'.lt).le, h3.trans (hθ.mem m hm).2⟩
      have h4 : ∀ u ∈ Icc (θ m') 1, b.run u ∉ e.near D := by rw [e3]; exact h'.far
      have h5 := up m' hm' h4
      refine ⟨m', hm', pos m' h5, ?_, e3.le, h5, h4⟩
      rw [← e3] at h3
      exact ((hθ.mono.le_iff_le hm' hm).1 h3).trans hmσ
  obtain ⟨m, hm, -, m1, m2, m3, m4⟩ := key
  have hmI : m ∈ I := ⟨hm.1, hm.2.trans ht.2⟩
  have hmI' : θ m ∈ I := ⟨(hθ.mem m hm).1, (hθ.mem m hm).2.trans ht'.2⟩
  obtain ⟨c1, q, hq, c2, c3⟩ := rec_pre ha h hZ hmI m1 m3
  obtain ⟨d1, q', hq', d2, d3⟩ := rec_pre hb h' hZ hmI' m2 m4
  have iτ : τ ∈ Icc 0 t := ⟨h.pos.le, c1.le.trans hm.2⟩
  have e4 := hθ.part ha hb le_rfl ht.2 le_rfl ht'.2 iτ hm c1
  have e5 : θ τ = s' := by
    have h6 : θ τ ∈ I := ⟨(hθ.mem τ iτ).1, (hθ.mem τ iτ).2.trans ht'.2⟩
    refine hb h6 h'.lst.mem ?_
    rw [hθ.run τ iτ]
    have := congrArg Curve.finish he
    rwa [N1_1J.part_finish, N1_1J.part_finish] at this
  rw [e5] at e4
  exact ⟨_, ⟨q, hq, c2⟩, ⟨q', hq', by rw [d2, e4]⟩, c3, by rw [e4]; exact d3⟩

end IGBlueprint.Lib.N12_2Fin.Osc
