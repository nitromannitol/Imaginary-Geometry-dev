import IGBlueprint.Lib.N12_1FinArc
import IGBlueprint.Lib.N12_1FinEnd
import IGBlueprint.Lib.N8_4FinRem

/-!
# Node 12.1: the word of a cursor

`cursor_word`: the word of a cursor of a pass along the wall `v` has the chordal law of a word with a
protected shore and a wall with the same top as `v`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin

variable {k : ℝ} {s : Side} {v : Wall} {h : HField} {c : Cursor}

theorem real_far (s : Side) : Tendsto (fun r : ℝ => realPt (s.sign * r)) atTop (𝓝 pole) := by
  have h1 : Tendsto (fun r : ℝ => (((s.sign * r : ℝ)) : ℂ)) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun r => ?_) tendsto_id
    rw [Complex.norm_real, Real.norm_eq_abs, sgn_abs]
    exact le_abs_self r
  exact (OnePoint.tendsto_coe_infty).comp (h1.mono_right (by rw [coclosedCompact_eq_cocompact]))

theorem trav_real_far {f : SphereMap} {P : Curve} (hT : Trav s f P) (σ : Side) :
    Tendsto (fun r : ℝ => f (realPt (σ.sign * r))) atTop (𝓝 pole) := by
  have h1 := hT.emb.cont _ N17_2Chart.pole_mem
  have h2 : Tendsto (fun r : ℝ => realPt (σ.sign * r)) atTop (𝓝[closure half] pole) :=
    tendsto_nhdsWithin_iff.2 ⟨real_far σ, Eventually.of_forall fun r => realPt_mem _⟩
  have h3 := h1.tendsto.comp h2
  rw [hT.emb.inf] at h3
  exact h3

theorem opp_far {f : SphereMap} {P : Curve} (hT : Trav s f P) :
    ∀ᶠ r : ℝ in atTop, f (realPt (s.opp.sign * r)) ∈ s.opp.physicalRay := by
  filter_upwards [(trav_real_far hT s.opp).eventually ((closed_trace P).isOpen_compl.mem_nhds (trav_pole hT)),
    eventually_gt_atTop 0] with r h1 h2
  have h3 : f (realPt (s.opp.sign * r)) ∈ f '' shut s :=
    ⟨_, ⟨_, by show s.sign * (s.opp.sign * r) ≤ 0; rw [sgn_opp, neg_mul, mul_neg, ← mul_assoc, sign_sq]; linarith, rfl⟩, rfl⟩
  rw [hT.left] at h3
  exact h3.resolve_right h1

theorem val_of_top (v : Wall) : ∃ b : ℝ, 0 < b ∧ ∀ x, b ≤ x → v.val x = v.top := val_far v

/-- Far out the chart of a walk sends the side `s` far out on the side `s`. -/
theorem same_far {f : SphereMap} {P : Curve} (hT : Trav s f P) (b : ℝ) :
    ∀ᶠ r : ℝ in atTop, ∃ y : ℝ, f (realPt (s.sign * r)) = realPt y ∧ 0 < s.sign * y ∧ b ≤ |y| := by
  have h0 : IsClosed (pt '' closedBall (0 : ℂ) (max b 1)) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have h1 : pole ∉ pt '' closedBall (0 : ℂ) (max b 1) := by
    rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty _ e
  filter_upwards [(trav_real_far hT s).eventually (h0.isOpen_compl.mem_nhds h1), eventually_gt_atTop 0]
    with r h2 h3
  obtain ⟨g, hg, -⟩ := hT.real
  have h4 : 0 ≤ s.sign * (s.sign * r) := by rw [← mul_assoc, sign_sq]; linarith
  have h5 := hg _ h4
  have h7 : max b 1 < |g (s.sign * r)| := by
    by_contra hn
    refine h2 ⟨((g (s.sign * r) : ℝ) : ℂ), ?_, h5.symm⟩
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact not_lt.1 hn
  refine ⟨_, h5, ?_, (le_max_left _ _).trans h7.le⟩
  have h6 := hT.rim (N9_3Fin.rim_real h4)
  rw [h5] at h6
  rcases h6 with h6 | h6 | ⟨x, hx, h6⟩
  · rw [← realPt_zero] at h6
    rw [realPt_inj h6, abs_zero] at h7
    linarith [le_max_right b 1]
  · exact absurd h6 (OnePoint.coe_ne_infty _)
  · rw [← realPt_inj h6]; exact hx

theorem cursor_total (hk : ordinary k) (hS : St k s v h c) :
    c.w.total s.opp = avoid k ∧ c.w.total s = -2 + v.top := by
  obtain ⟨S, hSf, hS1⟩ := hS.hgt
  constructor
  · refine N8_4Fin.total_of_big hk.1 hS.ord ?_
    filter_upwards [opp_far hS.trav, N8_4Fin.off_large s.opp hSf] with r h1 h2
    rw [(hS1 _ h2).1 h1, sgn_opp]
    ring
  · refine N8_4Fin.total_of_big hk.1 hS.ord ?_
    obtain ⟨b, hb, hv⟩ := val_far v
    have h0 := same_far hS.trav b
    obtain ⟨R, hR⟩ := eventually_atTop.1 h0
    filter_upwards [N8_4Fin.off_large s hSf, eventually_gt_atTop R] with r h2 h3
    obtain ⟨y, h4, h5, h6⟩ := hR r h3.le
    have h7 : c.chart (realPt (s.sign * r)) ∉ s.opp.physicalRay := by
      rw [h4, mem_opp]; exact not_lt.2 h5.le
    have h8 : near s c.chart (s.sign * r) := by
      have h9 : ∀ᶠ x in 𝓝 (s.sign * r), R < s.sign * x := by
        refine (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds ?_)
        show R < s.sign * (s.sign * r)
        rw [← mul_assoc, sign_sq, one_mul]; exact h3
      filter_upwards [h9] with x hx
      obtain ⟨z, h10, h11, -⟩ := hR _ hx.le
      rw [← mul_assoc, sign_sq, one_mul] at h10
      rw [h10]; exact ⟨z, h11, rfl⟩
    rw [(hS1 _ h2).2.1 h7]
    unfold seen
    rw [ite_eq_left h8, h4]
    have h9 : (value (realPt y)).re = y := by
      show (value (pt ((y : ℝ) : ℂ))).re = y
      rw [show value (pt ((y : ℝ) : ℂ)) = (y : ℂ) from rfl]; exact Complex.ofReal_re y
    rw [h9, hv _ h6]
    ring

/-- **The word of a cursor.** -/
theorem cursor_word (hk : ordinary k) (hS : St k s v h c) :
    ∃ (l : Marks) (v' : Wall), Opp k s l ∧ (l.map Prod.snd).sum = avoid k ∧ v'.valid ∧ v'.top = v.top ∧
      chordal k c.w = chordal k (gw s l v') ∧ (∀ x, 0 ≤ x → v'.val x = c.w.cum s x + 2) := by
  obtain ⟨t1, t2⟩ := cursor_total hk hS
  have ho := (N8_4Fin.ordered_iff _).1 hS.ord
  have hl : Opp k s (c.w.atSide s.opp) := ⟨(ho s.opp).1, (ho s.opp).2, fun r hr => by
    have := hS.hgt.cum_opp hk hS.ord hr
    rwa [N14_1.cum_list'] at this⟩
  obtain ⟨v', h1, -, h3⟩ := exists_wall (((c.w.atSide s).map fun m => |m.1|).toFinset.filter fun x => 0 < x)
    (fun m hm => (Finset.mem_filter.1 hm).2) (fun x => c.w.cum s x + 2) (fun a b ha hab hm => by
      have : c.w.cum s a = c.w.cum s b := by
        rw [N14_1.cum_list', N14_1.cum_list']
        congr 1
        refine List.map_congr_left fun m hm' => if_congr ⟨fun h1 => h1.trans hab.le, fun h1 => ?_⟩ rfl rfl
        by_contra h2
        have h2 := not_le.1 h2
        refine hm |m.1| (Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm', rfl⟩), ?_⟩) ⟨h2, h1⟩
        exact ha.trans_lt h2
      rw [this])
  refine ⟨_, v', hl, ?_, h1, ?_, ?_, h3⟩
  · rw [← N8_3Fin.total_eq_sum]; exact t1
  · obtain ⟨b, hb, h4⟩ := val_far v'
    obtain ⟨r, h5, h6, h7⟩ := ((N8_4Fin.cum_total c.w s).and ((eventually_ge_atTop b).and (eventually_ge_atTop 0))).exists
    rw [← h4 r h6, h3 r h7, h5, t2]; ring
  · refine N14_1.chordal_eq_of_cum hk.1 hS.ord (gw_ordered hl h1) fun σ r hr => ?_
    obtain ⟨g1, g2⟩ := gw_cum s (c.w.atSide s.opp) h1 hr
    rcases side_cases s σ with rfl | rfl
    · rw [g1, h3 r hr]; ring
    · rw [g2, N14_1.cum_list']; rfl

/-- **The last piece of a ready cursor.** -/
theorem last_null (hk : ordinary k) (hS : St k s v h c) (hr : c.w.ready) {N : Set Curve} (hN : Tl N6_3.stubSeq N)
    (h0 : refT k s v.top N = 0) : ∀ᵐ d ∂chordal k c.w, d.finish = pole → d.rev ∉ N := by
  obtain ⟨l, v', h1, h2, h3, h4, h5, h6⟩ := cursor_word hk hS
  have hb : 0 < v'.bottom := by
    rw [← N8_1Fin.val_zero h3, h6 0 le_rfl]
    linarith [N8_1Fin.cum_of_ready hr s]
  rw [h5]
  by_cases ht : 0 < v'.top
  · exact pole_null hk h1 h2 h3 hb ht hN (by rw [h4]; exact h0)
  · exact (dies hk h1 h3 hb (not_lt.1 ht)).mono fun d hd h => absurd h hd

/-- A cursor that ends along the ray. -/
theorem last_ray (hk : ordinary k) (hS : St k s v h c) (hr : ¬ c.w.ready) (hE : c.w.sites s ∩ s.ray = ∅) :
    v.top ≤ 0 := by
  have h1 := hS.hgt.thr hk hS.ord hr
  have h2 := (cursor_total hk hS).2
  have h3 : c.w.total s = c.w.cum s 0 := by
    rw [N8_3Fin.total_eq_sum, N14_1.cum_list']
    congr 1
    refine List.map_congr_left fun m hm => ?_
    refine (ite_eq_left ?_).symm
    by_contra hn
    have h4 := ((N8_4Fin.ordered_iff _).1 hS.ord s).2 m hm
    have h5 : m.1 ≠ 0 := fun e => hn (by rw [e, abs_zero])
    have h6 : m.1 ∈ c.w.sites s ∩ s.ray := ⟨⟨m.2, hm⟩, lt_of_le_of_ne h4 fun e => h5
      ((mul_eq_zero.1 e.symm).resolve_left (sign_ne s))⟩
    rw [hE] at h6; exact h6
  linarith

end IGBlueprint.Lib.N12_1Fin
