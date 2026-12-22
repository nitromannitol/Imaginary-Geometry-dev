import IGBlueprint.Lib.N42_1FinOrder

/-!
# Node 42.1: the chart of the remaining domain

`Geo f q`: `f` is a chart of the domain that remains after the curve `q` in the half-plane, which may
touch both sides of the real line. Real points go to `q` or to real points of the same side that `q`
has not passed (`bd`), and those form an outer part of each side in increasing order (`mono`, `far`).

* `Geo.append`: a simple curve in the chart that touches only points that are still visible, read in
  the half-plane and appended to `q`.
* `Geo.comp`: the composition of two charts.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

local notation "I" => unitInterval

structure Geo (f : SphereMap) (q : Curve) : Prop where
  cont : ContinuousOn f (closure half)
  inf : f pole = pole
  tip : f (pt 0) = q.finish
  inj : InjOn f half
  up : MapsTo f half (half \ q.trace)
  bd : ∀ s : Side, ∀ x ∈ s.ray, f (realPt x) ∈ q.trace ∨ ∃ y ∈ s.ray, f (realPt x) = realPt y
  mono : ∀ s : Side, ∀ x ∈ s.ray, ∀ x', s.sign * x < s.sign * x' → ∀ y, f (realPt x) = realPt y →
    realPt y ∉ q.trace →
      ∃ y', f (realPt x') = realPt y' ∧ realPt y' ∉ q.trace ∧ s.sign * y < s.sign * y'
  far : ∀ s : Side, ∀ x ∈ s.ray, ∀ y, f (realPt x) = realPt y → realPt y ∉ q.trace →
    ∀ z ∈ s.ray, realPt z ∈ q.trace → s.sign * z < s.sign * y
  start : q.start = pt 0
  sub : q.trace ⊆ closure half
  simple : q.Nontrivial → q.Simple
  inc : Inc q.run
  fin : pole ∉ q.trace

/-- The points of the closed half-plane at which the chart is injective: all but the real points that
are already hidden. -/
def Seen (f : SphereMap) (q : Curve) : Set Sph :=
  {r | r ∈ half ∨ r = pole ∨ r = pt 0 ∨ ∃ s : Side, ∃ x ∈ s.ray, r = realPt x ∧ f r ∉ q.trace}

theorem pole_not_half : pole ∉ half := by
  rintro ⟨z, -, hz⟩
  exact OnePoint.coe_ne_infty z hz

theorem realPt_ne_pole (x : ℝ) : realPt x ≠ pole := OnePoint.coe_ne_infty _

theorem const_of_trivial {c : Curve} (h : c.trace = {c.start}) : c = Curve.const c.start := by
  rw [← ofFun_run c]
  conv_rhs => rw [Curve.const]
  refine N1_2.ofFun_congr fun u hu => ?_
  have h1 : c.run u ∈ c.trace := ⟨u, hu, rfl⟩
  rw [h] at h1
  rw [h1, ofFun_run]

namespace Geo

variable {f ζ : SphereMap} {q c : Curve}

theorem maps (h : Geo f q) : MapsTo f (closure half) (closure half) :=
  MapsTo.closure_of_continuousOn (fun _ hz => (h.up hz).1) h.cont

theorem seen_cases (h : Geo f q) {r : Sph} (hr : r ∈ Seen f q) :
    (r ∈ half ∧ f r ∈ half ∧ f r ∉ q.trace) ∨ (r = pole ∧ f r = pole) ∨
      (r = pt 0 ∧ f r ∈ q.trace ∧ f r ≠ pole) ∨
      ∃ s : Side, ∃ x ∈ s.ray, ∃ y ∈ s.ray, r = realPt x ∧ f r = realPt y ∧ f r ∉ q.trace := by
  rcases hr with hr | hr | hr | ⟨s, x, hx, hr, hn⟩
  · exact Or.inl ⟨hr, h.up hr⟩
  · exact Or.inr (Or.inl ⟨hr, by rw [hr, h.inf]⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨hr, ?_⟩))
    have h1 : f r ∈ q.trace := by rw [hr, h.tip]; exact finish_mem q
    exact ⟨h1, fun h2 => h.fin (h2 ▸ h1)⟩
  · subst hr
    rcases h.bd s x hx with h1 | ⟨y, hy, h1⟩
    · exact absurd h1 hn
    · exact Or.inr (Or.inr (Or.inr ⟨s, x, hx, y, hy, rfl, h1, hn⟩))

theorem mono' (h : Geo f q) {s : Side} {x x' y y' : ℝ} (hx : x ∈ s.ray)
    (hlt : s.sign * x < s.sign * x') (h1 : f (realPt x) = realPt y) (hn : realPt y ∉ q.trace)
    (h2 : f (realPt x') = realPt y') : s.sign * y < s.sign * y' := by
  obtain ⟨y'', h3, -, h4⟩ := h.mono s x hx x' hlt y h1 hn
  rwa [realPt_inj (h2.symm.trans h3)]

theorem inj_seen (h : Geo f q) : InjOn f (Seen f q) := by
  intro r hr r' hr' he
  rcases h.seen_cases hr with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | ⟨s, x, hx, y, hy, a1, a2, a3⟩ <;>
    rcases h.seen_cases hr' with ⟨b1, b2, b3⟩ | ⟨b1, b2⟩ | ⟨b1, b2, b3⟩ | ⟨s', x', hx', y', hy', b1, b2, b3⟩
  · exact h.inj a1 b1 he
  · rw [he, b2] at a2; exact absurd a2 pole_not_half
  · rw [he] at a3; exact absurd b2 a3
  · rw [he, b2] at a2; exact absurd a2 (realPt_not_half _)
  · rw [← he, a2] at b2; exact absurd b2 pole_not_half
  · rw [a1, b1]
  · rw [← he, a2] at b3; exact absurd rfl b3
  · rw [he, b2] at a2; exact absurd a2 (realPt_ne_pole _)
  · rw [← he] at b3; exact absurd a2 b3
  · rw [he, b2] at a3; exact absurd rfl a3
  · rw [a1, b1]
  · rw [← he] at b3; exact absurd a2 b3
  · rw [← he, a2] at b2; exact absurd b2 (realPt_not_half _)
  · rw [← he, a2] at b2; exact absurd b2 (realPt_ne_pole _)
  · rw [he] at a3; exact absurd b2 a3
  · have h1 : y = y' := realPt_inj (by rw [← a2, ← b2, he])
    subst h1
    obtain rfl := side_unique hy hy'
    rw [a1] at a2 a3
    rw [b1] at b2 b3
    rw [a2] at a3
    rw [b2] at b3
    rcases lt_trichotomy (s.sign * x) (s.sign * x') with h2 | h2 | h2
    · exact absurd (h.mono' hx h2 a2 a3 b2) (lt_irrefl _)
    · rw [a1, b1]
      congr 1
      cases s <;> simp only [Side.sign] at h2 <;> linarith
    · exact absurd (h.mono' hx' h2 b2 b3 a2) (lt_irrefl _)

/-- A seen point whose image is real. -/
theorem seen_real (h : Geo f q) {r : Sph} (hr : r ∈ Seen f q) {e : Side} {y : ℝ} (hy : y ∈ e.ray)
    (he : f r = realPt y) : (r = pt 0 ∧ realPt y ∈ q.trace) ∨
      ∃ x ∈ e.ray, r = realPt x ∧ f (realPt x) = realPt y ∧ realPt y ∉ q.trace := by
  rcases h.seen_cases hr with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | ⟨s, x, hx, y', hy', a1, a2, a3⟩
  · rw [he] at a2; exact absurd a2 (realPt_not_half _)
  · rw [he] at a2; exact absurd a2 (realPt_ne_pole _)
  · exact Or.inl ⟨a1, he ▸ a2⟩
  · have h1 : y' = y := realPt_inj (a2.symm.trans he)
    subst h1
    obtain rfl := side_unique hy hy'
    exact Or.inr ⟨x, hx, a1, a1 ▸ a2, a2 ▸ a3⟩

theorem seen_of (hc : c.trace ⊆ closure half)
    (hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ c.trace → f (realPt x) ∉ q.trace) :
    c.trace ⊆ Seen f q := by
  intro r hr
  rcases closed_cases (hc hr) with h1 | h1 | ⟨x, rfl⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · by_cases hx : x = 0
    · exact Or.inr (Or.inr (Or.inl (by rw [hx, realPt_zero])))
    · obtain ⟨s, hs⟩ := exists_side hx
      exact Or.inr (Or.inr (Or.inr ⟨s, x, hs, rfl, hexp s x hs hr⟩))

/-- **Appending a curve in the chart.** -/
theorem append (h : Geo f q) (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half)
    (hs : c.Nontrivial → c.Simple) (hi : Inc c.run)
    (hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ c.trace → f (realPt x) ∉ q.trace) :
    (q.join (c.map f)).start = pt 0 ∧ (q.join (c.map f)).finish = f c.finish ∧
      (q.join (c.map f)).trace = q.trace ∪ f '' c.trace ∧
      (q.join (c.map f)).trace ⊆ closure half ∧
      ((q.join (c.map f)).Nontrivial → (q.join (c.map f)).Simple) ∧
      Inc (q.join (c.map f)).run := by
  have hse := seen_of hc hexp
  obtain ⟨m1, m2, m3⟩ := map_facts hc h.cont
  have hj : q.finish = (c.map f).start := by rw [m1, h0, h.tip]
  have htr : (q.join (c.map f)).trace = q.trace ∪ f '' c.trace := by rw [trace_join hj, m3]
  have hst : (q.join (c.map f)).start = pt 0 := by rw [start_join hj, h.start]
  refine ⟨hst, by rw [finish_join hj, m2], htr, ?_, ?_, ?_⟩
  · rw [htr]
    exact union_subset h.sub (image_subset_iff.2 fun r hr => h.maps (hc hr))
  · rcases simple_or.1 hs with h1 | h1
    · have h2 : (c.map f).Simple := by
        rw [N17_2Chart.map_eq isClosed_closure.isCompact hc h.cont]
        refine N4_5B.simple_ofRaw fun u v huv => ?_
        rw [N17_2Chart.comp_apply, N17_2Chart.comp_apply] at huv
        have h := h.inj_seen (hse (N17_2Chart.rep_mem_trace c u))
          (hse (N17_2Chart.rep_mem_trace c v)) huv
        rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at h
        exact Subtype.ext (h1 u.2 v.2 h)
      rcases simple_or.1 h.simple with h3 | h3
      · refine fun _ => simple_join hj h3 h2 fun p hp hp' => ?_
        rw [m3] at hp'
        obtain ⟨r, hr, rfl⟩ := hp'
        rcases h.seen_cases (hse hr) with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ |
          ⟨s, x, hx, y, hy, a1, a2, a3⟩
        · exact absurd hp a3
        · exact absurd (a2 ▸ hp) h.fin
        · rw [m1, h0, a1]
        · exact absurd hp a3
      · rw [const_of_trivial h3]
        have h4 : q.start = (c.map f).start := by
          rw [← hj]
          have h5 := finish_mem q
          rw [h3] at h5
          exact h5.symm
        rw [h4, const_join h2]
        exact fun _ => h2
    · have h2 : c.map f = Curve.const q.finish := by
        have h3 : (c.map f).trace = {(c.map f).start} := by rw [m3, h1, m1, image_singleton]
        rw [const_of_trivial h3, ← hj]
      rw [h2, join_const]
      exact h.simple
  · have hq : ∀ e : Side, ∀ x ∈ e.ray, ∀ y ∈ e.ray, realPt x ∈ q.trace →
        f (pt 0) = realPt y → |x| ≤ |y| := by
      rintro e x hx y hy ⟨t, ht, hxt⟩ hy0
      rw [h.tip] at hy0
      exact h.inc e t ht 1 ⟨zero_le_one, le_rfl⟩ ht.2 x hx y hy hxt hy0
    refine inc_join hj h.inc (inc_map h.cont hc ?_) ?_
    · intro e s hs' t ht hst x hx y hy h1 h2
      have hr1 : c.run s ∈ c.trace := ⟨s, hs', rfl⟩
      have hr2 : c.run t ∈ c.trace := ⟨t, ht, rfl⟩
      simp only [Function.comp_apply] at h1 h2
      rcases h.seen_real (hse hr1) hx h1 with ⟨a1, a2⟩ | ⟨a, ha, a1, a2, a3⟩
      · rcases h.seen_real (hse hr2) hy h2 with ⟨b1, b2⟩ | ⟨b, hb, b1, b2, b3⟩
        · rw [a1] at h1
          rw [b1, h1] at h2
          rw [realPt_inj h2]
        · rw [abs_ray hx, abs_ray hy]
          exact (h.far e b hb y b2 b3 x hx a2).le
      · rcases h.seen_real (hse hr2) hy h2 with ⟨b1, b2⟩ | ⟨b, hb, b1, b2, b3⟩
        · rcases simple_or.1 hs with h5 | h5
          · have h6 : t = 0 := h5 ht ⟨le_rfl, zero_le_one⟩ (by rw [b1]; exact h0.symm)
            have h7 : s = 0 := le_antisymm (h6 ▸ hst) hs'.1
            rw [h7] at a1
            have h8 : realPt a = realPt 0 := by rw [← a1, realPt_zero]; exact h0
            exact absurd (realPt_inj h8) (ray_ne ha)
          · rw [h5, h0, a1] at hr1
            have h8 : realPt a = realPt 0 := by rw [realPt_zero]; exact hr1
            exact absurd (realPt_inj h8) (ray_ne ha)
        · have h5 := hi e s hs' t ht hst a ha b hb a1 b1
          rw [abs_ray ha, abs_ray hb] at h5
          rw [abs_ray hx, abs_ray hy]
          rcases h5.eq_or_lt with h6 | h6
          · have h7 : a = b := by cases e <;> simp only [Side.sign] at h6 <;> linarith
            subst h7
            rw [realPt_inj (a2.symm.trans b2)]
          · exact (h.mono' ha h6 a2 a3 b2).le
    · intro e x hx y hy hxq hy'
      rw [m3] at hy'
      obtain ⟨r, hr, hy'⟩ := hy'
      rcases h.seen_real (hse hr) hy hy' with ⟨b1, b2⟩ | ⟨b, hb, b1, b2, b3⟩
      · rw [b1] at hy'
        exact hq e x hx y hy hxq hy'
      · rw [abs_ray hx, abs_ray hy]
        exact (h.far e b hb y b2 b3 x hx hxq).le

/-- **Composition of charts.** -/
theorem comp (h : Geo f q) (g : Geo ζ c)
    (hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ c.trace → f (realPt x) ∉ q.trace) :
    Geo (f ∘ ζ) (q.join (c.map f)) := by
  have hse := seen_of g.sub hexp
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.append g.start g.sub g.simple g.inc hexp
  have hnot : ∀ {r : Sph}, r ∈ Seen f q → r ∉ c.trace → f r ∉ f '' c.trace := by
    rintro r hr hn ⟨r', hr', he⟩
    exact hn (h.inj_seen (hse hr') hr he ▸ hr')
  -- a visible point of the composition is visible for both charts
  have hvis : ∀ {s : Side} {x y : ℝ}, x ∈ s.ray → (f ∘ ζ) (realPt x) = realPt y →
      realPt y ∉ (q.join (c.map f)).trace → ∃ a ∈ s.ray, ζ (realPt x) = realPt a ∧
        realPt a ∉ c.trace ∧ f (realPt a) = realPt y ∧ realPt y ∉ q.trace := by
    intro s x y hx he hn
    rw [p3] at hn
    rcases g.bd s x hx with h1 | ⟨a, ha, h1⟩
    · exact absurd (Or.inr ⟨_, h1, he⟩) hn
    · have he' : f (realPt a) = realPt y := by rw [← h1]; exact he
      exact ⟨a, ha, h1, fun h2 => hn (Or.inr ⟨_, h2, he'⟩), he', fun h2 => hn (Or.inl h2)⟩
  refine ⟨h.cont.comp g.cont g.maps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, p1, p4, p5, p6, ?_⟩
  · rw [Function.comp_apply, g.inf, h.inf]
  · rw [Function.comp_apply, g.tip, p2]
  · exact h.inj.comp g.inj fun z hz => (g.up hz).1
  · intro z hz
    have h1 := g.up hz
    have h2 := h.up h1.1
    refine ⟨h2.1, ?_⟩
    rw [p3]
    rintro (h3 | h3)
    · exact h2.2 h3
    · exact hnot (Or.inl h1.1) h1.2 h3
  · intro s x hx
    rw [p3]
    rcases g.bd s x hx with h1 | ⟨a, ha, h1⟩
    · exact Or.inl (Or.inr ⟨_, h1, rfl⟩)
    · rcases h.bd s a ha with h2 | ⟨y, hy, h2⟩
      · exact Or.inl (Or.inl (by rw [Function.comp_apply, h1]; exact h2))
      · exact Or.inr ⟨y, hy, by rw [Function.comp_apply, h1, h2]⟩
  · intro s x hx x' hlt y he hn
    obtain ⟨a, ha, h1, h2, h3, h4⟩ := hvis hx he hn
    obtain ⟨a', b1, b2, b3⟩ := g.mono s x hx x' hlt a h1 h2
    obtain ⟨y', c1, c2, c3⟩ := h.mono s a ha a' b3 y h3 h4
    refine ⟨y', by rw [Function.comp_apply, b1, c1], ?_, c3⟩
    rw [p3]
    rintro (h5 | h5)
    · exact c2 h5
    · have ha' : a' ∈ s.ray := lt_trans (show 0 < s.sign * a from ha) b3
      rw [← c1] at h5
      exact hnot (Or.inr (Or.inr (Or.inr ⟨s, a', ha', rfl, c1 ▸ c2⟩))) b2 h5
  · intro s x hx y he hn z hz hz'
    obtain ⟨a, ha, h1, h2, h3, h4⟩ := hvis hx he hn
    rw [p3] at hz'
    rcases hz' with h5 | ⟨r, hr, h5⟩
    · exact h.far s a ha y h3 h4 z hz h5
    · rcases h.seen_real (hse hr) hz h5 with ⟨b1, b2⟩ | ⟨b, hb, b1, b2, b3⟩
      · exact h.far s a ha y h3 h4 z hz b2
      · exact h.mono' hb (g.far s x hx a h1 h2 b hb (b1 ▸ hr)) b2 b3 h3
  · rw [p3]
    rintro (h1 | ⟨r, hr, h1⟩)
    · exact h.fin h1
    · rcases h.seen_cases (hse hr) with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ |
        ⟨s, x, hx, y, hy, a1, a2, a3⟩
      · rw [h1] at a2; exact pole_not_half a2
      · exact g.fin (a1 ▸ hr)
      · exact a3 h1
      · rw [h1] at a2; exact realPt_ne_pole _ a2.symm

end Geo

end IGBlueprint.Lib.N42_1Fin
