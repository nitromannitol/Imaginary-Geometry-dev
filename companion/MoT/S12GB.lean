import MoT.S12GA

/-!
# 12-G, part B: all components of a simple chord together (deterministic)

`side_total`: a side which is not touched has one component. `side_many`: a side with contacts near
`0` and near `∞` has infinitely many. `small_comps`: only finitely many components are large.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (shore contacts left_contacts contact_order shore_subset times_of_dom dom_of_overlap)
open IGBlueprint.Lib.N3_2 (heightOf disks_eq_off_trace)
open IGBlueprint.Lib.N6_6Region (closed_cases dom_in run_mem base_closure)

namespace MoT.S12G

variable {c : Curve} {p q : Pocket} {s : Side}

theorem order_contacts (hc : N5_3Fin.Good c) (s : Side) : ∀ x ∈ s.ray, ∀ y ∈ s.ray,
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      c.run t = realPt x → c.run u = realPt y → (t < u ↔ |x| < |y|) := by
  intro x hx y hy t ht u hu e e'
  have h1 : t ∈ contacts s c := ⟨ht, by
    show c.run t ∈ shore s
    rw [e]; exact ray_shore (le_of_lt hx)⟩
  have h2 : u ∈ contacts s c := ⟨hu, by
    show c.run u ∈ shore s
    rw [e']; exact ray_shore (le_of_lt hy)⟩
  have h := (contact_order hc).lt_iff_lt h1 h2
  simp only [Function.comp_apply, e, e'] at h
  rw [← h, height_iff]

/-- A point of the base of one pocket on the closure of another one is on the base of that one. -/
theorem base_of_closure (hp : p.ofChord c) (hq : q.ofChord c) {z : Sph} (hz : z ∈ p.base)
    (hz' : z ∈ closure (onSphere q.dom)) : z ∈ q.base := by
  rcases closed_cases hq hz' with h | h | ⟨t, -, rfl⟩
  · exact (shore_not_half (subset_closure (hp.2.2.2.2.2.1 hz)) (dom_in hq h).1).elim
  · exact h
  · exact (disjoint_left.1 hp.2.2.2.2.2.2.1 hz (N9_8.run_mem_trace c t)).elim

theorem base_nonempty (p : Pocket) : p.base.Nonempty :=
  ⟨_, _, ⟨p.side.sign, (by
    show 0 < p.side.sign * p.side.sign
    rw [N4_5G.sign_sq]; exact one_pos), rfl⟩, rfl⟩

theorem same_pocket (hc : N5_3Fin.Good c) (hp : p.ofChord c) (hq : q.ofChord c)
    (h : p.dom = q.dom) : p.side = q.side ∧ p.first = q.first ∧ p.last = q.last := by
  refine ⟨?_, times_of_dom hc hp hq h⟩
  obtain ⟨z, hz⟩ := base_nonempty p
  have hz' := base_of_closure hp hq hz (h ▸ base_closure hp hz)
  obtain ⟨x, hx, rfl⟩ := hp.2.2.2.2.2.1 hz
  obtain ⟨y, hy, e⟩ := hq.2.2.2.2.2.1 hz'
  have : y = x := Complex.ofReal_injective (OnePoint.coe_injective e)
  subst this
  exact N14_1.side_eq_of_ray hx hy

theorem apart_pockets (hc : N5_3Fin.Good c) (hp : p.ofChord c) (hq : q.ofChord c)
    (hs : p.side = q.side) (hne : p.dom ≠ q.dom) : p.last ≤ q.first ∨ q.last ≤ p.first := by
  by_contra! h
  have h2 : (Ioo p.first p.last ∩ Ioo q.first q.last).Nonempty := by
    rw [Ioo_inter_Ioo, nonempty_Ioo]
    exact max_lt (lt_min hp.2.1 h.2) (lt_min h.1 hq.2.1)
  obtain ⟨t, ht, ht'⟩ := h2
  exact hne (dom_of_overlap hc hp hs hq rfl ht ht')

theorem closure_of_near {x : ℝ} {U : Window}
    (hw : ∀ r > 0, ∃ w ∈ Metric.ball (x : ℂ) r, 0 < w.im ∧ w ∈ points U) :
    realPt x ∈ closure (onSphere U) := by
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1
    (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds ht)
  obtain ⟨w, hwb, -, hwd⟩ := hw r hr
  exact ⟨pt w, hrt hwb, w, hwd, rfl⟩

/-- Every point of the ray off the chord is on the base of a pocket on that side. -/
theorem exists_base (hG : N4_5I.Good c) {x : ℝ} (hx : x ∈ s.ray) (hn : realPt x ∉ c.trace) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ realPt x ∈ p.base := by
  obtain ⟨A, hA, hw⟩ := N14_1.exists_comp_near hn
  obtain ⟨p, hp, rfl⟩ := N4_5H.all_pocket hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2 hA
  refine ⟨p, hp, N14_1.side_eq_of_ray (N14_1.side_of_near hp hn hw) hx, ?_⟩
  rcases closed_cases hp (closure_of_near hw) with h | h | ⟨t, -, h⟩
  · exact ((N4_5B.realPt_mem_frontier x).2 (dom_in hp h).1).elim
  · exact h
  · exact (hn (h ▸ N9_8.run_mem_trace c t)).elim

theorem cover_ray (hG : N4_5I.Good c) (s : Side) :
    (⋃ p : Pocket, ⋃ _ : p.ofChord c ∧ p.side = s, p.base) = s.physicalRay \ c.trace := by
  ext z
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, ⟨hp, rfl⟩, hz⟩
    exact ⟨hp.2.2.2.2.2.1 hz, disjoint_left.1 hp.2.2.2.2.2.2.1 hz⟩
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    obtain ⟨p, hp, hs, h⟩ := exists_base hG hx hn
    exact ⟨p, ⟨hp, hs⟩, h⟩

theorem run_eq_zero (hc : N5_3Fin.Good c) {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : c.run t = realPt x) : t = 0 ↔ x = 0 := by
  have h0 : c.run 0 = realPt 0 := by
    rw [show c.run 0 = pt 0 from hc.2.1]; simp [realPt]
  constructor
  · rintro rfl
    exact Complex.ofReal_injective (OnePoint.coe_injective (h.symm.trans h0))
  · rintro rfl
    exact hc.1 ht ⟨le_rfl, zero_le_one⟩ (h.trans h0.symm)

/-- **A side which is not touched.** -/
theorem side_total (hG : N4_5I.Good c) (hc : N5_3Fin.Good c)
    (hd : Disjoint c.trace s.physicalRay) : (∃! A, OnSide c s A) ∧
      ∀ p : Pocket, p.ofChord c → p.side = s →
        p.first = 0 ∧ p.last = 1 ∧ p.base = s.physicalRay := by
  have hall : ∀ p : Pocket, p.ofChord c → p.side = s →
      p.first = 0 ∧ p.last = 1 ∧ p.base = s.physicalRay := by
    rintro p hp rfl
    have hoff : ∀ t y, c.run t = realPt y → ¬ 0 < p.side.sign * y := fun t y e hy =>
      disjoint_left.1 hd (N9_8.run_mem_trace c t) (e ▸ ⟨y, hy, rfl⟩)
    obtain ⟨x, hx, h, h'⟩ := base_eq hc hp
    have hx0 : x = 0 := side_inj (s := p.side) (by
      rw [mul_zero]; exact le_antisymm (not_lt.1 (hoff _ _ h)) hx)
    subst hx0
    refine ⟨(run_eq_zero hc ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩ h).2 rfl, ?_⟩
    rcases h' with ⟨h1, -, hb⟩ | ⟨-, y, hy, h1, -⟩
    · refine ⟨h1, hb.trans ?_⟩
      simp only [mul_zero]
      rfl
    · exact (hoff _ _ h1 (hx.trans_lt hy)).elim
  refine ⟨?_, hall⟩
  have hs1 : s.sign ∈ s.ray := by
    show 0 < s.sign * s.sign
    rw [N4_5G.sign_sq]; exact one_pos
  have hn : realPt s.sign ∉ c.trace := fun h => disjoint_left.1 hd h ⟨_, hs1, rfl⟩
  obtain ⟨p, hp, hps, hb⟩ := exists_base hG hs1 hn
  refine ⟨points p.dom, ⟨p, hp, hps, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, hqs, rfl⟩
  have hb' : realPt s.sign ∈ q.base := by
    rw [(hall q hq hqs).2.2]; exact ⟨_, hs1, rfl⟩
  exact congrArg points (disks_eq_off_trace hq hp hn (base_closure hq hb') (base_closure hp hb))

theorem bounded_of_pole {U : Window} (h : pole ∉ closure (onSphere U)) :
    Bornology.IsBounded (points U) := by
  have h1 := ((OnePoint.isOpen_iff_of_mem (show pole ∈ (closure (onSphere U))ᶜ from h)).1
    isClosed_closure.isOpen_compl).2
  refine h1.isBounded.subset fun z hz h2 => ?_
  exact h2 (subset_closure ⟨z, hz, rfl⟩)

theorem closure_points {U : Window} {z : ℂ} :
    z ∈ closure (points U) ↔ pt z ∈ closure (onSphere U) := by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
  rfl

/-- **A side with contacts near `0` and near `∞`.** -/
theorem side_many (hG : N4_5I.Good c) (hc : N5_3Fin.Good c) (h0 : volume c.realTrace = 0)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ x ∈ s.ray, |x| < ε ∧ realPt x ∈ c.trace)
    (hfar : ∀ R : ℝ, ∃ x ∈ s.ray, R < |x| ∧ realPt x ∈ c.trace) :
    {A | OnSide c s A}.Infinite ∧ ∀ p : Pocket, p.ofChord c → p.side = s →
      0 < p.first ∧ p.last < 1 ∧ Bornology.IsBounded (points p.dom) ∧
        (0 : ℂ) ∉ closure (points p.dom) := by
  have hall : ∀ p : Pocket, p.ofChord c → p.side = s →
      0 < p.first ∧ p.last < 1 ∧ Bornology.IsBounded (points p.dom) ∧
        (0 : ℂ) ∉ closure (points p.dom) := by
    rintro p hp rfl
    have hoff := disjoint_left.1 hp.2.2.2.2.2.2.1
    have hfm : p.first ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩
    obtain ⟨x, hx, h, h'⟩ := base_eq hc hp
    have hl : p.last < 1 := by
      rcases h' with ⟨-, -, hb⟩ | ⟨h1, -⟩
      · obtain ⟨z, hz, hzx, hzt⟩ := hfar |x|
        rw [abs_side hx, abs_side (le_of_lt hz)] at hzx
        exact (hoff (hb ▸ ⟨z, hzx, rfl⟩) hzt).elim
      · exact h1
    have hf : 0 < p.first := by
      refine lt_of_le_of_ne hp.1 fun he => ?_
      have hx0 : x = 0 := (run_eq_zero hc hfm h).1 he.symm
      subst hx0
      rcases h' with ⟨h1, -⟩ | ⟨-, y, hy, -, hb⟩
      · exact hl.ne h1
      · rw [mul_zero] at hy
        obtain ⟨z, hz, hzy, hzt⟩ := hnear (p.side.sign * y) hy
        rw [abs_side (le_of_lt hz)] at hzy
        refine hoff (hb ▸ ⟨z, ⟨?_, hzy⟩, rfl⟩) hzt
        rw [mul_zero]; exact hz
    refine ⟨hf, hl, bounded_of_pole fun hm => ?_, fun hm => ?_⟩
    · rw [← show c.run 1 = pole from hc.2.2.1, run_mem hp hc.1 ⟨zero_le_one, le_rfl⟩] at hm
      exact absurd hm.2 (not_le.2 hl)
    · rw [closure_points, ← show c.run 0 = pt 0 from hc.2.1,
        run_mem hp hc.1 ⟨le_rfl, zero_le_one⟩] at hm
      exact absurd hm.1 (not_le.2 hf)
  refine ⟨fun hfin => ?_, hall⟩
  have hK : IsClosed (⋃ A ∈ {A | OnSide c s A}, closure A) :=
    hfin.isClosed_biUnion fun _ _ => isClosed_closure
  have h0K : (0 : ℂ) ∈ (⋃ A ∈ {A | OnSide c s A}, closure A)ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    rintro _ ⟨p, hp, hs, rfl⟩
    exact (hall p hp hs).2.2.2
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hK.isOpen_compl 0 h0K
  have hO : IsOpen (s.ray ∩ Metric.ball (0 : ℝ) ε) := (N3_2.ray_open s).inter Metric.isOpen_ball
  obtain ⟨y, hy, hyε, -⟩ := hnear ε hε
  have hpos := hO.measure_pos volume ⟨y, hy, by simpa [Real.dist_eq] using hyε⟩
  obtain ⟨x, ⟨hx, hxε⟩, hn⟩ : ∃ x ∈ s.ray ∩ Metric.ball (0 : ℝ) ε, x ∉ c.realTrace := by
    by_contra! hsub
    exact hpos.ne' (measure_mono_null hsub h0)
  obtain ⟨p, hp, hs, hxb⟩ := exists_base hG hx hn
  refine hb (show (x : ℂ) ∈ Metric.ball 0 ε by
    simpa [Real.dist_eq] using hxε) (mem_iUnion₂.2 ⟨points p.dom, ⟨p, hp, hs, rfl⟩, ?_⟩)
  exact closure_points.2 (base_closure hp hxb)

attribute [local instance] CurveBorel.sphMetric

theorem sDiam_le {S : Set Sph} {z : Sph} {δ : ℝ} (hδ : 0 < δ)
    (h : S ⊆ Metric.ball z (δ / 4)) : sDiam S ≤ δ := by
  refine Real.sSup_le ?_ hδ.le
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have h1 : dist x y ≤ dist x z + dist y z := dist_triangle_right x y z
  have h2 : dist x z < δ / 4 := h hx
  have h3 : dist y z < δ / 4 := h hy
  have h4 := CurveBorel.sdist_le_dist x y
  nlinarith [Real.pi_le_four, Real.pi_pos, dist_nonneg (x := x) (y := y)]

theorem small_side (hc : N5_3Fin.Good c) (s : Side) {δ : ℝ} (hδ : 0 < δ) :
    {A | OnSide c s A ∧ δ < sDiam (pt '' A)}.Finite := by
  by_contra hinf
  let f := Set.Infinite.natEmbedding _ hinf
  choose p hp hs hA using fun n => (f n).2.1
  have hinj : ∀ m n, (p m).dom = (p n).dom → m = n := fun m n h =>
    f.injective (Subtype.ext ((hA m).trans ((congrArg points h).trans (hA n).symm)))
  have hK := (N5_3Fin.contacts_compact s c).prod (N5_3Fin.contacts_compact s c)
  obtain ⟨ab, hab, φ, hφ, hlim⟩ := hK.tendsto_subseq
    (x := fun n => ((p n).first, (p n).last)) fun n => left_contacts (hp n) (hs n)
  have h1 : Tendsto (fun n => (p (φ n)).first) atTop (𝓝 ab.1) :=
    (continuous_fst.tendsto ab).comp hlim
  have h2 : Tendsto (fun n => (p (φ n)).last) atTop (𝓝 ab.2) :=
    (continuous_snd.tendsto ab).comp hlim
  have hle : ab.1 ≤ ab.2 := le_of_tendsto_of_tendsto' h1 h2 fun n => (hp (φ n)).2.1.le
  rcases hle.eq_or_lt with he | he
  · obtain ⟨η, hη, hsmall⟩ := N5_3Fin.small_disk hc hab.1
      (Metric.ball_mem_nhds (c.run ab.1) (by linarith : 0 < δ / 4))
    obtain ⟨n, hn1, hn2⟩ := ((h1.eventually (Ioi_mem_nhds (show ab.1 - η < ab.1 by linarith))).and
      (h2.eventually (Iio_mem_nhds (show ab.2 < ab.1 + η by linarith)))).exists
    have h := (f (φ n)).2.2
    rw [hA (φ n)] at h
    exact absurd (sDiam_le hδ (subset_closure.trans
      (hsmall _ (hp (φ n)) (hs (φ n)) hn1 hn2))) (not_le.2 h)
  · obtain ⟨t, ht1, ht2⟩ := exists_between he
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((h1.eventually (Iio_mem_nhds ht1)).and (h2.eventually (Ioi_mem_nhds ht2)))
    have h := hinj _ _ (dom_of_overlap hc (hp (φ N)) (hs _) (hp (φ (N + 1))) (hs _)
      (hN N le_rfl) (hN (N + 1) (Nat.le_succ N)))
    exact absurd (hφ.injective h) (Nat.succ_ne_self N).symm

theorem small_comps (hG : N4_5I.Good c) (hc : N5_3Fin.Good c) {δ : ℝ} (hδ : 0 < δ) :
    {A | IsComp (H \ c.finiteTrace) A ∧ δ < sDiam (pt '' A)}.Finite := by
  refine ((small_side hc .left hδ).union (small_side hc .right hδ)).subset ?_
  rintro A ⟨hA, hd⟩
  obtain ⟨p, hp, h⟩ := N4_5H.all_pocket hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2 hA
  cases hs : p.side
  · exact Or.inl ⟨⟨p, hp, hs, h⟩, hd⟩
  · exact Or.inr ⟨⟨p, hp, hs, h⟩, hd⟩

end MoT.S12G
