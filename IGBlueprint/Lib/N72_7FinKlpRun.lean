import IGBlueprint.Lib.N72_7FinFdeFst
import IGBlueprint.Lib.N72_7FinFplCmp
import IGBlueprint.Lib.N72_7FinFsiMis

/-!
# Node 72.7, `LineP`: the end of a program on the left line (no probability)

`no_site`: no vertex beyond a visible point, if the boundary data do not change there. `curve_end`: a curve which ends with a part of the left line. `past_walk`: the walk to infinity.
`strand_end`: a strand which reaches a point with sum `-2` ends there, and the program walks to infinity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Klp

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_3Fin (realPt_inj realPt_zero)
open IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde (ray_facts tip_left end_ready seg_fin)

variable {k m y l δ : ℝ} {b : Steps} {u : BoundaryPlan} {f : SphereMap} {q : Curve} {w : Word}

theorem left_ray : y ∈ Side.left.ray ↔ y < 0 := by
  show 0 < (-1 : ℝ) * y ↔ _
  constructor <;> intro h <;> linarith

/-- The points of the chart over the left line. -/
theorem left_src (hf : Geo f q) (hm : m < 0) (hn : realPt m ∉ q.trace) {p : Sph} (hp : p ∈ closure half) (h : f p = realPt m) : ∃ y : ℝ, y < 0 ∧ p = realPt y := by
  rcases N7_3Fin.closed_cases hp with h1 | rfl | ⟨x, rfl⟩
  · have h2 := (hf.up h1).1; rw [h] at h2; exact absurd h2 (N7_3Fin.realPt_not_half _)
  · rw [hf.inf] at h; exact absurd h.symm (realPt_ne_pole _)
  refine ⟨x, ?_, rfl⟩
  rcases lt_trichotomy x 0 with h1 | rfl | h1
  · exact h1
  · rw [realPt_zero, hf.tip] at h
    exact absurd ⟨1, N60_4Fin.i1, h⟩ hn
  · rcases hf.bd .right x (show 0 < (1 : ℝ) * x by linarith) with h2 | ⟨y, hy, h2⟩
    · rw [h] at h2; exact absurd h2 hn
    · have h3 : m = y := realPt_inj (h.symm.trans h2)
      have h4 : 0 < (1 : ℝ) * y := hy
      linarith

/-- **No vertex beyond a visible point of the left line.** -/
theorem no_mark (h : Fit k b u f q w l) (hy : y < 0) (e : f (realPt y) = realPt m) (hn : realPt m ∉ q.trace) (hc : ∀ m' ≤ m, m' ∉ b.changes) {x : ℝ} (hx : x ≤ y) :
    x ∉ w.marks := by
  intro hm
  have hx0 : x ∈ Side.left.ray := left_ray.2 (hx.trans_lt hy)
  rcases hx.eq_or_lt with rfl | hlt
  · exact hc m le_rfl (h.mrk .left _ hx0 hm m e hn)
  · obtain ⟨m', h1, h2, h3⟩ := h.geo.mono .left y (left_ray.2 hy) x (by simp only [Side.sign]; linarith) m e hn
    simp only [Side.sign] at h3
    exact hc m' (by linarith) (h.mrk .left _ hx0 hm m' h1 h2)

theorem no_site (h : Fit k b u f q w l) (hy : y < 0) (e : f (realPt y) = realPt m) (hn : realPt m ∉ q.trace) (hc : ∀ m' ≤ m, m' ∉ b.changes) :
    ∀ x ∈ (turnW k w δ).sites .left, y < x := by
  intro x hx
  by_cases h0 : x = 0
  · rw [h0]; exact hy
  by_contra h1
  refine no_mark h hy e hn hc (not_lt.1 h1) ?_
  obtain ⟨r, hr⟩ := (Fot.Tu.Fde.turn_sites w δ h0).1 hx
  exact (N7_1H.mem_marks w x).2 (Or.inr (Or.inl ⟨(x, r), hr, rfl⟩))

/-- **A curve whose rest is on the left line.** -/
theorem curve_end {L X : Curve} (hL : L.Simple) (hI : Inc L.run) (hX : X.Prefix L) (hm : m < 0) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) (he : L.run κ = realPt m)
    (hXm : realPt m ∈ X.trace → X.finish = realPt m) (hsub : ∀ z ∈ L.trace, z ∈ X.trace ∨ z = pole ∨ ∃ y : ℝ, y < 0 ∧ z = realPt y) :
    ∀ t ∈ Icc κ 1, L.run t = pole ∨ ∃ y ≤ m, L.run t = realPt y := by
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hκ.1.trans ht.1, ht.2⟩
  rcases hsub _ ⟨t, ht', rfl⟩ with h | h | ⟨y, hy, h⟩
  · obtain ⟨τ, hτ, rfl⟩ := hX
    rw [N60_4Fin.part_tr L le_rfl hτ.1 hτ.2] at h hXm
    obtain ⟨r, hr, h1⟩ := h
    have h2 : r = t := hL ⟨hr.1, hr.2.trans hτ.2⟩ ht' h1
    have h3 := hXm ⟨κ, ⟨hκ.1, ht.1.trans (h2 ▸ hr.2)⟩, he⟩
    rw [N1_1J.part_finish] at h3
    have h4 : τ = κ := hL hτ hκ (h3.trans he.symm)
    have h5 : t = κ := le_antisymm (h2 ▸ h4 ▸ hr.2) ht.1
    exact Or.inr ⟨m, le_rfl, h5 ▸ he⟩
  · exact Or.inl h
  · refine Or.inr ⟨y, ?_, h⟩
    have h1 := hI .left κ hκ t ht' ht.1 m (left_ray.2 hm) y (left_ray.2 hy) he h
    rw [abs_of_neg hm, abs_of_neg hy] at h1
    linarith

/-- The trace of the past after a walk to infinity on the left side. -/
theorem past_walk (hf : Geo f q) : ∀ z ∈ (q.join ((alongRay .left).map f)).trace, z ∈ q.trace ∨ z = pole ∨ ∃ y : ℝ, y < 0 ∧ z = realPt y := by
  obtain ⟨r1, r2, -⟩ := ray_facts .left
  obtain ⟨m1, -, m3⟩ := N7_3Fin.map_facts r1 hf.cont
  intro z hz
  rw [N7_3Fin.trace_join (by rw [m1, r2, hf.tip]), m3] at hz
  rcases hz with hz | ⟨p, hp, rfl⟩
  · exact Or.inl hz
  rw [N7_3Fin.alongRay_trace] at hp
  rcases hp with rfl | ⟨x, hx, rfl⟩
  · exact Or.inr (Or.inl hf.inf)
  · have hx' : 0 ≤ (-1 : ℝ) * x := hx
    rcases eq_or_ne x 0 with rfl | h0
    · left; rw [realPt_zero, hf.tip]; exact ⟨1, N60_4Fin.i1, rfl⟩
    · rcases hf.bd .left x (left_ray.2 (lt_of_le_of_ne (by linarith) h0)) with h | ⟨y, hy, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨y, left_ray.1 hy, h⟩)

/-! ### The two last steps -/

variable {C : Outward} {i : BoundaryTurn} {θ : ℝ}

/-- **A walk over a point of the left line with no change beyond goes to infinity.** -/
theorem walk_end (hS : St k b u C) (hd : C.state.done = false) (hi : u[C.index]? = some (foreverTurn θ .left)) (he : ¬ C.ended u)
    (hr : ¬ C.state.runs k θ) (hm : m < 0) (hc : ∀ m' ≤ m, m' ∉ b.changes) (hn : realPt m ∉ C.state.past.trace) (hq : realPt m ∈ (C.step k u).state.past.trace) :
    (C.step k u).state.done = true ∧ (C.step k u).state.past = C.state.past.join ((alongRay .left).map C.state.chart) := by
  obtain ⟨hfit, -⟩ := hS.live hd
  set i := foreverTurn θ .left with hi0
  have hr' : ¬ C.state.runs k i.θ := hr
  rw [step_walk he hi hr'] at hq ⊢
  -- the point on the line in the chart
  have key : ∀ Z : Curve, Z.trace ⊆ closure half → Z.start = pt 0 → realPt m ∈ (C.state.past.join (Z.map C.state.chart)).trace →
      ∃ y < 0, realPt y ∈ Z.trace ∧ C.state.chart (realPt y) = realPt m := by
    intro Z hsub hst hz
    obtain ⟨m1, -, m3⟩ := N7_3Fin.map_facts hsub hfit.geo.cont
    rw [N7_3Fin.trace_join (by rw [m1, hst, hfit.geo.tip]), m3] at hz
    rcases hz with h1 | ⟨p, h1, h2⟩
    · exact absurd h1 hn
    obtain ⟨y, hy, rfl⟩ := left_src hfit.geo hm hn (hsub h1) h2
    exact ⟨y, hy, h1, h2⟩
  have side : ∀ y < 0, 0 ≤ (wside C k i).sign * y → wside C k i = .left := fun y hy h => by
    cases h1 : wside C k i with
    | left => rfl
    | right => rw [h1] at h; simp only [Side.sign] at h; linarith
  rcases lt_or_eq_of_le (le_top : wtime C k i ≤ ⊤) with ht | ht
  · exfalso
    rw [walk_fin ht] at hq
    have htr := linePiece_trace (wend_nonneg (c := C) (k := k) (i := i))
    obtain ⟨y, hy, h1, h2⟩ := key _ (by rw [htr]; rintro _ ⟨x, -, rfl⟩; exact N7_3Fin.realPt_mem x) (N47_3Fin.line_beg _) hq
    rw [mem_linePiece wend_nonneg] at h1
    have hs := side y hy h1.1
    have h3 : Outward.lengthToVertex (C.state.turn k i.θ) (wside C k i) < ⊤ := by
      by_contra h
      exact ht.ne (min_eq_top.2 ⟨rfl, top_le_iff.1 (not_lt.1 h)⟩)
    obtain ⟨-, ⟨x, ⟨hx, hx'⟩, -⟩, -⟩ := sInf_lt_iff.1 h3
    have h4 := wend_free hx hx'
    rw [hs] at hx
    have h5 := no_site hfit hy h2 hn hc x hx
    have h6 := h1.2.trans h4
    rw [hs] at h6
    simp only [Side.sign] at h6
    linarith
  · rw [walk_top ht] at hq ⊢
    obtain ⟨y, hy, h1, -⟩ := key _ (ray_facts _).1 (ray_facts _).2.1 hq
    rw [N7_3Fin.alongRay_trace] at h1
    rcases h1 with h1 | ⟨x, h1, h2⟩
    · exact absurd h1 (realPt_ne_pole _)
    · rw [side y hy (realPt_inj h2 ▸ h1)]
      exact ⟨rfl, rfl⟩

/-- **A strand which reaches the left line where the reading is `-2` ends there; then the program walks to infinity.** -/
theorem strand_end (hk : flowing k) (hb : b.valid) (hS : St k b u C) (hS1 : St k b u (C.step k u)) (hd : C.state.done = false) (hi : u[C.index]? = some (foreverTurn θ .left))
    (he : ¬ C.ended u) (hr : C.state.runs k θ) (hg : N42_1Fin.Launch k u C) (hF : Fpl.Fn (C.state.turn k θ) (C.state.strand k θ))
    (hm : m < 0) (hc : ∀ m' ≤ m, m' ∉ b.changes) (hR : b.reading k θ .left m = -2) (hn : realPt m ∉ C.state.past.trace) (hq : realPt m ∈ (C.step k u).state.past.trace) :
    ¬ (C.step k u).ended u ∧ (C.step k u).state.past.finish = realPt m ∧ ((C.step k u).step k u).state.done = true ∧
      ((C.step k u).step k u).state.past = (C.step k u).state.past.join ((alongRay .left).map (C.step k u).state.chart) := by
  obtain ⟨hfit, -⟩ := hS.live hd
  set i := foreverTurn θ .left with hi0
  have hr' : C.state.runs k i.θ := hr
  have hs : StrandOK k (C.state.turn k θ) (C.state.strand k θ) := (hg i hi hr').ok
  have hreg := hs.reg
  have hv : (C.state.turn k θ).ordered := turnW_ordered hfit.ord _
  have hft : ftime C k i = (C.state.strand k θ).life := min_eq_right le_top
  -- the visit
  obtain ⟨r, y, hrl, hy, hη, hch⟩ : ∃ (r : ℝ≥0) (y : ℝ), (r : ℝ≥0∞) ≤ (C.state.strand k θ).life ∧ y < 0 ∧ (C.state.strand k θ).η r = (y : ℂ) ∧
      C.state.chart (realPt y) = realPt m := by
    have key : ∀ Z : Curve, Z.trace ⊆ closure half → Z.start = pt 0 → realPt m ∈ (C.state.past.join (Z.map C.state.chart)).trace →
        ∃ y < 0, realPt y ∈ Z.trace ∧ C.state.chart (realPt y) = realPt m := by
      intro Z hsub hst hz
      obtain ⟨m1, -, m3⟩ := N7_3Fin.map_facts hsub hfit.geo.cont
      rw [N7_3Fin.trace_join (by rw [m1, hst, hfit.geo.tip]), m3] at hz
      rcases hz with h1 | ⟨p, h1, h2⟩
      · exact absurd h1 hn
      obtain ⟨y, hy, rfl⟩ := left_src hfit.geo hm hn (hsub h1) h2
      exact ⟨y, hy, h1, h2⟩
    rw [step_flow he hi hr'] at hq
    rcases lt_or_eq_of_le (le_top : ftime C k i ≤ ⊤) with ht | ht
    · rw [flow_fin ht] at hq
      have hl : ((ftime C k i).toNNReal : ℝ≥0∞) ≤ (C.state.strand k i.θ).life := (ENNReal.coe_toNNReal ht.ne).trans_le (min_le_right _ _)
      obtain ⟨y, hy, h1, h2⟩ := key _ (N47_3Fin.seg_sub hreg hl) (N47_3Fin.seg_start hreg) hq
      obtain ⟨r, hr1, h3⟩ := segment_pt hreg _ h1
      exact ⟨r, y, (ENNReal.coe_le_coe.2 hr1).trans hl, hy, (OnePoint.coe_injective h3).symm, h2⟩
    · rw [flow_top ht] at hq
      have hl : (C.state.strand k i.θ).life = ⊤ := top_le_iff.1 (ht.symm.trans_le (min_le_right _ _))
      obtain ⟨y, hy, h1, h2⟩ := key _ (N4_1.trace_path_subset hreg.gen) (hreg.path_facts hs.pos hl).1 hq
      rcases path_pt hreg.gen hl h1 with h4 | ⟨r, h4⟩
      · exact absurd h4 (realPt_ne_pole _)
      · exact ⟨r, y, hl ▸ le_top, hy, (OnePoint.coe_injective h4).symm, h2⟩
  have hy' : y ∈ Side.left.ray := left_ray.2 hy
  have hr0 : 0 < r := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, hreg.gen.1.1] at hη
    have : (0 : ℝ) = y := by exact_mod_cast hη
    linarith
  -- the strand ends there
  have hcum : (C.state.turn k θ).cum .left |y| = -2 :=
    (Fot.Mis.cum_read (i := i) hk.1 hb hfit hy' (no_mark hfit hy hch hn hc le_rfl) hch hn (hc m le_rfl)).trans hR
  have hlife : (C.state.strand k θ).life = r := by
    refine le_antisymm (not_lt.1 fun h => ?_) hrl
    have h1 := (Fpl.ready_tip hreg hv hr0 hrl hy' hη).1 ((hF.thr r hrl).2 h)
    rw [hcum] at h1; exact lt_irrefl _ h1
  have hsites : ∀ x ∈ (C.state.turn k θ).sites .left, y ≤ x := fun x hx => (no_site hfit hy hch hn hc x hx).le
  have hft' : ftime C k i = r := hft.trans hlife
  have hfl : ftime C k i < ⊤ := by rw [hft']; exact ENNReal.coe_lt_top
  have hS2 := step_flow he hi hr'
  rw [flow_fin hfl] at hS2
  simp only [hft', ENNReal.toNNReal_coe] at hS2
  set C₁ := C.step k u with hC₁
  have hunused : ¬ i.test C.log (C.state.strand k i.θ) ≤ (C.state.strand k i.θ).life := by
    show ¬ (⊤ : ℝ≥0∞) ≤ (C.state.strand k θ).life
    rw [hlife]; exact not_le.2 ENNReal.coe_lt_top
  have hidx1 : C₁.index = C.index := by rw [hS2]; exact ite_eq_right hunused
  have hlive1 : C₁.state.done = false := by rw [hS2]
  have hchart1 : C₁.state.chart = C.state.chart ∘ (C.state.strand k θ).zipChart r := by rw [hS2]; rfl
  have hturn1 : C₁.state.turn k θ = turnW k ((C.state.strand k θ).reword (C.state.turn k θ) r) 0 := by
    rw [turn_eq, hS2]; show turnW k _ (θ - θ) = _; rw [sub_self]; rfl
  obtain ⟨hfit1, -⟩ := hS1.live hlive1
  have hi1 : u[C₁.index]? = some i := by rw [hidx1]; exact hi
  have hne1 : ¬ C₁.ended u := by
    rintro (h | h)
    · rw [hlive1] at h; exact Bool.false_ne_true h
    · rw [hidx1] at h; exact he (Or.inr h)
  have htip := tip_left hk hv hreg hr0 hrl hy hη hsites
  obtain ⟨e1, e2, e3⟩ := end_ready (k := k) hv hreg hr0 hrl hy hη hcum (fun r hr => (htip r hr).1) .left
  have hrun1 : ¬ C₁.state.runs k i.θ := fun h => by
    have h1 := (ready_iff.1 h.2).2 .left
    rw [show C₁.state.turn k i.θ = _ from hturn1, e1] at h1
    exact lt_irrefl _ h1
  have hside : wside C₁ k i = .left := by unfold wside; rw [show C₁.state.turn k i.θ = _ from hturn1]; exact e2
  have hwt : wtime C₁ k i = ⊤ := by
    unfold wtime
    rw [hside, show C₁.state.turn k i.θ = _ from hturn1, e3]; exact min_self _
  refine ⟨hne1, ?_, ?_⟩
  · rw [← hfit1.geo.tip, hchart1]
    show C.state.chart ((C.state.strand k θ).zipChart r (pt 0)) = _
    rw [(hreg.geo hr0 hrl).tip, seg_fin hreg, hη]; exact hch
  · rw [step_walk hne1 hi1 hrun1, walk_top hwt, hside]
    exact ⟨rfl, rfl⟩

end IGBlueprint.Lib.N72_7Fin.Klp
