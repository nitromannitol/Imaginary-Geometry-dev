import IGBlueprint.Lib.N42_1FinThr
import IGBlueprint.Lib.N7_3FinThin

/-!
# Node 42.1: the four kinds of steps, on the geometry

For a state with `Fit k b u f q w l` and the outgoing word `v = turnW k w (i.θ - l)` of a turn `i`:

* `flow_fit`: an active piece up to a finite time;
* `flow_path`: an active piece of infinite length;
* `walk_fit`: an interval of the real line up to the first site at most;
* `walk_ray`: a whole ray without sites.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

/-- The curves which end a walk or are traced so far. -/
structure Tame (q : Curve) : Prop where
  start : q.start = pt 0
  sub : q.trace ⊆ closure half
  simple : q.Nontrivial → q.Simple
  inc : Inc q.run

theorem Geo.tame {f : SphereMap} {q : Curve} (h : Geo f q) : Tame q := ⟨h.start, h.sub, h.simple, h.inc⟩

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {f : SphereMap} {q : Curve} {w : Word} {l : ℝ}
  {i : BoundaryTurn} {a : Stage}

theorem site_of_mark {v : Word} (hv : v.ordered) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hm : x ∈ v.marks) :
    x ∈ v.sites s := by
  obtain ⟨m, h1, h2⟩ := mark_side hv hx hm
  exact ⟨m.2, by rw [← h2]; exact h1⟩

/-- The real points of a good strand are visible. -/
theorem Fit.exp_strand (hk : 0 < k) (h : Fit k b u f q w l) (hi : i ∈ u)
    (hg : StrandOK k (turnW k w (i.θ - l)) a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) {s : Side} {x : ℝ}
    (hx : x ∈ s.ray) (he : a.η t = (x : ℂ)) : f (realPt x) ∉ q.trace := by
  intro hq
  have hv := turnW_ordered (k := k) h.ord (i.θ - l)
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne bot_le fun h0 => ray_ne hx ?_
    have h1 : a.η 0 = 0 := hg.reg.gen.1.1
    have h2 : a.η t = 0 := by rw [← h1]; exact congrArg a.η h0.symm
    rw [he] at h2
    exact_mod_cast h2
  obtain ⟨h1, h2⟩ := hg.visit t ht0 ht s x hx he
  have h3 : x ∉ w.marks := fun hm => h1 (site_of_mark hv hx (by rw [turnW_marks]; exact hm))
  exact absurd (h.hidden hk hi hx h3 hq) (not_le.2 h2)

theorem segment_pt {v : Word} (h : Reg v a) (t : ℝ≥0) {p : Sph} (hp : p ∈ (a.segment t).trace) :
    ∃ r ≤ t, p = pt (a.η r) := by
  obtain ⟨R, hR, hRu⟩ := h.segment_eq t
  rw [hR, N19_2.trace_ofRaw] at hp
  obtain ⟨u, rfl⟩ := hp
  exact ⟨_, Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg u.2.2), hRu u⟩

theorem path_pt (hg : a.generated) (hl : a.life = ⊤) {p : Sph} (hp : p ∈ a.path.trace) :
    p = pole ∨ ∃ r, p = pt (a.η r) := by
  rw [N9_2Path.trace_path hg] at hp
  obtain ⟨u, hu, rfl⟩ := hp
  unfold Stage.fromTime
  split_ifs with h
  · exact Or.inr ⟨_, rfl⟩
  · unfold Stage.endPoint
    rw [ite_eq_left hl]
    exact Or.inl rfl

theorem flow_fit (hk : flowing k) (hu : ∀ i ∈ u, ∀ j ∈ u, |i.θ - j.θ| ≤ π) (h : Fit k b u f q w l)
    (hi : i ∈ u) (hg : StrandOK k (turnW k w (i.θ - l)) a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) :
    Fit k b u (f ∘ a.zipChart t) (q.join ((a.segment t).map f)) (a.reword (turnW k w (i.θ - l)) t) i.θ ∧
      (q.join ((a.segment t).map f)).trace = q.trace ∪ f '' (a.segment t).trace := by
  have hp := hg.reg.pieceAll hk (turnW_ordered h.ord (i.θ - l)) hg.pos ht
  have hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ (a.segment t).trace → f (realPt x) ∉ q.trace := by
    intro s x hx hm
    obtain ⟨r, hr, he⟩ := segment_pt hg.reg t hm
    exact h.exp_strand hk.1 hi hg ((ENNReal.coe_le_coe.2 hr).trans ht) hx (OnePoint.coe_injective he).symm
  exact ⟨h.step hk.1 hu hi hp hexp,
    (h.geo.append hp.geo.start hp.geo.sub hp.geo.simple hp.geo.inc hexp).2.2.1⟩

/-- Real points are met in increasing order. -/
theorem Reg.times {v : Word} (h : Reg v a) {s' u' : ℝ≥0} (hle : s' ≤ u') (hul : (u' : ℝ≥0∞) ≤ a.life)
    {e : Side} {x y : ℝ} (hx : x ∈ e.ray) (hy : y ∈ e.ray) (h1 : a.η s' = x) (h2 : a.η u' = y) :
    |x| ≤ |y| := by
  rcases hle.eq_or_lt with h3 | h3
  · rw [h3, h2] at h1
    rw [Complex.ofReal_injective h1]
  · obtain ⟨r, -, h5, h6⟩ := N2_8.exists_record h.gen.1 h.fr.1 h.zero h.inj (bot_le.trans_lt h3) hul
      (by rw [h2, Complex.ofReal_im])
    have h7 := h6 s' h3 (by rw [h1, Complex.ofReal_im])
    rw [h2, Complex.ofReal_re] at h5 h7
    rw [h1, Complex.ofReal_re, side_unique h5 hy] at h7
    rw [abs_ray hx, abs_ray hy]
    exact h7.le

theorem Reg.path_facts {v : Word} (h : Reg v a) (hpos : 0 < a.life) (hl : a.life = ⊤) :
    a.path.start = pt 0 ∧ a.path.finish = pole ∧ a.path.trace ⊆ closure half ∧ a.path.Simple ∧
      Inc a.path.run := by
  have hF := N4_3Start.fromTime_continuousOn h.gen
  have he : a.path = Curve.ofRaw (N1_1.rawOf hF) := N1_1.ofFun_eq_rawOf hF
  refine ⟨?_, ?_, N4_1.trace_path_subset h.gen, ?_, ?_⟩
  · rw [he, N4_3Rep.start_ofRaw]
    show a.fromTime 0 = pt 0
    unfold Stage.fromTime
    rw [ite_eq_left one_pos]
    simp [h.gen.1.1]
  · rw [he, N4_3Rep.finish_ofRaw]
    show a.fromTime 1 = pole
    unfold Stage.fromTime Stage.endPoint
    rw [ite_eq_right (lt_irrefl _), ite_eq_left hl]
  · exact path_simple h.gen (N2_8.simpleStage_of h.gen.1 h.fr.1 h.zero h.inj) hpos fun h' => absurd hl h'
  · rw [he]
    refine inc_ofRaw (F := a.fromTime) (fun u => rfl) ?_
    intro e s hs u hu hsu x hx y hy h1 h2
    unfold Stage.fromTime at h1 h2
    split_ifs at h1 with h3
    · split_ifs at h2 with h4
      · refine h.times ?_ (by rw [hl]; exact le_top) hx hy (OnePoint.coe_injective h1)
          (OnePoint.coe_injective h2)
        refine Real.toNNReal_le_toNNReal ?_
        exact div_le_div₀ hu.1 hsu (by linarith) (by linarith)
      · unfold Stage.endPoint at h2
        rw [ite_eq_left hl] at h2
        exact absurd h2.symm (realPt_ne_pole y)
    · unfold Stage.endPoint at h1
      rw [ite_eq_left hl] at h1
      exact absurd h1.symm (realPt_ne_pole x)

theorem Geo.tame_append {c : Curve} (h : Geo f q) (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half)
    (hs : c.Nontrivial → c.Simple) (hi : Inc c.run)
    (hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ c.trace → f (realPt x) ∉ q.trace) :
    Tame (q.join (c.map f)) ∧ (q.join (c.map f)).finish = f c.finish ∧
      (q.join (c.map f)).trace = q.trace ∪ f '' c.trace := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.append h0 hc hs hi hexp
  exact ⟨⟨h1, h4, h5, h6⟩, h2, h3⟩

theorem flow_path (hk : flowing k) (h : Fit k b u f q w l) (hi : i ∈ u)
    (hg : StrandOK k (turnW k w (i.θ - l)) a) (hl : a.life = ⊤) :
    Tame (q.join (a.path.map f)) ∧ (q.join (a.path.map f)).finish = pole ∧
      (q.join (a.path.map f)).trace = q.trace ∪ f '' a.path.trace := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg.reg.path_facts hg.pos hl
  have hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ a.path.trace → f (realPt x) ∉ q.trace := by
    intro s x hx hm
    rcases path_pt hg.reg.gen hl hm with h6 | ⟨r, h6⟩
    · exact absurd h6 (realPt_ne_pole x)
    · exact h.exp_strand hk.1 hi hg (t := r) (by rw [hl]; exact le_top) hx (OnePoint.coe_injective h6).symm
  obtain ⟨h6, h7, h8⟩ := h.geo.tame_append h1 h3 (fun _ => h4) h5 hexp
  exact ⟨h6, by rw [h7, h2, h.geo.inf], h8⟩

/-- Up to the first site of a dead side everything is visible. -/
theorem Fit.exp_walk (hk : 0 < k) (h : Fit k b u f q w l) (hi : i ∈ u) {s : Side}
    (hcum : (turnW k w (i.θ - l)).cum s 0 ≤ -2) {x : ℝ} (hx : x ∈ s.ray)
    (hfree : ∀ z ∈ (turnW k w (i.θ - l)).sites s, z ∈ s.ray → s.sign * x ≤ s.sign * z) :
    f (realPt x) ∉ q.trace := by
  intro hq
  set v := turnW k w (i.θ - l) with hvdef
  have hv : v.ordered := turnW_ordered h.ord (i.θ - l)
  obtain ⟨⟨z, hz, hlt, hn, -⟩, -⟩ := exists_near hx (N7_1H.finite_marks w) (p := fun _ => True)
    (Eventually.of_forall fun _ => trivial)
  have hq' : f (realPt z) ∈ q.trace := by
    by_contra h5
    rcases h.geo.bd s z hz with h4 | ⟨y, -, h4⟩
    · exact h5 h4
    · rw [h4] at h5
      obtain ⟨y', h6, h7, -⟩ := h.geo.mono s z hz x hlt y h4 h5
      exact h7 (h6 ▸ hq)
  have h1 := h.hidden hk hi hz hn hq'
  rw [← hvdef, cum_first hv hz fun z' hz' hz'' => hlt.trans_le (hfree z' hz' hz'')] at h1
  unfold avoid at h1
  linarith

theorem walk_fit (hk : flowing k) (hu : ∀ i ∈ u, ∀ j ∈ u, |i.θ - j.θ| ≤ π) (h : Fit k b u f q w l)
    (hi : i ∈ u) {s : Side} (hcum : (turnW k w (i.θ - l)).cum s 0 ≤ -2) {y₀ : ℝ} (hy : 0 ≤ s.sign * y₀)
    (hfree : ∀ x ∈ (turnW k w (i.θ - l)).sites s, x ∈ s.ray → s.sign * y₀ ≤ s.sign * x) :
    Fit k b u (f ∘ translate (y₀ : ℂ)) (q.join ((linePiece 0 y₀).map f))
        ((turnW k w (i.θ - l)).atNewRoot k y₀) i.θ ∧
      (q.join ((linePiece 0 y₀).map f)).trace = q.trace ∪ f '' (linePiece 0 y₀).trace := by
  have hp := piece_walk hk (turnW_ordered (k := k) h.ord (i.θ - l)) hy hcum hfree
  have hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ (linePiece 0 y₀).trace → f (realPt x) ∉ q.trace := by
    intro s' x hx hm
    rw [mem_linePiece hy] at hm
    have hs : x ∈ s.ray := lt_of_le_of_ne hm.1 fun h0 =>
      ray_ne hx ((mul_eq_zero.1 h0.symm).resolve_left (N7_3Fin.sign_ne s))
    exact h.exp_walk hk.1 hi hcum hs fun z hz hz' => hm.2.trans (hfree z hz hz')
  exact ⟨h.step hk.1 hu hi hp hexp,
    (h.geo.append hp.geo.start hp.geo.sub hp.geo.simple hp.geo.inc hexp).2.2.1⟩

theorem inc_ray (s : Side) : Inc (alongRay s).run := by
  rw [N14_1.alongRay_eq]
  refine inc_ofRaw (F := N14_1.rayFun s) (fun u => rfl) ?_
  intro e a ha c hc hac x hx y hy h1 h2
  unfold N14_1.rayFun at h1 h2
  split_ifs at h1 with h3
  · split_ifs at h2 with h4
    · rw [← realPt_inj h1, ← realPt_inj h2, abs_div, abs_div, abs_mul, abs_mul,
        abs_of_nonneg ha.1, abs_of_nonneg hc.1, abs_of_pos (sub_pos.2 h3), abs_of_pos (sub_pos.2 h4)]
      exact div_le_div₀ (mul_nonneg (abs_nonneg _) hc.1) (mul_le_mul_of_nonneg_left hac (abs_nonneg _))
        (by linarith) (by linarith)
    · exact absurd h2.symm (realPt_ne_pole y)
  · exact absurd h1.symm (realPt_ne_pole x)

theorem walk_ray (hk : flowing k) (h : Fit k b u f q w l) (hi : i ∈ u) {s : Side}
    (hcum : (turnW k w (i.θ - l)).cum s 0 ≤ -2)
    (hfree : ∀ x ∈ (turnW k w (i.θ - l)).sites s, x ∉ s.ray) :
    Tame (q.join ((alongRay s).map f)) ∧ (q.join ((alongRay s).map f)).finish = pole ∧
      (q.join ((alongRay s).map f)).trace = q.trace ∪ f '' (alongRay s).trace := by
  have hexp : ∀ s' : Side, ∀ x ∈ s'.ray, realPt x ∈ (alongRay s).trace → f (realPt x) ∉ q.trace := by
    intro s' x hx hm
    rw [alongRay_trace] at hm
    rcases hm with hm | ⟨x', hm, he⟩
    · exact absurd hm (realPt_ne_pole x)
    · obtain rfl := realPt_inj he
      have hs : x' ∈ s.ray := lt_of_le_of_ne hm fun h0 =>
        ray_ne hx ((mul_eq_zero.1 h0.symm).resolve_left (N7_3Fin.sign_ne s))
      exact h.exp_walk hk.1 hi hcum hs fun z hz hz' => absurd hz' (hfree z hz)
  have hsub : (alongRay s).trace ⊆ closure half := by
    rw [alongRay_trace]
    rintro _ (rfl | ⟨x, -, rfl⟩)
    · exact N1_1.pole_mem_closure_half
    · exact realPt_mem x
  obtain ⟨h6, h7, h8⟩ := h.geo.tame_append (N14_1.alongRay_start s) hsub (fun _ => alongRay_simple s)
    (inc_ray s) hexp
  refine ⟨h6, ?_, h8⟩
  rw [h7]
  have h9 : (alongRay s).finish = pole := by
    rw [N14_1.alongRay_eq, N4_3Rep.finish_ofRaw]
    show N14_1.rayFun s 1 = pole
    unfold N14_1.rayFun
    exact ite_eq_right (lt_irrefl _)
  rw [h9, h.geo.inf]

end IGBlueprint.Lib.N42_1Fin
