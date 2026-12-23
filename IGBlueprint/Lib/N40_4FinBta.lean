import IGBlueprint.Lib.N40_4FinBtw
import IGBlueprint.Lib.N40_4FinVis
import IGBlueprint.Lib.N40_4FinCts
import IGBlueprint.Lib.N40_4FinTlt

/-!
# Node 40.4: the line of a switched ray between the walls, almost surely

`Btw`: what is used of the walls `d` and the field `h` for the entry of a gap. `btw_ae`: it holds almost surely, by node 40.3.
`Btw.off`, `Btw.hit`: a function with support over a gap keeps a distance from the walls and from the run up to the entry.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt n40_2_rep)
open IGBlueprint.Lib.N40_3Fin (Repaired40_3 wl ae_ln ae_lines tipProps_of_proper)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below NoShare below_of_up below_of_down)
open IGBlueprint.Lib.N29_2 (properLine_deck)

variable {p : Seed} {K : ℝ} {u : StrictPlan}

/-- The walls and the line between them. -/
structure Btw (u : StrictPlan) (p : Seed) (d : Walls) (h : PlaneField) : Prop where
  ha : ProperLine (wallLines p d).1.pos
  hb : ProperLine (line u p h).pos
  hc : ProperLine (wallLines p d).2.pos
  h1 : Below (wallLines p d).1.pos (line u p h).pos
  h2 : Below (line u p h).pos (wallLines p d).2.pos
  fr : ∀ x y, x < y → ¬ (line u p h).pos '' Icc x y ⊆ range (wallLines p d).1.pos ∧
    ¬ (line u p h).pos '' Icc x y ⊆ range (wallLines p d).2.pos
  inj : InjOn Complex.exp ((wallLines p d).1.gapRegion (wallLines p d).2)
  ra : ∀ (n : ℕ) (t : ℝ), (d.1 n).η t ∈ range fun s => Complex.exp ((wallLines p d).1.pos s)
  rc : ∀ (n : ℕ) (t : ℝ), (d.2 n).η t ∈ range fun s => Complex.exp ((wallLines p d).2.pos s)
  gen : (run u p h).e.generated
  ne : ∀ t, (run u p h).e.η t ≠ 0
  ex : ∀ t, Complex.exp ((line u p h).pos t) = (run u p h).e.η t
  pos : (line u p h).pos = (run u p h).e.tipLog

/-- **Almost surely the line lies between the walls.** -/
theorem btw_ae (h403 : Repaired40_3) (hp : p.sector K) (hu : u.valid) :
    ∀ᵐ h ∂wpField p.r, Btw u p (walls p h) (sectorField p h) := by
  have hbt := h403 K p {u} hp (countable_singleton u) (by rintro _ rfl; exact hu)
  have hpr := (n40_2_rep K p {u} hp (countable_singleton u) (by rintro _ rfl; exact hu)).2.2.1
  filter_upwards [hbt, hpr, ae_ln n40_2_rep hp hu, ae_lines hp, no_arc hp hu, ae_origin_line hp (π/2),
    ae_origin_line hp (3*π/2), shiftStep K p u hp hu, shapeStep K p hp] with h a1 a2 a3 a4 a5 a6 a7 a8 a9
  have t1 := tipProps_of_proper (a2 u rfl).2
  have b1 := a1 u rfl
  have w1 : wl p (π/2) h.rep = (originRay p (π/2) h.rep).tipLog := by
    rw [show wl p (π/2) h.rep = _ from (N29_7Fin.sheet_line a6.1 p (π/2) 0).2.1, N29_5Fin.deck_zero_comp]
  have w2 : wl p (3*π/2) h.rep = (originRay p (3*π/2) h.rep).tipLog := by
    rw [show wl p (3*π/2) h.rep = _ from (N29_7Fin.sheet_line a7.1 p (3*π/2) 0).2.1, N29_5Fin.deck_zero_comp]
  have c1 : Below (wl p (π/2) h.rep) (run u p h.rep).e.tipLog := below_of_up a4.1 a3.line fun z hz => by
    rw [← a3.pos] at hz; exact (b1 hz).1
  have c2 : Below (run u p h.rep).e.tipLog (wl p (3*π/2) h.rep) := below_of_down a3.line a4.2 fun z hz => by
    rw [← a3.pos] at hz; exact (b1 hz).2
  obtain ⟨m, hm⟩ := sector_shift p h
  have e1 : (wallLines p (walls p h)).1.pos = deck m ∘ wl p (π/2) h.rep := by
    show (sheets p (π/2) (originRay p (π/2) (sectorField p h)).sequence 0).pos = _
    rw [hm, w1]; exact (a6.2 m).2
  have e2 : (wallLines p (walls p h)).2.pos = deck m ∘ wl p (3*π/2) h.rep := by
    show (sheets p (3*π/2) (originRay p (3*π/2) (sectorField p h)).sequence 0).pos = _
    rw [hm, w2]; exact (a7.2 m).2
  have e3 : (line u p (sectorField p h)).pos = deck m ∘ (run u p h.rep).e.tipLog := by
    show (sheets p u.first (run u p (sectorField p h)).e.sequence 0).pos = _
    rw [hm, a8 m]
    have := N29_1.logLine_pos t1 m 0 ⊤ rfl p u.first
    rwa [add_zero] at this
  have hinj : ∀ m : ℤ, Function.Injective (deck m) := fun m a b hab => by simpa [deck] using hab
  have hr : run u p (sectorField p h) = turned m (run u p h.rep) := by rw [hm, a8 m]
  have hgen := (a2 u rfl).2.1
  have hne : ∀ t, (run u p h.rep).e.η t ≠ 0 := fun t => ((a2 u rfl).2.2.2 t).1
  have hexp : ∀ t, Complex.exp ((run u p h.rep).e.tipLog t) = (run u p h.rep).e.η t := fun t => by
    rw [← ((a2 u rfl).2.2.2 t).2.1]; exact congrArg _ (congrFun a3.pos t).symm
  have hdeck : ∀ (m : ℤ) z, Complex.exp (deck m z) = Complex.exp z := fun m z => by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
    simp only [deck, fullTurn]; push_cast; ring
  have hwall : ∀ (θ : ℝ), N29_7Fin.Fine (originRay p θ h.rep) → (∀ m : ℤ,
      originRay p θ (shift h.rep (m * p.r)) = (originRay p θ h.rep).addIndex m ∧
      (sheets p θ (originRay p θ (shift h.rep (m * p.r))).sequence 0).pos = deck m ∘ (originRay p θ h.rep).tipLog) →
      ∀ (n : ℕ) (t : ℝ), ((originRay p θ (sectorField p h)).sequence n).η t ∈
        range fun s => Complex.exp ((sheets p θ (originRay p θ (sectorField p h)).sequence 0).pos s) := fun θ hf ho n t => by
    rw [hm, (ho m).2, (ho m).1]
    exact ⟨min (((originRay p θ h.rep).addIndex m).exitTime (exhauster ⊤ n)) t, by
      show Complex.exp (deck m ((originRay p θ h.rep).tipLog _)) = _
      rw [hdeck, N29_9Fin.eta_eq hf]; rfl⟩
  refine ⟨e1 ▸ properLine_deck a4.1 m, e3 ▸ properLine_deck a3.line m, e2 ▸ properLine_deck a4.2 m, ?_, ?_, ?_, a9.2.2.2.1,
    hwall _ a6.1 a6.2, hwall _ a7.1 a7.2, ?_, ?_, ?_, ?_⟩
  · rw [e1, e3]; exact below_shift a4.1 a3.line c1 m
  · rw [e2, e3]; exact below_shift a3.line a4.2 c2 m
  · intro x y hxy
    rw [e1, e2, e3, image_comp, range_comp, range_comp, image_subset_image_iff (hinj m), image_subset_image_iff (hinj m)]
    exact a5 x y hxy
  · rw [hr]; exact N40_2Rep.gen_addIndex hgen m
  · intro t; rw [hr]; exact hne t
  · intro t
    rw [e3, hr]
    show Complex.exp (deck m _) = _
    rw [hdeck, hexp]; rfl
  · rw [e3, hr]; funext t; exact (N29_1.tipLog_addIndex m t).symm

/-- The images of a proper line under the exponential map keep a distance from a compact set which they do not meet. -/
theorem exp_dist {f : ℝ → ℂ} (hf : ProperLine f) {S : Set ℂ} (hS : IsCompact S) (h0 : (0:ℂ) ∉ S)
    (h : ∀ t, Complex.exp (f t) ∉ S) : ∃ m : ℕ, ∀ t, (1 / (m + 1) : ℝ≥0∞) ≤ infEDist (Complex.exp (f t)) S := by
  have hc : Continuous fun t => Complex.exp (f t) := Complex.continuous_exp.comp hf.cont
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.1 (hS.isClosed.isOpen_compl.mem_nhds h0)
  have hnorm : ∀ t, ‖Complex.exp (f t)‖ = Real.exp (f t).re := fun t => Complex.norm_exp _
  have l1 : ∀ᶠ t in atBot, Real.exp (f t).re < δ / 2 :=
    (Real.tendsto_exp_atBot.comp hf.lo).eventually_lt_const (by linarith)
  have l2 : ∀ᶠ t in atTop, R + 1 < Real.exp (f t).re := (Real.tendsto_exp_atTop.comp hf.hi).eventually_gt_atTop _
  obtain ⟨A, hA⟩ := eventually_atBot.1 l1
  obtain ⟨B, hB⟩ := eventually_atTop.1 l2
  -- the middle part
  have hK : IsCompact ((fun t => Complex.exp (f t)) '' Icc A B) := isCompact_Icc.image hc
  have hdis : Disjoint ((fun t => Complex.exp (f t)) '' Icc A B) S := disjoint_left.2 fun _ ⟨t, _, ht⟩ => ht ▸ h t
  obtain ⟨r, hr, h3⟩ := exists_pos_forall_lt_edist hK hS.isClosed hdis
  have hc0 : 0 < min (min (r:ℝ) (δ/2)) 1 := lt_min (lt_min hr (by linarith)) one_pos
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc0
  refine ⟨m, fun t => le_infEDist.2 fun y hy => ?_⟩
  have key : min (min (r:ℝ) (δ/2)) 1 ≤ dist (Complex.exp (f t)) y := by
    have hy1 : ‖y‖ ≤ R := by simpa using hR hy
    have hy2 : δ ≤ ‖y‖ := by
      by_contra h'
      exact hδS (show y ∈ ball (0:ℂ) δ by simpa using not_le.1 h') hy
    rcases lt_or_ge t A with ht | ht
    · refine ((min_le_left _ _).trans (min_le_right _ _)).trans ?_
      have k1 := hA t ht.le
      rw [← hnorm] at k1
      have k2 := norm_sub_norm_le y (Complex.exp (f t))
      rw [dist_comm, dist_eq_norm]; linarith
    rcases le_or_gt t B with ht' | ht'
    · refine ((min_le_left _ _).trans (min_le_left _ _)).trans ?_
      have k1 := h3 _ ⟨t, ⟨ht, ht'⟩, rfl⟩ y hy
      rw [edist_nndist] at k1
      exact_mod_cast (ENNReal.coe_lt_coe.1 k1).le
    · refine (min_le_right _ _).trans ?_
      have k1 := hB t ht'.le
      rw [← hnorm] at k1
      have k2 := norm_sub_norm_le (Complex.exp (f t)) y
      rw [dist_eq_norm]; linarith
  have e : (1 / (m + 1) : ℝ≥0∞) = ENNReal.ofReal (1 / ((m:ℝ) + 1)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  rw [e, edist_dist]
  exact ENNReal.ofReal_le_ofReal (hm.le.trans key)

variable {d : Walls} {h : PlaneField} {l : Lens}

/-- A function with support over the gap keeps a distance from the walls. -/
theorem Btw.off (B : Btw u p d h) (hl : l.occupied p d) (f : Sl) (hf : tsupport f.1 ⊆ Complex.exp '' points l.dom) : d ∈ Off f := by
  have h0 : (0:ℂ) ∉ tsupport f.1 := fun h' => by
    obtain ⟨z, -, hz⟩ := hf h'
    exact Complex.exp_ne_zero z hz
  have hw := wall_dom B.ha B.hb B.hc B.h1 B.h2 B.fr B.inj hl.1
  obtain ⟨m₁, k1⟩ := exp_dist B.ha f.2.2.1.isCompact h0 fun t ht => (hw t).1 (hf ht)
  obtain ⟨m₂, k2⟩ := exp_dist B.hc f.2.2.1.isCompact h0 fun t ht => (hw t).2 (hf ht)
  have hle : ∀ {i j : ℕ}, i ≤ j → (1 / (j + 1) : ℝ≥0∞) ≤ 1 / (i + 1) := fun hij =>
    ENNReal.div_le_div_left (by gcongr) _
  refine ⟨max m₁ m₂, fun n q => ⟨?_, ?_⟩⟩
  · obtain ⟨t, ht⟩ := B.ra n q
    rw [← ht]; exact (hle (le_max_left _ _)).trans (k1 t)
  · obtain ⟨t, ht⟩ := B.rc n q
    rw [← ht]; exact (hle (le_max_right _ _)).trans (k2 t)

/-- **The entry**, and the run up to it. -/
theorem Btw.hit (B : Btw u p d h) (hl : l.occupied p d) (hne : l.entry ≠ pt (-1)) :
    ∃ s, packed ((line u p h).pos s) = l.entry ∧ ∀ f : Sl, tsupport f.1 ⊆ Complex.exp '' points l.dom →
      Disjoint (tsupport f.1) ((run u p h).e.trace s) := by
  obtain ⟨s, h1, h2⟩ := exists_hit B.ha B.hb B.hc B.h1 B.h2 B.fr B.inj hl.1 hne
  refine ⟨s, h1, fun f hf => disjoint_left.2 fun z hz hzT => ?_⟩
  rcases hzT with rfl | ⟨t, ht, rfl⟩
  · obtain ⟨w, -, hw⟩ := hf hz
    exact Complex.exp_ne_zero w hw
  · exact h2 t ht (B.ex t ▸ hf hz)

/-- The time of the entry is the only one. -/
theorem Btw.time (B : Btw u p d h) {s : ℝ} {e : Sph} (hs : packed ((line u p h).pos s) = e) :
    (Classical.epsilon fun t => packed ((line u p h).pos t) = e) = s := by
  have h1 : packed ((line u p h).pos (Classical.epsilon fun t => packed ((line u p h).pos t) = e)) = e :=
    Classical.epsilon_spec (p := fun t => packed ((line u p h).pos t) = e) ⟨s, hs⟩
  exact B.hb.inj (N29_5Fin.pk_injective (OnePoint.coe_injective (h1.trans hs.symm)))

end IGBlueprint.Lib.N40_4Fin
