import IGBlueprint.Lib.N59_1FinTrkRst
import IGBlueprint.Lib.N67_1FinBnk

/-!
# Node 65.4: the chart of what remains after a walk which may touch its own stem

A walk with a positive number of turns may touch its own stem. Then the stem and the walk together are not a simple curve, and `Geo` of 42.1 and `Pos`
of 59.1 are not available. `Hull` is `Geo` for a closed set in place of a simple curve. `Hull.comp`: charts can be composed without any condition on the
contacts. `Pos0` is `Pos` of 59.1 with `Hull`, without the bound on the flanks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate FarTame)
open IGBlueprint.Lib.N42_1Fin (Geo Seen Piece turnW pole_not_half realPt_ne_pole side_unique)
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N59_1Fin (seen Slit Tip Near real_mem)
open QuantumZipper (Hbar)

theorem closure_real (x : ℝ) : realPt x ∈ closure half := (N4_5B.realPt_mem_frontier x).1

/-- The chart `f` of what remains after the closed set `T`. -/
structure Hull (f : SphereMap) (T : Set Sph) : Prop where
  cont : ContinuousOn f (closure half)
  inf : f pole = pole
  tip : f (pt 0) ∈ T
  inj : InjOn f half
  up : MapsTo f half (half \ T)
  bd : ∀ s : Side, ∀ x ∈ s.ray, f (realPt x) ∈ T ∨ ∃ y ∈ s.ray, f (realPt x) = realPt y
  mono : ∀ s : Side, ∀ x ∈ s.ray, ∀ x', s.sign * x < s.sign * x' → ∀ y, f (realPt x) = realPt y → realPt y ∉ T →
    ∃ y', f (realPt x') = realPt y' ∧ realPt y' ∉ T ∧ s.sign * y < s.sign * y'
  far : ∀ s : Side, ∀ x ∈ s.ray, ∀ y, f (realPt x) = realPt y → realPt y ∉ T → ∀ z ∈ s.ray, realPt z ∈ T → s.sign * z < s.sign * y
  fin : pole ∉ T
  closed : IsClosed T

theorem Hull.of_geo {f : SphereMap} {q : Curve} (h : Geo f q) : Hull f q.trace :=
  ⟨h.cont, h.inf, by rw [h.tip]; exact N15_8Fin.finish_mem q, h.inj, h.up, h.bd, h.mono, h.far, h.fin, N19_1Rep.trace_closed q⟩

namespace Hull

variable {f ζ : SphereMap} {T : Set Sph} {c : Curve}

theorem maps (h : Hull f T) : MapsTo f (closure half) (closure half) :=
  MapsTo.closure_of_continuousOn (fun _ hz => (h.up hz).1) h.cont

/-- The points of the closed half-plane. -/
theorem cases (h : Hull f T) {r : Sph} (hr : r ∈ closure half) :
    (r ∈ half ∧ f r ∈ half ∧ f r ∉ T) ∨ (r = pole ∧ f r = pole) ∨ f r ∈ T ∨
      ∃ s : Side, ∃ x ∈ s.ray, ∃ y ∈ s.ray, r = realPt x ∧ f r = realPt y ∧ f r ∉ T := by
  rcases closed_cases hr with h1 | h1 | ⟨x, rfl⟩
  · exact Or.inl ⟨h1, h.up h1⟩
  · exact Or.inr (Or.inl ⟨h1, by rw [h1, h.inf]⟩)
  · by_cases hx : x = 0
    · rw [hx]; exact Or.inr (Or.inr (Or.inl h.tip))
    · obtain ⟨s, hs⟩ := N19_2.exists_side hx
      by_cases h1 : f (realPt x) ∈ T
      · exact Or.inr (Or.inr (Or.inl h1))
      · obtain ⟨y, hy, h2⟩ := (h.bd s x hs).resolve_left h1
        exact Or.inr (Or.inr (Or.inr ⟨s, x, hs, y, hy, rfl, h2, h1⟩))

/-- **The chart is injective at free points.** -/
theorem inj_free (h : Hull f T) {r r' : Sph} (hr : r ∈ closure half) (hr' : r' ∈ closure half) (he : f r = f r') (hn : f r ∉ T) : r = r' := by
  have hn' : f r' ∉ T := he ▸ hn
  rcases h.cases hr with ⟨a1, a2, -⟩ | ⟨a1, a2⟩ | a1 | ⟨s, x, hx, y, hy, a1, a2, a3⟩
  · rcases h.cases hr' with ⟨b1, b2, -⟩ | ⟨b1, b2⟩ | b1 | ⟨s', x', hx', y', hy', b1, b2, b3⟩
    · exact h.inj a1 b1 he
    · rw [he, b2] at a2; exact absurd a2 pole_not_half
    · exact absurd b1 hn'
    · rw [he, b2] at a2; exact absurd a2 (realPt_not_half _)
  · rcases h.cases hr' with ⟨b1, b2, -⟩ | ⟨b1, b2⟩ | b1 | ⟨s', x', hx', y', hy', b1, b2, b3⟩
    · rw [← he, a2] at b2; exact absurd b2 pole_not_half
    · rw [a1, b1]
    · exact absurd b1 hn'
    · rw [← he, a2] at b2; exact absurd b2.symm (realPt_ne_pole _)
  · exact absurd a1 hn
  · rcases h.cases hr' with ⟨b1, b2, -⟩ | ⟨b1, b2⟩ | b1 | ⟨s', x', hx', y', hy', b1, b2, b3⟩
    · rw [← he, a2] at b2; exact absurd b2 (realPt_not_half _)
    · rw [← he, a2] at b2; exact absurd b2 (realPt_ne_pole _)
    · exact absurd b1 hn'
    · obtain rfl : y = y' := realPt_inj (by rw [← a2, ← b2, he])
      obtain rfl := side_unique hy hy'
      rw [a1] at a2 a3
      rw [b1] at b2 b3
      rcases lt_trichotomy (s.sign * x) (s.sign * x') with h2 | h2 | h2
      · obtain ⟨y'', c1, -, c2⟩ := h.mono s x hx x' h2 y a2 (a2 ▸ a3)
        rw [realPt_inj (c1.symm.trans b2)] at c2; exact absurd c2 (lt_irrefl _)
      · rw [a1, b1]
        congr 1
        cases s <;> simp only [Side.sign] at h2 <;> linarith
      · obtain ⟨y'', c1, -, c2⟩ := h.mono s x' hx' x h2 y b2 (b2 ▸ b3)
        rw [realPt_inj (c1.symm.trans a2)] at c2; exact absurd c2 (lt_irrefl _)

/-- A free point of the chart outside of `c` is outside of the image of `c`. -/
theorem not_image (h : Hull f T) (hc : c.trace ⊆ closure half) {r : Sph} (hr : r ∈ closure half) (hf : f r ∉ T) (hn : r ∉ c.trace) : f r ∉ f '' c.trace := by
  rintro ⟨r', hr', he⟩
  exact hn (h.inj_free hr (hc hr') he.symm hf ▸ hr')

/-- A visible point of the composition is visible for both charts. -/
theorem vis_comp (_h : Hull f T) (g : Geo ζ c) {s : Side} {x y : ℝ} (hx : x ∈ s.ray) (he : (f ∘ ζ) (realPt x) = realPt y)
    (hn : realPt y ∉ T ∪ f '' c.trace) : ∃ a ∈ s.ray, ζ (realPt x) = realPt a ∧ realPt a ∉ c.trace ∧ f (realPt a) = realPt y ∧ realPt y ∉ T := by
  rcases g.bd s x hx with h1 | ⟨a, ha, h1⟩
  · exact absurd (Or.inr ⟨_, h1, he⟩) hn
  · have he' : f (realPt a) = realPt y := by rw [← h1]; exact he
    exact ⟨a, ha, h1, fun h2 => hn (Or.inr ⟨_, h2, he'⟩), he', fun h2 => hn (Or.inl h2)⟩

/-- A hidden point of the composition is hidden for one of the charts. -/
theorem hid_comp (h : Hull f T) (g : Geo ζ c) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hn : (f ∘ ζ) (realPt x) ∈ T ∪ f '' c.trace) :
    ζ (realPt x) ∈ c.trace ∨ ∃ a ∈ s.ray, ζ (realPt x) = realPt a ∧ realPt a ∉ c.trace ∧ f (realPt a) ∈ T := by
  by_cases h1 : ζ (realPt x) ∈ c.trace
  · exact Or.inl h1
  · obtain ⟨a, ha, h2⟩ := (g.bd s x hx).resolve_left h1
    rw [h2] at h1
    refine Or.inr ⟨a, ha, h2, h1, ?_⟩
    by_contra h3
    have h4 : (f ∘ ζ) (realPt x) = f (realPt a) := by rw [Function.comp_apply, h2]
    rw [h4] at hn
    exact hn.elim h3 (h.not_image g.sub (closure_real a) h3 h1)

/-- **Composition of charts**, without a condition on the contacts. -/
theorem comp (h : Hull f T) (g : Geo ζ c) : Hull (f ∘ ζ) (T ∪ f '' c.trace) := by
  refine ⟨h.cont.comp g.cont g.maps, by rw [Function.comp_apply, g.inf, h.inf], ?_, h.inj.comp g.inj fun z hz => (g.up hz).1, fun z hz => ?_, fun s x hx => ?_,
    fun s x hx x' hlt y he hn => ?_, fun s x hx y he hn z hz hz' => ?_, ?_, ?_⟩
  · exact Or.inr ⟨c.finish, N15_8Fin.finish_mem c, by rw [Function.comp_apply, g.tip]⟩
  · have h1 := g.up hz
    have h2 := h.up h1.1
    exact ⟨h2.1, fun h3 => h3.elim h2.2 (h.not_image g.sub (subset_closure h1.1) h2.2 h1.2)⟩
  · rcases g.bd s x hx with h1 | ⟨a, ha, h1⟩
    · exact Or.inl (Or.inr ⟨_, h1, rfl⟩)
    · rcases h.bd s a ha with h2 | ⟨y, hy, h2⟩
      · exact Or.inl (Or.inl (by rw [Function.comp_apply, h1]; exact h2))
      · exact Or.inr ⟨y, hy, by rw [Function.comp_apply, h1, h2]⟩
  · obtain ⟨a, ha, h1, h2, h3, h4⟩ := h.vis_comp g hx he hn
    obtain ⟨a', b1, b2, b3⟩ := g.mono s x hx x' hlt a h1 h2
    obtain ⟨y', c1, c2, c3⟩ := h.mono s a ha a' b3 y h3 h4
    refine ⟨y', by rw [Function.comp_apply, b1, c1], fun h5 => h5.elim c2 ?_, c3⟩
    rw [← c1]
    exact h.not_image g.sub (closure_real a') (c1 ▸ c2) b2
  · obtain ⟨a, ha, h1, h2, h3, h4⟩ := h.vis_comp g hx he hn
    rcases hz' with h5 | ⟨r, hr, h5⟩
    · exact h.far s a ha y h3 h4 z hz h5
    · rcases h.cases (g.sub hr) with ⟨b1, b2, -⟩ | ⟨b1, b2⟩ | b1 | ⟨s', b, hb, v, hv, b1, b2, b3⟩
      · rw [h5] at b2; exact absurd b2 (realPt_not_half _)
      · rw [h5] at b2; exact absurd b2 (realPt_ne_pole _)
      · exact h.far s a ha y h3 h4 z hz (h5 ▸ b1)
      · obtain rfl : v = z := realPt_inj (b2.symm.trans h5)
        obtain rfl := side_unique hv hz
        obtain ⟨y'', c1, -, c2⟩ := h.mono s' b hb a (g.far s' x hx a h1 h2 b hb (b1 ▸ hr)) v (b1 ▸ b2) (b2 ▸ b3)
        rwa [realPt_inj (c1.symm.trans h3)] at c2
  · rintro (h1 | ⟨r, hr, h1⟩)
    · exact h.fin h1
    · rcases h.cases (g.sub hr) with ⟨b1, b2, -⟩ | ⟨b1, b2⟩ | b1 | ⟨s', b, hb, v, hv, b1, b2, b3⟩
      · rw [h1] at b2; exact pole_not_half b2
      · exact g.fin (b1 ▸ hr)
      · exact h.fin (h1 ▸ b1)
      · rw [h1] at b2; exact realPt_ne_pole _ b2.symm
  · have h1 : IsCompact c.trace := (N19_1Rep.trace_closed c).isCompact
    exact h.closed.union (h1.image_of_continuousOn (h.cont.mono g.sub)).isClosed

/-- **The real points after the tip are free**, if the end of the last piece is visible. -/
theorem free_comp (h : Hull f T) (g : Geo ζ c) {σ : Side} {x₁ : ℝ} (hx₁ : x₁ ∈ σ.ray) (hv : f (realPt x₁) ∉ T) (he : ζ (pt 0) = realPt x₁)
    (hf : ∀ x ∈ σ.ray, ζ (realPt x) ∉ c.trace) : ∀ x ∈ σ.ray, (f ∘ ζ) (realPt x) ∉ T ∪ f '' c.trace := by
  intro x hx hm
  have hx₁m : realPt x₁ ∈ c.trace := by rw [← he, g.tip]; exact N15_8Fin.finish_mem c
  rcases h.hid_comp g hx hm with h1 | ⟨a, ha, h1, h2, h3⟩
  · exact hf x hx h1
  · have h4 := g.far σ x hx a h1 h2 x₁ hx₁ hx₁m
    obtain ⟨v, -, hv'⟩ := (h.bd σ x₁ hx₁).resolve_left hv
    obtain ⟨v', h6, h7, -⟩ := h.mono σ x₁ hx₁ a h4 v hv' (hv' ▸ hv)
    exact h7 (h6 ▸ h3)

end Hull

/-! ### The position of a walk -/

/-- The position of the walk `A` after the stem `S` at the time `t` (`Pos` of 59.1 for a hull, without the bound on the flanks). -/
structure Pos0 (k : ℝ) (b : Steps) (r : ℝ) (S A : Curve) (t : ℝ) (F : SphereMap) (T : Set Sph) (w : Word) (l : ℝ) (f : ℂ → ℂ) (θ : ℂ → ℝ) : Prop where
  hull : Hull F T
  ord : w.ordered
  vis : ∃ S₀ : Set ℝ, S₀.Finite ∧ ∀ s : Side, ∀ x ∈ s.ray, x ∉ S₀ → ∀ y, F (realPt x) = realPt y → realPt y ∉ T →
    w.heights k x - l * chi k = b.value (y + r)
  mrk : ∀ s : Side, ∀ x ∈ s.ray, x ∈ w.marks → ∀ y, F (realPt x) = realPt y → realPt y ∉ T → y + r ∈ b.changes
  eq : ∀ z ∈ Hbar, pt (f z) = translate (r : ℂ) (F (pt z))
  plate : Plate f θ
  tame : ∀ e, FarTame e f θ
  same : ∀ z : ℂ, pt z ∈ S.trace ∪ (A.part 0 t).trace ↔ pt (z - r) ∈ T
  run : A.run t = translate (r : ℂ) (F (pt 0))

theorem moved_change {b : Steps} {r y : ℝ} (h : y ∈ (b.moved r).changes) : y + r ∈ b.changes := by
  obtain ⟨u, hu, he⟩ := Finset.mem_image.1 h
  rw [← he, sub_add_cancel]; exact hu

namespace Pos0

variable {k : ℝ} {b : Steps} {r : ℝ} {S A : Curve} {t : ℝ} {F : SphereMap} {T : Set Sph} {w : Word} {l : ℝ}
  {f : ℂ → ℂ} {θ : ℂ → ℝ} {σ : Side} {y : ℝ}

theorem of_pos {i : BoundaryTurn} {q : Curve} (h : N59_1Fin.Pos k b i r S A t F q w l f θ) : Pos0 k b r S A t F q.trace w l f θ := by
  obtain ⟨S₀, h1, h2⟩ := h.fit.vis
  exact ⟨Hull.of_geo h.fit.geo, h.fit.ord, ⟨S₀, h1, h2⟩, fun s x hx hm y he hn => moved_change (h.fit.mrk s x hx hm y he hn), h.eq, h.plate, h.tame, h.same, h.run⟩

variable (h : Pos0 k b r S A t F T w l f θ)
include h

theorem back {z : ℂ} (hz : z ∈ Hbar) : F (pt z) = pt (f z - r) := N59_1Fin.pt_sub_eq (h.eq z hz)

theorem mem_iff {z : ℂ} (hz : z ∈ Hbar) : f z ∈ seen S A t ↔ F (pt z) ∈ T := by
  rw [h.back hz]; exact h.same (f z)

theorem real_iff {x v : ℝ} : F (realPt x) = realPt v ↔ f x = ((v + r : ℝ) : ℂ) := by
  have h1 := h.back (real_mem x)
  constructor
  · intro h2
    have h4 : f x - r = v := OnePoint.coe_injective (h1.symm.trans h2)
    rw [Complex.ofReal_add, ← h4, sub_add_cancel]
  · intro h2
    show F (pt x) = _
    rw [h1, h2, Complex.ofReal_add, add_sub_cancel_right]; rfl

theorem bd {s : Side} {x : ℝ} (hx : x ∈ s.ray) : f x ∈ seen S A t ∨ ((f x).im = 0 ∧ 0 < s.sign * ((f x).re - r)) := by
  rcases h.hull.bd s x hx with h1 | ⟨v, hv, h1⟩
  · exact Or.inl ((h.mem_iff (real_mem x)).2 h1)
  · rw [h.real_iff] at h1
    refine Or.inr ⟨by rw [h1, Complex.ofReal_im], ?_⟩
    rw [h1, Complex.ofReal_re, add_sub_cancel_right]; exact hv

omit h in
theorem closed : IsClosed (seen S A t) := N59_1Fin.Pos.closed

/-- The chart is a slit. -/
theorem slit0 : Slit r (seen S A t) (f 0) f θ where
  plate := h.plate
  closed := closed
  disj z hz hm := (h.hull.up ⟨z, hz, rfl⟩).2 ((h.mem_iff (show (0 : ℝ) ≤ z.im from le_of_lt hz)).1 hm)
  tip := rfl
  mem := by
    have h0 : (0 : ℂ) ∈ Hbar := by show (0 : ℝ) ≤ (0 : ℂ).im; simp
    rw [h.mem_iff h0]; exact h.hull.tip
  bd s x hx := h.bd hx
  flat x hx hn := by
    obtain ⟨e, he⟩ : ∃ e : Side, x ∈ e.ray := by
      rcases N59_1Fin.side_cases .right hx with h1 | ⟨s, h1, -⟩
      exacts [⟨_, h1⟩, ⟨_, h1⟩]
    have hc : ContinuousAt (fun v : ℝ => f v) x := (h.plate.cont.comp_continuous Complex.continuous_ofReal real_mem).continuousAt
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (hc.eventually (closed.isOpen_compl.mem_nhds hn))
    have h2 : ∀ v : ℝ, |v - x| < ε → v ∈ e.ray → (f v).im = 0 := fun v hv hve =>
      ((h.bd hve).resolve_left (h1 (by rw [mem_ball, Real.dist_eq]; exact hv))).1
    refine N59_1Fin.flat_of_tame h.plate (h.tame e) (c := max 0 (e.sign * x - ε)) (max_lt he (by linarith)) fun v hv => ?_
    have hve : v ∈ e.ray := (le_max_left _ _).trans_lt hv
    rcases lt_or_ge (e.sign * x) (e.sign * v) with h3 | h3
    · obtain ⟨u, hu⟩ : ∃ u : ℝ, F (realPt x) = realPt u := by
        rcases h.hull.bd e x he with h4 | ⟨u, -, h4⟩
        · exact absurd ((h.mem_iff (real_mem x)).2 h4) hn
        · exact ⟨u, h4⟩
      obtain ⟨u', h5, -, -⟩ := h.hull.mono e x he v h3 u hu (hu ▸ fun h4 => hn ((h.mem_iff (real_mem x)).2 h4))
      rw [h.real_iff.1 h5, Complex.ofReal_im]
    · refine h2 v ?_ hve
      have h4 : |v - x| = |e.sign * v - e.sign * x| := by
        rw [← mul_sub, abs_mul]
        cases e <;> simp [Side.sign]
      rw [h4, abs_lt]
      have := (le_max_right 0 (e.sign * x - ε)).trans_lt hv
      constructor <;> linarith

theorem at_zero : A.run t = pt (f 0) := by
  rw [h.run, ← h.eq 0 (by show (0 : ℝ) ≤ (0 : ℂ).im; simp)]

theorem slit : Slit r (seen S A t) (value (A.run t)) f θ := by
  rw [h.at_zero]; exact h.slit0

/-- The chart at a real point, when all real points after the tip are free. -/
theorem tip (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) (hf : ∀ x ∈ σ.ray, F (realPt x) ∉ T) : Tip r σ (seen S A t) y f θ := by
  have h1 := h.slit
  rw [hy] at h1
  exact ⟨h1, hσ, fun x hx hm => hf x hx ((h.mem_iff (real_mem x)).1 hm)⟩

/-- **The reading of the data just after the tip**, for a walk with the angle `α`. -/
theorem near (hk : 0 < k) (ht : Tip r σ (seen S A t) y f θ) {α : ℝ} {P : ℝ → Prop} (hP : P ((turnW k w (α - l)).cum σ 0)) : Near b k α σ y P := by
  obtain ⟨T₀, hT, hv⟩ := h.vis
  set v := turnW k w (α - l) with hvd
  have hvo : v.ordered := N42_1Fin.turnW_ordered h.ord _
  obtain ⟨ε, hε, h1⟩ := N59_1Fin.Pos.small_ray v (hT.union (N7_1H.finite_marks v)) σ
  have h2 : 0 < N59_1Fin.pos σ f y (ε / 2) := ht.pos_pos (by linarith)
  refine eventually_nhdsWithin_iff.2 ?_
  have h3 : ∀ᶠ x : ℝ in 𝓝 y, σ.sign * (x - y) < N59_1Fin.pos σ f y (ε / 2) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.eventually (gt_mem_nhds (by simpa using h2))
  filter_upwards [h3] with x hx hx0
  obtain ⟨s, hs, hsx⟩ := ht.pos_surj hx0
  have hse : s < ε / 2 := by
    by_contra hc
    have := ht.pos_mono (by linarith : (0 : ℝ) ≤ ε / 2) (not_lt.1 hc)
    linarith
  obtain ⟨h4, h5⟩ := h1 s ⟨hs, by linarith⟩
  rw [mem_union, not_or] at h5
  have hr := N59_1Fin.ray_of σ hs
  have h6 : f ((σ.sign * s : ℝ) : ℂ) = x := by
    rw [N59_1Fin.real_of (ht.im_ray hr)]
    congr 1
    have h7 : σ.sign * ((f ((σ.sign * s : ℝ) : ℂ)).re - y) = σ.sign * (x - y) := hsx
    have h8 := congrArg (σ.sign * ·) h7
    simp only [N59_1Fin.of_ray] at h8
    linarith
  have h7 : F (realPt (σ.sign * s)) = realPt (x - r) := h.real_iff.2 (by rw [h6, sub_add_cancel])
  have h8 := hv σ _ hr h5.1 _ h7 fun hm => ht.free _ hr ((h.mem_iff (real_mem _)).2 (by
    show F (realPt _) ∈ _
    rw [h7]; exact hm))
  rw [sub_add_cancel] at h8
  have h10 : b.reading k α σ x = v.cum σ |σ.sign * s| := by
    rw [N42_1Fin.cum_heights hk hvo hr h5.2, hvd, N42_1Fin.turnW_heights hk _ _ (N7_2Fin.ray_ne hr)]
    unfold Steps.reading
    rw [← h8]
    ring_nf
  have h11 : |σ.sign * s| = s := by
    rw [abs_mul, abs_of_pos hs]; cases σ <;> simp [Side.sign]
  rw [h10, h11, h4]
  exact hP

/-- The marks at free points are changes of the data. -/
theorem marks {x : ℝ} (hx : x ∈ w.marks) (h0 : x ≠ 0) (hn : f x ∉ seen S A t) : (f x).re ∈ b.changes := by
  obtain ⟨s, hs⟩ := N19_2.exists_side h0
  have h1 : F (realPt x) ∉ T := fun hm => hn ((h.mem_iff (real_mem x)).2 hm)
  obtain ⟨v, -, hv⟩ := (h.hull.bd s x hs).resolve_left h1
  rw [h.real_iff.1 hv, Complex.ofReal_re]
  exact h.mrk s x hs hx v hv (hv ▸ h1)

end Pos0

end IGBlueprint.Lib.N65_4Fin
