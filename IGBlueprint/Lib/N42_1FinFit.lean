import IGBlueprint.Lib.N42_1FinGeo
import IGBlueprint.Lib.N7_1Heights

/-!
# Node 42.1: the word of the remaining domain

`Fit k b u f q w l`: the word `w` in the chart `f` of the domain that remains after `q` has the
original heights `b` at the visible points (with the angle `l` of the last piece added), a reading at
least `avoid k` for every angle of the plan `u` at the points of `q`, and its marks at visible points
are marks of `b`.

`Piece k v ζ c w'`: one more piece `c` with chart `ζ` started with the word `v`, and the word `w'`
after it. `Fit.step` composes the two.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

namespace Geo

variable {f ζ : SphereMap} {q c : Curve}

/-- A visible point of the composition is visible for both charts. -/
theorem vis_comp (h : Geo f q) (g : Geo ζ c)
    (hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ c.trace → f (realPt x) ∉ q.trace)
    {s : Side} {x y : ℝ} (hx : x ∈ s.ray) (he : (f ∘ ζ) (realPt x) = realPt y)
    (hn : realPt y ∉ (q.join (c.map f)).trace) : ∃ a ∈ s.ray, ζ (realPt x) = realPt a ∧
      realPt a ∉ c.trace ∧ f (realPt a) = realPt y ∧ realPt y ∉ q.trace := by
  rw [(h.append g.start g.sub g.simple g.inc hexp).2.2.1] at hn
  rcases g.bd s x hx with h1 | ⟨a, ha, h1⟩
  · exact absurd (Or.inr ⟨_, h1, he⟩) hn
  · have he' : f (realPt a) = realPt y := by rw [← h1]; exact he
    exact ⟨a, ha, h1, fun h2 => hn (Or.inr ⟨_, h2, he'⟩), he', fun h2 => hn (Or.inl h2)⟩

/-- A hidden point of the composition is hidden for one of the charts. -/
theorem hid_comp (h : Geo f q) (g : Geo ζ c)
    (hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ c.trace → f (realPt x) ∉ q.trace)
    {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hn : (f ∘ ζ) (realPt x) ∈ (q.join (c.map f)).trace) :
    ζ (realPt x) ∈ c.trace ∨ ∃ a ∈ s.ray, ζ (realPt x) = realPt a ∧ realPt a ∉ c.trace ∧
      f (realPt a) ∈ q.trace := by
  rw [(h.append g.start g.sub g.simple g.inc hexp).2.2.1] at hn
  by_cases h1 : ζ (realPt x) ∈ c.trace
  · exact Or.inl h1
  · rcases g.bd s x hx with h2 | ⟨a, ha, h2⟩
    · exact absurd h2 h1
    · rw [h2] at h1
      refine Or.inr ⟨a, ha, h2, h1, ?_⟩
      by_contra h3
      have h4 : (f ∘ ζ) (realPt x) = f (realPt a) := by rw [Function.comp_apply, h2]
      rw [h4] at hn
      rcases hn with hn | ⟨r, hr, he⟩
      · exact h3 hn
      · exact h1 (h.inj_seen (seen_of g.sub hexp hr)
          (Or.inr (Or.inr (Or.inr ⟨s, a, ha, rfl, h3⟩))) he ▸ hr)

/-- The visible points over a finite set are finitely many. -/
theorem finite_vis (g : Geo ζ c) {S : Set ℝ} (hS : S.Finite) :
    {x : ℝ | (∃ s : Side, x ∈ s.ray) ∧ ∃ y ∈ S, ζ (realPt x) = realPt y ∧ realPt y ∉ c.trace}.Finite := by
  refine Set.Finite.of_finite_image (f := fun x => (value (ζ (realPt x))).re) (hS.subset ?_) ?_
  · rintro _ ⟨x, ⟨-, y, hy, h1, -⟩, rfl⟩
    show (value (ζ (realPt x))).re ∈ S
    rw [h1]
    exact hy
  · rintro x ⟨⟨s, hs⟩, y, -, h1, h2⟩ x' ⟨⟨s', hs'⟩, y', -, h1', h2'⟩ he
    have he' : (value (ζ (realPt x))).re = (value (ζ (realPt x'))).re := he
    rw [h1, h1'] at he'
    have he2 : y = y' := he'
    subst he2
    exact realPt_inj (g.inj_seen (Or.inr (Or.inr (Or.inr ⟨s, x, hs, rfl, h1 ▸ h2⟩)))
      (Or.inr (Or.inr (Or.inr ⟨s', x', hs', rfl, h1' ▸ h2⟩))) (h1.trans h1'.symm))

end Geo

/-- The word with an angle added at the root. -/
def turnW (k : ℝ) (w : Word) (δ : ℝ) : Word :=
  ⟨(0, -(δ * chi k / lam k)) :: w.left, (0, δ * chi k / lam k) :: w.right⟩

theorem lam_pos {k : ℝ} (hk : 0 < k) : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)

theorem turnW_heights {k : ℝ} (hk : 0 < k) (w : Word) (δ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    (turnW k w δ).heights k x = w.heights k x + δ * chi k := by
  have hl : Real.pi / Real.sqrt k = lam k := rfl
  have h0 := (lam_pos hk).ne'
  rw [N7_1H.heights_eq, N7_1H.heights_eq, hl]
  rcases lt_or_gt_of_ne hx with h | h
  · simp only [h, ite_true, turnW, List.map_cons, List.sum_cons]
    field_simp
    ring
  · simp only [not_lt.2 h.le, h.le, ite_true, ite_false, turnW, List.map_cons, List.sum_cons]
    field_simp
    ring

theorem turnW_marks (k : ℝ) (w : Word) (δ : ℝ) : (turnW k w δ).marks = w.marks := by
  ext x
  rw [N7_1H.mem_marks, N7_1H.mem_marks]
  simp only [turnW, List.mem_cons]
  constructor
  · rintro (h | ⟨m, rfl | h, h'⟩ | ⟨m, rfl | h, h'⟩)
    exacts [Or.inl h, Or.inl h'.symm, Or.inr (Or.inl ⟨m, h, h'⟩), Or.inl h'.symm,
      Or.inr (Or.inr ⟨m, h, h'⟩)]
  · rintro (h | ⟨m, h, h'⟩ | ⟨m, h, h'⟩)
    exacts [Or.inl h, Or.inr (Or.inl ⟨m, Or.inr h, h'⟩), Or.inr (Or.inr ⟨m, Or.inr h, h'⟩)]

structure Fit (k : ℝ) (b : Steps) (u : BoundaryPlan) (f : SphereMap) (q : Curve) (w : Word)
    (l : ℝ) : Prop where
  geo : Geo f q
  ord : w.ordered
  vis : ∃ S : Set ℝ, S.Finite ∧ ∀ s : Side, ∀ x ∈ s.ray, x ∉ S → ∀ y, f (realPt x) = realPt y →
    realPt y ∉ q.trace → w.heights k x - l * chi k = b.value y
  flank : ∃ S : Set ℝ, S.Finite ∧ ∀ s : Side, ∀ x ∈ s.ray, x ∉ S → f (realPt x) ∈ q.trace →
    ∀ i ∈ u, avoid k ≤ -1 + s.sign * (w.heights k x + (i.θ - l) * chi k) / lam k
  mrk : ∀ s : Side, ∀ x ∈ s.ray, x ∈ w.marks → ∀ y, f (realPt x) = realPt y → realPt y ∉ q.trace →
    y ∈ b.changes

structure Piece (k : ℝ) (v : Word) (ζ : SphereMap) (c : Curve) (w' : Word) : Prop where
  geo : Geo ζ c
  ord : w'.ordered
  vis : ∃ S : Set ℝ, S.Finite ∧ ∀ s : Side, ∀ x ∈ s.ray, x ∉ S → ∀ y, ζ (realPt x) = realPt y →
    realPt y ∉ c.trace → w'.heights k x = v.heights k y
  flank : ∃ S : Set ℝ, S.Finite ∧ ∀ s : Side, ∀ x ∈ s.ray, x ∉ S → ζ (realPt x) ∈ c.trace →
    ∀ δ : ℝ, |δ| ≤ π → avoid k ≤ -1 + s.sign * (w'.heights k x + δ * chi k) / lam k
  mrk : ∀ s : Side, ∀ x ∈ s.ray, x ∈ w'.marks → ∀ y, ζ (realPt x) = realPt y → realPt y ∉ c.trace →
    y ∈ v.marks

/-- **One more piece.** -/
theorem Fit.step {k : ℝ} (hk : 0 < k) {b : Steps} {u : BoundaryPlan}
    (hu : ∀ i ∈ u, ∀ j ∈ u, |i.θ - j.θ| ≤ π) {f ζ : SphereMap} {q c : Curve} {w w' : Word} {l : ℝ}
    (h : Fit k b u f q w l) {i : BoundaryTurn} (hi : i ∈ u)
    (g : Piece k (turnW k w (i.θ - l)) ζ c w')
    (hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ c.trace → f (realPt x) ∉ q.trace) :
    Fit k b u (f ∘ ζ) (q.join (c.map f)) w' i.θ := by
  refine ⟨h.geo.comp g.geo hexp, g.ord, ?_, ?_, ?_⟩
  · obtain ⟨S, hS, h1⟩ := h.vis
    obtain ⟨S', hS', h2⟩ := g.vis
    refine ⟨_, hS'.union (g.geo.finite_vis hS), fun s x hx hn y he hy => ?_⟩
    obtain ⟨a, ha, a1, a2, a3, a4⟩ := h.geo.vis_comp g.geo hexp hx he hy
    rw [h2 s x hx (fun h' => hn (Or.inl h')) a a1 a2, turnW_heights hk _ _ (ray_ne ha),
      ← h1 s a ha (fun h' => hn (Or.inr ⟨⟨s, hx⟩, a, h', a1, a2⟩)) y a3 a4]
    ring
  · obtain ⟨S, hS, h1⟩ := h.flank
    obtain ⟨S', hS', h2⟩ := g.flank
    obtain ⟨S'', hS'', h3⟩ := g.vis
    refine ⟨_, (hS'.union hS'').union (g.geo.finite_vis hS), fun s x hx hn he j hj => ?_⟩
    rcases h.geo.hid_comp g.geo hexp hx he with a1 | ⟨a, ha, a1, a2, a3⟩
    · exact h2 s x hx (fun h' => hn (Or.inl (Or.inl h'))) a1 _ (hu j hj i hi)
    · have h4 := h1 s a ha (fun h' => hn (Or.inr ⟨⟨s, hx⟩, a, h', a1, a2⟩)) a3 j hj
      rw [h3 s x hx (fun h' => hn (Or.inl (Or.inr h'))) a a1 a2, turnW_heights hk _ _ (ray_ne ha)]
      convert h4 using 4
      ring
  · intro s x hx hm y he hy
    obtain ⟨a, ha, a1, a2, a3, a4⟩ := h.geo.vis_comp g.geo hexp hx he hy
    have h1 := g.mrk s x hx hm a a1 a2
    rw [turnW_marks] at h1
    exact h.mrk s a ha h1 y a3 a4

end IGBlueprint.Lib.N42_1Fin
