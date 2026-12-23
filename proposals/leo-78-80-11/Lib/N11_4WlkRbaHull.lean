import IGBlueprint.Lib.N11_4WlkRbaDom
import IGBlueprint.Lib.N11_4RflSet
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, `BaseStep`: the fixed hull

The hull of the redrawn case is larger than the one of the walk-free case: it holds everything which is joined to the box
in the window of `9L/2`, off a neighbourhood `O` of the cut. So it does not depend on the key, and each key can use it.

Copy of `N11_4RbaHull` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`. Changed: the arc `γ` of `Way`, the level `11/2 L` for `9/2 L`, and the clause `P ∩ K₁ ⊆ (Win J)ᶜ` as in `N11_4RchBase`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Wlk.Rba

open IGBlueprint.Lib.N11_4Rba

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

/-- The point of the box to which the end is joined. -/
def ctr (J : Junction) : Sph := (J.box .free).F.box.F ⟨1, 0⟩

/-- The fixed data: the domain and the hull, the neighbourhood `O` of the cut, and a set `R` which joins the end to the box. -/
structure Base (J : Junction) (P : Set Sph) (r₀ : ℝ) (K₁ U₀ S O R : Set Sph) : Prop where
  dom : FreeDomain J r₀ K₁ U₀ S
  win : S ⊆ J.e.near (-(6 * J.L))
  opn : IsOpen O
  cover : K₁ ⊆ O ∪ (J.e.near (-(11 / 2 * J.L)))ᶜ
  offP : Disjoint (closure O) P
  off6 : Disjoint (closure O) (J.e.near (6 * J.L))
  route : IsPreconnected R
  route_off : Disjoint (closure O) R
  route_near : R ⊆ J.e.near (-(4 * J.L))
  route_end : J.e.turn (pt 0) ∈ R
  route_ctr : ctr J ∈ R
  route_kinds : ∀ q ∈ R, q ∈ (J.box .free).F.box.area ∨ q ∈ J.e.near (7 * J.L) ∨
    ∃ k, k + 1 < (J.A.mid J.i).broad.n ∧ q ∈ (J.A.mid J.i).broad.patch k
  fill : ∀ E : Set Sph, IsPreconnected E → ctr J ∈ E → E ⊆ half → E ⊆ J.e.near (-(11 / 2 * J.L)) →
    Disjoint E (closure O) → E ⊆ S

/-- The box and its levels. -/
theorem area_near {J : Junction} (hJ : Fit J) {d : ℝ} (hd : 4 * J.L ≤ d) : (J.box .free).F.box.area ⊆ J.e.near (-d) := by
  have hL := hJ.pos
  have hbox := hJ.box
  have hval := hJ.vband
  show (J.mid J.i).box.area ⊆ _
  rw [hbox.box]
  exact fun p hp => near_sub _ (by linarith) (Front.band_near J.e hL (hval.1.2.2 hp) (hval.2.1 hp))

theorem area_half {J : Junction} (hJ : Fit J) : (J.box .free).F.box.area ⊆ half :=
  (hJ.box).valid.1.2.2

theorem area_off {J : Junction} (hJ : Fit J) {d : ℝ} (hd : J.L < d) :
    Disjoint (J.box .free).F.box.area (closure (J.e.near d)) := by
  have hL := hJ.pos
  have hbox := hJ.box
  have hval := hJ.vband
  show Disjoint (J.mid J.i).box.area _
  rw [hbox.box, disjoint_left]
  exact fun p hp h => N11_4Rfl.closure_near h (N11_4Rfl.band_bey (by linarith) (hval.2.1 hp))

theorem ctr_area (J : Junction) : ctr J ∈ (J.box .free).F.box.area :=
  ⟨_, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, rfl⟩

/-- **The fixed data exist**, and the closed set `P` meets the cut only outside the window. -/
theorem exists_base {J : Junction} (hJ : Fit J) (hd : Fed J) {P : Set Sph} {γ : Curve} (hP : IsClosed P)
    (hPb : Disjoint P (J.box .free).F.box.area) (hγ : Way J P γ) :
    ∃ (r₀ : ℝ) (K₁ U₀ S O R : Set Sph), Base J P r₀ K₁ U₀ S O R ∧ P ∩ K₁ ⊆ (Win J)ᶜ := by
  have hL := hJ.pos
  obtain ⟨r₀, K₁, U₀, S, D, hSw, hkind, R, hRS, hRc, hRn, hRe, hRb, hRk⟩ := domain_kinds hJ hd hγ
  have hPK : P ∩ K₁ ⊆ (Win J)ᶜ := by
    rintro p ⟨hp, hk⟩
    rcases hkind p hk with h | h | h
    exacts [h, absurd h (disjoint_left.1 hPb hp), absurd h (disjoint_left.1 hγ.off hp)]
  set G := J.e.near (-(11 / 2 * J.L)) with hG
  have hGc : closure G ⊆ J.e.near (-(6 * J.L)) := N11_4Fre.closure_near J.e (by linarith)
  -- the near part of the cut
  have hM : IsClosed (K₁ ∩ closure G) := D.closed.inter isClosed_closure
  have hMk : ∀ p ∈ K₁ ∩ closure G, p ∈ (J.box .free).F.box.area ∨ p ∈ γ.trace := fun p hp =>
    (hkind p hp.1).resolve_left fun h => h (near_sub _ (by linarith) (hGc hp.2))
  have hMQ : Disjoint (K₁ ∩ closure G) ((P ∪ closure (J.e.near (6 * J.L))) ∪ S) := by
    rw [disjoint_left]
    rintro p hp ((h | h) | h)
    · rcases hMk p hp with k | k
      exacts [disjoint_left.1 hPb h k, disjoint_left.1 hγ.off h k]
    · rcases hMk p hp with k | k
      · exact disjoint_left.1 (area_off hJ (by linarith)) k h
      · exact disjoint_left.1 hγ.stage k (closure_mono (near_sub _ (by linarith)) h)
    · exact disjoint_left.1 D.hull_off h hp.1
  obtain ⟨O, hO, hMO, hOQ⟩ := exists_room hM ((hP.union isClosed_closure).union D.hull.isClosed) hMQ
  have hOS : Disjoint (closure O) S := hOQ.mono_right subset_union_right
  have hcov : K₁ ⊆ O ∪ Gᶜ := fun p hp => by
    by_cases h : p ∈ G
    · exact Or.inl (hMO ⟨hp, subset_closure h⟩)
    · exact Or.inr h
  -- what is joined to the box
  have ha := ctr_area J
  set Y := (half ∩ G) \ closure O with hY
  have hcY : ctr J ∈ Y := ⟨⟨area_half hJ ha, area_near hJ (by linarith) ha⟩, fun h => disjoint_left.1 hOS h (hRS hRb)⟩
  set W := connectedComponentIn Y (ctr J) with hW
  have hWY : W ⊆ Y := connectedComponentIn_subset _ _
  have hWc : IsPreconnected W := isPreconnected_connectedComponentIn
  have hcW : ctr J ∈ W := mem_connectedComponentIn hcY
  have hWG : closure W ⊆ closure G := closure_mono fun p hp => (hWY hp).1.2
  have hWK : Disjoint (closure W) K₁ := by
    rw [disjoint_left]
    intro p hp hk
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 hp O hO (hMO ⟨hk, hWG hp⟩)
    exact (hWY hq').2 (subset_closure hq)
  have hc0 : ctr J ∈ U₀ := D.inner ⟨⟨1, 0⟩, ⟨⟨show (-1 : ℝ) < 1 by norm_num, show (1 : ℝ) < r₀ by linarith [D.range.1]⟩,
    show |(0 : ℝ)| < 8 / 5 by norm_num⟩, rfl⟩
  have hWU : closure W ∩ half ⊆ U₀ := by
    rintro p ⟨hp, hph⟩
    have h1 : IsPreconnected (insert p W) := hWc.subset_closure (subset_insert _ _) (insert_subset hp subset_closure)
    have h2 : insert p W ⊆ (halfᶜ ∪ K₁)ᶜ := by
      rintro q hq (h | h)
      · rcases hq with rfl | hq
        exacts [h hph, h (hWY hq).1.1]
      · exact disjoint_left.1 hWK (insert_subset hp subset_closure hq) h
    obtain ⟨z, hz, e⟩ := D.comp
    rw [e] at hc0 ⊢
    rw [connectedComponentIn_eq hc0]
    exact h1.subset_connectedComponentIn (Or.inr hcW) h2 (Or.inl rfl)
  refine ⟨r₀, K₁, U₀, S ∪ closure W, O, R, ⟨?_, union_subset hSw (hWG.trans hGc), hO, hcov,
    hOQ.mono_right (subset_union_left.trans subset_union_left),
    hOQ.mono_right ((subset_closure.trans subset_union_right).trans subset_union_left), hRc, hOS.mono_right hRS, hRn, hRe, hRb,
    hRk, fun E hE hc h1 h2 h3 => ?_⟩, hPK⟩
  · exact { D with
      hull := (D.hull.isClosed.union isClosed_closure).isCompact
      hull_half := union_subset D.hull_half (closure_mono fun p hp => (hWY hp).1.1)
      hull_off := disjoint_union_left.2 ⟨D.hull_off, hWK⟩
      hull_in := by
        rintro p ⟨h | h, hp⟩
        exacts [D.hull_in ⟨h, hp⟩, hWU ⟨h, hp⟩]
      base := Or.inl D.base
      crossing := D.crossing.trans subset_union_left
      outer := fun c h1 h2 h3 => (D.outer c h1 h2 h3).trans subset_union_left }
  · have h4 : E ⊆ Y := fun q hq => ⟨⟨h1 hq, h2 hq⟩, disjoint_left.1 h3 hq⟩
    have h5 : E ⊆ W := hE.subset_connectedComponentIn hc h4
    exact (h5.trans subset_closure).trans subset_union_right

end IGBlueprint.Lib.N11_4Wlk.Rba
