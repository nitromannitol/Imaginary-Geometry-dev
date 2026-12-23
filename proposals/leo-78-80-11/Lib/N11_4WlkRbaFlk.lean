import IGBlueprint.Lib.N11_4WlkRbaHull
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, `BaseStep`: the flanks against the fixed data

A flank with a shield is a path `G` from the end to the other end. Up to a time `s` it lies in the window of `4L`; after `s`
it stays below `6L` and off the set `R` which joins the end to the box.

Copy of `N11_4RbaFlk` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`. Changed: `exists_cut2` reads the flank from `Flanks.split` and `Seat`; before its own box the flank is in the window of `5L`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Wlk.Rba

open IGBlueprint.Lib.N11_4Rba

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N11_4Rdg IGBlueprint.Lib.N11_4Rfl

variable {J : Junction} {P : Set Sph} {r₀ : ℝ} {K₁ U₀ S O R : Set Sph} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- One flank with a shield, cut at the time when it is through its own box. -/
structure Cut2 (J : Junction) (P R : Set Sph) (T : Set Sph) (G : ℝ → Sph) (s : ℝ) : Prop where
  cont : ContinuousOn G (Icc 0 1)
  inj : InjOn G (Icc 0 1)
  im : G '' Icc 0 1 = T
  start : G 0 = J.e.turn (pt 0)
  fin : G 1 = J.e.turn pole
  s_mem : s ∈ Icc (0 : ℝ) 1
  near : ∀ u ∈ Icc 0 s, G u ∈ J.e.near (-(5 * J.L))
  inP : ∀ u ∈ Icc 0 s, G u ∈ P
  late : ∀ u ∈ Icc s 1, G u ∉ J.e.near (6 * J.L)
  off : ∀ u ∈ Icc s 1, G u ∉ R

theorem exists_cut2 (hJ : Fit J) {Z : Set Sph} (sP : Seat J P Z) (B : Base J P r₀ K₁ U₀ S O R)
    (F : Flanks J P Z x) {t : Side} (ht : J.e.wallValue (J.p.wall t) ≠ 0) :
    ∃ (G : ℝ → Sph) (s : ℝ), Cut2 J P R (flk J x t) G s := by
  have hL := hJ.pos
  obtain ⟨g, s, τ, h0, h1, h2, g1, g2, g3, -, g5, g6, g7, g8⟩ := F.split t ht
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨h0, h1.trans h2⟩
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, g u ∈ flk J x t := fun u hu => g3 ▸ mem_image_of_mem _ hu
  have hlate : ∀ u ∈ Icc s 1, g u ∉ J.e.near (6 * J.L) := fun u hu k => by
    rcases g8 u hu with h | h
    · exact disjoint_left.1 sP.c_near h (subset_closure k)
    · exact h (near_sub _ (by linarith) k)
  refine ⟨g, s, g1, g2, g3, g5, g6, hs, g7,
    fun u hu => F.facts.inP t ⟨hmem u ⟨hu.1, hu.2.trans hs.2⟩, near_sub _ (by linarith) (g7 u hu)⟩, hlate, fun u hu hR => ?_⟩
  have hZ := (g8 u hu).resolve_right fun k => k (near_sub _ (by linarith) (B.route_near hR))
  rcases B.route_kinds _ hR with h | h | ⟨k, hk, h⟩
  · exact disjoint_left.1 sP.c_area hZ h
  · exact hlate u hu (near_sub _ (by linarith) h)
  · exact disjoint_left.1 (sP.c_tube k hk) hZ (subset_closure h)

/-- The box lies in the region of the chord. -/
theorem area_region (hJ : Fit J) (hPb : Disjoint P (J.box .free).F.box.area) (hPh : halfᶜ ⊆ P) (ok : Chd J x r N₀ B₀)
    (F : FlankFacts J P x) : (J.box .free).F.box.area ⊆ (x.zoomed J .redraw).region := by
  have hL := hJ.pos
  have hoff : (J.box .free).F.box.area ⊆ (depCut J .redraw x)ᶜ := by
    rintro p hp ⟨q, hq | hq, rfl⟩
    · have h : depShift J .redraw x q ∈ halfᶜ := by
        rw [← depShift_compl_half J .redraw x]; exact mem_image_of_mem _ hq
      exact disjoint_left.1 hPb (hPh h) hp
    · obtain ⟨t, hq⟩ := mem_iUnion.1 hq
      exact disjoint_left.1 hPb (F.inP t ⟨mem_image_of_mem _ hq, area_near hJ (by linarith) hp⟩) hp
  have hc : IsPreconnected (J.box .free).F.box.area := by
    have hB : (J.box .free).F.box.valid := (hJ.box).valid.1
    refine IsPreconnected.image ?_ _ hB.1
    have e : EndBox.frame = {z : ℂ | z.re ∈ Icc (-4) 5 ∧ |z.im| ≤ 4} := rfl
    rw [e]
    exact (N11_4FrD.convex_box _ _ _).isPreconnected
  obtain ⟨p, hp, hpa⟩ := ok.meets
  obtain ⟨z, hz, e⟩ := comp_depCut ok
  rw [e] at hp ⊢
  rw [connectedComponentIn_eq hp]
  exact hc.subset_connectedComponentIn hpa hoff

end IGBlueprint.Lib.N11_4Wlk.Rba
