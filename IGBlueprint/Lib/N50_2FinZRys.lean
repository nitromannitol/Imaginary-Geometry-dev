import IGBlueprint.Lib.N50_2FinZSwg
import IGBlueprint.Lib.N34_5FinSamPin

/-!
# Node 50.2, step `LastStep`: the rays from close points are linked, and the open sides

`near_rys`: the rays from `p` are linked with the rays from almost all points of the filter, in both directions. `side_eq`, `side_bij`: the open
sides of a point of a world, and the gaps of its walls. `comp_map`: the components of a gap are the components of the side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Mat pos Nice)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_11Fin (line Alt properLine)
open IGBlueprint.Lib.N31_2Fin (Nets dy)
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N31_6Fin (turn exp_turn)
open IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (past_eq future_eq tr_closure split_left disj_sides cover_sides sideStep)

variable {k : ℝ} {p : ℂ} {S : Set ℂ} {e e' : ℂ → PlaneRay} {x y : PlaneRay} {c : Contour} {T : ℂ → ℝ} {𝒱 : Ultrafilter ℂ} {v : ℂ} {d : ℤ}

theorem low_bound {f : ℝ → ℂ} (hf : ProperLine f) (r : ℝ) : ∃ m : ℝ, ∀ t, r ≤ t → m ≤ (f t).re := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hf.hi.eventually_ge_atTop 0)
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := r) (b := max r b)).bddBelow_image (Complex.continuous_re.comp hf.cont).continuousOn
  refine ⟨min m 0, fun t ht => ?_⟩
  rcases le_total t (max r b) with h | h
  · exact (min_le_left _ _).trans (hm ⟨t, ⟨ht, h⟩, rfl⟩)
  · exact (min_le_right _ _).trans (hb t ((le_max_right _ _).trans h))

/-- **The rays from `p` and from the close points are linked.** -/
theorem near_rys (W : World k e e' S) (h𝒱 : (𝒱 : Filter ℂ) ≤ 𝓝 p) (hS : ∀ᶠ w in (𝒱 : Filter ℂ), w ∈ S) (hx : Rp x) (hy : Rp y)
    (Nx : Nb 𝒱 e p (pos x p)) (Ny : Nb 𝒱 e' p (pos y p)) :
    ∃ D, Alt x y D ∧ ∀ R : ℝ, ∀ᶠ w in (𝒱 : Filter ℂ), ∃ d', Alt (e w) (e' w) d' ∧ Rys x y (e w) (e' w) D d' (p - w) R ∧
      Rys (e w) (e' w) x y d' D (w - p) R := by
  have hT : ∀ᶠ w in (𝒱 : Filter ℂ), Two2 (e w) (e' w) := hS.mono fun w hw => World.two W hw
  have L := hx.lg Nx 0
  have L' := hy.lg Ny 0
  obtain ⟨D, hD, hb⟩ := exists_alt L L' hT
  have hA : Alt x y D := fun m => by
    have := hb m
    simp only [← line_eq_deck] at this
    exact ⟨this.1.1, this.2.1⟩
  refine ⟨D, hA, fun R => ?_⟩
  obtain ⟨r₀, -, h1⟩ := L.both L' R 0
  obtain ⟨m, hm⟩ := low_bound L.prop r₀
  obtain ⟨m', hm'⟩ := low_bound L'.prop r₀
  have hfar : ∀ m : ℝ, ∀ᶠ w in (𝒱 : Filter ℂ), 16 * ‖p - w‖ < Real.exp m := fun m => by
    have h2 : Tendsto (fun w : ℂ => 16 * ‖p - w‖) (𝓝 p) (𝓝 (16 * ‖p - p‖)) := by
      exact (continuous_const.mul (continuous_const.sub continuous_id).norm).tendsto p
    rw [sub_self, norm_zero, mul_zero] at h2
    exact h𝒱 (h2.eventually (gt_mem_nhds (Real.exp_pos m)))
  filter_upwards [h1, hD, hT, hfar m, hfar m'] with w ⟨n, n', k1, k2⟩ ⟨i, i', d', j1, j2, ha, he⟩ hw f1 f2
  obtain rfl := j1.uniq hw.nice ⟨_, _, k1⟩
  obtain rfl := j2.uniq hw.nice' ⟨_, _, k2⟩
  have nx := hx.nice Nx
  have ny := hy.nice Ny
  refine ⟨d', ha, ⟨nx, ny, hw.nice, hw.nice', hA, ha, i, i', r₀, r₀, k1, k2, he⟩, ?_⟩
  have := Rys.symm nx ny hw.nice hw.nice' hA ha ⟨i, i', r₀, r₀, k1, k2, he,
    fun t ht => lt_of_lt_of_le f1 (Real.exp_le_exp.2 (hm t ht)), fun t ht => lt_of_lt_of_le f2 (Real.exp_le_exp.2 (hm' t ht))⟩
  rwa [neg_sub] at this

/-- The open side of a time of the contour. -/
def sd (c : Contour) (t : ℝ) (s : Side) : Set ℂ := s.select (c.η '' Ici t)ᶜ (c.η '' Iic t)ᶜ

/-- **The open sides** are the complements of the closed future and the closed past. -/
theorem side_eq (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c T) (hv : v ∈ S) (s : Side) :
    points (c.openSide v s) = sd c (T v) s := by
  obtain ⟨d, hd⟩ := W.alt v hv
  have hS := dense_dy.mono hD
  have hK := tr_closure W hv hd
  have h := sideStep k e e' S W hD c T F v hv d hd
  have hcov := cover_sides W hv hd
  have hdis := disj_sides W hv hd
  cases s
  · show _ = (c.η '' Ici (T v))ᶜ
    rw [h.1, future_eq W hS F hv hd, (split_left (open_rt W hv d) (open_lf W hv d) hdis.symm ((union_comm _ _).trans hcov)
      (hK.trans inter_subset_right) (hK.trans inter_subset_left)).1, compl_compl]
  · show _ = (c.η '' Iic (T v))ᶜ
    rw [h.2.1, past_eq W hS F hv hd, (split_left (open_lf W hv d) (open_rt W hv d) hdis hcov
      (hK.trans inter_subset_left) (hK.trans inter_subset_right)).1, compl_compl]

/-- **The gap of the two walls** is mapped to the open side. -/
theorem side_bij (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c T) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) (s : Side) :
    BijOn (fun a => Complex.exp a + v) ((pr k (e v) (e' v) d 0 s).1.gapRegion (pr k (e v) (e' v) d 0 s).2) (sd c (T v) s) := by
  have nL := W.nL v hv
  have nR := W.nR v hv
  obtain ⟨o1, o2, o3⟩ := pr_ok (k := k) nL nR hd 0 s
  have hdk : N29_5Fin.Below (pr k (e v) (e' v) d 0 s).2.pos (deck 1 ∘ (pr k (e v) (e' v) d 0 s).1.pos) := by
    cases s
    · show N29_5Fin.Below (sheets _ _ _ _).pos (deck 1 ∘ (sheets _ _ _ _).pos)
      rw [N34_5Fin.sheet_pos nR, sheet_pos0 nL, ← line_shift, show -d + (0 + 1) = 1 - d by ring, add_zero]
      have := (below_alt hd nL nR (1 - d)).1
      rwa [sub_add_cancel] at this
    · show N29_5Fin.Below (sheets _ _ _ _).pos (deck 1 ∘ (sheets _ _ _ _).pos)
      rw [N34_5Fin.sheet_pos nR, sheet_pos0 nL, ← line_shift, show 1 + (-d + 0) = -d + 1 by ring]
      have := (below_alt hd nL nR (-d)).2
      rwa [neg_add_cancel] at this
  have hi := N40_4Fin.gap_injOn o1.line o3 hdk
  have hi' : InjOn (fun a => Complex.exp a + v) ((pr k (e v) (e' v) d 0 s).1.gapRegion (pr k (e v) (e' v) d 0 s).2) := fun a ha b hb h =>
    hi ha hb (add_right_cancel h)
  suffices hs : (fun a => Complex.exp a + v) '' ((pr k (e v) (e' v) d 0 s).1.gapRegion (pr k (e v) (e' v) d 0 s).2) = sd c (T v) s from
    hs ▸ hi'.bijOn_image
  have h := sideStep k e e' S W hD c T F v hv d hd
  rw [← side_eq W hD F hv s]
  cases s
  · rw [h.1]
    show _ '' (upSet (sheets _ _ _ _).pos ∩ downSet (sheets _ _ _ _).pos) = _
    rw [N34_5Fin.sheet_pos nR, sheet_pos0 nL, show -d + (0 + 1) = 0 + 1 - d by ring]; rfl
  · rw [h.2.1]
    show _ '' (upSet (sheets _ _ _ _).pos ∩ downSet (sheets _ _ _ _).pos) = _
    rw [N34_5Fin.sheet_pos nR, sheet_pos0 nL, add_zero]
    have h1 : ∀ m : ℤ, upSet (line (e' v) m) ∩ downSet (line (e v) (m + d)) = N34_5Fin.Bd e e' d v m := fun m => rfl
    have h2 := h1 (-d)
    have h3 := h1 (0 + 1 - d)
    rw [neg_add_cancel] at h2
    rw [sub_add_cancel] at h3
    unfold Rt
    rw [h2, h3]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨a + turn 1, ?_, by show Complex.exp (a + turn 1) + v = _; rw [exp_turn]⟩
      have := (N34_5Fin.bd_shift W hv (d := d) (n := -d) 1).2 ha
      rwa [show -d + 1 = 0 + 1 - d by ring] at this
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨a + turn (-1), ?_, by show Complex.exp (a + turn (-1)) + v = _; rw [exp_turn]⟩
      have := (N34_5Fin.bd_shift W hv (d := d) (n := 0 + 1 - d) (-1)).2 ha
      rwa [show 0 + 1 - d + -1 = -d by ring] at this

/-- **Components under an open bijection.** -/
theorem comp_map {φ : ℂ → ℂ} (hc : Continuous φ) (ho : IsOpenMap φ) {G V A : Set ℂ} (hG : IsOpen G) (hb : BijOn φ G V) (hA : IsComp G A) :
    IsComp V (φ '' A) := by
  have hAG := comp_sub hA
  have oA := comp_open hG hA
  obtain ⟨z, hz, rfl⟩ := hA
  have hzA := mem_connectedComponentIn hz
  refine ⟨φ z, hb.mapsTo hz, Subset.antisymm ((isPreconnected_connectedComponentIn.image _ hc.continuousOn).subset_connectedComponentIn
    ⟨z, hzA, rfl⟩ ((image_mono hAG).trans hb.image_eq.subset)) ?_⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (ho _ oA) ⟨_, mem_connectedComponentIn (hb.mapsTo hz), z, hzA, rfl⟩ ?_
  rintro w ⟨hw1, hw2⟩
  obtain ⟨b, hb', rfl⟩ := hb.surjOn (connectedComponentIn_subset _ _ hw2)
  obtain ⟨_, ⟨a, ha, rfl⟩, a', ha', e⟩ := mem_closure_iff.1 hw1 _ (ho _ (hG.connectedComponentIn (x := b))) ⟨b, mem_connectedComponentIn hb', rfl⟩
  obtain rfl := hb.injOn (hAG ha') (connectedComponentIn_subset _ _ ha) e
  refine ⟨b, ?_, rfl⟩
  rw [connectedComponentIn_eq ha', ← connectedComponentIn_eq ha]
  exact mem_connectedComponentIn hb'

theorem expc (v : ℂ) : Continuous fun a : ℂ => Complex.exp a + v := by fun_prop

theorem expo (v : ℂ) : IsOpenMap fun a : ℂ => Complex.exp a + v := (Homeomorph.addRight v).isOpenMap.comp Complex.isOpenMap_exp

end IGBlueprint.Lib.N50_2Fin.LastZ
