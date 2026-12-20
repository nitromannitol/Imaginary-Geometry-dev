import IGBlueprint.Lib.N37_3MushParams
import IGBlueprint.Lib.N37_3GlueA

/-!
# Node 37.3: the exhaustion by sheared caps

* `closure_pt`: a finite point of the closed inside of a valid cap is in the open upper half or on
  its flat.
* `within_tCap`: a valid cap is within a sheared cap as soon as the inverse shear maps its closed
  inside into the open disk of the radius.
* `exists_params`: for a compact set of the closed upper half meeting the real line inside `[l, r]`,
  rational shear parameters do this, with the outer flat of the sheared nest inside `I`.
* **`exists_exhaust`**: every open real interval containing `0` has an exhaustion
  (`N37_3Ed.Exhaust`).
* `exists_graph_general`: hence the glued graph of N37_3GlueA exists for every valid `v`, with the
  trace and edge clauses (the kernel clause is not part of it).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N37_3Mu

open IGBlueprint IGBlueprint.Lib.N6_3Nest

/-- **Every valid cap with flat in `I` is within the inner cap of an admissible sheared nest.** -/
theorem exists_good_within {I : Set ℝ} (hI : IsOpen I) (hc : I.OrdConnected) {B : Cap}
    (hB : B.valid) (hBI : B.flat ⊆ I) :
    ∃ p : ℚ × ℚ × ℕ × ℕ, GoodM I p.1 p.2.1 p.2.2.1 ∧ B.within (pNest p).inner := by
  set K := closure (onSphere B.inside) with hKdef
  have hpole : pole ∉ K := hB.2.2.2.2.2.2.2
  have hsub : K ⊆ range pt := fun q hq => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (show q ≠ pole from fun h => hpole (h ▸ hq))
    exact ⟨z, hz⟩
  have hKe : pt '' (pt ⁻¹' K) = K := image_preimage_eq_of_subset hsub
  have hKc : IsCompact (pt ⁻¹' K) := by
    have hcl : IsClosed (pt '' (pt ⁻¹' K)) := by rw [hKe]; exact isClosed_closure
    exact (OnePoint.isClosed_image_coe.1 hcl).2
  have hlr : B.l ≤ B.r := (hB.1.trans hB.2.1).le
  obtain ⟨m, s, R, k, hg, hn⟩ := exists_params hKc hB.1 hB.2.1 (fun w hw => closure_pt hB hw) hI
    hc (hBI ⟨le_rfl, hlr⟩) (hBI ⟨hlr, le_rfl⟩)
  have hR : (0 : ℝ) < R := Nat.cast_pos.2 hg.2.1
  exact ⟨(m, s, R, k), hg, within_tCap hB (div_pos hg.1 hR) hR fun w hw => hn w hw⟩

open scoped Classical in
/-- The `j`-th admissible parameter (the fixed `p0` where the enumeration is not admissible). -/
def pickM (I : Set ℝ) (p0 : ℚ × ℚ × ℕ × ℕ) (j : ℕ) : ℚ × ℚ × ℕ × ℕ :=
  if GoodM I (Denumerable.ofNat (ℚ × ℚ × ℕ × ℕ) j).1 (Denumerable.ofNat (ℚ × ℚ × ℕ × ℕ) j).2.1
    (Denumerable.ofNat (ℚ × ℚ × ℕ × ℕ) j).2.2.1 then Denumerable.ofNat (ℚ × ℚ × ℕ × ℕ) j else p0

theorem pick_good {I : Set ℝ} {p0 : ℚ × ℚ × ℕ × ℕ} (hp0 : GoodM I p0.1 p0.2.1 p0.2.2.1) (j : ℕ) :
    GoodM I (pickM I p0 j).1 (pickM I p0 j).2.1 (pickM I p0 j).2.2.1 := by
  unfold pickM
  split_ifs with h
  exacts [h, hp0]

theorem exists_pick {I : Set ℝ} {p0 p : ℚ × ℚ × ℕ × ℕ} (hp : GoodM I p.1 p.2.1 p.2.2.1) :
    ∃ j, pickM I p0 j = p := by
  obtain ⟨j, hj⟩ : ∃ j, Denumerable.ofNat (ℚ × ℚ × ℕ × ℕ) j = p := ⟨_, Denumerable.ofNat_encode p⟩
  refine ⟨j, ?_⟩
  unfold pickM
  rw [hj, if_pos hp]

/-- **The exhaustion.** Every open real interval containing `0` is exhausted by sheared nests. -/
theorem exists_exhaust {I : Set ℝ} (hI : IsOpen I) (hc : I.OrdConnected) (h0 : (0 : ℝ) ∈ I) :
    Nonempty (N37_3Ed.Exhaust I) := by
  obtain ⟨p0, hp0⟩ : ∃ p : ℚ × ℚ × ℕ × ℕ, GoodM I p.1 p.2.1 p.2.2.1 := by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hI 0 h0
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 4 by positivity)
    refine ⟨(0, s, 1, 0), hs1, Nat.one_pos, by rw [Rat.cast_zero, abs_zero]; exact hs1, ?_⟩
    rintro x ⟨h1, h2⟩
    apply hb
    push_cast at h1 h2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  exact ⟨⟨fun j => pNest (pickM I p0 j), fun j => (pNest_valid (pick_good hp0 j)).1,
    fun j => (pNest_valid (pick_good hp0 j)).2, fun B hB hBI => by
      obtain ⟨p, hp, hw⟩ := exists_good_within hI hc hB hBI
      obtain ⟨j, hj⟩ := exists_pick (p0 := p0) hp
      exact ⟨j, by rw [hj]; exact hw⟩⟩⟩

open MeasureTheory in
/-- **The graph for general `v` without the kernel clause**: a measurable graph with the trace
clause almost surely and the edge clause on every nest with outer flat in `I`. -/
theorem exists_graph_general {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) :
    ∃ G' : HField → Stage, Measurable G' ∧ (∀ᵐ h ∂gffLaw hWin v, d.trace (G' h)) ∧
      ∀ N : Nest, N.valid → N.outer.flat ⊆ d.I → ∃ f, atOpening N d.k d.word f ∧
        ∀ᵐ h ∂gffLaw hWin v, d.edge (G' h) N.inner = f (restrictField N.middle.inside h) := by
  obtain ⟨E⟩ := exists_exhaust hd.2.1 hd.2.2.1 hd.2.2.2.1
  exact N37_3Ed.exists_graph_glue hd E

end IGBlueprint.Lib.N37_3Mu
