import IGBlueprint.Lib.N53_1FinCBnd
import IGBlueprint.Lib.N53_1FinCCts
import IGBlueprint.Lib.N53_1FinCRaw

/-!
# Node 53.1: step `BoundStep`

`passed_past`: the physical past at a label is the past of the path in the logarithmic plane at one time. `boundStep`: the step.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N40_3Fin (wl)

variable {K : ℝ} {G : HGraph} {p : Seed} {g : PlaneField} {S : ℝ → ℂ} {v : ℂ} {n j : ℤ}

/-- **The physical past at a label.** -/
theorem passed_past (hL : Lay K G p g S) (hv : v ≠ 0) (ho : Off p v (sectorWalls p (shift g (n * p.r))))
    (hj : deck j v.log ∈ sectorInterior p (sectorWalls p (shift g (n * p.r)))) :
    ∃ x, (passed G ⟨K, p, shift g (n * p.r), deck j v.log⟩).trace = Phy S x := by
  obtain ⟨t, ht, e⟩ := hL.on_path hv ho hj
  obtain ⟨g1, g2⟩ := fst_mem hL.cE ⟨t, ht, e⟩
  obtain ⟨g3, -⟩ := estp_inner g1 g2 hv
  refine ⟨N29_5Fin.lt (fst (estp S) (pt v)), ?_⟩
  rw [phy_eq, sig_lt g3]
  refine (congrArg Curve.trace (hL.past hv ho hj)).trans ?_
  rw [through_eq hL.cE ⟨t, ht, e⟩ (by rw [estp_zero]; exact fun h => OnePoint.infty_ne_coe _ h)]
  exact scale_trace hL.cE ⟨g3.1, g3.2.le⟩

/-- **Step `BoundStep`.** -/
theorem boundStep : BoundStep := by
  intro K G p v H hp hv
  have hd : ∀ᵐ x ∂wpField p.r, ∀ S, (∃ T φ, Run (wallLines p (sectorWalls p x.rep)).1 (wallLines p (sectorWalls p x.rep)).2 T (cel K G p x.rep) φ S) →
      ∀ y, (Bornology.IsBounded (pt ⁻¹' Zc (Phy S y)) ↔ p.r < 2 * lam p.q) := by
    rcases lt_or_ge p.r (2 * lam p.q) with h | h
    · filter_upwards [next_contacts hp h] with x a1 S ⟨T, φ, R⟩ y
      exact iff_of_true (bdd_of R (fun b => by obtain ⟨s, u, h1, h2⟩ := a1 b; exact ⟨s, u, h1, h2⟩) y) h
    · filter_upwards [next_free hp h] with x a1 S ⟨T, φ, R⟩ y
      exact iff_of_false (not_bdd R (fun s u => a1 s u) y) (not_lt.2 h)
  filter_upwards [fil_ae H hp, off_ae H.narrow hp hv, hd] with x a1 a2 a3 n j c hu
  obtain ⟨T, hT, hF⟩ := a1.fam H.narrow
  obtain ⟨φ, S, R⟩ := N48_6Fin.pathStep _ _ _ _ hF
  obtain ⟨h1, h2⟩ := a1.shf n
  obtain ⟨y, hy⟩ := passed_past (lay_of a1 hT R) hv (a2.1.shf h1 h2) hu
  rw [← a3 S ⟨T, φ, R⟩ y]
  have e : points (dom G c) = pt ⁻¹' Zc (Phy S y) := by
    show interior (pt ⁻¹' zeroComponent (passed G c).trace) = _
    rw [hy]; exact ((zc_open (phy_closed R y)).preimage OnePoint.continuous_coe).interior_eq
  rw [e]

end IGBlueprint.Lib.N53_1Fin
