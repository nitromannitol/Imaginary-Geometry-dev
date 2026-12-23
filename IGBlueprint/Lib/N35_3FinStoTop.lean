import IGBlueprint.Lib.N35_3FinStoHit
import IGBlueprint.Lib.N35_3FinChdFol
import IGBlueprint.S35Fusion

/-!
# Node 35.3: the common cuts are stops of the record of the other branch

`stop35`: the time at which the branch to `u` has covered the cut `p` of the branch to `v` is the first time at which the
clock of the branch to `v`, read from the branch to `u`, equals `p`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

namespace Sto

open Reb

/-- Two targets stay together at equal cuts of two curves. -/
theorem together_swap {v u : Sph} {c c' : Curve} {s t : ℝ} (he : c.part 0 s = c'.part 0 t)
    (h : availableTogether half v u c s) : availableTogether half u v c' t := by
  obtain ⟨h1, h2, A, h3, h4, h5⟩ := h
  rw [he] at h1 h2 h3
  exact ⟨h2, h1, A, h3, h5, h4⟩

end Sto

/-- The time of a common cut is one of countably many bounded stops of the record of the branch to `u`. -/
theorem stop35 : Stop35 := by
  intro K w hK hw v u hv hu hne hiv hiu p
  have hK0 : 0 < K := by linarith
  refine ⟨fun n r => Sto.stop (Reb.tgt u v) p n r.W, fun n => Sto.recordStop ?_ _ p n, ?_⟩
  · filter_upwards [(n35_2 K 0 0 (w.circular K u) hK0 hiu.1 (by rw [hiu.2.1]; linarith)).1,
      N24_1.ae_radial_solves_all (μ := 0/Real.sqrt K) hK0 hiu.1] with r h1 h2
    exact ⟨h1, h2.2.1⟩
  filter_upwards [Reb.good_ae hK hiv, Reb.good_ae hK hiu] with h h1 h2
  intro r r2 ha hs
  obtain ⟨s, hs, he⟩ := hs
  obtain ⟨a, -, hcut⟩ := cut_part35 h1.full hv p
  have hav := Sto.together_swap (hcut.trans he.symm) (available_of_dom35 h1.full hv hu ha hcut)
  obtain ⟨τ, hτ, hdom⟩ := cutParam35 r2 h2.full u v hu hv hne.symm s hs hav
  have hc : radialCut35 r v p = radialCut35 r2 u τ := he.symm.trans hτ
  obtain ⟨-, hclk, -⟩ := Reb.chain_of_cut h2.full h1.full hu hv hne.symm h2.cW h1.cW hdom hc
    (Reb.start_eq hu hv h2 h1)
  obtain ⟨n, hn⟩ := exists_nat_ge τ
  refine ⟨n, ?_⟩
  have hst : Sto.stop (Reb.tgt u v) p n r2.W = τ := Sto.stop_eq h2.cW hdom hclk hn
  show radialCut35 r2 u (Sto.stop (Reb.tgt u v) p n r2.W) = _
  rw [hst, hc]

end IGBlueprint.Lib.N35_3
