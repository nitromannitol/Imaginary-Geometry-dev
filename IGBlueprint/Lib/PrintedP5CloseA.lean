import IGBlueprint.Lib.PrintedP5StopRead
import IGBlueprint.Lib.PrintedP5HeightExists
import IGBlueprint.Lib.PrintedP5HeightMean

/-!
# IG IV, Theorem 1.7, part A: the core for one line

One line, stopped at any positive stopping time of its own past: the strong form (`OffStopRead`, the law given the
stopped line and an integer) and the core (`OffStopCore`, the law given the stopped line alone).

* the height of the line: `exists_height_of_banks`;
* the mean off the stopped line is read from the stopped line and its height: `mean_of_height`;
* both together give the strong form: `offStopRead_of_heights`;
* averaging over the integer gives the core: `offStopCore_of_read`.

One hypothesis is taken here besides those of the printed theorem: `h3`, the values of the mean of a stopped ray at its
banks (`RayBanks`), for every plane version of the rays. `PrintedP5Law` proves it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

variable {b : Background} {p : Seed}

/-- **The strong form for one line**, given the bank values of the stopped rays. -/
theorem offStopRead_of_banks (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h3 : ∀ (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay), PlaneVersion (sd p.q) F →
      RayBanks b p ⟨hp.1, hk⟩ hG F)
    (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U) (v : ℝ) : OffStopRead b p u v :=
  offStopRead_of_heights hb hp hk h0 hu (fun _ hF => exists_height_of_banks hb hp hk h3 h0 hu hF)
    fun _ _ _ hF hN _ _ hT hM _ hq => mean_of_height hb hp hk h0 hu hF hN hT hM hq

/-- **The core for one line**, in a proper domain and in the plane with the field known modulo `2πχ`, given the bank
values of the stopped rays. -/
theorem offStopCore_of_banks (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h3 : ∀ (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay), PlaneVersion (sd p.q) F →
      RayBanks b p ⟨hp.1, hk⟩ hG F)
    (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U) (v : ℝ) : OffStopCore b p u v :=
  offStopCore_of_read b p u v (offStopRead_of_banks hb hp hk h3 h0 hu v)

end IGBlueprint.PrintedP5
