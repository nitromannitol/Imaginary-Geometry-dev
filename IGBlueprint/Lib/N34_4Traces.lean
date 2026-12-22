import IGBlueprint.LensFields
import IGBlueprint.S31NetsData
import IGBlueprint.S34CellsData
import IGBlueprint.Lib.N34_3_BranchEnds
import IGBlueprint.Lib.N34_3_SepRays
import IGBlueprint.Lib.N34_4RoomLines
import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.N29_1C

/-! 34.4 `orientation_band`, the hypothesis `htr`: almost surely the plane branch of an ordinary
sample starts at `z`, its trace is read from the lifted line, and the line is nice. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

theorem ae_sample_branch (k θ : ℝ) (hk : 0 < k) (hu : k < 4) (P : Measure Ω)
    [IsProbabilityMeasure P] (z : ℂ) (h : Ω → PlaneField) (L : Ω → Ray)
    (hl : ordinarySample P (.plane (period k)) k z θ h L) :
    ∀ᵐ x ∂P, (planeBranch z (L x)).start = pt z ∧
      (planeBranch z (L x)).trace = insert (pt z) (insert pole
        (range fun t => pt (Complex.exp (Ray.logPath ⊤ (L x) t) + z))) := by
  obtain ⟨hflow, -, hper⟩ := band_parameters k hk hu
  set p := Seed.flow k 0 0 with hpd
  have hgood : p.good := PlaneTurn.flow_good hflow
  have hq : p.q < 4 := hu
  have hsl : RaySample (.plane p.r) p P z θ h L := by rw [hper]; exact hl.2.2
  have hQ : ∀ᵐ e ∂p.rayLaw, e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧
      N29_1.LogProps e := by
    obtain ⟨F, hF⟩ := N24_5.exists_F hgood
    filter_upwards [hF, N29_1.ae_logProps hgood hq] with e he hg
    exact ⟨he.1, he.2.2.2.1, hg⟩
  filter_upwards [ae_sample hgood hsl hQ] with x ⟨e, hqe, i, hLx⟩
  have hbr : planeBranch z (L x) = planeBranch z e.sequence := by
    rw [hLx, ← PlaneTurn.sequence_addIndex, PlaneTurn.planeBranch_addIndex]
  obtain ⟨s0, -, tr, -⟩ := planeBranch_facts hqe.1 hqe.2.1 z
  refine ⟨by rw [hbr]; exact s0, ?_⟩
  rw [hbr, tr]
  congr 3
  funext t
  rw [hLx, N29_1.logPath_sequence hqe.2.2.toTipProps, exp_deck,
    N29_1.exp_tipLog (hqe.2.2.tip t) (hqe.2.2.ne t)]

/-- The branch of a deck turn of the ray has the same lifted trace. -/
lemma exp_logPath_addIndex (a : Ray) (n : ℤ) (t : ℝ) :
    Complex.exp (Ray.logPath ⊤ (Ray.addIndex a n) t) = Complex.exp (Ray.logPath ⊤ a t) := by
  rw [N27_1.TurnShift.logPath_addIndex ⊤ a n t, exp_deck]

/-- **htr** of `orientation_of_walk`. -/
theorem ae_traces (k : ℝ) (hk : 0 < k) (hu : k < 4) (P : Measure Ω)
    [IsProbabilityMeasure P] (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P, (planeBranch z (L x)).trace = insert (pt z) (insert pole
        (range fun t => pt (Complex.exp (Ray.logPath ⊤ (L x).ground t) + z))) ∧
      (planeBranch z (R x)).trace = insert (pt z) (insert pole
        (range fun t => pt (Complex.exp (Ray.logPath ⊤ ((L x).companion (R x)) t) + z))) := by
  filter_upwards [ae_sample_branch k (π/2) hk hu P z h L hl,
    ae_sample_branch k (-π/2) hk hu P z h R hr] with x hL hR
  refine ⟨?_, ?_⟩
  · rw [hL.2]
    congr 3
    funext t
    rw [show (L x).ground = Ray.addIndex (L x) (L x).groundIndex from rfl, exp_logPath_addIndex]
  · rw [hR.2]
    congr 3
    funext t
    rw [show (L x).companion (R x) = Ray.addIndex (R x) (L x).groundIndex from rfl,
      exp_logPath_addIndex]

end IGBlueprint.Lib.N34_4
