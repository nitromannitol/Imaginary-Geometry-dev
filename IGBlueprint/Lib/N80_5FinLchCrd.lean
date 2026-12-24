import IGBlueprint.Lib.N30_4FinSMeB
import IGBlueprint.Lib.N80_5FinGltHgt

/-!
# Node 80.5, `LiftChoice`: the coordinate of a ray at a random time and a random point

`measurable_coord`: the disk coordinate of a random exterior point at a random time is measurable. The chart is jointly measurable
(`N30_4FinSMe.measurable_chart_point`) and injective, so its graph map is a measurable embedding.
`measurable_qIm`: the imaginary part of the logarithm of `z j(z) / e^t` at a random point is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_5FinLch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_3 (GoodRay puncDisc jCoord_chart chart_jCoord jCoord_mem)

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {e : Ω → PlaneRay} {s : Ω → ℝ} {z : Ω → ℂ}

section
variable (he : Measurable e) (hc : ∀ ω, e ω ∈ N20_0.planeCont) (hs : Measurable s) (hg : ∀ ω, GoodRay (e ω))
  (hf : ∀ ω, reciprocalDisk ((e ω).trace (s ω)) (s ω) ((e ω).inv (s ω))) (hz : Measurable z) (hzE : ∀ ω, z ω ∈ (e ω).exterior (s ω))
include he hc hs hg hf hz hzE

theorem measurable_coord : Measurable fun ω => (e ω).jCoord (s ω) (z ω) := by
  let T := {w : ℂ // w ∈ (puncDisc : Set ℂ)}
  have hT : StandardBorelSpace T := puncDisc.isOpen.measurableSet.standardBorel
  set c : Ω × T → ℂ := fun q => localCoord ((e q.1).inv (s q.1)) q.2.1 with hcdef
  have hcm : Measurable c := (N30_4FinSMe.measurable_chart_point (default : Seed) (e := fun q : Ω × T => e q.1) (s := fun q => s q.1) (he.comp measurable_fst)
    (fun q => hc q.1) (hs.comp measurable_fst) (fun q => hg q.1) (fun q => hf q.1) (w := fun q => q.2.1)
    (measurable_subtype_coe.comp measurable_snd) fun q => q.2.2).1
  have hΦ : MeasurableEmbedding fun q : Ω × T => (q.1, c q) := by
    refine (measurable_fst.prodMk hcm).measurableEmbedding ?_
    rintro ⟨ω, w⟩ ⟨ω', w'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain rfl : ω = ω' := h1
    have h3 := jCoord_chart (hf ω) w.2
    have h4 := jCoord_chart (hf ω) w'.2
    have h5 : w.1 = w'.1 := h3.symm.trans ((congrArg ((e ω).jCoord (s ω)) h2).trans h4)
    rw [Subtype.ext h5]
  have h1 : Measurable fun ω => ((ω, ⟨(e ω).jCoord (s ω) (z ω), jCoord_mem (hf ω) (hzE ω)⟩) : Ω × T) := by
    rw [← hΦ.measurable_comp_iff]
    refine (congrArg Measurable (funext fun ω => ?_)).mp (measurable_id.prodMk hz)
    exact Prod.ext rfl (chart_jCoord (hf ω) (hzE ω)).symm
  exact measurable_subtype_coe.comp (measurable_snd.comp h1)

theorem measurable_term (p : Seed) : Measurable fun ω => (e ω).chartTerm p (s ω) (z ω) := by
  have h := (N30_4FinSMe.measurable_chart_point p he hc hs hg hf (measurable_coord he hc hs hg hf hz hzE) fun ω => jCoord_mem (hf ω) (hzE ω)).2
  refine (congrArg Measurable (funext fun ω => ?_)).mp h
  exact congrArg _ (chart_jCoord (hf ω) (hzE ω))

/-- **The height of the coordinate at infinity** at a random time and point. -/
theorem measurable_qIm : Measurable fun ω => (N80_5FinGlt.qLog (e ω) (s ω) (z ω)).im := by
  have h1 := measurable_term he hc hs hg hf hz hzE ⟨1, 0, 0⟩
  have h2 := measurable_term he hc hs hg hf hz hzE ⟨1, 1, 0⟩
  have h3 := (h2.sub h1).div_const ((⟨1, 1, 0⟩ : Seed).a - (⟨1, 0, 0⟩ : Seed).a)
  have hne : (⟨1, 1, 0⟩ : Seed).a - (⟨1, 0, 0⟩ : Seed).a ≠ 0 := by
    have hl : 0 < lam 1 := by unfold lam InteractingSLE.sleLambda; positivity
    have hf : 0 < fullTurn := Real.two_pi_pos
    have h4 : (⟨1, 1, 0⟩ : Seed).a - (⟨1, 0, 0⟩ : Seed).a = lam 1 / fullTurn := by
      simp only [Seed.a, Seed.A, Seed.r, Seed.σ]; ring
    rw [h4]; exact (div_pos hl hf).ne'
  refine (congrArg Measurable (funext fun ω => ?_)).mp h3
  rw [div_eq_iff hne]
  show (e ω).chartTerm _ _ _ - (e ω).chartTerm _ _ _ = _
  unfold PlaneRay.chartTerm N80_5FinGlt.qLog Seed.σ
  ring

end

end IGBlueprint.Lib.N80_5FinLch
