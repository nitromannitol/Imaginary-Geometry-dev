import IGBlueprint.Lib.N79_1CmnInnMea
import IGBlueprint.Lib.N80_3FinGrwTop
import IGBlueprint.Lib.N24_1FinFib

/-!
# Node 79.1, `InnerEdge`: the two disks of one cut on the path

`ref_good`: the almost sure facts about the radial path of the reference. `chart_rel`: for a cut `J` on the path, the exterior disk
of the first stub is reached from the exterior disk of the new stub by the inverse radial map of time `lag I J`.
These are the first steps of `PullStep` and `ShiftStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.QMarkov IGBlueprint.QLines
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1CmnInn

open N79_1Cmn

variable {p : PairParameters} {I J : AnnularCut} {x : ℝ} {r : Radial}

theorem rho_gt (hp : p.good) : -2 < p.ρ := by
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have := div_pos hr hl
  have e : p.ρ = p.r / lam p.q - 2 := by
    unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
  rw [e]; linarith

/-- The radial path of the reference: it starts at the driver, solves its equation, and is generated at all restarts. -/
theorem ref_good (hp : p.good) (hI : I.marked) (hs : I.separated) : ∀ᵐ r ∂radial p.q 0 (refWord p I),
    r.W 0 = (refRay I).w I.time ∧ N23_1Fin.AllGen r.W ∧ ∃ B, r.solves p.q 0 (refWord p I) B := by
  have ha := ref_ordered p I hp hI hs (tipRead hI)
  have hk : ¬(refWord p I).killed := by
    have hz : ∀ z, -2 < (refWord p I).atGap z := fun z => by
      have e : (refWord p I).atGap z = if (refWord p I).gap (0 : Fin 1) = z then p.ρ else 0 := Fin.sum_univ_one _
      rw [e]; split_ifs
      · exact rho_gt hp
      · norm_num
    rintro (h | h) <;> exact absurd h (not_le.2 (hz _))
  have hx : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := ha.2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rwa [e] at h
  filter_upwards [N24_1Fin.ae_solves (μ := 0) hp.1.1 ha hk, N79_1RefTail.ae_allGen_reciprocal (μ := 0) hp.1.1 (rho_gt hp) hx]
    with r h1 h2
  exact ⟨h1.2.1, h2, h1.2.2⟩

/-- The glued ray, continued from the first cut, is the radial path. -/
theorem inward_eq (h0 : r.W 0 = (refRay I).w I.time) : ((gluedRay I r).inward I.time).W = r.W := by
  have h1 : (gluedRay I r).U I.time = (refRay I).U I.time := ite_eq_left le_rfl
  have h2 : (gluedRay I r).w I.time = (refRay I).w I.time := by unfold PlaneRay.w; rw [h1]
  funext t
  show (gluedRay I r).w I.time - ((gluedRay I r).U (I.time + t) - (gluedRay I r).U I.time) = r.W t
  rw [h2, h1]
  have h3 : (gluedRay I r).U (I.time + t) = (refRay I).U I.time - (r.W t - r.W 0) := by
    show glued I r (I.time + t) = _
    unfold glued
    split_ifs with h
    · have h4 : t = 0 := le_antisymm (by have : (t : ℝ) ≤ 0 := by linarith
                                         exact_mod_cast this) zero_le
      rw [h4]; simp
    · rw [add_sub_cancel_left, Real.toNNReal_coe]
  rw [h3, h0]; ring

/-- On a cut the chart is the exterior coordinate of every ray through its stub. -/
theorem inChart_ray (hJ : J.marked) {e : PlaneRay} (he : e.generated) (h : J.stub = e.prefixTo J.time) :
    N79_1Cmn.inChart J = e.jCoord J.time := by
  obtain ⟨-, h2, -⟩ := N80_3Fin.Grw.same_end (ray_spec hJ).1 he ((ray_spec hJ).2.symm.trans h)
  show localCoord ((refRay J).j J.time) = localCoord (e.j J.time)
  rw [h2]

theorem lag_time (h : OnRay I x r J) : J.time = I.time + (lag I J : ℝ) := by
  obtain ⟨A, -, -, -, -, -, hg, -⟩ := h
  have h1 : I.time < J.time := hg.2.2.2.1
  unfold lag
  rw [Real.coe_toNNReal _ (by linarith)]; ring

/-- **The new window lies in the old one, and the inverse radial map joins the two disks.** -/
theorem chart_rel (hI : I.marked) (h0 : r.W 0 = (refRay I).w I.time) (h : OnRay I x r J) :
    points J.window ⊆ points I.window ∧ ∀ z ∈ points J.window, N79_1Cmn.inChart J z ∈ Metric.ball (0 : ℂ) 1 ∧
      N79_1Cmn.inChart I z = r.inv (lag I J) (N79_1Cmn.inChart J z) := by
  have hlag := lag_time h
  obtain ⟨A, -, -, -, -, -, hgr, hg, hsI, hsJ⟩ := h
  have hJ : J.marked := hgr.2.1
  have hfI := (cut_data hI hg hsI).1
  have hfJ := (cut_data hJ hg hsJ).1
  have hinI := inChart_ray hI hg hsI
  have hinJ := inChart_ray hJ hg hsJ
  have hstep := ((hg (I.time + lag I J)).2.2.2 I.time (by simp)).2.2.2 (lag I J) le_rfl
  have hW := inward_eq (I := I) h0
  have hsub : ∀ z ∈ points J.window, z ∈ (gluedRay I r).exterior J.time ∧ pt z ∈ J.outer.region := fun z hz => by
    obtain ⟨-, -, -, -, hreg, hO, -⟩ := cut_data hJ hg hsJ
    have h1 : pt z ∈ J.region := interior_subset (s := pt ⁻¹' J.region) hz
    rw [hreg] at h1
    exact ⟨h1.2, h1.1⟩
  have key : ∀ z ∈ points J.window, N79_1Cmn.inChart J z ∈ Metric.ball (0 : ℂ) 1 ∧ z ∈ (gluedRay I r).exterior I.time ∧
      N79_1Cmn.inChart I z = r.inv (lag I J) (N79_1Cmn.inChart J z) := fun z hz => by
    have hzJ := (hsub z hz).1
    set a := N79_1Cmn.inChart J z with ha
    have haP : a ∈ (N21_3.puncDisc : Set ℂ) := by rw [ha, hinJ]; exact N21_3.jCoord_mem hfJ hzJ
    have haz : N21_3.chart ((gluedRay I r).inv J.time) a = z := by rw [ha, hinJ]; exact N21_3.chart_jCoord hfJ hzJ
    have h1 : (gluedRay I r).inv J.time (pt a) = pt z := by rw [N21_3.chart_spec hfJ haP, haz]
    have h2 := hstep.2.2 a (subset_closure haP.1)
    rw [← hlag, h1] at h2
    change pt z = (gluedRay I r).inv I.time (pt (radialInv ((gluedRay I r).inward I.time).W (lag I J) a)) at h2
    rw [hW] at h2
    set b := r.inv (lag I J) a with hb
    have hgen := hstep.1
    rw [hW] at hgen
    have hbD : b ∈ D := by
      have h3 : b ∈ radialDomain r.W (lag I J) := hgen.2.2.1.mapsTo haP.1
      rw [hgen.2.2.2.2.2] at h3
      exact (connectedComponentIn_subset _ _ h3).1
    have hb0 : b ≠ 0 := fun h => by
      have h3 : pt z = (gluedRay I r).inv I.time (pt b) := h2
      rw [h, hfI.2.1] at h3
      exact OnePoint.coe_ne_infty z h3
    have hbP : b ∈ (N21_3.puncDisc : Set ℂ) := ⟨hbD, hb0⟩
    have h4 : N21_3.chart ((gluedRay I r).inv I.time) b = z :=
      OnePoint.coe_injective (by show pt _ = pt z; rw [← N21_3.chart_spec hfI hbP]; exact h2.symm)
    refine ⟨haP.1, ?_, ?_⟩
    · rw [← N21_3.exterior_eq hfI]; exact ⟨b, hbP, h4⟩
    · rw [hinI, ← h4]; exact N21_3.jCoord_chart hfI hbP
  refine ⟨fun z hz => ?_, fun z hz => ⟨(key z hz).1, (key z hz).2.2⟩⟩
  obtain ⟨-, -, -, -, hreg, hO, -⟩ := cut_data hI hg hsI
  have hdom : IsOpen ((gluedRay I r).domain I.time) := hfI.1.1.2.1.1
  show z ∈ interior (pt ⁻¹' I.region)
  rw [hreg]
  refine (((hO.inter hdom).preimage OnePoint.continuous_coe).interior_eq).symm ▸ ?_
  exact ⟨hgr.1 ▸ (hsub z hz).2, (key z hz).2.1⟩

end IGBlueprint.Lib.N79_1CmnInn
