import IGBlueprint.Lib.N20_0StationaryLaw
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N20_2Mirror
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 74.0: conjugation of one stationary ray

`tip_conj`: two generated rays with opposite drivers have conjugate tips. `path_conj`: so their curves are conjugate. `gap_conj`: the
stationary gap for the noise `-B` and the drift `-μ` is `2π` minus the gap for `B` and `μ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N74_0Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.OneRad

theorem cis_inv (x : ℝ) : cis (-x) = (cis x)⁻¹ := by simp [cis,Complex.exp_neg]

/-- The finite tips are conjugate. -/
theorem finite_conj {U V : ℝ → ℝ} (hU : exteriorGenerated U) (hV : exteriorGenerated V) (h : ∀ t, cis (V t) = cis (-U t)) {s t : ℝ} :
    finiteExteriorTip V s t = conj (finiteExteriorTip U s t) := by
  let W := exteriorDriver U s
  have e : ∀ u : ℝ≥0, cis (exteriorDriver V s u) = cis (-W u) := fun u => by
    show cis (-V _) = cis (- -U _)
    rw [cis_inv,h,←cis_inv]
  have g1 : diskGenerated W (t-s).toNNReal := (hU s).2 _
  have g2 : diskGenerated (fun u => -W u) (t-s).toNNReal := (diskGenerated_prefix_of_cis fun u _ => e u).1 ((hV s).2 _)
  have e2 := (radial_geometry_prefix_of_cis (V := fun u => -W u) (T := (t-s).toNNReal) (fun u _ => e u) _ le_rfl).2.2.1
  have hc : cis (-V t) ∈ closure D := RadSew.mem_closure_D_cis _
  have e3 : conj (cis (-V t)) = cis (-U t) := by rw [←N20_2.cis_neg_eq_conj,neg_neg,h]
  unfold finiteExteriorTip finiteExterior
  rw [e2,N20_2.radialInv_neg g1 g2 hc,e3,map_mul,map_inv₀,Complex.conj_ofReal]

/-- **Opposite drivers have conjugate tips.** -/
theorem tip_conj {a b : PlaneRay} (ha : a.generated) (hb : b.generated) (h : ∀ t, cis (b.U t) = cis (-a.U t)) (t : ℝ) :
    b.η t = conj (a.η t) := by
  have key {e : PlaneRay} (he : e.generated) : Tendsto (fun n : ℕ => finiteExteriorTip e.U (-(n : ℝ)) t) atTop (𝓝 (e.η t)) := by
    have hU := (continuous_of_generated he).1
    have hE := exteriorGenerated_of_generated he
    obtain ⟨F,η,-,-,-,hlim,-⟩ := exists_exterior_tip_limit hU hE
    have hη : η = e.η := (exteriorTipM_eq hU hE hlim).symm.trans (exteriorTipM_eq_generated he)
    rw [←hη]
    exact (hlim t).tendsto_at (mem_Ici.2 le_rfl)
  refine tendsto_nhds_unique (key hb) ?_
  refine ((Complex.continuous_conj.tendsto _).comp (key ha)).congr fun n => ?_
  exact (finite_conj (exteriorGenerated_of_generated ha) (exteriorGenerated_of_generated hb) h).symm

theorem continuous_star : Continuous (atInfinity star) :=
  OnePoint.continuous_map Complex.continuous_conj (by
    rw [coclosedCompact_eq_cocompact]
    exact Complex.conjLIE.toHomeomorph.isClosedEmbedding.tendsto_cocompact)

/-- **Conjugate rays have conjugate curves.** -/
theorem path_conj {a b : PlaneRay} (ha : a.generated) (hi : Tendsto a.η atTop (Bornology.cobounded ℂ)) (h : ∀ t, b.η t = conj (a.η t)) :
    conjugateCurve a.path = b.path := by
  have hc : Continuous (N24_5.pathF a) := N24_5.continuous_pathF (N24_5.mem_regSet ha hi)
  rw [N24_5.path_eq_ofFun,N24_5.path_eq_ofFun]
  unfold conjugateCurve
  rw [N62_7Fin.map_ofFun hc.continuousOn (continuous_star.comp hc).continuousOn]
  congr 1
  funext t
  unfold N24_5.pathF
  split_ifs
  · show pt (conj 0) = pt 0
    rw [map_zero]
  · rw [h]; rfl
  · rfl

/-- **The gap of the opposite noise.** -/
theorem gap_conj {q ρ μ : ℝ} (hρ : -2 < ρ) {B G G' : ℝ → ℝ}
    (h : ∀ s : ℝ, GoodGap q ρ μ (G s) (fun u => B (s+u)-B s) fun u : ℝ≥0 => G (s+u))
    (h' : ∀ s : ℝ, GoodGap q ρ (-μ) (G' s) (fun u => -B (s+u) - -B s) fun u : ℝ≥0 => G' (s+u)) : G' = fun t => 2*π-G t := by
  have f1 : GapPullbackFamily q ρ (-μ) B (fun _ => G') := fun n s _ => by
    have := N20_0.gapEq_of_goodGap (h' s) (by simp)
    convert this using 2
    ring
  have f2 : GapPullbackFamily q ρ (-μ) B (fun _ t => 2*π-G t) := fun n s _ => by
    have := N20_0.gapEq_of_goodGap (N20_2.goodGap_reflect (h s)) (by simp)
    convert this using 2
    ring
  exact gapPullback_unique hρ f1 f2 (fun _ => tendsto_const_nhds) fun _ => tendsto_const_nhds

end IGBlueprint.Lib.N74_0Fin
