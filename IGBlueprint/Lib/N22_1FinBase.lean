import IGBlueprint.Lib.N22_1FinRelift
import IGBlueprint.Lib.N22_1FinKey
import IGBlueprint.Lib.N22_1FinBound
import IGBlueprint.Lib.N26_1FinRecover

/-!
# Node 22.1: the exit law made from the plane law

On the pasted law the integer `lvl` matches the proper field with the mean of the canonical ray.
The ray turned by this integer and stopped at the exit from `V`, with the proper field, has the law
`J` which satisfies the exit prescription. Here are the parts of the prescription which do not
involve stops: the path conditions, the absolute continuity of the local reading, and the
quasi-invariance of the law of the ray under turns (`Setup.transfer`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

/-- The data of the construction. -/
structure Setup (p : Seed) (ν : Measure (PlanePair p)) (m : ℂ → ℝ) (V O U : Window) (T : ℝ)
    (M₀ : PlanePair p → PlaneField) : Prop where
  hp : p.good
  hJ : PlanePrescription p ν
  hsnd : ν.map Prod.snd = wpField p.r
  hcan : ∀ᵐ x ∂ν, x.1.canonical
  hU : properData U m
  hOU : insideCompactly O U
  h0 : (0 : ℂ) ∈ points O
  hVO : insideCompactly V O
  h0V : (0 : ℂ) ∈ points V
  hT0 : 0 ≤ T
  hleave : ∀ᵐ x ∂ν, Leaves V x.1 ∧ x.1.exitTime V ≤ T
  base : StopData ν (fun _ => T) M₀ fun x => 0 - turn (x.1.U T)

theorem stop_const {p : Seed} {ν : Measure (PlanePair p)} (T : ℝ) :
    RecordStop (ν.map Prod.fst) PlaneRay.past fun _ => T := by
  refine ⟨aemeasurable_const, fun t => ?_⟩
  by_cases h : T ≤ t
  · exact ⟨univ, @MeasurableSet.univ _ (observed fun e : PlaneRay => e.past t),
      ae_of_all _ fun _ => by simp [h]⟩
  · exact ⟨∅, @MeasurableSet.empty _ (observed fun e : PlaneRay => e.past t),
      ae_of_all _ fun _ => by simp [h]⟩

theorem ac_map_ae {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P Q : Measure Ω}
    (h : Q ≪ P) {f : Ω → X} (hf : AEMeasurable f P) : Q.map f ≪ P.map f := by
  rw [Measure.map_congr hf.ae_eq_mk, Measure.map_congr (h.ae_le hf.ae_eq_mk)]
  exact h.map hf.measurable_mk

/-- The ray stopped at the exit from a window satisfies the path conditions. -/
theorem adm_exit {p : Seed} {V : Window} {a : PlaneRay} (hl : Leaves V a)
    (h1 : a.admissibleTo (a.exitTime V)) (h2 : p.ρ = 0 → a.passiveTo (a.exitTime V)) :
    Adm p V (a.exitRay V) := by
  have hsp : SamePast a (a.exitRay V) (a.exitTime V) := SamePast.absolute a _
  have hT := exitTime_congr hsp hl le_rfl
  have hl' := leaves_congr hsp hl le_rfl
  refine ⟨⟨hl'.1, hl'.2, ?_⟩, ?_, fun hρ => ?_⟩
  · show (a.exitRay V).absolute ((a.exitRay V).exitTime V) = a.exitRay V
    rw [hT]
    exact absolute_absolute a le_rfl
  · rw [hT]; exact hsp.admissibleTo h1
  · rw [hT]; exact hsp.passiveTo (h2 hρ)

theorem exitRay_addIndex (a : PlaneRay) (n : ℤ) (V : Window) :
    (a.addIndex n).exitRay V = (a.exitRay V).addIndex n := rfl

variable {p : Seed} {ν : Measure (PlanePair p)} {m : ℂ → ℝ} {V O U : Window} {T : ℝ}
  {M₀ : PlanePair p → PlaneField}

/-- the integer which matches the proper field with the canonical ray -/
def lvl (T : ℝ) (M₀ : PlanePair p → PlaneField) (x : PlanePair p × Fld U) : ℤ :=
  lev M₀ x + (0 - turn (x.1.1.U T))

/-- the turned ray stopped at the exit -/
def ray (V : Window) (T : ℝ) (M₀ : PlanePair p → PlaneField) (x : PlanePair p × Fld U) : PlaneRay :=
  (x.1.1.addIndex (lvl T M₀ x)).exitRay V

theorem stdAe_trip (hp : p.good) {Q : Measure (PlanePair p × Fld U)}
    (h : ∀ᵐ x ∂Q, x.1.1 ∈ Good) : StdAe Q := by
  have hr := r_pos hp
  have h1 : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have h2 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have h3 : StandardBorelSpace ((RayPath × PlaneField) × Fld U) := StandardBorelSpace.prod
  refine ⟨(RayPath × PlaneField) × Fld U, inferInstance, h3,
    fun x => ((rayCode x.1.1, x.1.2.rep), x.2),
    fun s => ((rayDecode s.1.1, reduceField p.r s.1.2), s.2), ?_, ?_, ?_⟩
  · exact ((measurable_rayCode.comp measurable_fst.fst).prodMk
      ((N21_2.measurable_rep hr).comp measurable_fst.snd)).prodMk measurable_snd
  · exact ((measurable_rayDecode.comp measurable_fst.fst).prodMk
      ((measurable_reduceField _).comp measurable_fst.snd)).prodMk measurable_snd
  · filter_upwards [h] with x hx
    exact Prod.ext (Prod.ext (rayDecode_rayCode hx) (N21_2Fin.reduce_rep hr _)) rfl

namespace Setup

variable (S : Setup p ν m V O U T M₀)
include S

abbrev Q (S : Setup p ν m V O U T M₀) : Measure (PlanePair p × Fld U) := paste ν S.hp S.hU O

theorem hO : (points O).Nonempty := ⟨0, S.h0⟩

theorem prob : IsProbabilityMeasure S.Q := paste_prob S.hp S.hJ S.hsnd S.hU S.hOU S.hO

theorem fst : S.Q.map Prod.fst ≪ ν := paste_fst S.hp S.hJ S.hsnd S.hU S.hOU S.hO

theorem ae_of_plane {R : PlanePair p → Prop} (h : ∀ᵐ x ∂ν, R x) : ∀ᵐ x ∂S.Q, R x.1 :=
  ae_of_ae_map measurable_fst.aemeasurable (S.fst.ae_le h)

theorem ae_good_plane : ∀ᵐ x ∂ν, x.1 ∈ Good :=
  ae_of_ae_map measurable_fst.aemeasurable (ae_good_fst S.hJ)

theorem std : StdAe S.Q := stdAe_trip S.hp (S.ae_of_plane S.ae_good_plane)

theorem lvl_eq {σ : PlaneRay → ℝ} {M n} (h : StopData ν σ M n) (hT : ∀ᵐ x ∂ν, σ x.1 ≤ T) :
    ∀ᵐ x ∂S.Q, lev M x + n x.1 = lvl T M₀ x := by
  filter_upwards [lev_spec S.hp S.hJ S.hsnd S.hU S.hOU S.hO S.h0 h,
    lev_spec S.hp S.hJ S.hsnd S.hU S.hOU S.hO S.h0 S.base,
    S.ae_of_plane (idx_const S.hp S.hJ h S.base hT)] with x h1 h2 h3
  obtain ⟨l, hl, hl', -⟩ := h1
  obtain ⟨l₀, hl₀, hl₀', -⟩ := h2
  have h4 : l = l₀ := by
    obtain ⟨k, hk⟩ := (nearTest_tsupport S.h0).exists
    have h5 := (hl _ hk).symm.trans (hl₀ _ hk)
    rw [mass_nearTest] at h5
    have h6 : p.r * ((l : ℝ) - l₀) = 0 := by linarith
    have h7 := (mul_eq_zero.1 h6).resolve_left (r_pos S.hp).ne'
    exact_mod_cast sub_eq_zero.1 h7
  unfold idx at h3
  beta_reduce at h3
  unfold lvl
  rw [hl', hl₀', h4]
  omega

theorem aem_lvl : AEMeasurable (lvl (U := U) T M₀) S.Q := by
  have h1 := aem_lev (U := U) S.hp S.hJ S.hsnd S.hU S.hOU S.hO S.base
  have h2 : Measurable fun x : PlanePair p × Fld U => 0 - turn (x.1.1.U T) :=
    (measurable_of_countable fun n : ℤ => 0 - n).comp
      ((measurable_turnAt T).comp measurable_fst.fst)
  exact (measurable_of_countable fun y : ℤ × ℤ => y.1 + y.2).comp_aemeasurable
    (h1.prodMk h2.aemeasurable)

/-- the measurable map into exit pairs -/
def pairMap (S : Setup p ν m V O U T M₀) (x : PlanePair p × Fld U) : ExitPair U :=
  (onGood (fun e => e.exitRay V) (x.1.1.addIndex (S.aem_lvl.mk _ x)), x.2)

theorem measurable_pairMap : Measurable S.pairMap :=
  ((measurable_onGood (measurable_exitRay V)).comp (measurable_addIndexP.comp
    (S.aem_lvl.measurable_mk.prodMk measurable_fst.fst))).prodMk measurable_snd

theorem pairMap_eq : ∀ᵐ x ∂S.Q, S.pairMap x = (ray V T M₀ x, x.2) := by
  filter_upwards [S.aem_lvl.ae_eq_mk, S.ae_of_plane S.ae_good_plane] with x h1 h2
  unfold pairMap ray
  rw [onGood_eq (N26_1Fin.good_addIndex h2 _), ← h1]

/-- **The exit law.** -/
def law (S : Setup p ν m V O U T M₀) : Measure (ExitPair U) := S.Q.map S.pairMap

theorem prob_law : IsProbabilityMeasure S.law :=
  have := S.prob
  (Measure.isProbabilityMeasure_map_iff S.measurable_pairMap.aemeasurable).2 this

theorem ae_adm_ray : ∀ᵐ x ∂S.Q, Adm p V (ray V T M₀ x) := by
  filter_upwards [S.ae_of_plane S.hleave, S.ae_of_plane S.hcan, S.ae_of_plane S.hJ.2.2.1]
    with x h1 h2 h3
  exact N26_1Fin.adm_addIndex (adm_exit h1.1 (h3.2 _) fun _ => (h2.2 _).2) _

theorem ae_good_law : ∀ᵐ y ∂S.law, y.1 ∈ Good := by
  refine (ae_map_iff S.measurable_pairMap.aemeasurable (measurable_fst measurableSet_good)).2 ?_
  filter_upwards [S.pairMap_eq, S.ae_adm_ray] with x h1 h2
  rw [h1]; exact h2.good

theorem std_law : StdAe S.law := stdAe_pair S.ae_good_law

theorem ae_law {R : ExitPair U → Prop} (h : ∀ᵐ x ∂S.Q, R (ray V T M₀ x, x.2)) :
    ∀ᵐ y ∂S.law, R y := by
  have := S.prob
  refine ae_map_of_ae' S.measurable_pairMap S.std S.std_law ?_
  filter_upwards [S.pairMap_eq, h] with x h1 h2
  rwa [h1]

theorem of_law {R : ExitPair U → Prop} (h : ∀ᵐ y ∂S.law, R y) :
    ∀ᵐ x ∂S.Q, R (ray V T M₀ x, x.2) := by
  filter_upwards [S.pairMap_eq, ae_of_ae_map S.measurable_pairMap.aemeasurable h] with x h1 h2
  rwa [← h1]

/-- **Properties of the exit law hold for every turn of the plane ray.** -/
theorem transfer (R : PlaneRay → Prop) (h : ∀ᵐ e ∂S.law.map Prod.fst, R e) :
    ∀ᵐ a ∂ν.map Prod.fst, ∀ j : ℤ, R ((a.addIndex j).exitRay V) := by
  have := S.prob
  have := S.hJ.1
  have h1 : ∀ᵐ x ∂S.Q, R (ray V T M₀ x) :=
    S.of_law (R := fun y => R y.1) (ae_of_ae_map measurable_fst.aemeasurable h)
  obtain ⟨ψ, hψ⟩ := N26_1Fin.exists_plateau (U := U) S.hOU.1 S.hOU.2
  obtain ⟨hψ1, hψ2, hψ3, W, -, hW, hψ4⟩ := hψ
  let θ : zsSub (U : Set ℂ) := ⟨ψ, hψ1, hψ2, hψ3⟩
  have hθ : ∀ z ∈ points O, θ.1 z = 1 := fun z hz => hψ4 (hW (subset_closure hz))
  have h2 : ∀ᵐ x ∂S.Q, ∀ i : ℤ, R ((x.1.1.addIndex (lvl T M₀ x + i)).exitRay V) := by
    refine ae_all_iff.2 fun i => ?_
    have h3 := (paste_shift S.hp S.hJ S.hsnd S.hU S.hOU S.hO θ hθ i).ae_le h1
    have hm : Measurable (Prod.map (id : PlanePair p → PlanePair p)
        fun h : Fld U => h + dirFld U θ (i * p.r)) :=
      measurable_id.prodMap (N25_2.measurable_add_fld _)
    filter_upwards [ae_of_ae_map hm.aemeasurable h3,
      lev_shift S.hp S.hJ S.hsnd S.hU S.hOU S.hO S.h0 S.base θ hθ i] with x h4 h5
    have h6 : lvl T M₀ (x.1, x.2 + dirFld U θ (i * p.r)) = lvl T M₀ x + i := by
      unfold lvl; rw [h5]; ring
    rw [← h6]; exact h4
  have h3 : ∀ᵐ x ∂S.Q, ∀ j : ℤ, R ((x.1.1.addIndex j).exitRay V) := h2.mono fun x hx j => by
    have := hx (j - lvl T M₀ x)
    rwa [add_sub_cancel] at this
  have hm : Measurable fun x : PlanePair p × Fld U => x.1.1 := measurable_fst.fst
  have hg : ∀ᵐ a ∂S.Q.map (fun x => x.1.1), a ∈ Good :=
    (ae_map_iff hm.aemeasurable measurableSet_good).2 (S.ae_of_plane S.ae_good_plane)
  have h4 : ∀ᵐ a ∂S.Q.map (fun x => x.1.1), ∀ j : ℤ, R ((a.addIndex j).exitRay V) :=
    ae_map_of_ae' hm S.std (stdAe_ray hg) (p := fun a => ∀ j : ℤ, R ((a.addIndex j).exitRay V)) h3
  have h5 : ν.map Prod.fst ≪ S.Q.map fun x => x.1.1 := by
    have h6 := (paste_fst' S.hp S.hJ S.hsnd S.hU S.hOU S.hO).map
      (measurable_fst (α := PlaneRay) (β := WPField p.r))
    rwa [Measure.map_map measurable_fst measurable_fst] at h6
  exact h5.ae_le h4

theorem gff_law : GFF S.law Prod.snd m := by
  have hml := locallyIntegrableOn_of_proper S.hU
  refine gff_map hml (N25_2.gff_gffLaw S.hU.1.2 hml) S.prob_law measurable_snd ?_
  have h1 : S.law.map Prod.snd = S.Q.map Prod.snd := by
    show (S.Q.map S.pairMap).map Prod.snd = _
    rw [Measure.map_map measurable_snd S.measurable_pairMap]; rfl
  rw [h1, show S.Q.map Prod.snd = gffLaw U m from
    paste_snd S.hp S.hJ S.hsnd S.hU S.hOU S.hO]
  exact Measure.map_id.symm

theorem noLift_ray {a : PlaneRay} (hl : Leaves V a) (n : ℤ) :
    ((a.addIndex n).exitRay V).noLift (((a.addIndex n).exitRay V).exitTime V) =
      a.noLift (a.exitTime V) := by
  have hT : (a.exitRay V).exitTime V = a.exitTime V :=
    exitTime_congr (SamePast.absolute a _) hl le_rfl
  have hT' : ((a.addIndex n).exitRay V).exitTime V = a.exitTime V := hT
  rw [hT']
  have h1 : fracTurn (a.U (a.exitTime V) + n * fullTurn) = fracTurn (a.U (a.exitTime V)) := by
    unfold fracTurn
    have h2 : cis (n * fullTurn) = 1 := (N21_1.cis_eq_one_iff _).2 ⟨n, by unfold fullTurn; ring⟩
    rw [N21_2.cis_add, h2, mul_one]
  unfold PlaneRay.noLift
  simp only [PlaneRay.mk.injEq]
  refine ⟨funext fun s => ?_, funext fun s => ?_, funext fun s => ?_⟩
  · show fracTurn (a.U (min (a.exitTime V) (a.exitTime V)) + n * fullTurn) +
      (a.U (min (a.exitTime V) (min s (a.exitTime V))) + n * fullTurn -
        (a.U (min (a.exitTime V) (a.exitTime V)) + n * fullTurn)) = _
    rw [min_self, h1, min_eq_right (min_le_right s _)]; ring
  · show a.X (min (a.exitTime V) (min (a.exitTime V) s)) = a.X (min (a.exitTime V) s)
    rw [min_eq_right (min_le_left _ _)]
  · show a.η (min (a.exitTime V) (min (a.exitTime V) s)) = a.η (min (a.exitTime V) s)
    rw [min_eq_right (min_le_left _ _)]

/-- **The local reading of the exit law is absolutely continuous.** -/
theorem law_ac (hpl : AEMeasurable (planeRead p V O) ν) :
    S.law.map (localRead p V O) ≪ ν.map (planeRead p V O) := by
  have h1 := aemeasurable_localRead (p := p) (V := V) (subset_closure.trans S.hOU.2 : O ≤ U)
    S.ae_good_law
  have h2 : S.law.map (localRead p V O) = (S.Q.map Prod.fst).map (planeRead p V O) := by
    show (S.Q.map S.pairMap).map _ = _
    rw [AEMeasurable.map_map_of_aemeasurable h1 S.measurable_pairMap.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable (hpl.mono_ac S.fst) measurable_fst.aemeasurable]
    refine Measure.map_congr ?_
    filter_upwards [S.pairMap_eq, paste_read S.hp S.hJ S.hsnd S.hU S.hOU S.hO,
      S.ae_of_plane S.hleave] with x h3 h4 h5
    show localRead p V O (S.pairMap x) = planeRead p V O x.1
    rw [h3]
    exact Prod.ext h4 (S.noLift_ray h5.1 _)
  rw [h2]
  exact ac_map_ae S.fst hpl

end Setup

end IGBlueprint.Lib.N22_1Fin
