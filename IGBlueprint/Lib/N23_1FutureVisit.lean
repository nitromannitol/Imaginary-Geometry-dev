import IGBlueprint.Lib.N23_1FiniteAccess
import IGBlueprint.Lib.N23_1PastChartRead
import IGBlueprint.Lib.N29_1InteriorEvent
import IGBlueprint.Lib.N1_1Cond

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib.SphereTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- Compact-time future hits in the physical coordinates of a past
chart can be tested by countably many Borel observations. -/
def compactHit (F : CutRecord × ℂ → Sph) (m : ℕ) : Set ((CutRecord × Angle) × ℝ) :=
  ⋂ k : ℕ, ⋃ t : ℚ, {a |
    dist (F (a.1.1,N20_1T.tipM (max 0 (min (m : ℝ) (t : ℝ))).toNNReal a.1.2))
      (F (a.1.1,cis a.2)) < 1 / ((k : ℝ)+1)}

theorem measurableSet_compactHit {F : CutRecord × ℂ → Sph} (hF : Measurable F) (m : ℕ) :
    MeasurableSet (compactHit F m) := by
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun t => ?_
  have hH : Measurable fun a : (CutRecord × Angle) × ℝ => a.1.1 :=
    measurable_fst.comp measurable_fst
  have hW : Measurable fun a : (CutRecord × Angle) × ℝ => a.1.2 :=
    measurable_snd.comp measurable_fst
  have hc : Measurable cis := by unfold cis; fun_prop
  have h1 := hF.comp (hH.prodMk ((N20_1T.measurable_tipM
    (max 0 (min (m : ℝ) (t : ℝ))).toNNReal).comp hW))
  have h2 := hF.comp (hH.prodMk (hc.comp measurable_snd))
  exact measurableSet_lt (h1.dist h2) measurable_const

/-- On an actual continuous valid restart and generated past, the
countable compact-time tests are equivalent to an actual hit. -/
theorem compactHit_iff {F : CutRecord × ℂ → Sph} {a : PlaneRay} {r : Radial}
    {ρ s : ℝ} (hg : a.generated) (hF : ∀ z ∈ closure D, F (a.record ρ s,z) = a.inv s (pt z))
    (hW : Continuous r.W) (hv : r.valid) (hl : r.life = ⊤) (m : ℕ) (θ : ℝ) :
    ((a.record ρ s,r.W),θ) ∈ compactHit F m ↔
      ∃ t : ℝ≥0, (t : ℝ) ≤ m ∧ a.inv s (pt (r.tip t)) = a.inv s (cpt θ) := by
  have hgen (t : ℝ≥0) : diskGenerated r.W t :=
    hv.2 t (by rw [hl]; exact ENNReal.coe_lt_top)
  have htt (t : ℝ≥0) : r.tip t ∈ closure D := RadSew.tip_mem_closure hW (hgen t)
  have hc : Continuous r.tip := continuousOn_univ.1 (hv.1.mono fun t _ => by rw [hl]; exact ENNReal.coe_lt_top)
  have hC : ContinuousOn (a.inv s ∘ pt) (closure D) :=
    ((N24_5Ray.atTip_of_generated hg s).1.1.2).comp OnePoint.continuous_coe.continuousOn
      (fun z hz => image_closure_subset_closure_image OnePoint.continuous_coe ⟨z,hz,rfl⟩)
  have hrc : Continuous fun u : ℝ => a.inv s (pt (r.tip u.toNNReal)) :=
    continuousOn_univ.1 (hC.comp (hc.comp continuous_real_toNNReal).continuousOn (fun u _ => htt u.toNNReal))
  let d : ℝ → ℝ := fun u => dist (a.inv s (pt (r.tip u.toNNReal))) (a.inv s (cpt θ))
  have hd : Continuous d := hrc.dist continuous_const
  have hθ : cis θ ∈ closure D := N20_2.mem_closure_D (by rw [cis,Complex.norm_exp_ofReal_mul_I])
  have hread (k : ℕ) (t : ℚ) :
      ((a.record ρ s,r.W),θ) ∈ {b : (CutRecord × Angle) × ℝ |
        dist (F (b.1.1,N20_1T.tipM (max 0 (min (m : ℝ) (t : ℝ))).toNNReal b.1.2))
          (F (b.1.1,cis b.2)) < 1 / ((k : ℝ)+1)} ↔
        d (max 0 (min (m : ℝ) (t : ℝ))) < 1 / ((k : ℝ)+1) := by
    change dist (F (a.record ρ s,N20_1T.tipM (max 0 (min (m : ℝ) (t : ℝ))).toNNReal r.W))
      (F (a.record ρ s,cis θ)) < 1 / ((k : ℝ)+1) ↔ _
    rw [N20_1T.tipM_eq hW (hgen _)]
    change dist (F (a.record ρ s,r.tip (max 0 (min (m : ℝ) (t : ℝ))).toNNReal))
      (F (a.record ρ s,cis θ)) < 1 / ((k : ℝ)+1) ↔ _
    rw [hF _ (htt _),hF _ hθ]
    rfl
  constructor
  · intro he
    obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 (Nat.cast_nonneg (α := ℝ) m)) hd.continuousOn
    refine ⟨u.toNNReal,by rw [Real.coe_toNNReal _ hu.1]; exact hu.2,?_⟩
    by_contra hn
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (dist_pos.2 hn)
    obtain ⟨t,ht⟩ := mem_iUnion.1 (mem_iInter.1 he k)
    have htI : max 0 (min (m : ℝ) (t : ℝ)) ∈ Icc (0 : ℝ) (m : ℝ) :=
      ⟨le_max_left _ _,max_le (Nat.cast_nonneg _) (min_le_left _ _)⟩
    exact (not_lt_of_ge (hmin htI)) (((hread k t).1 ht).trans hk)
  · rintro ⟨t,ht,he⟩
    refine mem_iInter.2 fun k => ?_
    let g : ℝ → ℝ := fun u => d (max 0 (min (m : ℝ) u))
    have hgC : Continuous g := hd.comp (continuous_const.max (continuous_const.min continuous_id))
    have htG : g t < 1 / ((k : ℝ)+1) := by
      dsimp [g,d]
      rw [min_eq_right ht,max_eq_right (show 0 ≤ (t : ℝ) from t.2),Real.toNNReal_coe,he,dist_self]
      positivity
    obtain ⟨v,hv⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_Iio.preimage hgC)
      ⟨(t : ℝ),htG⟩
    exact mem_iUnion.2 ⟨v,(hread k v).2 hv⟩

/-- Future hit at any nonnegative capacity. -/
def futureHit (F : CutRecord × ℂ → Sph) : Set ((CutRecord × Angle) × ℝ) :=
  ⋃ m : ℕ, compactHit F m

theorem measurableSet_futureHit {F : CutRecord × ℂ → Sph} (hF : Measurable F) :
    MeasurableSet (futureHit F) := MeasurableSet.iUnion (measurableSet_compactHit hF)

/-- Equality on actual paths, including the zero-time tip. -/
theorem futureHit_iff {F : CutRecord × ℂ → Sph} {a : PlaneRay} {r : Radial}
    {ρ s : ℝ} (hg : a.generated) (hF : ∀ z ∈ closure D, F (a.record ρ s,z) = a.inv s (pt z))
    (hW : Continuous r.W) (hv : r.valid) (hl : r.life = ⊤) (θ : ℝ) :
    ((a.record ρ s,r.W),θ) ∈ futureHit F ↔
      ∃ t : ℝ≥0, a.inv s (pt (r.tip t)) = a.inv s (cpt θ) := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := mem_iUnion.1 h
    obtain ⟨t,ht,he⟩ := (compactHit_iff hg hF hW hv hl m θ).1 hm
    exact ⟨t,he⟩
  · rintro ⟨t,ht⟩
    obtain ⟨m,hm⟩ := exists_nat_ge (t : ℝ)
    exact mem_iUnion.2 ⟨m,(compactHit_iff hg hF hW hv hl m θ).2 ⟨t,hm,ht⟩⟩

end IGBlueprint.Lib.N23_1
