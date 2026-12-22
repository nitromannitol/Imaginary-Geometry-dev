import IGBlueprint.Lib.N25_6StoppedTipRead
import IGBlueprint.Lib.N37_3MC

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical unitInterval
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib CurveBorel

attribute [local instance] sphMetric sph_secondCountable
local instance : BorelSpace Sph := ⟨rfl⟩

/-- The continuous raw read, up to a measurable finite horizon. -/
theorem aemeasurable_raw_read {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → unitInterval → Sph}
    (hc : ∀ᵐ x ∂P, Continuous (f x))
    (hm : ∀ u, AEMeasurable (fun x => f x u) P) :
    ∃ R : Ω → RawCurve, AEMeasurable R P ∧ ∀ᵐ x ∂P, ∀ u, R x u = f x u := by
  obtain ⟨D,hD,hDense⟩ := TopologicalSpace.exists_countable_dense unitInterval
  letI : Countable D := hD.to_subtype
  let E (p : RawCurve) : D → Sph := fun u => p u.1
  have hE : Measurable E := measurable_pi_iff.2 fun u => (continuous_eval_const u.1).measurable
  have hEi : Function.Injective E := by
    intro a b h
    apply ContinuousMap.ext
    intro u
    exact closure_minimal (show D ⊆ {v | a v = b v} from
      fun v hv => congrFun h ⟨v,hv⟩) (isClosed_eq a.continuous b.continuous) (hDense u)
  letI : CompleteSpace Sph := inferInstance
  letI : StandardBorelSpace RawCurve := inferInstance
  let R (x : Ω) : RawCurve := if h : Continuous (f x) then ⟨f x,h⟩
    else ⟨fun _ => pole,continuous_const⟩
  refine ⟨R,(hE.measurableEmbedding hEi).aemeasurable_comp_iff.1 ?_,?_⟩
  · apply AEMeasurable.of_eval
    intro u
    apply (hm u.1).congr
    filter_upwards [hc] with x hx
    simp [E,R,hx]
  · filter_upwards [hc] with x hx u
    simp [R,hx]

/-- The first time a raw continuous path reaches a closed set, capped
at one. This is the raw time, before quotienting by parametrization. -/
def rawHit (A : Set Sph) (r : RawCurve) : ℝ :=
  sInf (insert 1 {t : ℝ | ∃ u : unitInterval, (u : ℝ) = t ∧ r u ∈ A})

theorem measurable_rawHit {A : Set Sph} (hA : IsClosed A) : Measurable (rawHit A) := by
  refine measurable_of_Iic fun a => ?_
  have he : rawHit A ⁻¹' Iic a =
      {r | 1 ≤ a} ∪ {r : RawCurve | ∃ u : unitInterval, (u : ℝ) ≤ a ∧ r u ∈ A} := by
    ext r
    let T : Set ℝ := (fun u : unitInterval => (u : ℝ)) '' (r ⁻¹' A)
    have hT : IsCompact T := ((isCompact_univ.of_isClosed_subset
      (hA.preimage r.continuous) (subset_univ _))).image continuous_subtype_val
    have heT : T = {t : ℝ | ∃ u : unitInterval, (u : ℝ) = t ∧ r u ∈ A} := by
      ext t; simp [T,and_comm]
    have hB : BddBelow (insert 1 T) := ⟨0,by
      rintro t (rfl | ⟨u,hu,rfl⟩)
      · exact zero_le_one
      · exact u.2.1⟩
    change rawHit A r ≤ a ↔ _
    unfold rawHit
    rw [←heT]
    constructor
    · intro h
      rcases (hT.insert 1).sInf_mem (insert_nonempty 1 T) with h₁ | ⟨u,hu,he⟩
      · exact Or.inl (le_of_eq_of_le h₁.symm h)
      · exact Or.inr ⟨u,le_of_eq_of_le he h,hu⟩
    · rintro (h | ⟨u,hu,ha⟩)
      · exact (csInf_le hB (mem_insert 1 T)).trans h
      · exact (csInf_le hB (mem_insert_of_mem 1 ⟨u,ha,rfl⟩)).trans hu
  rw [he]
  exact (MeasurableSet.const _).union (N37_3.isClosed_meets hA a).measurableSet

theorem rawHit_eq {A : Set Sph} {r : RawCurve} {u : unitInterval}
    (hh : r u ∈ A) (hprev : ∀ v : unitInterval, v < u → r v ∉ A) :
    rawHit A r = u := by
  unfold rawHit
  apply le_antisymm
  · exact csInf_le ⟨0,by
      rintro t (rfl | ⟨v,rfl,hv⟩)
      · exact zero_le_one
      · exact v.2.1⟩ (mem_insert_of_mem 1 ⟨u,rfl,hh⟩)
  · apply le_csInf (insert_nonempty _ _)
    rintro t (rfl | ⟨v,rfl,hv⟩)
    · exact u.2.2
    · exact le_of_not_gt fun h => hprev v h hv

/-- The stopped compact opening read is measurable using only radial
tip values up to the compact exit. The edge hit need only occur before
that exit. No generated continuation of the frozen driver is needed. -/
theorem aemeasurable_toEdge_prefix {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r : Ω → Radial} (hr : AEMeasurable r P) {S : Ω → ℝ≥0} (hS : AEMeasurable S P)
    (o : Opening) (N : Nest) (hu : o.usable N)
    (hc : ∀ᵐ x ∂P, ContinuousOn (r x).tip (Icc 0 (S x)) ∧
      (∀ u ≤ S x, N20_1T.tipM u (r x).W = (r x).tip u) ∧
      (∀ u ≤ S x, (r x).tip u ∈ closure D) ∧
      ∃ T : ℝ≥0, 0 < T ∧ T ≤ S x ∧
        pt (o.inv ((r x).tip T)) ∈ N.inner.edge.trace ∧
        (∀ u < T, pt (o.inv ((r x).tip u)) ∉ N.inner.edge.trace) ∧
        ∀ u ≤ T, (r x).tip u ≠ o.poleImage) :
    AEMeasurable (fun x => o.toEdge N (r x)) P := by
  have hz : 0 < o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  obtain ⟨hB,hEdge⟩ := opening_edge_image o N hu.2.1 hz
  let B := pt '' (o.f '' (pt ⁻¹' N.inner.edge.trace))
  have hBc : IsClosed B := (hB.image OnePoint.continuous_coe).isClosed
  let scale (x : Ω) (u : ℝ) := (((S x : ℝ) * u).toNNReal)
  have hscale (x : Ω) (u : unitInterval) : scale x u ≤ S x := by
    apply Real.toNNReal_le_iff_le_coe.2
    exact mul_le_of_le_one_right (S x).2 u.2.2
  let F (x : Ω) (u : unitInterval) := pt ((r x).tip (scale x u))
  obtain ⟨R,hR,hRe⟩ := aemeasurable_raw_read (f:=F) (by
    filter_upwards [hc] with x hx
    exact OnePoint.continuous_coe.comp (continuousOn_univ.1 (hx.1.comp
      (show Continuous (fun u : unitInterval => scale x u) by dsimp [scale];fun_prop).continuousOn
      (fun u _ => ⟨zero_le,hscale x u⟩))))
    (fun u => OnePoint.continuous_coe.measurable.comp_aemeasurable
      (aemeasurable_tip_at_prefix hr
        ((NNReal.continuous_coe.measurable.comp_aemeasurable hS).mul_const (u:ℝ) |>.real_toNNReal)
        (hc.mono fun x hx => ⟨hscale x u,hx.1,hx.2.1⟩)))
  let clock (x : Ω) := ((S x : ℝ) * rawHit B (R x)).toNNReal
  have hclock : AEMeasurable clock P :=
    ((NNReal.continuous_coe.measurable.comp_aemeasurable hS).mul
      ((measurable_rawHit hBc).comp_aemeasurable hR)).real_toNNReal
  have hExact : ∀ᵐ x ∂P, clock x = o.exitClock N (r x) ∧ clock x ≤ S x ∧
      ∀ u ≤ clock x, (r x).tip u ≠ o.poleImage := by
    filter_upwards [hc,hRe] with x hx hRx
    obtain ⟨T,hT,hTS,hHit,hPrev,hPole⟩ := hx.2.2.2
    have hSpos : 0 < (S x : ℝ) := NNReal.coe_pos.2 (hT.trans_le hTS)
    let v : unitInterval := ⟨(T:ℝ)/(S x:ℝ),div_nonneg T.2 hSpos.le,
      (div_le_one hSpos).2 (NNReal.coe_le_coe.2 hTS)⟩
    have hv : scale x v = T := by
      dsimp [scale,v]
      rw [mul_div_cancel₀ _ hSpos.ne', Real.toNNReal_coe]
    have hmem (u : unitInterval) : R x u ∈ B ↔
        pt (o.inv ((r x).tip (scale x u))) ∈ N.inner.edge.trace := by
      rw [hRx u]
      change pt ((r x).tip (scale x u)) ∈ B ↔ _
      rw [show pt ((r x).tip (scale x u)) ∈ B ↔
        (r x).tip (scale x u) ∈ o.f '' (pt ⁻¹' N.inner.edge.trace) from
          ⟨fun ⟨z,hz,he⟩ => OnePoint.coe_injective he ▸ hz,fun h => ⟨_,h,rfl⟩⟩]
      exact hEdge _ (hx.2.2.1 _ (hscale x u))
    have ht : rawHit B (R x) = v := by
      apply rawHit_eq
      · exact (hmem v).2 (hv.symm ▸ hHit)
      · intro u huv he
        have hlt : scale x u < T := by
          apply NNReal.coe_lt_coe.1
          dsimp [scale]
          have hh := (lt_div_iff₀ hSpos).1 (show (u:ℝ)<(T:ℝ)/(S x:ℝ) from huv)
          exact max_lt (by simpa [mul_comm] using hh) (NNReal.coe_pos.2 hT)
        exact hPrev _ hlt ((hmem u).1 he)
    have hC : clock x = T := by change ((S x:ℝ)*rawHit B (R x)).toNNReal=T;rw [ht]; exact hv
    rw [hC]
    refine ⟨?_,hTS,hPole⟩
    symm
    unfold Opening.exitClock
    exact le_antisymm (csInf_le ⟨0,fun _ _=>zero_le⟩ hHit)
      (le_csInf ⟨T,hHit⟩ fun u hu => le_of_not_gt fun h => hPrev u h hu)
  have hτ : AEMeasurable (fun x => o.exitClock N (r x)) P :=
    hclock.congr (hExact.mono fun _ h => h.1)
  have hinv : Measurable o.inv := by
    unfold Opening.inv
    exact ((measurable_id.mul measurable_const).sub measurable_const).div
      (measurable_id.sub measurable_const)
  unfold Opening.toEdge
  apply aemeasurable_curve_ofFun
  · filter_upwards [hc,hExact] with x hx he
    have hT : o.exitClock N (r x)=clock x := by first | exact he.1 | exact he.1.symm
    simp only [hT]
    let T := clock x
    have htime (u : unitInterval) : ((T:ℝ)*u).toNNReal ≤ T :=
      Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right T.2 u.2.2)
    have hg : Continuous (fun u : unitInterval => (r x).tip (((T:ℝ)*u).toNNReal)) := by
      apply continuousOn_univ.1
      exact hx.1.comp (show Continuous (fun u : unitInterval=>((T:ℝ)*u).toNNReal) by fun_prop).continuousOn
        (fun u _=>⟨zero_le,(htime u).trans he.2.1⟩)
    apply OnePoint.continuous_coe.comp
    unfold Opening.inv
    exact ((hg.mul continuous_const).sub continuous_const).div (hg.sub continuous_const)
      (fun u=>sub_ne_zero.2 (he.2.2 _ (htime u)))
  · intro u
    apply OnePoint.continuous_coe.measurable.comp_aemeasurable
    apply hinv.comp_aemeasurable
    exact aemeasurable_tip_at_prefix hr
      ((NNReal.continuous_coe.measurable.comp_aemeasurable hτ).mul_const (u:ℝ) |>.real_toNNReal)
      (by filter_upwards [hc,hExact] with x hx he
          exact ⟨(Real.toNNReal_le_iff_le_coe.2
            (mul_le_of_le_one_right (o.exitClock N (r x)).2 u.2.2)).trans (he.1 ▸ he.2.1),hx.1,hx.2.1⟩)

end IGBlueprint.Lib.N25_6
