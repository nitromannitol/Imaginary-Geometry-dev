import IGBlueprint.Lib.N30_1RecordedBlocks
import IGBlueprint.Lib.N30_1Arc

/-! A simple lifted raw interval can be read in the canonical clock
of its actual physical recorded part, without changing the lifted
image or the projected record. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped unitInterval
open InteractingSLE.Foundations.ThetaCurve (arc)

namespace IGBlueprint.Lib.N30_1CanonicalChartBlock

open IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.N4_5B

/-- Reparametrization of a simple raw curve by its canonical clock
reparametrizes any simultaneous simple lifted traversal as well. -/
theorem exists_canonical_lift {p : RawCurve} (hpi : Function.Injective p)
    {q : unitInterval → ℂ} (hqc : Continuous q) (hqi : Function.Injective q)
    {f : ℂ → ℂ} (hproj : ∀ t, f (q t) = value (p t)) :
    ∃ u : ℝ → ℂ, ContinuousOn u (Icc 0 1) ∧ InjOn u (Icc 0 1) ∧
      arc u = range q ∧ EqOn (f ∘ u) (value ∘ (Curve.ofRaw p).run) (Icc 0 1) := by
  have hL := clock_pos hpi
  have hΦc : Continuous (Phi p) := Phi_continuous p
  have hΦb : Function.Bijective (Phi p) := ⟨Phi_inj hpi,Phi_surj p hL⟩
  let E := (Equiv.ofBijective (Phi p) hΦb).toHomeomorphOfContinuousClosed hΦc hΦc.isClosedMap
  let u (t : ℝ) := q (E.symm (projIcc 0 1 zero_le_one t))
  have hu : Continuous u := hqc.comp (E.symm.continuous.comp continuous_projIcc)
  have hProj (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      projIcc 0 1 zero_le_one t = ⟨t,ht⟩ := projIcc_of_mem zero_le_one ht
  have hui : InjOn u (Icc 0 1) := by
    intro t ht s hs he
    have he' := E.symm.injective (hqi he)
    rw [hProj t ht,hProj s hs] at he'
    exact congrArg Subtype.val he'
  have huArc : arc u = range q := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t,ht,rfl⟩
      exact mem_range_self _
    · rintro _ ⟨t,rfl⟩
      refine ⟨(E t : ℝ),(E t).2,?_⟩
      change q (E.symm (projIcc 0 1 zero_le_one (E t : ℝ))) = q t
      rw [hProj _ (E t).2,E.symm_apply_apply]
  refine ⟨u,hu.continuousOn,hui,huArc,fun t ht => ?_⟩
  let a := E.symm (projIcc 0 1 zero_le_one t)
  change f (q a) = value ((Curve.ofRaw p).run t)
  have hEq : Phi p a = ⟨t,ht⟩ := by
    change E (E.symm (projIcc 0 1 zero_le_one t)) = _
    rw [E.apply_symm_apply,hProj t ht]
  rw [hproj a,← run_Phi hpi a,hEq]

/-- The lifted affine interval of a simple original traversal has
a canonical parametrization matching the actual recorded part. -/
theorem exists_canonical_part_lift {c : Curve} (hc : c.Simple)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {q : ℝ → ℂ} (hqc : ContinuousOn q (Icc a b)) (hqi : InjOn q (Icc a b))
    {f : ℂ → ℂ} (hproj : EqOn (f ∘ q) (value ∘ c.run) (Icc a b)) :
    ∃ u : ℝ → ℂ, ContinuousOn u (Icc 0 1) ∧ InjOn u (Icc 0 1) ∧
      arc u = q '' Icc a b ∧ EqOn (f ∘ u) (value ∘ (c.part a b).run) (Icc 0 1) := by
  let p := partP c a b
  let q' (t : unitInterval) := q (a+(b-a)*(t : ℝ))
  have hq'm (t : unitInterval) : a+(b-a)*(t : ℝ) ∈ Icc a b :=
    N30_1Arc.mem_Icc_affine hab t.2
  have hqc' : Continuous q' := continuousOn_univ.1
    (hqc.comp ((continuous_const.add (continuous_const.mul continuous_subtype_val)).continuousOn)
      (fun t _ => hq'm t))
  have hqi' : Function.Injective q' := by
    intro t s he
    have h := hqi (hq'm t) (hq'm s) he
    exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hab.ne') (add_left_cancel h))
  have hpro (t : unitInterval) : f (q' t) = value (p t) := hproj (hq'm t)
  obtain ⟨u,huc,hui,huq,huEq⟩ := exists_canonical_lift (partP_inj hc ha hab hb) hqc' hqi' hpro
  have hqr : range q' = q '' Icc a b := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t,rfl⟩
      exact ⟨_,hq'm t,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      have hba : 0 < b-a := sub_pos.2 hab
      let t : unitInterval := ⟨(z-a)/(b-a),div_nonneg (sub_nonneg.2 hz.1) hba.le,
        (div_le_one hba).2 (sub_le_sub_right hz.2 a)⟩
      refine ⟨t,?_⟩
      change q (a+(b-a)*((z-a)/(b-a))) = q z
      rw [mul_div_cancel₀ _ hba.ne',add_sub_cancel]
  refine ⟨u,huc,hui,huq.trans hqr,?_⟩
  rw [part_eq]
  exact huEq

end IGBlueprint.Lib.N30_1CanonicalChartBlock
