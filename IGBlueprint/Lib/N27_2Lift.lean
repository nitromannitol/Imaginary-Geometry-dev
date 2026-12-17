import IGBlueprint.Meetings
import IGBlueprint.Lib.N4_2Core
import QuantumZipper.Proofs.Complex.KoebeBasic

/-! Simultaneous argument lift of the divided difference on distinct pairs of the
closed domain. Contract both points toward an interior point. At the contracted
pair the divided difference is the nonzero derivative. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace IGBlueprint.Lib.N27_2
open N4_2

theorem arg_of_exp_unit {x : ℝ} {z : ℂ} (hz : z ≠ 0) (hx : Circle.exp x = unit z) :
    ArgOf x z := by
  have he := congrArg (fun w : Circle => (w : ℂ)) hx
  change (Circle.exp x : ℂ) = (unit z : ℂ) at he
  rw [Circle.coe_exp, coe_unit hz] at he
  refine ⟨hz,?_⟩
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [cis,he,mul_div_cancel₀ _ hn]

theorem lift_pairs {K : Set ℂ} {f : ℂ → ℂ} (hi : InjOn f K)
    (Q : unitInterval → ℂ → ℂ → ℂ)
    (hc : ContinuousOn (fun p : unitInterval × ℂ × ℂ => Q p.1 p.2.1 p.2.2)
      (univ ×ˢ {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2}))
    (hn : ∀ t, ∀ z ∈ K, ∀ w ∈ K, z ≠ w → Q t z w ≠ 0)
    (hs : ∀ t z w, Q t z w = Q t w z)
    {c : ℂ} (h0 : ∀ z w, Q 0 z w = c)
    (h1 : ∀ z w, z ≠ w → Q 1 z w = (f w - f z)/(w-z)) :
    ∃ L, PairLift K f L := by
  let D : Set (ℂ × ℂ) := {p | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2}
  let q : unitInterval × D → ℂ := fun p => Q p.1 p.2.val.1 p.2.val.2
  have cq : Continuous q := hc.comp_continuous
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    (fun p => ⟨mem_univ _,p.2.property⟩)
  have hne (p : unitInterval × D) : q p ≠ 0 :=
    hn _ _ p.2.property.1 _ p.2.property.2.1 p.2.property.2.2
  have cu : Continuous (fun p => unit (q p)) := by
    refine continuous_induced_rng.mpr ?_
    exact (cq.div (Complex.continuous_ofReal.comp cq.norm) (fun p => by
      change (‖q p‖ : ℂ) ≠ 0
      exact_mod_cast norm_ne_zero_iff.mpr (hne p))).congr (fun p => (coe_unit (hne p)).symm)
  let H : C(unitInterval × D, Circle) := ⟨_,cu⟩
  obtain ⟨a,ha⟩ := Circle.exp_surjective (unit c)
  let A : C(D,ℝ) := ContinuousMap.const D a
  have hh : ∀ p, H (0,p) = Circle.exp (A p) := by
    intro p
    change unit (Q 0 _ _) = Circle.exp a
    rw [h0,ha]
  let R := Circle.isCoveringMap_exp.liftHomotopy H A hh
  have he (t : unitInterval) (p : D) : Circle.exp (R (t,p)) = unit (Q t p.val.1 p.val.2) :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H A hh) (t,p)
  have hr (p : D) : R (0,p) = a := Circle.isCoveringMap_exp.liftHomotopy_zero H A hh p
  let L := fun z w => if h : (z,w) ∈ D then R (1,⟨(z,w),h⟩) else 0
  have hl (p : D) : L p.val.1 p.val.2 = R (1,p) := dif_pos p.property
  refine ⟨L,?_,?_⟩
  · change ContinuousOn (Function.uncurry L) D
    rw [continuousOn_iff_continuous_domRestrict]
    exact (R.continuous.comp (continuous_const.prodMk continuous_id)).congr
      (fun p => (hl p).symm)
  intro z hz w hw hzw
  let p : D := ⟨(z,w),hz,hw,hzw⟩
  let p' : D := ⟨(w,z),hw,hz,hzw.symm⟩
  rw [show L z w = R (1,p) from hl p, show L w z = R (1,p') from hl p']
  constructor
  · apply arg_of_exp_unit (div_ne_zero (sub_ne_zero.mpr (hi.ne hw hz hzw.symm))
      (sub_ne_zero.mpr hzw.symm))
    exact (he 1 p).trans (congrArg _ (h1 z w hzw))
  · have hh' := increment_eq
      (R.continuous.comp (continuous_id.prodMk (continuous_const (y := p))))
      (R.continuous.comp (continuous_id.prodMk (continuous_const (y := p'))))
      (fun t => (he t p).trans ((congrArg unit (hs t z w)).trans (he t p').symm))
    change R (1,p) - R (0,p) = R (1,p') - R (0,p') at hh'
    rw [hr,hr] at hh'
    exact sub_left_inj.mp hh'

theorem lift_convex {U : Set ℂ} (ho : IsOpen U) (hv : Convex ℝ U) {a : ℂ} (ha : a ∈ U)
    {f : ℂ → ℂ} (hc : ContinuousOn f (closure U)) (hi : InjOn f (closure U))
    (hd : DifferentiableOn ℂ f U) : ∃ L, PairLift (closure U) f L := by
  let S : Set (ℂ × ℂ) := {p | p.1 ∈ closure U ∧ p.2 ∈ closure U ∧ (p.1 = p.2 → p.1 ∈ U)}
  have cs : ContinuousOn (fun p : ℂ × ℂ => dd f p.1 p.2) S := by
    intro p hp
    by_cases he : p.1 = p.2
    · have hm : p ∈ U ×ˢ U := ⟨hp.2.2 he, he ▸ hp.2.2 he⟩
      exact ((continuousOn_dd ho hd).continuousAt ((ho.prod ho).mem_nhds hm)).continuousWithinAt
    have c1 : ContinuousOn (fun z : ℂ × ℂ => f z.1) S :=
      hc.comp continuousOn_fst (fun _ h => h.1)
    have c2 : ContinuousOn (fun z : ℂ × ℂ => f z.2) S :=
      hc.comp continuousOn_snd (fun _ h => h.2.1)
    have cc := ((c1 p hp).sub (c2 p hp)).div
      (continuousWithinAt_fst.sub continuousWithinAt_snd) (sub_ne_zero.mpr he)
    refine cc.congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)] with z hz
    exact if_neg hz
  have ns : ∀ p ∈ S, dd f p.1 p.2 ≠ 0 := by
    intro p hp
    unfold dd
    split_ifs with he
    · rw [← he]
      exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn ho hd (hi.mono subset_closure) (hp.2.2 he)
    exact div_ne_zero (sub_ne_zero.mpr (hi.ne hp.1 hp.2.1 he)) (sub_ne_zero.mpr he)
  let P := fun (t : unitInterval) (z : ℂ) => (1-t.val) • a + t.val • z
  have hP (z : ℂ) : P 1 z = z := by simp [P]
  have hP0 (z : ℂ) : P 0 z = a := by simp [P]
  have incl (t : unitInterval) (z : ℂ) (hz : z ∈ closure U) (ht : t.val < 1) : P t z ∈ U := by
    rcases t.property.1.eq_or_lt with h|h
    · simpa [P,← h] using ha
    have hmem : a ∈ interior U := ho.interior_eq.symm ▸ ha
    exact interior_subset (hv.openSegment_interior_closure_subset_interior hmem hz
      ⟨_,_,sub_pos.mpr ht,h,sub_add_cancel _ _,rfl⟩)
  have mem (t : unitInterval) {z w} (hz : z ∈ closure U) (hw : w ∈ closure U) (hne : z ≠ w) :
      (P t z,P t w) ∈ S := by
    rcases t.property.2.eq_or_lt with he|ht
    · rw [show t = 1 from Subtype.ext he, hP,hP]
      exact ⟨hz,hw,fun h => (hne h).elim⟩
    exact ⟨subset_closure (incl t z hz ht),subset_closure (incl t w hw ht),fun _ => incl t z hz ht⟩
  refine lift_pairs hi (fun t z w => dd f (P t z) (P t w)) ?_
    (fun t _ hz _ hw hn => ns _ (mem t hz hw hn)) ?_ (c := deriv f a) ?_ ?_
  · have cc : Continuous (fun p : unitInterval × ℂ × ℂ => (P p.1 p.2.1,P p.1 p.2.2)) := by
      unfold P; fun_prop
    exact cs.comp cc.continuousOn fun p hp => mem p.1 hp.2.1 hp.2.2.1 hp.2.2.2
  · intro t z w
    by_cases h : P t z = P t w
    · rw [h]
    simp only [dd, if_neg h, if_neg (Ne.symm h)]
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  · intro z w
    simp [hP0,dd]
  · intro z w h
    rw [hP,hP,dd,if_neg h,← neg_div_neg_eq,neg_sub,neg_sub]

end IGBlueprint.Lib.N27_2
