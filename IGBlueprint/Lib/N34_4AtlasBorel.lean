import IGBlueprint.Lib.N34_4AtlasDefs

/-! The fixed disk readers of the physical atlas of node 34.4 are Borel. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4

section
variable {X : Type} [MeasurableSpace X] (c : Code44) (K : X → Set ℂ)

private theorem isClosed_base44 : IsClosed (rotCompactBase c.D.1 (pythUnit c.u)) :=
  Metric.isClosed_closedBall.sdiff Metric.isOpen_ball

private theorem isCompact_base44 : IsCompact (rotCompactBase c.D.1 (pythUnit c.u)) :=
  (isCompact_closedBall c.D.1.center (c.D.1.rad : ℝ)).diff Metric.isOpen_ball

private theorem cont_base44 :
    ContinuousOn (rotMobiusDiskToH c.D.1 (pythUnit c.u))
      (rotCompactBase c.D.1 (pythUnit c.u)) :=
  continuousOn_rotMobiusDiskToH c.D.2 (norm_pythUnit c.u)
    (rotPole_notMem_rotCompactBase c.D.2 (pythUnit c.u))

theorem isCompact_pre44 {A : Set ℂ} (hA : IsCompact A) : IsCompact (pre44 c A) := by
  refine IsCompact.image_of_continuousOn ?_ ((cont_base44 c).mono inter_subset_right)
  exact (hA.image (show Continuous (fun z : ℂ => z + (c.n : ℂ) * Complex.I) by fun_prop)).inter
    (isCompact_base44 c)

variable (hKc : ∀ x, IsCompact (K x))
  (hK : ∀ L : Set ℂ, IsCompact L → MeasurableSet {x | (K x ∩ L).Nonempty})
include hKc hK

omit hKc in
theorem dyadic_pre44 : Restart.IsDyadicHitMeasurable (fun x => pre44 c (K x)) := fun n i => by
  set Q := Restart.dyadicSquare n i with hQ
  set L : Set ℂ := (fun z => z - (c.n : ℂ) * Complex.I) ''
    (rotCompactBase c.D.1 (pythUnit c.u) ∩ rotMobiusDiskToH c.D.1 (pythUnit c.u) ⁻¹' Q) with hL
  have hLc : IsCompact L := by
    refine IsCompact.image ?_
      (show Continuous (fun z : ℂ => z - (c.n : ℂ) * Complex.I) by fun_prop)
    exact (isCompact_base44 c).of_isClosed_subset
      ((cont_base44 c).preimage_isClosed_of_isClosed (isClosed_base44 c)
        (Restart.isClosed_dyadicSquare n i)) inter_subset_left
  have heq : {x | (Q ∩ pre44 c (K x)).Nonempty} = {x | (K x ∩ L).Nonempty} := by
    ext x
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨_, hwQ, z, ⟨⟨y, hy, rfl⟩, hb⟩, rfl⟩
      exact ⟨y, hy, _, ⟨hb, hwQ⟩, add_sub_cancel_right _ _⟩
    · rintro ⟨y, hy, z, ⟨hb, hzQ⟩, hzy⟩
      have hz : y + (c.n : ℂ) * Complex.I = z := by rw [← hzy]; exact sub_add_cancel _ _
      exact ⟨_, hzQ, z, ⟨⟨y, hy, hz⟩, hb⟩, rfl⟩
  rw [heq]
  exact hK L hLc

theorem measurableSet_pre44_preconnected :
    MeasurableSet {x | IsPreconnected (pre44 c (K x) ∪ Restart.lowerHalf)} :=
  measurableSet_isPreconnected_dyadic (dyadic_pre44 c K hK) (fun x => isCompact_pre44 c (hKc x))

theorem measurable_map44 (ζ : ℂ) : Measurable (fun x => map44 c (K x) ζ) := by
  have hdy : Restart.IsDyadicHitMeasurable (fun x => safe44 c (K x)) := fun n i => by
    have heq : {x | (Restart.dyadicSquare n i ∩ safe44 c (K x)).Nonempty} =
        {x | IsPreconnected (pre44 c (K x) ∪ Restart.lowerHalf)} ∩
        {x | (Restart.dyadicSquare n i ∩ pre44 c (K x)).Nonempty} := by
      ext x
      by_cases hp : IsPreconnected (pre44 c (K x) ∪ Restart.lowerHalf) <;>
        simp [safe44, hp]
    rw [heq]
    exact (measurableSet_pre44_preconnected c K hKc hK).inter (dyadic_pre44 c K hK n i)
  have hco : ∀ x, IsCompact (safe44 c (K x)) := fun x => by
    unfold safe44
    split_ifs
    · exact isCompact_pre44 c (hKc x)
    · exact isCompact_empty
  have hpr : ∀ x, IsPreconnected (safe44 c (K x) ∪ Restart.lowerHalf) := fun x => by
    unfold safe44
    split_ifs with hp
    · exact hp
    · rw [empty_union]
      exact (convex_halfSpace_im_le 0).isPreconnected
  convert Restart.measurable_indicator_mapOut hdy hco hpr ζ using 1
  funext x
  unfold map44
  rw [Set.indicator_apply]
  exact if_congr Iff.rfl rfl rfl

theorem measurable_tip44 : Measurable (fun p : X × ℂ => tip44 c (K p.1) p.2) := by
  have hm : ∀ ζ : ℂ, Measurable (fun p : X × ℂ => map44 c (K p.1) ζ) := fun ζ =>
    (measurable_map44 c K hKc hK ζ).comp measurable_fst
  have hzr : Measurable (fun p : X × ℂ =>
      rotMobiusDiskToH c.D.1 (pythUnit c.u) (p.2 + (c.n : ℂ) * Complex.I)) := by
    unfold rotMobiusDiskToH mobiusDiskToH rotToNorth
    fun_prop
  refine (StronglyMeasurable.limUnder fun m => Measurable.stronglyMeasurable ?_).measurable
  exact measurable_dite_find
    (P := fun idx (p : X × ℂ) => ‖denseHPt idx -
        rotMobiusDiskToH c.D.1 (pythUnit c.u) (p.2 + (c.n : ℂ) * Complex.I)‖ < 1 / ((m : ℝ) + 1) ∧
      map44 c (K p.1) (denseHPt idx) ≠ 0)
    (f := fun idx p => (map44 c (K p.1) (denseHPt idx)).re) (d := 0)
    (fun idx => (measurableSet_lt (measurable_const.sub hzr).norm measurable_const).inter
      (measurableSet_eq_fun (hm _) measurable_const).compl)
    (fun idx => Complex.measurable_re.comp (hm _))

attribute [local irreducible] map44 tip44

theorem measurable_tipC44 :
    Measurable (fun p : X × ℂ × ℂ => (tip44 c (K p.1) p.2.1 : ℂ)) := by
  have h1 := measurable_tip44 c K hKc hK
  have h2 : Measurable (fun p : X × ℂ × ℂ => (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  exact Complex.measurable_ofReal.comp
    (Measurable.comp (g := fun p : X × ℂ => tip44 c (K p.1) p.2)
      (f := fun p : X × ℂ × ℂ => (p.1, p.2.1)) h1 h2)

theorem measurable_inv44 :
    Measurable (fun p : X × ℂ × ℂ => inv44 c (K p.1) p.2.1 p.2.2) := by
  have hm : ∀ ζ : ℂ, Measurable (fun p : X × ℂ × ℂ => map44 c (K p.1) ζ) := fun ζ =>
    (measurable_map44 c K hKc hK ζ).comp measurable_fst
  have ht : Measurable (fun p : X × ℂ × ℂ =>
      ((c.q.1 : ℚ) : ℂ) * p.2.2 + (tip44 c (K p.1) p.2.1 : ℂ)) :=
    (measurable_const.mul (measurable_snd.comp measurable_snd)).add
      (measurable_tipC44 c K hKc hK)
  unfold inv44
  refine (StronglyMeasurable.limUnder fun m => Measurable.stronglyMeasurable ?_).measurable
  refine measurable_dite_find (f := fun idx _ => denseHPt idx) (d := Complex.I)
    (fun idx => ?_) (fun _ => measurable_const)
  exact (measurableSet_eq_fun (hm _) measurable_const).compl.inter
    (measurableSet_lt ((hm _).sub ht).norm measurable_const)

end

theorem borel_policy44 : Borel44 policy44 := by
  intro X _ K hKc hK i
  have h : Measurable (rotMobiusHToDisk (code44 i).D.1 (pythUnit (code44 i).u)) := by
    unfold rotMobiusHToDisk rotFromNorth mobiusHToDisk
    fun_prop
  exact (h.comp (measurable_inv44 (code44 i) K hKc hK)).sub measurable_const

end IGBlueprint.Lib.N34_4
