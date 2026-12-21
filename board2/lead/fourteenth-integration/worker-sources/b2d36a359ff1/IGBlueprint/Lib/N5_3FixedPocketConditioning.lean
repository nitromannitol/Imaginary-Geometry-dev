import IGBlueprint.Lib.N5_3IndependentGiven
import IGBlueprint.Lib.N5_3FullLawReduction
import IGBlueprint.Lib.N5_3RationalRepresentative
import IGBlueprint.Lib.N14_1PocketShift

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint

def AllDisks (c : Curve) := {U : Window // ∃ p : Pocket, p.ofChord c ∧ p.dom = U}

def representativeMark {c : Curve} (i : AllDisks c) (n : ℕ) : Prop :=
  N9_8.ispec c (rationalMark n) (incident c (rationalMark n)) ∧
    (incident c (rationalMark n)).dom = i.val

theorem representativeMark_exists {c : Curve} (hc : c.Simple ∧ halfChord c) (i : AllDisks c) :
    ∃ n, representativeMark i n := by
  obtain ⟨p,hp,he⟩ := i.property
  obtain ⟨n,hn,hn'⟩ := rational_incident_cover hc hp
  exact ⟨n,hn,hn'.trans he⟩

/-- Choose the first rational boundary mark of a physical pocket, when
available. This gives the same physical disk and makes its chart readable
from the observed chord by countable Borel tests. -/
def allRepresentative {c : Curve} (i : AllDisks c) : Pocket :=
  if h : ∃ n, representativeMark i n then incident c (rationalMark (Nat.find h))
  else i.property.choose

theorem all_rep_info {c : Curve} (i : AllDisks c) :
    (allRepresentative i).ofChord c ∧ (allRepresentative i).dom = i.val := by
  unfold allRepresentative
  split_ifs with h
  · exact ⟨(Nat.find_spec h).1.1,(Nat.find_spec h).2⟩
  · exact i.property.choose_spec

theorem allRepresentative_rational {c : Curve} (hc : c.Simple ∧ halfChord c) (i : AllDisks c) :
    ∃ n, representativeMark i n ∧ (∀ m < n, ¬ representativeMark i m) ∧
      allRepresentative i = incident c (rationalMark n) := by
  have h := representativeMark_exists hc i
  exact ⟨Nat.find h,Nat.find_spec h,fun m hm => Nat.find_min h hm,by rw [allRepresentative,dif_pos h]⟩

theorem countable_all_disks {c : Curve} (hc : c.Simple ∧ halfChord c) : Countable (AllDisks c) := by
  letI := countable_disks (side := .left) hc
  letI := countable_disks (side := .right) hc
  let f : SideDisks .left c ⊕ SideDisks .right c → AllDisks c := Sum.elim
    (fun i => ⟨i.val,(sideRepresentative i),(side_rep_info i).1,(side_rep_info i).2.2⟩)
    (fun i => ⟨i.val,(sideRepresentative i),(side_rep_info i).1,(side_rep_info i).2.2⟩)
  refine Function.Surjective.countable (f := f) ?_
  intro i
  obtain ⟨hp,hd⟩ := all_rep_info i
  cases hs : (allRepresentative i).side
  · exact ⟨Sum.inl (sideDiskOf hp hs),Subtype.ext hd⟩
  · exact ⟨Sum.inr (sideDiskOf hp hs),Subtype.ext hd⟩

/-- The unshifted physical component fields of a fixed legal first holder
form an independent countable family, including both shores. -/
theorem independent_all_fields {k : ℝ} {w : Word} (hw : w.legal) {c : Curve}
    {P : Measure HField} (hP : PocketFields k w c P) :
    iIndepFun (fun i : AllDisks c => (allRepresentative i).inPocket k) P := by
  rw [iIndepFun_iff_finset]
  intro s
  let e := Fintype.equivFin s
  let p : Fin (Fintype.card ↥s) → Pocket := fun j => allRepresentative (e.symm j).val
  have hp (j : Fin (Fintype.card ↥s)) : (p j).eligible w c :=
    ⟨(all_rep_info _).1,Or.inr (Or.inl hw)⟩
  have hpinj : Function.Injective (Pocket.dom ∘ p) := by
    intro i j he
    apply e.symm.injective
    apply Subtype.ext
    apply Subtype.ext
    simpa [p,Function.comp_def,(all_rep_info (e.symm i).val).2,(all_rep_info (e.symm j).val).2] using he
  exact ((hP.2 _ p hp hpinj).precomp e.injective).congr (fun i => ae_of_all _ fun H => by simp [p])

/-- For one fixed first holder, condition simultaneously on every component
graph of the second path. Untouched components use a constant observation,
and all active component fields are already in the shifted normalization. -/
theorem fixed_pocket_conditioning {k d b : ℝ} (hk : ordinary k) {w v : Word}
    (hw : w.legal) (hv : v.legal) (hd : DiffBy k d w v)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c)
    (hb : -2 < b) (hsep : side.sign*lam k-d = -side.sign*lam k*(1+b))
    {P : Measure HField} [IsProbabilityMeasure P] (hP : PocketFields k w c P) :
    let U (i : AllDisks c) := secondPocketWord k d b w (allRepresentative i)
    let V (i : AllDisks c) (H : HField) :=
      (allRepresentative i).inPocket k (if (allRepresentative i).side = side then shift H (-d) else H)
    let X (i : AllDisks c) (H : HField) :=
      if (allRepresentative i).side = side then graphPath k (U i) (V i H) else default
    ∃ κ : AllDisks c → Kernel Curve HField, ∃ hκ : ∀ i, IsMarkovKernel (κ i),
      letI := hκ
      Given P (fun H i => X i H) (fun H i => V i H)
        (fun x => Measure.infinitePi (fun i => κ i (x i))) ∧
      (∀ i, (allRepresentative i).side = side →
        ∀ᵐ x ∂P.map (X i), PocketFields k (U i) x (κ i x)) ∧
      (∀ i, (allRepresentative i).side ≠ side →
        ∀ᵐ x ∂P.map (X i), κ i x = P.map (V i)) := by
  dsimp only
  classical
  letI := countable_all_disks hc
  let U (i : AllDisks c) := secondPocketWord k d b w (allRepresentative i)
  let V (i : AllDisks c) (H : HField) :=
    (allRepresentative i).inPocket k (if (allRepresentative i).side = side then shift H (-d) else H)
  let X (i : AllDisks c) (H : HField) :=
    if (allRepresentative i).side = side then graphPath k (U i) (V i H) else default
  have hlocal (i : AllDisks c) (hs : (allRepresentative i).side = side) :
      (U i).legal ∧ (allRepresentative i).readsWord v (U i) b ∧ HasLawOn P (V i) ((U i).field k) := by
    simpa only [U,secondPocketWord,V,if_pos hs] using shifted_pocket_fieldLaw_fixed hk.1 hw hv hd (all_rep_info i).1 hb
      (by rw [hs]; exact hsep) hP
  have hi (i : AllDisks c) : (allRepresentative i).eligible w c :=
    ⟨(all_rep_info i).1,Or.inr (Or.inl hw)⟩
  have hshift : Measurable (fun H : HField => shift H (-d)) := N25_2.measurable_add_fld _
  have hV (i : AllDisks c) : Measurable (V i) := by
    by_cases hs : (allRepresentative i).side = side
    · simp only [V,if_pos hs]
      exact (hP.1 _ (hi i)).1.comp hshift
    · simp only [V,if_neg hs]
      exact (hP.1 _ (hi i)).1
  let f (i : AllDisks c) (H : HField) : HField :=
    if (allRepresentative i).side = side then shift H (-d) else H
  have hf (i : AllDisks c) : Measurable (f i) := by
    by_cases hs : (allRepresentative i).side = side
    · simp only [f,if_pos hs]
      exact hshift
    · simp only [f,if_neg hs]
      exact measurable_id
  have he (i : AllDisks c) (H : HField) : V i H = f i ((allRepresentative i).inPocket k H) := by
    by_cases hs : (allRepresentative i).side = side
    · simpa only [V,f,if_pos hs] using N14_1.inPocket_shift (all_rep_info i).1 k (-d) H
    · simp [V,f,hs]
  have hInd : iIndepFun V P := ((independent_all_fields hw hP).comp f hf).congr
    fun i => ae_of_all _ fun H => (he i H).symm
  let g (i : AllDisks c) (H : HField) :=
    if (allRepresentative i).side = side then graphPath k (U i) H else default
  have hg (i : AllDisks c) : Measurable (g i) := by
    by_cases hs : (allRepresentative i).side = side
    · have hGr : FieldGraph k (U i) (graphPath k (U i)) :=
        Classical.epsilon_spec (N4_1Stage.exists_fieldGraph hk.1 (hlocal i hs).1.1)
      simpa only [g,if_pos hs] using hGr.1
    · simp only [g,hs,if_false]
      exact measurable_const
  have hX (i : AllDisks c) : Measurable (X i) := (hg i).comp (hV i)
  have hIndPair : iIndepFun (fun i H => (X i H,V i H)) P :=
    hInd.comp (fun i H => (g i H,H)) (fun i => (hg i).prodMk measurable_id)
  have hK (i : AllDisks c) : ∃ K : Curve → Measure HField,
      Given P (X i) (V i) K ∧
      ((allRepresentative i).side = side → ∀ᵐ x ∂P.map (X i), PocketFields k (U i) x (K x)) ∧
      ((allRepresentative i).side ≠ side → ∀ᵐ x ∂P.map (X i), K x = P.map (V i)) := by
    by_cases hs : (allRepresentative i).side = side
    · have hpath : PathOf k (U i) P (V i) (X i) := by
        simpa only [X,if_pos hs] using pathOf_graphPath hk.1 (hlocal i hs).1.1 (hlocal i hs).2.2
      haveI := N4_1.isProbabilityMeasure_paired hk.1 (hlocal i hs).1.1
      obtain ⟨K,hK,hfields⟩ := conditional_of_joint_eq (Q := paired k (U i)) (C := Prod.fst) (D := Prod.snd) (hX i).aemeasurable (hV i).aemeasurable (hpath.2.trans Measure.map_id.symm)
        ((n4_5 k (U i) hk (N5_2.ready_of_legal (hlocal i hs).1)).2.1)
      exact ⟨K,hK,fun _ => hfields,fun h => (h hs).elim⟩
    · let K : Curve → Measure HField := fun _ => P.map (V i)
      haveI := (Measure.isProbabilityMeasure_map_iff (hV i).aemeasurable).2 (inferInstance : IsProbabilityMeasure P)
      refine ⟨K,⟨(hX i).aemeasurable,(hV i).aemeasurable,aemeasurable_const,
        ae_of_all _ fun _ => inferInstance,?_⟩,fun h => (hs h).elim,fun _ => ae_of_all _ fun _ => rfl⟩
      intro A B hA hB
      by_cases hm : (default : Curve) ∈ A
      · have he : {H | X i H ∈ A ∧ V i H ∈ B} = V i ⁻¹' B := by ext H; simp [X,hs,hm]
        have he' : X i ⁻¹' A = univ := by ext H; simp [X,hs,hm]
        rw [he,he',Measure.restrict_univ]
        change P (V i ⁻¹' B) = ∫⁻ _ : HField, P.map (V i) B ∂P
        rw [lintegral_const,measure_univ,mul_one]
        exact (Measure.map_apply (hV i) hB).symm
      · have he : {H | X i H ∈ A ∧ V i H ∈ B} = ∅ := by ext H; simp [X,hs,hm]
        have he' : X i ⁻¹' A = ∅ := by ext H; simp [X,hs,hm]
        rw [he,he',measure_empty,Measure.restrict_empty,lintegral_zero_measure]
  choose K hK hactive hpassive using hK
  obtain ⟨κ,hκ,hκK,hGiven⟩ := given_independent_coordinates hX hV hIndPair hK
  refine ⟨κ,hκ,hGiven,fun i hs => ?_,fun i hs => ?_⟩
  · filter_upwards [hκK i,hactive i hs] with x he h
    rwa [he]
  · filter_upwards [hκK i,hpassive i hs] with x he h
    exact he.trans h

end IGBlueprint.Lib.N5_3
