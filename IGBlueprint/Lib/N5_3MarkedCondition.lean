import IGBlueprint.Lib.N5_3MarkedCellRead
import IGBlueprint.Lib.N5_3IndependentKernel
import IGBlueprint.Lib.N5_3IteratedDisintegration

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

def orderedWordKernel (k : ℝ) (hk : 0 < k) : Kernel Word HField := by
  let L := (exists_word_field_kernel k hk).choose
  have hL : Measurable L := (exists_word_field_kernel k hk).choose_spec.1
  let R (w : Word) := if L w univ = 1 then L w else Measure.dirac 0
  have hR : Measurable R := Measurable.ite
    (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hL) measurable_const)
    hL measurable_const
  exact ⟨R,hR⟩

instance orderedWordKernel_markov (k : ℝ) (hk : 0 < k) : IsMarkovKernel (orderedWordKernel k hk) := by
  constructor
  intro w
  change IsProbabilityMeasure (if (exists_word_field_kernel k hk).choose w univ = 1 then
      (exists_word_field_kernel k hk).choose w else Measure.dirac 0)
  split_ifs with h
  · exact ⟨h⟩
  · infer_instance

theorem orderedWordKernel_spec {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    orderedWordKernel k hk w = w.field k := by
  have h := (exists_word_field_kernel k hk).choose_spec.2 w hw
  haveI := N2_3KK.isProbabilityMeasure_coupled hk hw
  have hprob : IsProbabilityMeasure (w.field k) := by
    rw [←N4_1.coupled_snd' hk hw]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  change (if (exists_word_field_kernel k hk).choose w univ = 1 then
    (exists_word_field_kernel k hk).choose w else Measure.dirac 0) = _
  rw [if_pos (h.symm ▸ hprob.measure_univ),h]

/-- For any finite family of distinct valid labels, the normalized
conditional law is the measurable product of its prescribed word fields. -/
def MarkedCondition (k d b : ℝ) (hk : 0 < k) (w : Word) (side : Side)
    (η : Kernel (Curve × Curve) HField) (z : Curve × Curve) : Prop :=
  ∀ s : Finset MarkLabel, (∀ l ∈ s, markCellValid side z l) →
    (η z).map (fun H (l : s) => markedRead k d side l.val (z,H)) =
      Measure.infinitePi (fun l : s => orderedWordKernel k hk (markedWord k d b w side l.val z))

theorem measurableSet_markedCondition (k d b : ℝ) (hk : 0 < k) (w : Word) (side : Side)
    (η : Kernel (Curve × Curve) HField) [IsMarkovKernel η] :
    MeasurableSet {z | MarkedCondition k d b hk w side η z} := by
  unfold MarkedCondition
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro s
  let F : (Curve × Curve) × HField → (s → HField) :=
    fun z l => markedRead k d side l.val z
  have hF : Measurable F := measurable_pi_iff.2 fun l => measurable_markedRead k d side l.val
  let K : Kernel (Curve × Curve) (s → HField) := (Kernel.id ×ₖ η).map F
  have hK (z : Curve × Curve) : K z = (η z).map (fun H => F (z,H)) := by
    change ((Kernel.id ×ₖ η).map F) z = _
    rw [Kernel.map_apply _ hF,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,Measure.map_map hF measurable_prodMk_left]
    rfl
  let L (l : s) : Kernel (Curve × Curve) HField :=
    (orderedWordKernel k hk).comap (markedWord k d b w side l.val) (measurable_markedWord k d b w side l.val)
  letI (l : s) : IsMarkovKernel (L l) := inferInstance
  have hL : Measurable (fun z : Curve × Curve => Measure.infinitePi (fun l => L l z)) := measurable_infinite_kernel L
  have hEq : MeasurableSet {z : Curve × Curve | K z = Measure.infinitePi (fun l => L l z)} := by
    have he : {z : Curve × Curve | K z = Measure.infinitePi (fun l => L l z)} =
        ⋂ t : Finset ℕ, {z | K z (AeFactor.piGen (s → HField) t) =
          Measure.infinitePi (fun l => L l z) (AeFactor.piGen (s → HField) t)} := by
      ext z
      simp only [mem_setOf_eq,mem_iInter]
      constructor
      · intro h t; rw [h]
      · intro h
        exact AeFactor.ext_piGen h
    rw [he]
    apply MeasurableSet.iInter
    intro t
    exact measurableSet_eq_fun (K.measurable_coe (AeFactor.measurableSet_piGen t))
      ((Measure.measurable_coe (AeFactor.measurableSet_piGen t)).comp hL)
  have hAll : MeasurableSet {z : Curve × Curve | ∀ l ∈ s, markCellValid side z l} := by
    have he : {z : Curve × Curve | ∀ l ∈ s, markCellValid side z l} =
        ⋂ l ∈ s, {z | markCellValid side z l} := by ext z; simp
    rw [he]
    exact s.measurableSet_biInter (fun l _ => measurable_markCellValid side l)
  have hSet : {z : Curve × Curve | (∀ l ∈ s, markCellValid side z l) →
      (η z).map (fun H (l : s) => markedRead k d side l.val (z,H)) =
        Measure.infinitePi (fun l : s => orderedWordKernel k hk (markedWord k d b w side l.val z))} =
      {z | ∀ l ∈ s, markCellValid side z l}ᶜ ∪ {z | K z = Measure.infinitePi (fun l => L l z)} := by
    ext z
    simp only [mem_setOf_eq,mem_union,mem_compl_iff,imp_iff_not_or]
    rw [hK]
    rfl
  rw [hSet]
  exact hAll.compl.union hEq

/-- The measurable countable-label tests follow from the actual independent
final component laws. -/
theorem markedCondition_of_cell_law {k d b : ℝ} (hk : 0 < k)
    {w v : Word} (hw : w.legal) (hv : v.legal) (hd : DiffBy k d w v) (hb : -2 < b)
    {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c) (hy : Pasted c y side)
    {η : Kernel (Curve × Curve) HField} [IsMarkovKernel η]
    (hI : iIndepFun (cellRead (c := c) (y := y) (side := side) k d) (η (c,y)))
    (hLaw : ∀ a : CellLabels c y side, (η (c,y)).map (cellRead k d a) = (cellWord k d b w a).field k) :
    MarkedCondition k d b hk w side η (c,y) := by
  intro s hs
  choose A hA using fun l : s => mark_valid_corresponds hc hy (hs l.val l.property)
  have hi : Function.Injective A := by
    intro l m he
    apply Subtype.ext
    exact markCorresponds_unique_mark hc hy (hA l) (he.symm ▸ hA m)
  have hF (l : s) : Measurable (fun H => markedRead k d side l.val ((c,y),H)) :=
    (measurable_markedRead k d side l.val).comp measurable_prodMk_left
  have hI' : iIndepFun (fun l : s => fun H => markedRead k d side l.val ((c,y),H)) (η (c,y)) :=
    (hI.precomp hi).congr (fun l => ae_of_all _ fun H => (markedRead_spec hc hy (hA l) H).symm)
  rw [hI'.map_fun_eq_infinitePi_map hF]
  congr 1
  funext l
  have hread : (fun H => markedRead k d side l.val ((c,y),H)) = cellRead k d (A l) := funext fun H => markedRead_spec hc hy (hA l) H
  rw [hread,hLaw,markedWord_spec hk hw hv hd hb hc hy (hA l)]
  apply (orderedWordKernel_spec hk ?_).symm
  unfold cellWord
  split_ifs with h
  · exact (pocketWord_reads (all_rep_info (cellInner (A l).1 h (A l).2)).1 _ _).1
  · exact (pocketWord_reads (all_rep_info (A l).1).1 _ _).1


/-- Each measurable finite test gives independence and its individual
marginal identities on the finite family of valid labels. -/
theorem markedCondition_finite {k d b : ℝ} {hk : 0 < k} {w : Word} {side : Side}
    {η : Kernel (Curve × Curve) HField} [IsMarkovKernel η] {z : Curve × Curve}
    (h : MarkedCondition k d b hk w side η z) (s : Finset MarkLabel)
    (hs : ∀ l ∈ s, markCellValid side z l) :
    iIndepFun (fun l : s => fun H => markedRead k d side l.val (z,H)) (η z) ∧
      ∀ l : s, (η z).map (fun H => markedRead k d side l.val (z,H)) =
        orderedWordKernel k hk (markedWord k d b w side l.val z) := by
  have hF (l : s) : Measurable (fun H => markedRead k d side l.val (z,H)) :=
    (measurable_markedRead k d side l.val).comp measurable_prodMk_left
  have hEq := h s hs
  have hM (l : s) : (η z).map (fun H => markedRead k d side l.val (z,H)) =
      orderedWordKernel k hk (markedWord k d b w side l.val z) := by
    have he := congrArg (fun μ : Measure (s → HField) => μ.map (fun f => f l)) hEq
    rw [Measure.map_map (measurable_pi_apply l) (measurable_pi_iff.2 hF),Measure.infinitePi_map_eval] at he
    exact he
  refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hF).2 ?_,hM⟩
  rw [hEq]
  congr 1
  exact funext fun l => (hM l).symm

theorem cell_law_of_markedCondition {k d b : ℝ} {hk : 0 < k}
    {w v : Word} (hw : w.legal) (hv : v.legal) (hd : DiffBy k d w v) (hb : -2 < b)
    {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c) (hy : Pasted c y side)
    {η : Kernel (Curve × Curve) HField} [IsMarkovKernel η]
    (h : MarkedCondition k d b hk w side η (c,y)) :
    iIndepFun (cellRead (c := c) (y := y) (side := side) k d) (η (c,y)) ∧
      ∀ a : CellLabels c y side, (η (c,y)).map (cellRead k d a) = (cellWord k d b w a).field k := by
  choose L hL using fun a : CellLabels c y side => markedCell_of_label hc hy a
  have hi : Function.Injective L := fun a a' he => markCorresponds_unique_cell (hL a) (he.symm ▸ hL a')
  have hvL (a : CellLabels c y side) : markCellValid side (c,y) (L a) := markCorresponds_valid hc hy (hL a)
  refine ⟨?_,?_⟩
  · rw [iIndepFun_iff_finset]
    intro s
    let t := s.image L
    let f : s → t := fun a => ⟨L a.val,Finset.mem_image.2 ⟨a.val,a.property,rfl⟩⟩
    have hf : Function.Injective f := fun a a' he => Subtype.ext (hi (congrArg Subtype.val he))
    have ht (l : MarkLabel) (hl : l ∈ t) : markCellValid side (c,y) l := by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.1 hl
      exact hvL a
    obtain ⟨hI,_⟩ := markedCondition_finite h t ht
    exact (hI.precomp hf).congr (fun a => ae_of_all _ fun H => markedRead_spec hc hy (hL a.val) H)
  · intro a
    let s : Finset MarkLabel := {L a}
    have hs (l : MarkLabel) (hl : l ∈ s) : markCellValid side (c,y) l := by
      rw [Finset.mem_singleton] at hl
      exact hl.symm ▸ hvL a
    obtain ⟨_,hM⟩ := markedCondition_finite h s hs
    have he := hM ⟨L a,Finset.mem_singleton_self _⟩
    have hread : (fun H => markedRead k d side (L a) ((c,y),H)) = cellRead k d a := funext fun H => markedRead_spec hc hy (hL a) H
    rw [hread,markedWord_spec hk hw hv hd hb hc hy (hL a),orderedWordKernel_spec hk ?_] at he
    · exact he
    · unfold cellWord
      split_ifs with h'
      · exact (pocketWord_reads (all_rep_info (cellInner a.1 h' a.2)).1 _ _).1
      · exact (pocketWord_reads (all_rep_info a.1).1 _ _).1

end IGBlueprint.Lib.N5_3
