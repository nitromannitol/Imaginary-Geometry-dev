import IGBlueprint.Lib.N3_2Orders
import IGBlueprint.Lib.N6_3Match
import IGBlueprint.Lib.N5_2CenterField
import IGBlueprint.Lib.N5_2PocketField
import IGBlueprint.Lib.N7_1Flow
import InteractingSLE.Spec.Sec7.Prop74ProofWord
import InteractingSLE.Spec.Seal.Final

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Sec7

/-- A word with its only two marks at the opening has exactly the two seed
weights determined by the boundary heights and the angle. -/
theorem two_height_word (k l r θ : ℝ) :
    (⟨prop74Data l r,{0}⟩ : Steps).word k 0 θ =
      Word.adjacent ((l-θ*chi k)/lam k-1) ((r+θ*chi k)/lam k-1) := by
  let D : Steps := ⟨prop74Data l r,{0}⟩
  have hL : (D.word k 0 θ).left.length=1 := by
    simp [Steps.word,D,flowLineNL_prop74Data]
  have hR : (D.word k 0 θ).right.length=1 := by
    simp [Steps.word,D,flowLineNR_prop74Data]
  have heL : (D.word k 0 θ).left=[(0,(l-θ*chi k)/lam k-1)] := by
    apply List.ext_getElem (by simpa using hL)
    intro i hi _
    have hi0 : i=0 := by omega
    subst i
    simp only [Steps.word,List.getElem_ofFn,List.getElem_cons_zero]
    apply Prod.ext
    · simpa [D] using flowLineXL_prop74Data l r ⟨0,by rw [flowLineNL_prop74Data]; exact Nat.zero_lt_one⟩
    · simpa [D] using flowLineRhoL_prop74Data k l r θ ⟨0,by rw [flowLineNL_prop74Data]; exact Nat.zero_lt_one⟩
  have heR : (D.word k 0 θ).right=[(0,(r+θ*chi k)/lam k-1)] := by
    apply List.ext_getElem (by simpa using hR)
    intro i hi _
    have hi0 : i=0 := by omega
    subst i
    simp only [Steps.word,List.getElem_ofFn,List.getElem_cons_zero]
    apply Prod.ext
    · simpa [D] using flowLineXR_prop74Data l r ⟨0,by rw [flowLineNR_prop74Data]; exact Nat.zero_lt_one⟩
    · simpa [D] using flowLineRhoR_prop74Data k l r θ ⟨0,by rw [flowLineNR_prop74Data]; exact Nat.zero_lt_one⟩
  change D.word k 0 θ=_
  cases h : D.word k 0 θ with
  | mk L R =>
    rw [h] at heL heR
    simp only [Word.adjacent,Word.mk.injEq]
    exact ⟨heL,heR⟩

/-- The two adjacent words in the reversal rectangle come from the same
piecewise constant data with angle difference (b+2)λ/χ. -/
theorem adjacent_pair_words {k a b : ℝ} (hk : flowing k) (hb : -2<b) :
    let D := N5_2.wordSteps k (Word.adjacent a (b+2))
    let d := (b+2)*lam k
    let θ := -d/chi k
    D.word k 0 0=Word.adjacent a (b+2) ∧
      D.word k 0 θ=Word.adjacent (a+b+2) 0 ∧ θ<0 ∧ θ*chi k= -d := by
  intro D d θ
  have hLam := N5_3.lam_pos hk.1
  have hχ : 0<chi k := Sec4.chiC_pos hk.1 hk.2
  have hd : 0<d := mul_pos (by linarith) hLam
  have hθ : θ<0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hd) hχ
  have hθd : θ*chi k= -d := div_mul_cancel₀ _ hχ.ne'
  have hD : D=⟨prop74Data (lam k*(1+a)) (lam k*(1+(b+2))),{0}⟩ := by
    have hm : D.changes={0} := by
      apply Finset.coe_injective
      rw [Finset.coe_singleton]
      exact (N5_2.wordSteps_marks k (Word.adjacent a (b+2))).trans (N6_3Nest.adj_marks a (b+2))
    have hv : D.value=prop74Data (lam k*(1+a)) (lam k*(1+(b+2))) := by
      funext x
      change (Word.adjacent a (b+2)).heights k x=_
      rw [N6_3Nest.adj_heights]
      unfold prop74Data
      split_ifs <;> simp [sleLambda] <;> ring
    change (⟨D.value,D.changes⟩ : Steps)=_
    rw [hv,hm]
  refine ⟨?_,?_,hθ,hθd⟩
  · rw [hD,two_height_word]
    congr 1 <;> field_simp [hLam.ne'] <;> ring
  · rw [hD,two_height_word,hθd]
    congr 1 <;> dsimp [d] <;> field_simp [hLam.ne'] <;> ring

/-- The actual common-field pair for the adjacent rectangle exists with both
completed chordal marginals and the ordered-prefix property. -/
theorem exists_adjacent_actual_pair {k a b : ℝ} (hk : flowing k) (ha : -2<a) (hb : -2<b) :
    let w := Word.adjacent a (b+2)
    let v := Word.adjacent (a+b+2) 0
    let D := N5_2.wordSteps k w
    let d := (b+2)*lam k
    let θ := -d/chi k
    let P := w.field k
    ∃ ηL ηR : HField→ℝ≥0→ℂ, ∃ ζL ζR : HField→ℝ≥0∞,
      IsFlowLine k D.value D.changes 0 0 P id ηL ζL ∧
      IsFlowLine k D.value D.changes 0 θ P id ηR ζR ∧
      P.map (fun H=>completedTrace (ηL H) (ζL H))=chordal k w ∧
      P.map (fun H=>completedTrace (ηR H) (ζR H))=chordal k v ∧
      (∀ᵐ H ∂P, ζL H=⊤ ∧ ζR H=⊤) ∧
      ∀ᵐ H ∂P,∀ u t : ℝ≥0,HasOrderedProperCompletions (ηR H) u (ηL H) t := by
  intro w v D d θ P
  haveI : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (w.field k)
    haveI := N4_1.isProbabilityMeasure_paired hk.1 (ordered_adj a (b+2))
    rw [←N4_1.paired_snd' hk.1 (ordered_adj a (b+2))]
    infer_instance
  obtain ⟨hwordL,hwordR,hθ,hθd⟩ := adjacent_pair_words (a:=a) hk hb
  have hlegal (l r : ℝ) (hl : -2<l) (hr : -2<r) : (Word.adjacent l r).legal := by
    refine ⟨ordered_adj _ _,fun s t ht=>?_⟩
    rw [cum_adjacent_side _ _ _ ht]
    cases s
    · exact hl
    · exact hr
  have hw : w.legal := hlegal a (b+2) ha (by linarith)
  have hv : v.legal := hlegal (a+b+2) 0 (by linarith) (by norm_num)
  have hlegL : (D.word k 0 0).legal := hwordL ▸ hw
  have hlegR : (D.word k 0 θ).legal := hwordR ▸ hv
  have hD : D.valid := N5_2.wordSteps_valid k w
  have hG : IsGFFWithBoundaryData P id D.value D.changes :=
    N5_2.gff_wordSteps hk.1 hw.1 measurable_id Measure.map_id
  obtain ⟨ηL,ζL,hL⟩ := N7_1L.exists_isFlowLine_pos hk.1 hD (x:=0) (θ:=0) hG
  obtain ⟨ηR,ζR,hR⟩ := N7_1L.exists_isFlowLine_pos hk.1 hD (x:=0) (θ:=θ) hG
  have hmap {η : HField→ℝ≥0→ℂ} {ζ : HField→ℝ≥0∞} {α : ℝ}
      (hf : IsFlowLine k D.value D.changes 0 α P id η ζ)
      (hleg : (D.word k 0 α).legal) :
      P.map (fun H=>completedTrace (η H) (ζ H))=chordal k (D.word k 0 α) := by
    have hm := N7_1L.aemeasurable_ct hk.1 hleg hf
    simp only [N7_1L.map_translate_zero] at hm
    have hB : BoundaryLine k D 0 α P id (fun H=>completedTrace (η H) (ζ H)) :=
      ⟨hm,η,ζ,hf,Eventually.of_forall fun _=>rfl⟩
    obtain ⟨H',-,hpath⟩ := N5_2.pathOf_boundary' hk.1 hleg hB
    unfold PathOf at hpath
    simp only [N7_1L.map_translate_zero] at hpath
    rw [←N4_5ZT.paired_fst hk.1 hleg.1,←hpath.2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpath.1]
    rfl
  have htopL := N5_2.ae_life_top hk.1 hlegL hL
  have htopR := N5_2.ae_life_top hk.1 hlegR hR
  have hord := (Seal.Final.IsFlowLine_stays_right_of_lt hk.1 hk.2 hD le_rfl hθ hG hR hL).1
  refine ⟨ηL,ηR,ζL,ζR,hL,hR,by rw [hmap hL hlegL,hwordL],by rw [hmap hR hlegR,hwordR],
    htopL.and htopR,?_⟩
  filter_upwards [hord,htopL,htopR] with H ho hLtop hRtop u t
  exact ho u t (by rw [hRtop]; exact ENNReal.coe_lt_top) (by rw [hLtop]; exact ENNReal.coe_lt_top)

end IGBlueprint.Lib.N3_2
