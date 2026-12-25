import MoT.Sk13JoinA
import MoT.S13G
import MoT.S13M
import MoT.S13X

/-!
# Join of Sections 12 and 13, part B: the calculus of two rays; 13.A, 13.B, 13.I, 13.U, 13.T.

`Cut γ x y` is Theorem 13.3 for the weights `x`, `y` and every representation. Order of the proof: `Cut 2 w`, `Cut w 2` (13.A), `Cut u (2-u)` (13.B),
`Cut x (2i)` by gluing (13.I), `Cut (2i) x` by reflection, `LeftLaw b z` for `z ≥ 2`, all `Cut a b` (13.T). The critical weight is not used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk13

open MoT.Anc

variable {γ x y z w : ℝ}

/-! ## Regular representations -/

/-- A probability law on regular chains which represents `P_w`. -/
structure RegRep (γ w : ℝ) (ρ : Measure (RawChain HField)) : Prop where
  prob : IsProbabilityMeasure ρ
  rep : Represents γ w ρ
  reg : ∀ᵐ r ∂ρ, RegChain γ r

theorem half_lt_two (hγ : γ ∈ Ioo 0 2) : γ ^ 2 / 2 < 2 := by have := hγ.1; have := hγ.2; nlinarith

/-- 13.1, clause 1, off the critical weight: from 11.6. -/
theorem aux_thick (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) : auxLaw γ w = wedge γ w := (law_snd (MoT.Sk11.join_11_6 hγ hw).2.1).2

theorem exists_reg (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : ∃ ρ, RegRep γ w ρ := by
  rcases le_or_gt w (γ ^ 2 / 2) with h | h
  · obtain ⟨ρ, h1, h2, h3, -⟩ := MoT.S13P1.middle_regular hγ hw h
    exact ⟨ρ, h1, h2, h3.mono fun _ h => h.1⟩
  · exact ⟨rawWedge γ w, inferInstance, rep_wedge (aux_thick hγ h), reg_thick hγ h.le⟩

/-- Every representation is regular. -/
theorem reg_of_rep (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {ρ : Measure (RawChain HField)} (h : Represents γ w ρ) : RegRep γ w ρ := by
  obtain ⟨ρ', h'⟩ := exists_reg hγ hw
  have := h'.prob; have := rep_prob h
  exact ⟨this, h, (MoT.S13R1.same_law hγ (rep_eq h h'.rep) h'.reg).1.1⟩

theorem RegRep.map {ρ : Measure (RawChain HField)} (h : RegRep γ w ρ) : ρ.map (plainBeads γ) = auxLaw γ w := h.rep.2

/-- The wedge itself. -/
theorem reg_wedge (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) : RegRep γ w (rawWedge γ w) :=
  ⟨inferInstance, rep_wedge (aux_thick hγ hw), reg_thick hγ hw.le⟩

theorem aem_sides (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) {ρ : Measure (RawChain HField)} (h : RegRep γ w ρ) :
    AEMeasurable (sides γ) (cutAux γ x y ρ) := by
  have := h.prob
  rw [fan_one hγ hx hy]
  exact (aemeasurable_sector hγ (pos2 hx hy) (reg_labels h.reg) 0).prodMk (aemeasurable_sector hγ (pos2 hx hy) (reg_labels h.reg) 1)

theorem aem_withSides (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) {ρ : Measure (RawChain HField)} (h : RegRep γ w ρ) :
    AEMeasurable (withSides γ) (cutAux γ x y ρ) :=
  ((measurable_plainBeads γ).comp (RawChain.measurable_map measurable_fst)).aemeasurable.prodMk (aem_sides hγ hx hy h)

theorem aem_fan (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} (h : RegRep γ w ρ) (i : Fin 3) :
    AEMeasurable (sector γ i) (fan3 γ x y z ρ) := by
  have := h.prob
  exact aemeasurable_sector hγ (pos3 hx hy hz) (reg_labels h.reg) i

/-- **13.3 for one representation gives it for all** (13.R). -/
theorem cut_of_one (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) {ρ' : Measure (RawChain HField)} (h' : RegRep γ (x + y) ρ')
    (hl : HasLawOn (cutAux γ x y ρ') (sides γ) ((auxLaw γ x).prod (auxLaw γ y))) (hm : CutMatches γ (cutAux γ x y ρ')) : Cut γ x y := by
  intro ρ hρ
  have := h'.prob; have := rep_prob hρ
  have e := rep_eq hρ h'.rep
  refine ⟨?_, MoT.S13R1.same_matching hγ hx hy e h'.reg hm⟩
  have hg : Measurable fun q : Chain (DBead γ 1) × (Fin 2 → Chain (Bead γ)) => (q.2 0, q.2 1) :=
    ((measurable_pi_apply 0).comp measurable_snd).prodMk ((measurable_pi_apply 1).comp measurable_snd)
  have h1 := law_comp ((MoT.S13R1.same_law hγ e h'.reg).2 _ (pos2 hx hy)).1 hg
  have h2 := law_comp ((MoT.S13R1.same_law hγ (rfl : ρ'.map (plainBeads γ) = _) h'.reg).2 _ (pos2 hx hy)).1 hg
  rw [fan_one hγ hx hy] at hl ⊢
  rw [law_eq hl h2]
  exact h1

/-! ## One chain with two rays -/

section Two

variable (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ ρU ρV : Measure (RawChain HField)} (h : RegRep γ w ρ)

include hγ hx hy hz h

/-- `U` with its cut `(A, B)`. -/
theorem inner_left (hU : HasLawOn (cutAux γ (x + y) z ρ) (sector γ 0) (auxLaw γ (x + y))) (hρU : RegRep γ (x + y) ρU) :
    HasLawOn (cutAux γ x y ρU) (sides γ) ((fan3 γ x y z ρ).map fun r => (sector γ 0 r, sector γ 1 r)) := by
  have := h.prob; have := hρU.prob
  rw [← hρU.map] at hU
  have h1 := law_comp (((MoT.S13S2.inner_cut_law hγ hx hy hz h.reg).2 ρU hρU.reg).1 hU) measurable_snd
  refine ⟨aem_sides hγ hx hy hρU, ?_⟩
  rw [h1.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (aem_withSides hγ hx hy hρU)]
  rfl

/-- `V` with its cut `(B, C)`. -/
theorem inner_right (hV : HasLawOn (cutAux γ x (y + z) ρ) (sector γ 1) (auxLaw γ (y + z))) (hρV : RegRep γ (y + z) ρV) :
    HasLawOn (cutAux γ y z ρV) (sides γ) ((fan3 γ x y z ρ).map fun r => (sector γ 1 r, sector γ 2 r)) := by
  have := h.prob; have := hρV.prob
  rw [← hρV.map] at hV
  have h1 := law_comp (((MoT.S13S2.inner_cut_law hγ hx hy hz h.reg).1 ρV hρV.reg).1 hV) measurable_snd
  refine ⟨aem_sides hγ hy hz hρV, ?_⟩
  rw [h1.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (aem_withSides hγ hy hz hρV)]
  rfl

/-- `A` is independent of `B`. -/
theorem pair_left (hV : HasLawOn (cutAux γ x (y + z) ρ) (sides γ) ((auxLaw γ x).prod (auxLaw γ (y + z)))) :
    HasLawOn (fan3 γ x y z ρ) (fun r => (sector γ 0 r, sector γ 1 r)) ((auxLaw γ x).prod ((fan3 γ x y z ρ).map (sector γ 1))) := by
  obtain ⟨ρV, hρV⟩ := exists_reg hγ (add_pos hy hz)
  have := h.prob; have := hρV.prob
  rw [← hρV.map] at hV
  have h1 := ((MoT.S13S2.inner_cut_law hγ hx hy hz h.reg).1 ρV hρV.reg).2 _ hV
  have : IsProbabilityMeasure ((cutAux γ y z ρV).map (withSides γ)) := by
    have : IsProbabilityMeasure (cutAux γ y z ρV) := by unfold cutAux; infer_instance
    exact (Measure.isProbabilityMeasure_map_iff (aem_withSides hγ hy hz hρV)).2 this
  have hg : Measurable fun q : Chain (Bead γ) × Chain (Bead γ) × Chain (Bead γ) => q.2.1 := measurable_fst.comp measurable_snd
  have h2 := law_comp h1 (measurable_fst.prodMk (hg.comp measurable_snd))
  have e := prod_map_snd (μ := auxLaw γ x) (ν := (cutAux γ y z ρV).map (withSides γ)) hg
  have : IsProbabilityMeasure (((cutAux γ y z ρV).map (withSides γ)).map fun q => q.2.1) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have h3 : HasLawOn (fan3 γ x y z ρ) (fun r => (sector γ 0 r, sector γ 1 r)) _ := ⟨h2.1, h2.2.trans e⟩
  rwa [(law_snd h3).2]

/-- `B` is independent of `C`. -/
theorem pair_right (hU : HasLawOn (cutAux γ (x + y) z ρ) (sides γ) ((auxLaw γ (x + y)).prod (auxLaw γ z))) :
    HasLawOn (fan3 γ x y z ρ) (fun r => (sector γ 1 r, sector γ 2 r)) (((fan3 γ x y z ρ).map (sector γ 1)).prod (auxLaw γ z)) := by
  obtain ⟨ρU, hρU⟩ := exists_reg hγ (add_pos hx hy)
  have := h.prob; have := hρU.prob
  rw [← hρU.map] at hU
  have h1 := ((MoT.S13S2.inner_cut_law hγ hx hy hz h.reg).2 ρU hρU.reg).2 _ hU
  have : IsProbabilityMeasure ((cutAux γ x y ρU).map (withSides γ)) := by
    have : IsProbabilityMeasure (cutAux γ x y ρU) := by unfold cutAux; infer_instance
    exact (Measure.isProbabilityMeasure_map_iff (aem_withSides hγ hx hy hρU)).2 this
  have hg : Measurable fun q : Chain (Bead γ) × Chain (Bead γ) × Chain (Bead γ) => q.2.2 := measurable_snd.comp measurable_snd
  have h2 := law_comp h1 ((hg.comp measurable_fst).prodMk measurable_snd)
  have e := prod_map_fst (μ := (cutAux γ x y ρU).map (withSides γ)) (ν := auxLaw γ z) hg
  have : IsProbabilityMeasure (((cutAux γ x y ρU).map (withSides γ)).map fun q => q.2.2) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have h3 : HasLawOn (fan3 γ x y z ρ) (fun r => (sector γ 1 r, sector γ 2 r)) _ := ⟨h2.1, h2.2.trans e⟩
  rwa [(law_fst h3).2]

/-- `(A, B)` is independent of `C`, and `A` of `(B, C)`: only the second is needed. -/
theorem triple_right (hU : HasLawOn (cutAux γ (x + y) z ρ) (sides γ) ((auxLaw γ (x + y)).prod (auxLaw γ z))) (hC : Cut γ x y) :
    HasLawOn (fan3 γ x y z ρ) (fun r => (sector γ 0 r, sector γ 1 r, sector γ 2 r)) ((auxLaw γ x).prod ((auxLaw γ y).prod (auxLaw γ z))) := by
  obtain ⟨ρU, hρU⟩ := exists_reg hγ (add_pos hx hy)
  have := h.prob; have := hρU.prob
  rw [← hρU.map] at hU
  have h1 := ((MoT.S13S2.inner_cut_law hγ hx hy hz h.reg).2 ρU hρU.reg).2 _ hU
  have h2 := law_comp (g := fun q : (Chain (Bead γ) × Chain (Bead γ) × Chain (Bead γ)) × Chain (Bead γ) => (q.1.2, q.2)) h1
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have : SFinite ((cutAux γ x y ρU).map (withSides γ)) := by
    have : IsProbabilityMeasure (cutAux γ x y ρU) := by unfold cutAux; infer_instance
    infer_instance
  rw [prod_map_fst (g := fun q : Chain (Bead γ) × Chain (Bead γ) × Chain (Bead γ) => q.2) measurable_snd,
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (aem_withSides hγ hx hy hρU)] at h2
  have e : (cutAux γ x y ρU).map ((fun q : Chain (Bead γ) × Chain (Bead γ) × Chain (Bead γ) => q.2) ∘ withSides γ) =
      (auxLaw γ x).prod (auxLaw γ y) := (hC ρU hρU.rep).1.2
  rw [e] at h2
  have h3 := law_comp h2 MeasurableEquiv.prodAssoc.measurable
  rw [Measure.prodAssoc_prod] at h3
  exact h3

theorem seam0_out (hV : HasLawOn (cutAux γ x (y + z) ρ) (sector γ 1) (auxLaw γ (y + z)))
    (hB : HasLawOn (fan3 γ x y z ρ) (sector γ 1) (auxLaw γ y)) :
    CutMatches γ (cutAux γ x (y + z) ρ) ↔ ∀ᵐ r ∂fan3 γ x y z ρ, SeamAt γ 0 r := by
  obtain ⟨ρV, hρV⟩ := exists_reg hγ (add_pos hy hz)
  obtain ⟨ρB, hρB⟩ := exists_reg hγ hy
  have := h.prob; have := hρV.prob; have := hρB.prob
  have hM := (MoT.S13M.length_first_ray hγ hx hy hz h.reg).1 ρV hρV.reg (hρV.map.symm ▸ hV)
  exact ⟨hM.2 ρB hρB.reg (hρB.map.symm ▸ hB), hM.1⟩

theorem seam0_in (hU : HasLawOn (cutAux γ (x + y) z ρ) (sector γ 0) (auxLaw γ (x + y))) (hρU : RegRep γ (x + y) ρU) :
    CutMatches γ (cutAux γ x y ρU) ↔ ∀ᵐ r ∂fan3 γ x y z ρ, SeamAt γ 0 r := by
  have := h.prob; have := hρU.prob
  exact (MoT.S13M.length_first_ray hγ hx hy hz h.reg).2 ρU hρU.reg (hρU.map.symm ▸ hU)

theorem seam1_out (hU : HasLawOn (cutAux γ (x + y) z ρ) (sector γ 0) (auxLaw γ (x + y)))
    (hB : HasLawOn (fan3 γ x y z ρ) (sector γ 1) (auxLaw γ y)) :
    CutMatches γ (cutAux γ (x + y) z ρ) ↔ ∀ᵐ r ∂fan3 γ x y z ρ, SeamAt γ 1 r := by
  obtain ⟨ρU, hρU⟩ := exists_reg hγ (add_pos hx hy)
  obtain ⟨ρB, hρB⟩ := exists_reg hγ hy
  have := h.prob; have := hρU.prob; have := hρB.prob
  have hM := (MoT.S13M.length_second_ray hγ hx hy hz h.reg).1 ρU hρU.reg (hρU.map.symm ▸ hU)
  exact ⟨hM.2 ρB hρB.reg (hρB.map.symm ▸ hB), hM.1⟩

theorem seam1_in (hV : HasLawOn (cutAux γ x (y + z) ρ) (sector γ 1) (auxLaw γ (y + z))) (hρV : RegRep γ (y + z) ρV) :
    CutMatches γ (cutAux γ y z ρV) ↔ ∀ᵐ r ∂fan3 γ x y z ρ, SeamAt γ 1 r := by
  have := h.prob; have := hρV.prob
  exact (MoT.S13M.length_second_ray hγ hx hy hz h.reg).2 ρV hρV.reg (hρV.map.symm ▸ hV)

/-- The first ray alone: the sides are `A` and `V`. -/
theorem law_keep0 {μ : Measure (Chain (Bead γ) × Chain (Bead γ))}
    (hl : HasLawOn (fan3 γ x y z ρ) (fun r => (sector γ 0 r, sector γ 1 (keep 0 r))) μ) : HasLawOn (cutAux γ x (y + z) ρ) (sides γ) μ := by
  have := h.prob
  have ha := aem_sides hγ hx (add_pos hy hz) h
  rw [← keep0 hγ hx hy hz ρ] at ha ⊢
  exact law_map' (measurable_keep 0) ha (by simpa only [sides, sector_keep0] using hl)

/-- The second ray alone: the sides are `U` and `C`. -/
theorem law_keep1 {μ : Measure (Chain (Bead γ))} (hl : HasLawOn (fan3 γ x y z ρ) (fun r => sector γ 0 (keep 1 r)) μ) :
    HasLawOn (cutAux γ (x + y) z ρ) (sector γ 0) μ := by
  have := h.prob
  have ha := measurable_fst.comp_aemeasurable (aem_sides hγ (add_pos hx hy) hz h)
  rw [← keep1 hγ hx hy hz ρ] at ha ⊢
  exact law_map' (measurable_keep 1) ha hl

end Two

/-! ## The rules -/

theorem Cut.left (h : Cut γ x y) : LeftLaw γ x y := fun ρ hρ => law_fst (h ρ hρ).1

theorem assoc_rep {ρ : Measure (RawChain HField)} (h : RegRep γ (x + y + z) ρ) : Represents γ (x + (y + z)) ρ := by rw [← add_assoc]; exact h.rep

/-- The cut of `U`, if the law of the middle sector is known. -/
theorem cut_in_left (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} (h : RegRep γ (x + y + z) ρ)
    (hV : Cut γ x (y + z)) (hU : LeftLaw γ (x + y) z) (hB : (fan3 γ x y z ρ).map (sector γ 1) = auxLaw γ y) : Cut γ x y := by
  obtain ⟨ρU, hρU⟩ := exists_reg hγ (add_pos hx hy)
  have h1 := hV ρ (assoc_rep h)
  have h2 := pair_left hγ hx hy hz h h1.1
  rw [hB] at h2
  have h3 := inner_left hγ hx hy hz h (hU ρ h.rep) hρU
  rw [h2.2] at h3
  exact cut_of_one hγ hx hy hρU h3 ((seam0_in hγ hx hy hz h (hU ρ h.rep) hρU).2 ((seam0_out hγ hx hy hz h (law_snd h1.1) ⟨aem_fan hγ hx hy hz h 1, hB⟩).1 h1.2))

/-- The cut of `V`, if the law of the middle sector is known. -/
theorem cut_in_right (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} (h : RegRep γ (x + y + z) ρ)
    (hV : Cut γ x (y + z)) (hU : Cut γ (x + y) z) (hB : (fan3 γ x y z ρ).map (sector γ 1) = auxLaw γ y) : Cut γ y z := by
  obtain ⟨ρV, hρV⟩ := exists_reg hγ (add_pos hy hz)
  have h1 := hU ρ h.rep
  have hV' := law_snd (hV ρ (assoc_rep h)).1
  have h2 := pair_right hγ hx hy hz h h1.1
  rw [hB] at h2
  have h3 := inner_right hγ hx hy hz h hV' hρV
  rw [h2.2] at h3
  exact cut_of_one hγ hy hz hρV h3
    ((seam1_in hγ hx hy hz h hV' hρV).2 ((seam1_out hγ hx hy hz h (law_fst h1.1) ⟨aem_fan hγ hx hy hz h 1, hB⟩).1 h1.2))

/-- **13.A** (`17-splits.tex` 67 to 131), for all weights. -/
theorem n13_A (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : Cut γ 2 w ∧ Cut γ w 2 := by
  have h2 := half_lt_two hγ
  have thick : ∀ v, γ ^ 2 / 2 < v → Cut γ 2 v ∧ Cut γ v 2 := fun v hv => by
    have h0 : 0 < v := lt_of_le_of_lt (by positivity) hv
    have h := MoT.Sk11.join_11_6 hγ hv
    rw [← aux_thick hγ hv, ← aux_thick hγ h2] at h
    exact ⟨cut_of_one hγ two_pos h0 (reg_wedge hγ (by linarith)) h.2.1 h.2.2, cut_of_one hγ h0 two_pos (reg_wedge hγ (by linarith)) h.1.1 h.1.2⟩
  have h := reg_wedge (w := 2 + w + 2) hγ (by linarith)
  have hV := (thick (w + 2) (by linarith)).1
  have hU := (thick (2 + w) (by linarith)).2
  have hρU := reg_wedge (w := 2 + w) hγ (by linarith)
  have hB : (fan3 γ 2 w 2 (rawWedge γ (2 + w + 2))).map (sector γ 1) = auxLaw γ w := by
    have h3 := law_comp (inner_left hγ two_pos hw two_pos h (hU.left _ h.rep) hρU) measurable_snd
    have hp : AEMeasurable (fun r => (sector γ 0 r, sector γ 1 r)) (fan3 γ 2 w 2 (rawWedge γ (2 + w + 2))) :=
      (aem_fan hγ two_pos hw two_pos h 0).prodMk (aem_fan hγ two_pos hw two_pos h 1)
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hp] at h3
    exact h3.2.symm
  exact ⟨cut_in_left hγ two_pos hw two_pos h hV hU.left hB, cut_in_right hγ two_pos hw two_pos h hV hU hB⟩

/-- The law of the middle sector of `fan3 x y x`, `x + y = 2`. -/
theorem middle_two (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 2) :
    HasLawOn (cutAux γ x y (rawWedge γ 2)) (sides γ) ((auxLaw γ x).prod ((fan3 γ x y x (rawWedge γ (x + y + x))).map (sector γ 1))) ∧
    HasLawOn (cutAux γ y x (rawWedge γ 2)) (sides γ) (((fan3 γ x y x (rawWedge γ (x + y + x))).map (sector γ 1)).prod (auxLaw γ x)) := by
  have h2 := half_lt_two hγ
  have h := reg_wedge (w := x + y + x) hγ (by linarith)
  have hV : Cut γ x (y + x) := by rw [show y + x = 2 by linarith]; exact (n13_A hγ hx).2
  have hU : Cut γ (x + y) x := by rw [hxy]; exact (n13_A hγ hx).1
  have h3 := inner_left hγ hx hy hx h (hU.left _ h.rep) (reg_wedge (w := x + y) hγ (by linarith))
  have h4 := inner_right hγ hx hy hx h (law_snd (hV _ (assoc_rep h)).1) (reg_wedge (w := y + x) hγ (by linarith))
  rw [(pair_left hγ hx hy hx h (hV _ (assoc_rep h)).1).2, hxy] at h3
  rw [(pair_right hγ hx hy hx h (hU _ h.rep).1).2, hxy, show y + x = 2 by linarith] at h4
  rw [hxy]
  exact ⟨h3, h4⟩

/-- **13.B** (`17-splits.tex` 133 to 204). -/
theorem n13_B (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 2) : Cut γ x y := by
  have h2 := half_lt_two hγ
  have h := reg_wedge (w := x + y + x) hγ (by linarith)
  have hB : (fan3 γ x y x (rawWedge γ (x + y + x))).map (sector γ 1) = auxLaw γ y := by
    have : IsProbabilityMeasure ((fan3 γ x y x (rawWedge γ (x + y + x))).map (sector γ 1)) := by unfold fan3; infer_instance
    have : IsProbabilityMeasure ((fan3 γ y x y (rawWedge γ (y + x + y))).map (sector γ 1)) := by unfold fan3; infer_instance
    exact law_eq (law_fst (middle_two hγ hx hy hxy).2) (law_fst (middle_two hγ hy hx (by linarith)).1)
  refine cut_in_left hγ hx hy hx h ?_ (Cut.left ?_) hB
  · rw [show y + x = 2 by linarith]; exact (n13_A hγ hx).2
  · rw [hxy]; exact (n13_A hγ hx).1

/-- **Gluing on the right**: the cuts `(x+y, z)`, `(x, y)`, `(y, z)` give the cut `(x, y+z)`. -/
theorem cut_glue (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hk : γ ^ 2 / 2 < y + z) (hU : Cut γ (x + y) z) (hxy : Cut γ x y)
    (hyz : Cut γ y z) : Cut γ x (y + z) := by
  have h := reg_wedge (w := x + y + z) hγ (by linarith)
  obtain ⟨ρU, hρU⟩ := exists_reg hγ (add_pos hx hy)
  have h1 := hU _ h.rep
  have h3 := triple_right hγ hx hy hz h h1.1 hxy
  have hyz' := hyz _ (rep_wedge (aux_thick hγ hk))
  have hB := law_fst (law_snd h3)
  obtain ⟨f, hf, hfl, hfe⟩ := MoT.S13G.glue_right hγ hx hy hz hk hyz'.1 hyz'.2 (law_snd h3) ((seam1_out hγ hx hy hz h (law_fst h1.1) hB).1 h1.2)
  have h4 := law_comp h3 (measurable_fst.prodMk (hf.comp measurable_snd))
  have e := prod_map_snd (μ := auxLaw γ x) (ν := (auxLaw γ y).prod (auxLaw γ z)) hf
  rw [hfl, ← aux_thick hγ hk] at e
  have h5 : HasLawOn (fan3 γ x y z (rawWedge γ (x + y + z))) (fun r => (sector γ 0 r, sector γ 1 (keep 0 r))) ((auxLaw γ x).prod (auxLaw γ (y + z))) :=
    law_congr ⟨h4.1, h4.2.trans e⟩ (hfe.mono fun r hr => by simp only [hr]; rfl)
  have h6 := law_keep0 hγ hx hy hz h h5
  exact cut_of_one hγ hx (add_pos hy hz) ⟨h.prob, assoc_rep h, h.reg⟩ h6
    ((seam0_out hγ hx hy hz h (law_snd h6) hB).2 ((seam0_in hγ hx hy hz h (law_fst h1.1) hρU).1 (hxy ρU hρU.rep).2))

/-- **13.I** (`18-cyclic.tex` 47 to 85, for the half-plane): even weights on the right. -/
theorem n13_I (hγ : γ ∈ Ioo 0 2) (n : ℕ) : ∀ {x : ℝ}, 0 < x → Cut γ x (2 * (n + 1)) := by
  induction n with
  | zero => intro x hx; simpa using (n13_A hγ hx).2
  | succ n ih =>
    intro x hx
    have h0 : (0 : ℝ) < 2 * (n + 1) := by positivity
    have h := cut_glue hγ hx h0 two_pos (by linarith [half_lt_two hγ]) (n13_A hγ (add_pos hx h0)).2 (ih hx) (n13_A hγ h0).2
    rwa [show 2 * ((n : ℝ) + 1) + 2 = 2 * (((n + 1 : ℕ) : ℝ) + 1) by push_cast; ring] at h

/-! ## Reflection -/

theorem measurable_mapFlip (hγ : γ ∈ Ioo 0 2) : Measurable (RawChain.map flip) := RawChain.measurable_map (MoT.S13X.reflection hγ).1

theorem map_flip (hγ : γ ∈ Ioo 0 2) (ρ : Measure (RawChain HField)) :
    (ρ.map (RawChain.map flip)).map (plainBeads γ) = ρ.map fun r => plainBeads γ (r.map flip) :=
  Measure.map_map (measurable_plainBeads γ) (measurable_mapFlip hγ)

theorem flip_thick (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) : Represents γ w ((rawWedge γ w).map (RawChain.map flip)) := by
  have h0 : 0 < w := lt_of_le_of_lt (by positivity) hw
  exact ⟨(measurable_plainBeads γ).aemeasurable, by rw [map_flip hγ, ((MoT.S13X.reflection hγ).2.1 w h0).2, aux_thick hγ hw]⟩

/-- 13.1, clause 2: the laws `P_w` do not change under reflection. -/
theorem flip_rep (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {ρ : Measure (RawChain HField)} (h : Represents γ w ρ) :
    Represents γ w (ρ.map (RawChain.map flip)) := by
  have h2 := half_lt_two hγ
  have := rep_prob h
  have hr := reg_wedge (w := 2 + w) hγ (by linarith)
  have h1 := (n13_A hγ hw).1 _ hr.rep
  have h3 := (((MoT.S13X.reflection hγ).2.2 _ hr.reg).2 2 two_pos w hw).1 (rawWedge γ 2) ρ (by rw [(reg_wedge hγ h2).map, h.2]; exact h1.1)
  have h4 := (n13_A hγ hw).2 _ (show Represents γ (w + 2) _ by rw [add_comm]; exact flip_thick hγ (by linarith))
  have hm := (measurable_mapFlip hγ).aemeasurable (μ := ρ)
  have : IsProbabilityMeasure ((ρ.map (RawChain.map flip)).map (plainBeads γ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_plainBeads γ).aemeasurable).2 ((Measure.isProbabilityMeasure_map_iff hm).2 inferInstance)
  have : IsProbabilityMeasure (((rawWedge γ 2).map (RawChain.map flip)).map (plainBeads γ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_plainBeads γ).aemeasurable).2
      ((Measure.isProbabilityMeasure_map_iff (measurable_mapFlip hγ).aemeasurable).2 inferInstance)
  exact ⟨(measurable_plainBeads γ).aemeasurable, law_eq (law_fst h3) (law_fst h4.1)⟩

theorem cut_symm (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (h : Cut γ x y) : Cut γ y x := by
  obtain ⟨ρ, hρ⟩ := exists_reg hγ (add_pos hx hy)
  obtain ⟨ρA, hA⟩ := exists_reg hγ hx
  obtain ⟨ρB, hB⟩ := exists_reg hγ hy
  have := hρ.prob; have := hA.prob; have := hB.prob
  have hX := (((MoT.S13X.reflection hγ).2.2 ρ hρ.reg).2 x hx y hy)
  have h1 := hX.1 ρA ρB (by rw [hA.map, hB.map]; exact (h ρ hρ.rep).1)
  rw [(flip_rep hγ hx hA.rep).2, (flip_rep hγ hy hB.rep).2] at h1
  exact cut_of_one hγ hy hx (reg_of_rep hγ (add_pos hy hx) (by rw [add_comm]; exact flip_rep hγ (add_pos hx hy) hρ.rep)) h1 (hX.2 (h ρ hρ.rep).2)

/-! ## All weights -/

/-- The left part of width `u < 2` in a wedge of weight `> 2`. -/
theorem left_small (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hx2 : x < 2) (hz : 2 ≤ z) : LeftLaw γ x z := by
  have h2 := half_lt_two hγ
  have hy : 0 < 2 - x := by linarith
  have hz' : 0 < x + z - 2 := by linarith
  have ez : 2 - x + (x + z - 2) = z := by ring
  intro ρ hρ
  have h : RegRep γ (x + (2 - x) + (x + z - 2)) ρ := by
    rw [show x + (2 - x) + (x + z - 2) = x + z by ring]; exact reg_of_rep hγ (by linarith) hρ
  have hU : Cut γ (x + (2 - x)) (x + z - 2) := by rw [show x + (2 - x) = 2 by ring]; exact (n13_A hγ hz').1
  have hI := inner_left hγ hx hy hz' h (hU.left ρ h.rep) (reg_wedge (w := x + (2 - x)) hγ (by linarith))
  have hC := n13_B hγ hx hy (by ring) _ (reg_wedge (w := x + (2 - x)) hγ (by linarith)).rep
  have hp : HasLawOn (fan3 γ x (2 - x) (x + z - 2) ρ) (fun r => (sector γ 0 r, sector γ 1 r)) ((auxLaw γ x).prod (auxLaw γ (2 - x))) :=
    ⟨(aem_fan hγ hx hy hz' h 0).prodMk (aem_fan hγ hx hy hz' h 1), law_eq hI hC.1⟩
  have hA := law_fst hp
  have := h.prob
  have ha := measurable_fst.comp_aemeasurable (aem_sides hγ hx (add_pos hy hz') h)
  have hk := keep0 hγ hx hy hz' ρ
  rw [← hk] at ha
  have := law_map' (measurable_keep 0) ha (by simpa only [Function.comp_def, sides, sector_keep0] using hA)
  rw [hk, ez] at this
  exact this

/-- **The left part of any width**, if the right width is at least two (`18-cyclic.tex` 86 to 154, in one wedge). -/
theorem left_all (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hz : 2 ≤ z) : LeftLaw γ x z := by
  have h2 := half_lt_two hγ
  have hz0 : 0 < z := by linarith
  rcases lt_or_ge x 2 with hx2 | hx2
  · exact left_small hγ hx hx2 hz
  -- `x = 2 (n + 1) + u`, `0 ≤ u < 2`
  set n := ⌊(x - 2) / 2⌋₊
  have h1 : (n : ℝ) ≤ (x - 2) / 2 := Nat.floor_le (by linarith)
  have h3 : (x - 2) / 2 < n + 1 := Nat.lt_floor_add_one _
  have hc : (0 : ℝ) < 2 * (n + 1) := by positivity
  obtain ⟨u, hu⟩ : ∃ u, x = 2 * ((n : ℝ) + 1) + u := ⟨x - 2 * (n + 1), by ring⟩
  rcases (show 0 ≤ u by linarith).eq_or_lt with h0 | h0
  · rw [hu, ← h0, add_zero]
    exact (cut_symm hγ hz0 hc (n13_I hγ n hz0)).left
  rw [hu]
  have hu2 : u < 2 := by linarith
  have h := reg_wedge (w := 2 * ((n : ℝ) + 1) + u + z) hγ (by linarith)
  have hV := (cut_symm hγ (add_pos h0 hz0) hc (n13_I hγ n (add_pos h0 hz0))) _ (assoc_rep h)
  have hρV := reg_wedge (w := u + z) hγ (by linarith)
  have hB : (fan3 γ (2 * ((n : ℝ) + 1)) u z (rawWedge γ (2 * ((n : ℝ) + 1) + u + z))).map (sector γ 1) = auxLaw γ u := by
    have h4 := law_comp (inner_right hγ hc h0 hz0 h (law_snd hV.1) hρV) measurable_fst
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable ((aem_fan hγ hc h0 hz0 h 1).prodMk (aem_fan hγ hc h0 hz0 h 2))] at h4
    exact law_eq h4 (left_small hγ h0 hu2 hz _ hρV.rep)
  have hAB := pair_left hγ hc h0 hz0 h hV.1
  rw [hB] at hAB
  have hk : γ ^ 2 / 2 < 2 * ((n : ℝ) + 1) + u := by linarith
  have hC := (cut_symm hγ h0 hc (n13_I hγ n h0)) _ (rep_wedge (aux_thick hγ hk))
  obtain ⟨f, hf, hfl, hfe⟩ := MoT.S13G.glue_left hγ hc h0 hz0 hk hC.1 hC.2 hAB ((seam0_out hγ hc h0 hz0 h (law_snd hV.1) (law_snd hAB)).1 hV.2)
  have h5 := law_comp hAB hf
  rw [hfl, ← aux_thick hγ hk] at h5
  have h6 := law_keep1 hγ hc h0 hz0 h (law_congr h5 hfe)
  have hx' : 0 < 2 * ((n : ℝ) + 1) + u := by linarith
  -- to every representation
  intro ρ hρ
  have := rep_prob hρ; have := h.prob
  have hg : Measurable fun q : Chain (DBead γ 1) × (Fin 2 → Chain (Bead γ)) => q.2 0 := (measurable_pi_apply 0).comp measurable_snd
  have e := rep_eq hρ h.rep
  have h7 := law_comp ((MoT.S13R1.same_law hγ e h.reg).2 _ (pos2 hx' hz0)).1 hg
  have h8 := law_comp ((MoT.S13R1.same_law hγ (rfl : (rawWedge γ (2 * ((n : ℝ) + 1) + u + z)).map (plainBeads γ) = _) h.reg).2 _ (pos2 hx' hz0)).1 hg
  rw [fan_one hγ hx' hz0] at h6 ⊢
  rw [law_eq h6 h8]
  exact h7

/-- **13.T, clause 1 of Theorem 13.3** (`18-cyclic.tex` 155 to 186): all positive weights. The critical weight is not used. -/
theorem n13_T (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) : Cut γ x y := by
  have h2 := half_lt_two hγ
  obtain ⟨n, hn⟩ := exists_nat_ge (y / 2)
  have e : y + (2 * ((n : ℝ) + 1) - y) = 2 * (n + 1) := by ring
  have hz2 : 2 ≤ 2 * ((n : ℝ) + 1) - y := by linarith
  have hz : 0 < 2 * ((n : ℝ) + 1) - y := by linarith
  have hV : Cut γ x (y + (2 * ((n : ℝ) + 1) - y)) := by rw [e]; exact n13_I hγ n hx
  have h := reg_wedge (w := x + y + (2 * ((n : ℝ) + 1) - y)) hγ (by linarith)
  have hρV := reg_wedge (w := y + (2 * ((n : ℝ) + 1) - y)) hγ (by linarith)
  refine cut_in_left hγ hx hy hz h hV (left_all hγ (add_pos hx hy) hz2) ?_
  have h4 := law_comp (inner_right hγ hx hy hz h (law_snd (hV _ (assoc_rep h)).1) hρV) measurable_fst
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable ((aem_fan hγ hx hy hz h 1).prodMk (aem_fan hγ hx hy hz h 2))] at h4
  exact law_eq h4 (left_all hγ hy hz2 _ hρV.rep)

end MoT.Sk13
