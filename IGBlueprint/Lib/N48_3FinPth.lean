import IGBlueprint.Lib.N48_3FinClf
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N25_1FinCount

/-!
# Node 48.3, `PathStep`: the half path along the reversed graph and its filtration
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N1_1
open IGBlueprint.Lib.N48_1Fin (pairG)

local notation "I" => unitInterval

/-! ### Known events of a record -/

section
variable {Ω E : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} {R : Ω → E}

theorem known_obs {A : Set Ω} : Known P (observed R) A ↔ ∃ B : Set E, MeasurableSet B ∧ ∀ᵐ x ∂P, x ∈ A ↔ R x ∈ B := by
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, h⟩; exact ⟨B, hB, h⟩
  · rintro ⟨B, hB, h⟩; exact ⟨_, ⟨B, hB, rfl⟩, h⟩

theorem known_diff {A B : Set Ω} (hA : Known P (observed R) A) (hB : Known P (observed R) B) : Known P (observed R) (A \ B) := by
  obtain ⟨A', a1, a2⟩ := known_obs.1 hA
  obtain ⟨B', b1, b2⟩ := known_obs.1 hB
  refine known_obs.2 ⟨A' \ B', a1.diff b1, ?_⟩
  filter_upwards [a2, b2] with x h1 h2
  exact ⟨fun h => ⟨h1.1 h.1, fun h3 => h.2 (h2.2 h3)⟩, fun h => ⟨h1.2 h.1, fun h3 => h.2 (h2.1 h3)⟩⟩

theorem known_iUnion {A : ℕ → Set Ω} (h : ∀ n, Known P (observed R) (A n)) : Known P (observed R) (⋃ n, A n) := by
  choose B b1 b2 using fun n => known_obs.1 (h n)
  refine known_obs.2 ⟨⋃ n, B n, .iUnion b1, ?_⟩
  filter_upwards [ae_all_iff.2 b2] with x hx
  simp only [mem_iUnion]
  exact exists_congr hx

theorem known_inter' {A B : Set Ω} (hA : Known P (observed R) A) (hB : Known P (observed R) B) : Known P (observed R) (A ∩ B) :=
  N25_1Fin.known_inter hA hB

/-- The events which before each of the times `T i` are read from the records `R i`. -/
def obsFilt (R : ℕ → Ω → E) (T : ℕ → Ω → ℝ≥0) (hT : ∀ i t, Known P (observed (R i)) {x | t < T i x}) : Filtration ℝ≥0 mΩ where
  seq t :=
    { MeasurableSet' := fun A => MeasurableSet A ∧ ∀ i, Known P (observed (R i)) (A ∩ {x | t < T i x})
      measurableSet_empty := ⟨.empty, fun i => known_obs.2 ⟨∅, .empty, .of_forall fun x => by simp⟩⟩
      measurableSet_compl := fun A hA => ⟨hA.1.compl, fun i => by
        have := known_diff (hT i t) (hA.2 i)
        convert this using 1
        ext x; simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, Set.mem_sdiff]; tauto⟩
      measurableSet_iUnion := fun A hA => ⟨.iUnion fun n => (hA n).1, fun i => by
        rw [iUnion_inter]; exact known_iUnion fun n => (hA n).2 i⟩ }
  mono' s t hst A hA := ⟨hA.1, fun i => by
    have := known_inter' (hA.2 i) (hT i t)
    convert this using 1
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨h.1, hst.trans_lt h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩⟩
  le' _ _ hA := hA.1

theorem mem_obsFilt {R : ℕ → Ω → E} {T : ℕ → Ω → ℝ≥0} {hT : ∀ i t, Known P (observed (R i)) {x | t < T i x}} {t : ℝ≥0} {A : Set Ω} :
    MeasurableSet[obsFilt R T hT t] A ↔ MeasurableSet A ∧ ∀ i, Known P (observed (R i)) (A ∩ {x | t < T i x}) := Iff.rfl

theorem obsFilt_rc {R : ℕ → Ω → E} {T : ℕ → Ω → ℝ≥0} (hT : ∀ i t, Known P (observed (R i)) {x | t < T i x}) :
    (obsFilt R T hT).IsRightContinuous := by
  refine ⟨fun u D hD => ?_⟩
  rw [Filtration.rightCont_eq] at hD
  simp only [MeasurableSpace.measurableSet_iInf] at hD
  refine ⟨(hD (u + 1) (lt_add_one u)).1, fun i => ?_⟩
  have e : D ∩ {x | u < T i x} = ⋃ n : ℕ, D ∩ {x | u + 1 / ((n : ℝ≥0) + 1) < T i x} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨h1, h3⟩
      have h3' : (u:ℝ) < T i x := by exact_mod_cast h3
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h3')
      refine ⟨n, h1, ?_⟩
      rw [← NNReal.coe_lt_coe]; push_cast; linarith
    · rintro ⟨n, h1, h3⟩
      exact ⟨h1, lt_of_le_of_lt le_self_add h3⟩
  rw [e]
  exact known_iUnion fun n => (hD _ (lt_add_of_pos_right u (by positivity))).2 i

end

variable {K : ℝ} {G : HGraph} {z : SeedList}

theorem meas_cutAt (hG : Fill K G) (i : ℕ) : Measurable (cutAt K G z i) :=
  (N37_3.measurable_through isClosed_singleton).comp (N48_1Fin.meas_pairG hG.meas)

/-- **`PathStep`.** -/
theorem pathStep : PathStep := by
  intro K G z hK hG hz hd hpl
  have hcv : ∀ᵐ g ∂JJ K, Cv (pairG K G g) := by
    filter_upwards [pair_ae hK hG, hpl] with g h1 h2 using ⟨h1.1, h1.2.1, h2, h1.2.2.1.subset, h1.2.2.2⟩
  have hσ : ∀ᵐ g ∂JJ K, ∀ i, (pairG K G g).firstTime {pt (z i)} ∈ Ico (0:ℝ) 1 := by
    filter_upwards [hcv, hd] with g h1 h2 i
    obtain ⟨h3, h4⟩ := N36_2Fin.first_mem (h2.1 i)
    refine ⟨h3.1, lt_of_le_of_ne h3.2 fun h5 => ?_⟩
    rw [h5, show (pairG K G g).run 1 = pole from h1.finish] at h4
    exact OnePoint.coe_ne_infty _ h4.symm
  set T : ℕ → HField → ℝ≥0 := fun i g => (ck (cutAt K G z i g) 1).toNNReal with hTdef
  have hθ : Measurable fun c : Curve => (ck c 1).toNNReal := (meas_ck 1).ennreal_toNNReal
  have hT : ∀ i t, Known (JJ K) (observed (cutAt K G z i)) {g | t < T i g} := fun i t =>
    known_obs.2 ⟨{c | t < (ck c 1).toNNReal}, measurableSet_lt measurable_const hθ, .of_forall fun g => Iff.rfl⟩
  refine ⟨fun g => hp (pairG K G g), fun g => iv (pairG K G g), T, obsFilt (cutAt K G z) T hT, obsFilt_rc hT, fun t B hB => ?_, ?_, fun i => ?_,
    fun t A => mem_obsFilt⟩
  · refine mem_obsFilt.2 ⟨((meas_hp t).comp (N48_1Fin.meas_pairG hG.meas)) hB, fun i => ?_⟩
    have hm : MeasurableSet {c : Curve | t < (ck c 1).toNNReal} := measurableSet_lt measurable_const hθ
    refine known_obs.2 ⟨(fun c => (hp c).η t) ⁻¹' B ∩ {c | t < (ck c 1).toNNReal}, (meas_hp t hB).inter hm, ?_⟩
    filter_upwards [hcv, hσ] with g h1 h2
    constructor
    · rintro ⟨h3, h4⟩
      refine ⟨?_, h4⟩
      show (hp (cutAt K G z i g)).η t ∈ B
      have h5 := h1.read (h2 i) h4
      exact h5.symm ▸ h3
    · rintro ⟨h3, h4⟩
      refine ⟨?_, h4⟩
      show (hp (pairG K G g)).η t ∈ B
      have h5 := h1.read (h2 i) h4
      exact h5 ▸ h3
  · filter_upwards [hcv, hσ] with g h1 h2
    refine ⟨h1.follows, fun i => h1.iv_eq (h2 i) ?_⟩
    have hI : (pairG K G g).firstTime {pt (z i)} ∈ I := ⟨(h2 i).1, (h2 i).2.le⟩
    show _ = (((ck ((pairG K G g).part 0 ((pairG K G g).firstTime {pt (z i)})) 1).toNNReal : ℝ≥0) : ℝ)
    rw [ck_part _ hI ⟨zero_le_one, le_rfl⟩, mul_one, h1.ck_eq (h2 i)]
    exact (Real.coe_toNNReal _ (h1.kr_nonneg (h2 i))).symm
  · exact ⟨(meas_cutAt hG i).aemeasurable, _, hθ, .of_forall fun g => rfl⟩

end IGBlueprint.Lib.N48_3Fin
