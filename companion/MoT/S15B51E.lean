import MoT.S15B51D
import MoT.Sk15JoinDef

/-!
# Piece 15.B4, D: representations of the wedge by regular chains, records, and one ray

* `Rep γ W ρ`: `ρ` is a law of regular labelled chains whose ordered chain is the wedge of weight `W`. `rep_wedge`: the wedge itself is one, thin
  or thick (13.P1, 13.R1, 15.B1).
* `same_law` (13.R1): the ordered chain with its rays, and all sectors together, have the same law for all such `ρ`.
* `exists_record` (5.M5): one such `ρ` lives on chains which are Borel functions of the ordered chain of surfaces, also with rays.
* `record_sides` (15.B1): for this `ρ`, the labelled chain with one ray is a Borel function of the two sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15B51

open MoT.Anc MoT.Sk13
open MoT.S13F (pos)

attribute [local instance] LQGMetric.standardBorelSpace_distOn N56_3Fin.borel_curve

variable {γ W x y : ℝ}

/-- `ρ` is a probability law on regular labelled chains whose ordered chain of surfaces is the wedge of weight `W`. -/
structure Rep (γ W : ℝ) (ρ : Measure (RawChain HField)) : Prop where
  prob : IsProbabilityMeasure ρ
  law : ρ.map (plainBeads γ) = wedge γ W
  reg : ∀ᵐ r ∂ρ, RegChain γ r

/-- `P_W = W_W`, read from 15.B1. -/
theorem aux_wedge (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : auxLaw γ W = wedge γ W := (law_snd (MoT.Sk15.join_15_4 γ 2 W hγ two_pos hW).1).2

/-- A thick wedge has one entry. -/
theorem thick_one (hW : γ ^ 2 / 2 ≤ W) : ∀ᵐ r ∂rawWedge γ W, ∀ i, (r i).isSome → i = 0 := by
  unfold rawWedge
  rw [ite_eq_left hW]
  have hn : MeasurableSet ({none} : Set (Option (ℝ × HField))) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have h1 : ∀ᵐ r ∂(thickField γ W).map (RawChain.single (X := HField)), ∀ i : ℕ, r i ∈ if i = 0 then univ else ({none} : Set (Option (ℝ × HField))) := by
    refine ae_all_iff.2 fun i => (ae_map_iff RawChain.measurable_single.aemeasurable ((measurable_pi_apply i) ?_)).2 (.of_forall fun h => ?_)
    · split_ifs; exacts [MeasurableSet.univ, hn]
    · by_cases hi : i = 0 <;> simp [hi, RawChain.single]
  filter_upwards [h1] with r hr i hi
  by_contra h0
  have := hr i
  rw [ite_eq_right h0] at this
  rw [mem_singleton_iff.1 this] at hi
  simp at hi

theorem thick_reg (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) : ∀ᵐ r ∂rawWedge γ W, RegChain γ r := by
  have h0 : 0 < W := lt_of_lt_of_le (by have := hγ.1; positivity) hW
  filter_upwards [MoT.GEN.ae_wedge_area_length hγ h0, thick_one hW] with r h1 h2
  have h3 : ∀ i, (r i).isSome → ∀ j, ¬ ((r j).isSome ∧ lab r j < lab r i) := fun i hi j hj => by
    rw [h2 i hi, h2 j hj.1] at hj; exact lt_irrefl _ hj.2
  refine ⟨fun i j hi hj _ => (h2 i hi).trans (h2 j hj).symm, fun i l h e => ⟨(h1 i l h e).1, (h1 i l h e).2.2.1⟩,
    fun i l h e => ⟨(h1 i l h e).2.1, (h1 i l h e).2.2.2⟩, fun i hi => ?_, fun i s hi => ?_⟩
  · simp [h3 i hi]
  · unfold prefixLen; simp [h3 i hi]

/-- **The wedge itself**, thin, critical or thick. -/
theorem rep_wedge (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : Rep γ W (rawWedge γ W) := by
  rcases le_or_gt W (γ ^ 2 / 2) with h | h
  · obtain ⟨ρ, h1, h2, h3, -⟩ := MoT.S13P1.middle_regular hγ hW h
    refine ⟨inferInstance, rfl, (S13R1.same_law hγ (ρ := rawWedge γ W) (ρ' := ρ) ?_ (h3.mono fun _ h => h.1)).1.1⟩
    exact (aux_wedge hγ hW).symm.trans h2.2.symm
  · exact ⟨inferInstance, rfl, thick_reg hγ h.le⟩

/-- The ordered chain with its rays, and all sectors. -/
abbrev allSectors (γ : ℝ) {n : ℕ} (r : RawChain (Dec hWin n)) : Chain (DBead γ n) × (Fin (n + 1) → Chain (Bead γ)) :=
  (beads γ r, fun i => sector γ i r)

/-- **13.R1**: the law of the ordered chain with all rays and all sectors is the same for every representation. -/
theorem same_law (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {ρ : Measure (RawChain HField)} (h : Rep γ W ρ) {n : ℕ} {w : Fin (n + 1) → ℝ}
    (hw : ∀ i, 0 < w i) : HasLawOn (decorate ρ (fanLaw γ w)) (allSectors γ) ((decorate (rawWedge γ W) (fanLaw γ w)).map (allSectors γ)) := by
  have := h.prob
  exact ((S13R1.same_law hγ (ρ := ρ) (ρ' := rawWedge γ W) h.law (rep_wedge hγ hW).reg).2 w hw).1

/-- The two sides of one ray are independent wedges. -/
theorem sides_law (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) {ρ : Measure (RawChain HField)} (h : Rep γ (x + y) ρ) :
    HasLawOn (cutAux γ x y ρ) (sides γ) ((wedge γ x).prod (wedge γ y)) := by
  have hg : Measurable fun q : Chain (DBead γ 1) × (Fin 2 → Chain (Bead γ)) => (q.2 0, q.2 1) := by fun_prop
  have h0 : HasLawOn (cutAux γ x y (rawWedge γ (x + y))) (sides γ) ((wedge γ x).prod (wedge γ y)) := (MoT.Sk15.join_15_4 γ x y hγ hx hy).1
  rw [cutAux_fan hγ hx hy] at h0 ⊢
  have h1 := law_comp (same_law hγ (add_pos hx hy) h (pos2 hx hy)) hg
  have h2 := law_comp (same_law hγ (add_pos hx hy) (rep_wedge hγ (add_pos hx hy)) (pos2 hx hy)) hg
  exact ⟨h1.1, h1.2.trans (h2.2.symm.trans h0.2)⟩

theorem beads_zero (r : RawChain (Dec hWin 0)) : plainBeads γ (forget r) = beads γ r := by
  unfold plainBeads beads
  congr 1
  funext i
  show ((r i).map _).map _ = (r i).map _
  rw [Option.map_map]
  congr 1
  funext p
  show (p.1, DBead.mk γ (p.2.1, Fin.elim0)) = (p.1, DBead.mk γ p.2)
  rw [show p.2 = (p.2.1, Fin.elim0) from Prod.ext rfl (Subsingleton.elim _ _)]

theorem measurable_forget {n : ℕ} : Measurable (forget (U := hWin) (n := n)) := RawChain.measurable_map measurable_fst

theorem forget_decorated {n : ℕ} (W : ℝ) (μ : Measure (Fin n → Curve)) : (rawDecorated γ W μ).map forget = rawWedge γ W := by
  unfold rawDecorated
  rw [Measure.map_map measurable_forget S15O1.measurable_attach,
    show (forget ∘ attach : RawChain HField × (ℕ → Fin n → Curve) → RawChain HField) = Prod.fst from funext forget_attach,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- The wedge without curves: labelled chains as Borel functions of the ordered chain, which are records. -/
theorem exists_code (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : ∃ f : Chain (Bead γ) → RawChain HField, Measurable f ∧
    ∀ᵐ C ∂wedge γ W, plainBeads γ (f C) = C ∧ IsRecord γ (f C) := by
  obtain ⟨-, ⟨Ψ₀, hΨ₀, h0⟩, -⟩ := MoT.Sk06.record hγ hW (Measure.dirac (default : Fin 0 → Curve))
  refine ⟨fun C => forget (Ψ₀ C), measurable_forget.comp hΨ₀, ?_⟩
  have e0 : (rawDecorated γ W (Measure.dirac (default : Fin 0 → Curve))).map (beads γ) = wedge γ W := by
    rw [← show (plainBeads γ ∘ forget) = beads γ from funext beads_zero, ← Measure.map_map (measurable_plainBeads γ) measurable_forget,
      forget_decorated]
    rfl
  rw [e0] at h0
  exact h0.mono fun C h => ⟨(beads_zero _).trans h.1, h.2⟩

/-- **5.M5: a representation by records.** One representation `ρ` lives on labelled chains which are Borel functions of the ordered chain of surfaces;
the same with the rays of any fan. The last clause is for the wedge itself. -/
theorem exists_record (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : ∃ ρ, Rep γ W ρ ∧ ∀ {n : ℕ} {w : Fin (n + 1) → ℝ}, (∀ i, 0 < w i) →
    ∃ Ψ : Chain (DBead γ n) → RawChain (Dec hWin n), Measurable Ψ ∧ (∀ᵐ r ∂decorate ρ (fanLaw γ w), Ψ (beads γ r) = r) ∧
      ∀ᵐ r ∂decorate (rawWedge γ W) (fanLaw γ w), beads γ (Ψ (beads γ r)) = beads γ r := by
  obtain ⟨f, hf, h1⟩ := exists_code hγ hW
  have hP := measurable_plainBeads γ
  obtain ⟨G, hG, hGm, hGQ⟩ := h1.exists_measurable_mem
  have hS : MeasurableSet {r : RawChain HField | plainBeads γ r ∈ G ∧ f (plainBeads γ r) = r} :=
    (hP hGm).inter (measurableSet_eq_raw (hf.comp hP) measurable_id)
  have hrec : ∀ᵐ r ∂(wedge γ W).map f, IsRecord γ r := by
    have h2 : ∀ᵐ r ∂(wedge γ W).map f, plainBeads γ r ∈ G ∧ f (plainBeads γ r) = r :=
      (ae_map_iff hf.aemeasurable hS).2 (Eventually.mono hG fun C hC => by rw [(hGQ C hC).1]; exact ⟨hC, rfl⟩)
    filter_upwards [h2] with r hr
    rw [← hr.2]; exact (hGQ _ hr.1).2
  have pρ : IsProbabilityMeasure ((wedge γ W).map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hlaw : ((wedge γ W).map f).map (plainBeads γ) = wedge γ W := by
    rw [Measure.map_map hP hf, Measure.map_congr (show plainBeads γ ∘ f =ᵐ[wedge γ W] id from h1.mono fun C h => h.1), Measure.map_id]
  have hR := S13R1.same_law hγ (ρ := (wedge γ W).map f) (ρ' := rawWedge γ W) hlaw (rep_wedge hγ hW).reg
  have hrep : Rep γ W ((wedge γ W).map f) := ⟨pρ, hlaw, hR.1.1⟩
  refine ⟨_, hrep, fun {n w} hw => ?_⟩
  obtain ⟨hu, ⟨Ψ, hΨ, h2⟩, -⟩ := MoT.Sk06.record hγ hW (fanLaw γ w)
  refine ⟨Ψ, hΨ, ?_⟩
  have h3 := (hR.2 w hw).2 _ hu
  have h4 := law_comp (same_law hγ hW hrep hw) measurable_fst
  have h5 := law_comp (same_law hγ hW (rep_wedge hγ hW) hw) measurable_fst
  have h6 : (decorate ((wedge γ W).map f) (fanLaw γ w)).map (beads γ) = (rawDecorated γ W (fanLaw γ w)).map (beads γ) := h4.2.trans h5.2.symm
  refine ⟨?_, (ae_of_ae_map (measurable_beads γ n).aemeasurable h2).mono fun r h => h.1⟩
  rw [← h6] at h2
  filter_upwards [h3, ae_of_ae_map (measurable_beads γ n).aemeasurable h2, ae_forget hrec] with r hr h7 h8
  obtain ⟨r', hr', e⟩ := hr
  exact hr'.unique ⟨h7.1.trans e.symm, h7.2⟩ ⟨e.symm, h8⟩

/-- **15.B1 for records**: if the labelled chain with one ray is a Borel function of its ordered chain, it is one of the two sides. -/
theorem record_sides (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) {ρ : Measure (RawChain HField)} (h : Rep γ (x + y) ρ)
    {Ψ : Chain (DBead γ 1) → RawChain (Dec hWin 1)} (hΨ : Measurable Ψ) (hr : ∀ᵐ r ∂decorate ρ (fanLaw γ ![x, y]), Ψ (beads γ r) = r) :
    ∃ N : Chain (Bead γ) × Chain (Bead γ) → RawChain (Dec hWin 1), Measurable N ∧ ∀ᵐ r ∂cutAux γ x y ρ, N (sides γ r) = r := by
  obtain ⟨-, f, hf, hfa⟩ := (MoT.Sk15.join_15_4 γ x y hγ hx hy).2.2.1
  refine ⟨Ψ ∘ f, hΨ.comp hf, ?_⟩
  have hW := add_pos hx hy
  have hs : MeasurableSet {q : Chain (DBead γ 1) × (Fin 2 → Chain (Bead γ)) | Ψ q.1 = Ψ (f (q.2 0, q.2 1))} :=
    measurableSet_eq_raw (hΨ.comp measurable_fst) (hΨ.comp (hf.comp (by fun_prop)))
  have h1 : ∀ᵐ r ∂decorate (rawWedge γ (x + y)) (fanLaw γ ![x, y]), Ψ (beads γ r) = Ψ (f (sector γ 0 r, sector γ 1 r)) := by
    rw [← cutAux_fan hγ hx hy]
    exact Eventually.mono hfa fun r e => congrArg Ψ e.symm
  have h2 := ae_of_law (same_law hγ hW (rep_wedge hγ hW) (pos2 hx hy)) (same_law hγ hW h (pos2 hx hy)) hs h1
  rw [cutAux_fan hγ hx hy]
  filter_upwards [h2, hr] with r h3 h4
  exact h3.symm.trans h4

end MoT.S15B51
