import MoT.S13VJ
import MoT.S13R3
import MoT.S15A4B
import MoT.S13P1
import MoT.S13P2B

/-!
# 13.V, part K: sums over the beads of a chain; the banks of `P_w` are infinite, and `P_w` has one bead for `w ≥ γ²/2`

The first part is that of `S15B2G` (which cannot be imported: 15.B2 uses 13.V3), for both banks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0
open MoT.Sk15 (entry entry_eq beadLen beadLen_eq)
open IGBlueprint.Lib.N5_3Fin (Good shore)
open scoped NNReal ENNReal Real Classical

namespace MoT.S13V

variable {γ w : ℝ}

/-! ## Sums over the beads -/

/-- The sum of the size `f` over the objects of an ordered chain. -/
def sumOf {X : Type} (f : X → ℝ≥0∞) : Chain X → ℝ≥0∞ :=
  Quotient.lift (fun r : RawChain X => ∑' n, entry f r n) (by
    rintro r s ⟨e, h1, -⟩
    have key : ∀ r : RawChain X, ∑' n, entry f r n = ∑' n : {n // (r n).isSome}, f ((r n.1).get n.2).2 := fun r => by
      have h : (Function.support fun n => entry f r n) ⊆ {n | (r n).isSome} := fun n hn => by
        by_contra h
        exact hn (by simp [entry, Option.not_isSome_iff_eq_none.1 h])
      rw [← tsum_subtype_eq_of_support_subset h]
      exact tsum_congr fun n => entry_eq f n.2
    show ∑' n, entry f r n = ∑' n, entry f s n
    rw [key, key, ← e.tsum_eq]
    exact tsum_congr fun n => by rw [h1 n])

theorem meas_sumOf {X : Type} [MeasurableSpace X] {f : X → ℝ≥0∞} (hf : Measurable f) : Measurable (sumOf f) := by
  have h2 : Measurable fun r : RawChain X => ∑' n, entry f r n := Measurable.tsum fun n => S15A4.meas_entry hf n
  intro B hB
  exact h2 hB

theorem sumOf_beads (f : Bead γ → ℝ≥0∞) (r : RawChain HField) :
    sumOf f (plainBeads γ r) = ∑' n, if (r n).isSome then f (Bead.of γ (fieldAt r n)) else 0 := by
  show ∑' n, entry f (r.map (Bead.of γ)) n = _
  refine tsum_congr fun n => ?_
  by_cases h : (r n).isSome
  · rw [ite_eq_left h, S15A4.entry_map h]
  · simp [entry, RawChain.map, Option.not_isSome_iff_eq_none.1 h]

/-- The chains with infinite banks. -/
def InfC (γ : ℝ) : Set (Chain (Bead γ)) := {C | ∀ s, sumOf (beadLen γ s) C = ⊤}

theorem meas_infC : MeasurableSet (InfC γ) := by
  have : InfC γ = ⋂ s, {C | sumOf (beadLen γ s) C = ⊤} := by ext C; simp [InfC]
  rw [this]
  exact MeasurableSet.iInter fun s => meas_sumOf (S15A4.meas_beadLen γ s) (measurableSet_singleton ⊤)

/-- The chains with at most one bead. -/
def OneC (γ : ℝ) : Set (Chain (Bead γ)) := {C | sumOf (fun _ => 1) C ≤ 1}

theorem meas_oneC : MeasurableSet (OneC γ) := meas_sumOf measurable_const measurableSet_Iic

theorem oneC_iff (r : RawChain HField) : plainBeads γ r ∈ OneC γ ↔ ∀ i j, (r i).isSome → (r j).isSome → i = j := by
  show sumOf _ _ ≤ 1 ↔ _
  rw [sumOf_beads]
  constructor
  · intro h i j hi hj
    by_contra hij
    have h1 := (ENNReal.sum_le_tsum (f := fun n => if (r n).isSome then (1 : ℝ≥0∞) else 0) {i, j}).trans h
    rw [Finset.sum_pair hij, ite_eq_left hi, ite_eq_left hj, one_add_one_eq_two] at h1
    exact absurd h1 (by simp)
  · intro h
    by_cases h0 : ∃ i, (r i).isSome
    · obtain ⟨i, hi⟩ := h0
      rw [tsum_eq_single i fun j hj => ite_eq_right fun h' => hj (h j i h' hi), ite_eq_left hi]
    · push Not at h0
      simp [h0]

/-- The banks of a chain on which the lengths follow the charts. -/
theorem infC_iff {r : RawChain HField} (hr : ∀ i, (r i).isSome → LengthReadings γ (fieldAt r i)) :
    plainBeads γ r ∈ InfC γ ↔ Sk13.InfBanks γ r := by
  refine forall_congr' fun s => ?_
  rw [sumOf_beads]
  refine Eq.congr (tsum_congr fun n => ?_) rfl
  split_ifs with hn
  · exact beadLen_eq fun a ha => S13R3.bank_dil (hr n hn) ha _
  · rfl

theorem reading_at {r : RawChain HField} (hr : Sk13.RegChain γ r) (i : ℕ) (hi : (r i).isSome) : LengthReadings γ (fieldAt r i) := by
  obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hi
  have e : fieldAt r i = g := by simp [fieldAt, hg]
  rw [e]; exact (hr.length i l g hg).1

/-! ## Representations -/

theorem aux_thick (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) : auxLaw γ w = wedge γ w := by
  have h := ((MoT.Sk11.join_11_6 hγ hw).2.1).2
  have h1 := ((MoT.Sk11.join_11_6 hγ hw).2.1).1
  have h2 := congrArg (Measure.map Prod.snd) h
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h1, Measure.map_snd_prod, measure_univ, one_smul] at h2
  exact h2

theorem rep_raw (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) : Represents γ w (rawWedge γ w) :=
  ⟨(measurable_plainBeads γ).aemeasurable, (aux_thick hγ hw).symm⟩

/-- A thick wedge has one entry. -/
theorem raw_one (hw : γ ^ 2 / 2 ≤ w) : ∀ᵐ r ∂rawWedge γ w, ∀ i, (r i).isSome → i = 0 := by
  unfold rawWedge
  rw [ite_eq_left hw]
  have hn : MeasurableSet ({none} : Set (Option (ℝ × HField))) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have h1 : ∀ᵐ r ∂(thickField γ w).map (RawChain.single (X := HField)), ∀ i : ℕ, r i ∈ if i = 0 then univ else ({none} : Set (Option (ℝ × HField))) := by
    refine ae_all_iff.2 fun i => (ae_map_iff RawChain.measurable_single.aemeasurable ((measurable_pi_apply i) ?_)).2 (.of_forall fun h => ?_)
    · split_ifs; exacts [MeasurableSet.univ, hn]
    · by_cases hi : i = 0 <;> simp [hi, RawChain.single]
  filter_upwards [h1] with r hr i hi
  by_contra h0
  have := hr i
  rw [ite_eq_right h0] at this
  rw [mem_singleton_iff.1 this] at hi
  simp at hi

theorem reg_raw (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) : ∀ᵐ r ∂rawWedge γ w, Sk13.RegChain γ r := by
  have h0 : 0 < w := lt_of_lt_of_le (by have := hγ.1; positivity) hw
  filter_upwards [MoT.GEN.ae_wedge_area_length hγ h0, raw_one hw] with r h1 h2
  have h3 : ∀ i, (r i).isSome → ∀ j, ¬ ((r j).isSome ∧ lab r j < lab r i) := fun i hi j hj => by
    rw [h2 i hi, h2 j hj.1] at hj; exact lt_irrefl _ hj.2
  refine ⟨fun i j hi hj _ => (h2 i hi).trans (h2 j hj).symm, fun i l h e => ⟨(h1 i l h e).1, (h1 i l h e).2.2.1⟩,
    fun i l h e => ⟨(h1 i l h e).2.1, (h1 i l h e).2.2.2⟩, fun i hi => ?_, fun i s hi => ?_⟩
  · simp [h3 i hi]
  · unfold prefixLen; simp [h3 i hi]

/-- `P_w` has a representation by regular chains with infinite banks. -/
theorem exists_rep (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) :
    ∃ ρ : Measure (RawChain HField), Represents γ w ρ ∧ ∀ᵐ r ∂ρ, Sk13.RegChain γ r ∧ plainBeads γ r ∈ InfC γ := by
  rcases le_or_gt w (γ ^ 2 / 2) with h | h
  · obtain ⟨ρ, -, h1, h2, -⟩ := MoT.S13P1.middle_regular hγ hw h
    exact ⟨ρ, h1, h2.mono fun r hr => ⟨hr.1, (infC_iff (reading_at hr.1)).2 hr.2⟩⟩
  · refine ⟨rawWedge γ w, rep_raw hγ h, (reg_raw hγ h.le).and ?_⟩
    have h1 := MoT.GEN.ae_wedge_area_length hγ hw
    have hset : MeasurableSet {r : RawChain HField | plainBeads γ r ∈ InfC γ} := (measurable_plainBeads γ) meas_infC
    unfold rawWedge at h1 ⊢
    rw [ite_eq_left h.le] at h1 ⊢
    refine (ae_map_iff RawChain.measurable_single.aemeasurable hset).2 ?_
    filter_upwards [ae_of_ae_map RawChain.measurable_single.aemeasurable h1, MoT.GEN.ae_thick_bank hγ h.le] with g h2 h3 s
    have h4 := (h2 0 0 g rfl).2.1
    show sumOf (beadLen γ s) (plainBeads γ (RawChain.single g)) = ⊤
    rw [sumOf_beads, ENNReal.tsum_eq_top_of_eq_top ⟨0, ?_⟩]
    show beadLen γ s (Bead.of γ g) = ⊤
    rw [beadLen_eq fun a ha => S13R3.bank_dil h4 ha _]
    exact h3.2 s

/-- **The banks of a chain of law `P_w` are infinite.** -/
theorem aux_inf (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : ∀ᵐ C ∂auxLaw γ w, C ∈ InfC γ := by
  obtain ⟨ρ, h1, h2⟩ := exists_rep hγ hw
  rw [← h1.2]
  exact (ae_map_iff h1.1 meas_infC).2 (h2.mono fun _ h => h.2)

/-- What almost every chain of law `P_w` has, every representation has. -/
theorem rep_ae {ρ : Measure (RawChain HField)} (h : Represents γ w ρ) {p : Chain (Bead γ) → Prop} (hp : ∀ᵐ C ∂auxLaw γ w, p C) :
    ∀ᵐ r ∂ρ, p (plainBeads γ r) := by rw [← h.2] at hp; exact ae_of_ae_map h.1 hp

theorem rep_reg (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {ρ : Measure (RawChain HField)} (h : Represents γ w ρ) : ∀ᵐ r ∂ρ, Sk13.RegChain γ r := by
  obtain ⟨ρ', h1, h2⟩ := exists_rep hγ hw
  have := prob_rep h; have := prob_rep h1
  exact (MoT.S13R1.same_law hγ (h.2.trans h1.2.symm) (h2.mono fun _ h => h.1)).1.1

theorem rep_thin (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hk : w < γ ^ 2 / 2) {ρ : Measure (RawChain HField)} (h : Represents γ w ρ) :
    ∀ᵐ r ∂ρ, ThinChain γ r := by
  obtain ⟨ρ', h1, h2, h3, h4⟩ := MoT.S13P1.middle_regular hγ hw hk.le
  have := prob_rep h
  have h5 := (MoT.S13R1.same_law hγ (h.2.trans h2.2.symm) (h3.mono fun _ h => h.1)).1.2 (fun r => Sk13.RegChain γ r ∧ ThinChain γ r)
    ((h3.mono fun _ h => h.1).and (h4 hk))
  exact h5.mono fun r ⟨r', h, e⟩ => (S13R3.same_beads hγ e.symm h.1).1 h.2

/-! ## One bead -/

/-- Right of a chord of right weight at least `γ²/2 - 2` there is one component. -/
theorem aux_one (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) : ∀ᵐ C ∂auxLaw γ w, C ∈ OneC γ := by
  have h0 : 0 < w := lt_of_lt_of_le (by have := hγ.1; positivity) hw
  have hm := S13P2.aemeasurable_right hγ h0
  unfold auxLaw
  refine (ae_map_iff hm meas_oneC).2 ?_
  show ∀ᵐ r ∂cutAux γ 2 w (rawWedge γ (2 + w)), _
  have h1 : ∀ᵐ r ∂cutAux γ 2 w (rawWedge γ (2 + w)), ∀ i, (r i).isSome →
      Good (crv r i) ∧ ∀ A B, S12G.OnSide (crv r i) .right A → S12G.OnSide (crv r i) .right B → A = B := by
    refine ae_chords (ρ := rawWedge γ (2 + w)) (p := fun c => Good c ∧ ∀ A B, S12G.OnSide c .right A → S12G.OnSide c .right B → A = B)
      hγ two_pos h0 ?_
    filter_upwards [(S12G.chord_geometry (S13F.flowing_sq hγ) (l := 2 - 2) (r := w - 2) (by linarith) (by linarith)).1] with c hc
    refine ⟨⟨hc.simple, hc.chord⟩, fun A B hA hB => ?_⟩
    exact (hc.one .right (by show avoid (γ ^ 2) ≤ w - 2; unfold avoid; linarith)).2.1.unique hA hB
  have h2 : ∀ᵐ r ∂cutAux γ 2 w (rawWedge γ (2 + w)), ∀ i, (forget r i).isSome → i = 0 :=
    S13S2.ae_forget (p := fun r => ∀ i, (r i).isSome → i = 0) (raw_one (by linarith))
  filter_upwards [h1, h2] with r hr hz
  have hz' : ∀ i, (r i).isSome → i = 0 := fun i hi => hz i (by rwa [S13S2.forget_isSome])
  have hl : Labelled r := fun i j hi hj _ => (hz' i hi).trans (hz' j hj).symm
  obtain ⟨⟨d, hd⟩, hs⟩ := sector_chain (γ := γ) hl (1 : Fin 2) fun j l h c e => by
    have hc := (hr j (by rw [e]; rfl)).1
    have e' : crv r j = c 0 := congrFun (crv_eq e) 0
    rw [e'] at hc
    exact goodWalls_chord hc.1 (S13C1.outwards hc) _
  show sector γ 1 r ∈ OneC γ
  rw [hs d hd, oneC_iff]
  have hq : ∀ m, (d.out m).isSome → d.idx m = 0 ∧ (r 0).isSome ∧ PieceOn (crv r 0) .right (d.piece m) := fun m hm => by
    obtain ⟨⟨l', g⟩, e⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l, h, c, e1, e2, -⟩ := hd.1 m l' g e
    have h3 := hz' (d.idx m) (by rw [e1]; rfl)
    rw [h3] at e1
    refine ⟨h3, by rw [e1]; rfl, ?_⟩
    show IsPiece half (walls (sideOf .right) fun _ : Fin 1 => crv r 0) _
    rw [crv_eq e1]; exact e2
  intro m m' hm hm'
  obtain ⟨a1, a2, a3⟩ := hq m hm
  obtain ⟨b1, -, b3⟩ := hq m' hm'
  obtain ⟨hc, hu⟩ := hr 0 a2
  obtain ⟨q, q1, q2, q3, -⟩ := S13C1.piece_pocket_times hc a3
  obtain ⟨q', q1', q2', q3', -⟩ := S13C1.piece_pocket_times hc b3
  refine hd.2.1 m m' hm hm' (a1.trans b1.symm) ?_
  rw [← q3, ← q3']
  exact congrArg (fun A => pt '' A) (hu _ _ ⟨q, q1, q2, rfl⟩ ⟨q', q1', q2', rfl⟩)

end MoT.S13V
