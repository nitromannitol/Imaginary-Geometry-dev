import MoT.S15A4A
import MoT.Sk15Def
import MoT.S03A2MA
import MoT.S05M6
import MoT.S04J0

/-!
# 15.A41, part B: Borel maps of chains; the left length of a bead is a Borel function
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A4

open MoT.Sk15

/-! ## Chains -/

section Chains

variable {X : Type} [MeasurableSpace X] {f : X → ℝ≥0∞}

theorem meas_isSome (n : ℕ) : MeasurableSet {r : RawChain X | (r n).isSome} := by
  have e : {r : RawChain X | (r n).isSome} = ((fun r : RawChain X => r n) ⁻¹' {none})ᶜ := by
    ext r; simp [Option.isSome_iff_ne_none]
  rw [e]
  exact (measurable_pi_apply n (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl))).compl

theorem meas_lab (n : ℕ) : Measurable fun r : RawChain X => lab r n := by
  have e : (fun r : RawChain X => lab r n) = (fun o : Option (ℝ × X) => o.elim 0 Prod.fst) ∘ fun r => r n := by
    funext r; show ((r n).map Prod.fst).getD 0 = _; cases h : r n <;> simp [h]
  rw [e]
  exact (S04J0.measurable_elim 0 measurable_fst).comp (measurable_pi_apply n)

theorem meas_entry (hf : Measurable f) (n : ℕ) : Measurable fun r : RawChain X => entry f r n := by
  have e : (fun r : RawChain X => entry f r n) = (fun o : Option (ℝ × X) => o.elim 0 fun p => f p.2) ∘ fun r => r n := by
    funext r; show ((r n).map fun p => f p.2).getD 0 = _; cases h : r n <;> simp [h]
  rw [e]
  exact (S04J0.measurable_elim 0 (hf.comp measurable_snd)).comp (measurable_pi_apply n)

theorem meas_pre (hf : Measurable f) (n : ℕ) : Measurable fun r : RawChain X => rawPre f r n :=
  Measurable.tsum fun j => Measurable.ite
    ((meas_isSome j).inter (measurableSet_lt (meas_lab j) (meas_lab n))) (meas_entry hf j) measurable_const

theorem measurable_none {Y : Type} [MeasurableSpace Y] {Z : Type} [MeasurableSpace Z] : Measurable fun _ : Z => (none : Option Y) :=
  measurable_const

theorem meas_rawTrunc (hf : Measurable f) (L : ℝ≥0∞) : Measurable (rawTrunc f L : RawChain X → RawChain X) :=
  measurable_pi_iff.2 fun n => Measurable.ite (measurableSet_lt (meas_pre hf n) measurable_const) (measurable_pi_apply n) measurable_const

/-- **The record of a chain is a Borel map.** -/
theorem meas_trunc (hf : Measurable f) (L : ℝ≥0∞) : Measurable (Sk15.Chain.trunc f L) :=
  measurable_from_quotient.2 (Chain.measurable_mk.comp (meas_rawTrunc hf L))

/-- The label is replaced by a measurable one. -/
theorem meas_label {Z : Type} [MeasurableSpace Z] [Inhabited X] {t : Z → ℝ} {o : Z → Option (ℝ × X)} (ht : Measurable t) (ho : Measurable o) :
    Measurable fun z => (o z).map fun p => (t z, p.2) := by
  have h1 : MeasurableSet {z | o z = none} := ho (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl))
  have h2 : Measurable fun z => (o z).elim default Prod.snd := (S04J0.measurable_elim default measurable_snd).comp ho
  have e : (fun z => (o z).map fun p => (t z, p.2)) = fun z => if o z = none then none else some (t z, (o z).elim default Prod.snd) := by
    funext z; cases h : o z <;> simp
  rw [e]
  exact Measurable.ite h1 measurable_const (measurable_some.comp (ht.prodMk h2))

theorem meas_relab [Inhabited X] (hf : Measurable f) (n : ℕ) : Measurable fun r : RawChain X => relab f r n :=
  meas_label (meas_pre hf n).ennreal_toReal (measurable_pi_apply n)

theorem meas_At (hf : Measurable f) (q : ℝ≥0∞) (n : ℕ) : MeasurableSet {r : RawChain X | At f q r n} :=
  (meas_isSome n).inter ((measurableSet_lt (meas_pre hf n) measurable_const).inter
    (measurableSet_lt measurable_const ((meas_pre hf n).add (meas_entry hf n))))

theorem meas_pick [Inhabited X] (hf : Measurable f) (q : ℝ≥0∞) : Measurable (pick f q : RawChain X → Option (ℝ × X)) := by
  have hE : ∀ n, MeasurableSet {r : RawChain X | At f q r n ∧ ∀ m, At f q r m → m = n} := fun n =>
    (meas_At hf q n).inter (measurableSet_setOfPred.2 (Measurable.forall fun m =>
      (measurableSet_setOfPred.1 (meas_At hf q m)).imp measurable_const))
  intro B hB
  have e : pick f q ⁻¹' B = (⋃ n, {r : RawChain X | At f q r n ∧ ∀ m, At f q r m → m = n} ∩ (fun r => relab f r n) ⁻¹' B) ∪
      ((⋃ n, {r : RawChain X | At f q r n ∧ ∀ m, At f q r m → m = n})ᶜ ∩ {_r | none ∈ B}) := by
    ext r
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    by_cases H : ∃ n, At f q r n ∧ ∀ m, At f q r m → m = n
    · obtain ⟨n, hn, hu⟩ := H
      rw [pick_eq hn hu]
      constructor
      · exact fun h => Or.inl ⟨n, ⟨hn, hu⟩, h⟩
      · rintro (⟨m, ⟨hm, -⟩, h⟩ | ⟨h, -⟩)
        · rwa [hu m hm] at h
        · exact absurd ⟨n, hn, hu⟩ h
    · rw [pick_none H]
      exact ⟨fun h => Or.inr ⟨H, h⟩, fun h => h.elim (fun ⟨n, h1, _⟩ => absurd ⟨n, h1⟩ H) fun h => h.2⟩
  rw [e]
  exact (MeasurableSet.iUnion fun n => (hE n).inter (meas_relab hf n hB)).union
    ((MeasurableSet.iUnion hE).compl.inter (MeasurableSet.const _))

theorem meas_chainPick [Inhabited X] (hf : Measurable f) (q : ℝ≥0∞) : Measurable (Sk15.Chain.pick f q) :=
  measurable_from_quotient.2 (meas_pick hf q)

theorem meas_canon : Measurable (canon : RawChain X → RawChain X) := by
  refine measurable_pi_iff.2 fun n => Measurable.ite ?_ measurable_const (measurable_pi_apply n)
  have e : {g : RawChain X | ∃ k < n, (g k).isSome ∧ (g n).isSome ∧ lab g k = lab g n} =
      ⋃ k, ⋃ _ : k < n, {g | (g k).isSome} ∩ ({g | (g n).isSome} ∩ {g | lab g k = lab g n}) := by
    ext g
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨k, h1, h2⟩ => ⟨k, h1, h2⟩, fun ⟨k, h1, h2⟩ => ⟨k, h1, h2⟩⟩
  exact e ▸ MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    (meas_isSome k).inter ((meas_isSome n).inter (measurableSet_eq_fun (meas_lab k) (meas_lab n)))

/-- The rule which gives a chain back from its records at the levels `0, 1, 2, …`. -/
def join (f : X → ℝ≥0∞) (s : ℕ → Chain X) : Chain X :=
  Chain.mk (canon fun j => Sk15.Chain.pick f (level j) (s ⌈(level j).toReal⌉₊))

theorem meas_join [Inhabited X] (hf : Measurable f) : Measurable (join f) :=
  Chain.measurable_mk.comp (meas_canon.comp (measurable_pi_iff.2 fun _ => (meas_chainPick hf _).comp (measurable_pi_apply _)))

omit [MeasurableSpace X] in
theorem join_records {r : RawChain X} (h : Fine f r) :
    join f (fun n : ℕ => Sk15.Chain.trunc f (ENNReal.ofReal n) (Chain.mk r)) = Chain.mk r := by
  refine Eq.trans (congrArg (fun g => Chain.mk (canon g)) (funext fun j => ?_)) h.canon_eq
  show pick f (level j) (rawTrunc f (ENNReal.ofReal (⌈(level j).toReal⌉₊ : ℕ)) r) = pick f (level j) r
  by_cases hq : level j = ⊤
  · rw [pick_none, pick_none]
    · rintro ⟨n, hn, -⟩; exact not_top_lt (hq ▸ hn.2.2)
    · rintro ⟨n, hn, -⟩; exact not_top_lt (hq ▸ hn.2.2)
  · exact pick_trunc ((ENNReal.ofReal_toReal hq).symm.le.trans (ENNReal.ofReal_le_ofReal (Nat.le_ceil _)))

end Chains

/-! ## The length of a bank of a bead -/

theorem meas_qLen (γ : ℝ) : Measurable (qLen γ) := by
  have := (S03A2M.edge_borel γ (U := hWin) (J := {0}ᶜ) ⟨isOpen_compl_singleton, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩).1
  have e : (Anc.edgeLen γ {0}ᶜ : HField → Measure ℝ) = qLen γ := funext fun h => Anc.edgeLen_half γ _ h
  rwa [e] at this

theorem meas_bankTotal (γ : ℝ) (s : Side) : Measurable fun h : HField => bankTotal γ h s := by
  have h3 : MeasurableSet s.ray := (measurable_const_mul _ measurableSet_Ioi : MeasurableSet ((fun x : ℝ => s.sign * x) ⁻¹' Ioi 0))
  simp_rw [bankTotal_eq]
  exact (Measure.measurable_coe h3).comp (meas_qLen γ)

theorem meas_essLen (γ : ℝ) (s : Side) : Measurable (essLen γ s) := by
  let F : ℝ → ℂ → ℂ := fun a => mulChart ((if 0 < a then a else 1 : ℝ) : ℂ)
  have hF : ∀ a, Conf (F a) hWin hWin := fun a => conf_mul_half (by split_ifs with h; exacts [h, one_pos])
  have h1 : Measurable fun q : HField × ℝ => chg γ hWin (F q.2) q.1 := S05M6.measurable_chg_family γ hF fun z _ =>
    (Complex.measurable_ofReal.comp (Measurable.ite measurableSet_Ioi measurable_id measurable_const)).mul_const z
  have h2 : Measurable fun q : HField × ℝ => bankTotal γ (chg γ hWin (F q.2) q.1) s := (meas_bankTotal γ s).comp h1
  refine measurable_of_Iic fun c => ?_
  have e : essLen γ s ⁻¹' Iic c = {h | volume.restrict (Ioi (0 : ℝ)) {a | c < bankTotal γ (chg γ hWin (F a) h) s} = 0} := by
    ext h
    have h4 : essLen γ s h ≤ c ↔ ∀ᵐ a : ℝ ∂volume.restrict (Ioi (0 : ℝ)), bankTotal γ (chg γ hWin (mulChart (a : ℂ)) h) s ≤ c :=
      ⟨fun h5 => (ENNReal.ae_le_essSup _).mono fun a ha => ha.trans h5, fun h5 => essSup_le_of_ae_le _ h5⟩
    show essLen γ s h ≤ c ↔ _
    rw [h4]
    have h6 : ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)), F a = mulChart (a : ℂ) :=
      (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha => by simp only [F, ite_eq_left (show 0 < a from ha)])
    have h7 : (volume.restrict (Ioi (0 : ℝ)) {a | c < bankTotal γ (chg γ hWin (F a) h) s} = 0) ↔
        ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)), bankTotal γ (chg γ hWin (F a) h) s ≤ c := by
      rw [ae_iff]; simp only [not_le]
    show _ ↔ volume.restrict (Ioi (0 : ℝ)) {a | c < bankTotal γ (chg γ hWin (F a) h) s} = 0
    rw [h7]
    exact eventually_congr (h6.mono fun a ha => by rw [ha])
  rw [e]
  exact (measurable_measure_prodMk_left (ν := volume.restrict (Ioi (0 : ℝ))) (measurableSet_lt measurable_const h2)) (measurableSet_singleton 0)

/-- **The left length is a Borel function of the bead.** -/
theorem meas_beadLen (γ : ℝ) (s : Side) : Measurable (beadLen γ s) := by
  refine measurable_iff_comap_le.2 ?_
  rintro _ ⟨B, hB, rfl⟩
  exact ((meas_essLen γ s).comp measurable_fst) hB

theorem meas_record (γ L : ℝ) : Measurable (record γ L) := meas_trunc (meas_beadLen γ .left) _

/-! ## Good labelled chains of fields -/

theorem map_isSome {γ : ℝ} {r : RawChain HField} {n : ℕ} : (r.map (Bead.of γ) n).isSome ↔ (r n).isSome := by simp [RawChain.map]

theorem lab_map {γ : ℝ} {r : RawChain HField} (n : ℕ) : lab (r.map (Bead.of γ)) n = lab r n := by
  simp only [lab, RawChain.map]; cases r n <;> rfl

theorem entry_map {γ : ℝ} {f : Bead γ → ℝ≥0∞} {r : RawChain HField} {n : ℕ} (h : (r n).isSome) :
    entry f (r.map (Bead.of γ)) n = f (Bead.of γ (fieldAt r n)) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
  simp [entry, RawChain.map, fieldAt, hp]

theorem fine_of_good {γ : ℝ} {r : RawChain HField} (h : LeftGood γ r) : Fine (beadLen γ .left) (r.map (Bead.of γ)) := by
  have hE : ∀ i, (r i).isSome → entry (beadLen γ .left) (r.map (Bead.of γ)) i = bankTotal γ (fieldAt r i) .left := fun i hi => by
    rw [entry_map hi]; exact beadLen_eq (h.charts i hi)
  refine ⟨fun i j hi hj e => h.labels i j (map_isSome.1 hi) (map_isSome.1 hj) (by rwa [lab_map, lab_map] at e), fun i hi => ?_, fun i hi => ?_⟩
  · rw [hE i (map_isSome.1 hi)]; exact h.length i (map_isSome.1 hi)
  · refine lt_of_eq_of_lt (tsum_congr fun j => ?_) (h.pre i (map_isSome.1 hi))
    simp only [map_isSome, lab_map]
    by_cases hj : (r j).isSome ∧ lab r j < lab r i
    · rw [ite_eq_left hj, ite_eq_left hj, hE j hj.1]
    · rw [ite_eq_right hj, ite_eq_right hj]

end MoT.S15A4
