import MoT.S13O
import MoT.ZipItemsDef
import MoT.GEN
import MoT.S11C4

/-!
# The join of 11.6: from one bead (`FirstCut`) to chains

Used besides `S11C3.first_cut_aux`, `S11C4.first_cut_mirror`: `S13C1.walls_geometry` (13.C), `S13O.n13_O` (13.O, with `S13O.OuterReads.matches`), 12.G (`chord_geometry`), 13.C0 (`sector_chain`), `GEN.ae_wedge_area_length` (4.S1).
None of them uses 11.6.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk11

open Anc Zip

variable {γ : ℝ}

/-! ## The chain with one bead -/

theorem measurableEmbedding_some {X : Type} [MeasurableSpace X] : MeasurableEmbedding (some : X → Option X) :=
  ⟨Option.some_injective _, measurable_some, fun {B} hB => MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, hB, rfl⟩)⟩

theorem measurable_getD {X : Type} [MeasurableSpace X] (x : X) : Measurable fun o : Option X => o.getD x := by
  intro B hB
  have hn : MeasurableSet ({none} : Set (Option X)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have h : (fun o : Option X => o.getD x) ⁻¹' B = some '' B ∪ ({none} ∩ {_o | x ∈ B}) := by ext o; cases o <;> simp
  rw [h]
  exact (measurableEmbedding_some.measurableSet_image.2 hB).union (hn.inter (MeasurableSet.const _))

theorem measurableSet_none {X : Type} [MeasurableSpace X] (n : ℕ) : MeasurableSet {r : RawChain X | r n = none} := by
  have h : Measurable fun r : RawChain X => r n := measurable_pi_apply n
  exact h (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl))

theorem embedding_one : MeasurableEmbedding one := by
  let d : ℝ × Dec hWin 1 := (0, 0, fun _ => default)
  let g : RawChain (Dec hWin 1) → HField × Curve := fun r => (((r 0).getD d).2.1, ((r 0).getD d).2.2 0)
  have hg0 : Measurable fun r : RawChain (Dec hWin 1) => (r 0).getD d := (measurable_getD d).comp (measurable_pi_apply 0)
  have hg : Measurable g := (measurable_fst.comp (measurable_snd.comp hg0)).prodMk
    ((measurable_pi_apply 0).comp (measurable_snd.comp (measurable_snd.comp hg0)))
  refine MeasurableEmbedding.of_measurable_inverse measurable_one ?_ hg fun p => rfl
  have hr : range one = {r | r 0 ∈ some '' {q : ℝ × Dec hWin 1 | q.1 = 0}} ∩ ⋂ n : ℕ, {r | n ≠ 0 → r n = none} := by
    ext r
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨⟨(0, p.1, fun _ => p.2), rfl, rfl⟩, mem_iInter.2 fun n hn => by simp [one, RawChain.single, hn]⟩
    · rintro ⟨⟨⟨l, h, c⟩, hl, e⟩, h2⟩
      refine ⟨(h, c 0), funext fun n => ?_⟩
      by_cases hn : n = 0
      · subst hn
        rw [← e, show l = 0 from hl]
        have : (fun _ : Fin 1 => c 0) = c := funext fun i => by rw [Subsingleton.elim i 0]
        simp [one, RawChain.single, this]
      · rw [mem_iInter.1 h2 n hn]; simp [one, RawChain.single, hn]
  have h0 : MeasurableSet {q : ℝ × Dec hWin 1 | q.1 = 0} := measurable_fst (measurableSet_singleton (0 : ℝ))
  rw [hr]
  refine (measurableSet_preimage (measurable_pi_apply (0 : ℕ)) (measurableEmbedding_some.measurableSet_image.2 h0)).inter
    (MeasurableSet.iInter fun n => ?_)
  by_cases h' : n = 0
  · simp [h']
  · simpa [h'] using measurableSet_none n

theorem embedding_single : MeasurableEmbedding (RawChain.single : HField → RawChain HField) := by
  refine MeasurableEmbedding.of_measurable_inverse RawChain.measurable_single ?_
    (measurable_snd.comp ((measurable_getD ((0 : ℝ), (0 : HField))).comp (measurable_pi_apply 0))) fun p => rfl
  have hr : range (RawChain.single : HField → RawChain HField) =
      {r | r 0 ∈ some '' {q : ℝ × HField | q.1 = 0}} ∩ ⋂ n : ℕ, {r | n ≠ 0 → r n = none} := by
    ext r
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨⟨(0, p), rfl, rfl⟩, mem_iInter.2 fun n hn => by simp [RawChain.single, hn]⟩
    · rintro ⟨⟨⟨l, h⟩, hl, e⟩, h2⟩
      refine ⟨h, funext fun n => ?_⟩
      by_cases hn : n = 0
      · subst hn
        rw [← e, show l = 0 from hl]
        simp [RawChain.single]
      · rw [mem_iInter.1 h2 n hn]; simp [RawChain.single, hn]
  have h0 : MeasurableSet {q : ℝ × HField | q.1 = 0} := measurable_fst (measurableSet_singleton (0 : ℝ))
  rw [hr]
  refine (measurableSet_preimage (measurable_pi_apply (0 : ℕ)) (measurableEmbedding_some.measurableSet_image.2 h0)).inter
    (MeasurableSet.iInter fun n => ?_)
  by_cases h' : n = 0
  · simp [h']
  · simpa [h'] using measurableSet_none n

/-- The ordered chain with the one surface `b`. -/
def chainOne (b : Bead γ) : Chain (Bead γ) := Chain.mk (RawChain.single b)

theorem measurable_chainOne : Measurable (chainOne (γ := γ)) := Chain.measurable_mk.comp RawChain.measurable_single

theorem wedge_eq {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) : wedge γ W = (beadLaw γ W).map chainOne := by
  unfold wedge rawWedge beadLaw
  rw [ite_eq_left hW, Measure.map_map (measurable_plainBeads γ) RawChain.measurable_single,
    Measure.map_map measurable_chainOne (Bead.measurable_of γ)]
  congr 1
  funext h
  show Chain.mk _ = Chain.mk _
  congr 1
  funext n
  by_cases hn : n = 0 <;> simp [RawChain.map, RawChain.single, hn]

/-- A chain with exactly one entry. -/
theorem plainBeads_one {r : RawChain HField} {m : ℕ} {l : ℝ} {g : HField} (hm : r m = some (l, g)) (h : ∀ n, (r n).isSome → n = m) :
    plainBeads γ r = chainOne (Bead.of γ g) := by
  refine Quotient.sound ?_
  have h1 : ∀ n, ((r.map (Bead.of γ)) n).isSome → n = m := fun n hn => h n (by simpa [RawChain.map] using hn)
  have h2 : ∀ n, ((RawChain.single (Bead.of γ g)) n).isSome → n = 0 := fun n hn => by
    by_contra h0; simp [RawChain.single, h0] at hn
  have e1 : (r.map (Bead.of γ)) m = some (l, Bead.of γ g) := by simp [RawChain.map, hm]
  refine ⟨⟨fun _ => ⟨0, by simp [RawChain.single]⟩, fun _ => ⟨m, by rw [e1]; rfl⟩, fun n => Subtype.ext (h1 n n.2).symm,
    fun n => Subtype.ext (h2 n n.2).symm⟩, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    obtain rfl := h1 n hn
    simp [e1, RawChain.single]
  · rintro ⟨n, hn⟩ ⟨n', hn'⟩
    obtain rfl := h1 n hn
    obtain rfl := h1 n' hn'
    simp

/-! ## The laws -/

theorem measurable_const1 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id

theorem prob_chord (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2))) ∧ IsProbabilityMeasure (adjLaw (γ ^ 2) (a - 2) (b - 2)) := by
  have h : IsProbabilityMeasure (oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2))) := by
    rw [← SRO4.fanLaw_one hγ ha hb]
    exact (SRO4.fanLaw_spec hγ ![a, b] (by intro i; fin_cases i <;> assumption)).2.1
  refine ⟨h, ⟨?_⟩⟩
  have := h.measure_univ
  rwa [oneCurve, Measure.map_apply measurable_const1 MeasurableSet.univ] at this

theorem cutWedge_eq (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : γ ^ 2 / 2 ≤ a + b) :
    cutWedge γ a b = (cutLaw γ a b).map one := by
  obtain ⟨h1, h2⟩ := prob_chord hγ ha hb
  unfold cutWedge rawDecorated rawWedge cutLaw
  rw [ite_eq_left hab, asProb_eq, decorate_single]

/-! ## One piece on each side -/

theorem onSphere_eq {U V : Window} (h : points U = points V) : onSphere U = onSphere V := by unfold onSphere; rw [h]

/-- A chord which does not touch the two rays has exactly one piece on each side, and its walls are good (13.C, 12.G). -/
theorem one_piece (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : γ ^ 2 / 2 ≤ a) (hb : γ ^ 2 / 2 ≤ b) :
    ∀ᵐ c ∂adjLaw (γ ^ 2) (a - 2) (b - 2), ∀ s, S13C0.GoodWalls (walls (sideOf s) fun _ : Fin 1 => c) ∧
      ∃ p, IsPiece half (walls (sideOf s) fun _ : Fin 1 => c) p ∧ ∀ p', IsPiece half (walls (sideOf s) fun _ : Fin 1 => c) p' → p'.U = p.U := by
  have hk : 0 < γ ^ 2 / 2 := by have := hγ.1; positivity
  have hk4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hv : ∀ i, 0 < (![a, b] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> [exact hk.trans_le ha; exact hk.trans_le hb]
  have h1 := MoT.S13C1.walls_geometry hγ ![a, b] hv
  rw [SRO4.fanLaw_one hγ (hk.trans_le ha) (hk.trans_le hb)] at h1
  have h2 := ae_of_ae_map measurable_const1.aemeasurable h1
  have h3 := (S12G.chord_geometry (k := γ ^ 2) (l := a - 2) (r := b - 2) ⟨by linarith, hk4⟩ (by linarith) (by linarith)).1
  filter_upwards [h2, h3] with c hc hg s
  refine ⟨hc.1 (sideOf s), ?_⟩
  obtain ⟨-, h4, h5⟩ := hc.2 0
  have hs : avoid (γ ^ 2) ≤ s.select (a - 2) (b - 2) := by unfold avoid; cases s; exacts [show _ ≤ a - 2 by linarith, show _ ≤ b - 2 by linarith]
  obtain ⟨-, ⟨A, ⟨q, hq, hqs, hA⟩, hu⟩, -⟩ := hg.one s hs
  obtain ⟨p, hp, hpU, -⟩ := h5 q hq
  rw [hqs] at hp
  refine ⟨p, hp, fun p' hp' => ?_⟩
  obtain ⟨q', hq', hqs', hU', -⟩ := h4 s p' hp'
  rw [← hU', hpU]
  exact onSphere_eq ((hu _ ⟨q', hq', hqs', rfl⟩).trans hA)

/-- The list of the pieces on one side has one entry. -/
theorem list_one {x : HField × Curve} {s : Side} {d : CutData} (hd : d.Of γ half (walls (sideOf s)) (one x))
    (h : ∃ p, IsPiece half (walls (sideOf s) fun _ : Fin 1 => x.2) p ∧ ∀ p', IsPiece half (walls (sideOf s) fun _ : Fin 1 => x.2) p' → p'.U = p.U) :
    ∃ m l, IsPiece half (walls (sideOf s) fun _ : Fin 1 => x.2) (d.piece m) ∧ d.idx m = 0 ∧ d.out m = some (l, pieceField γ x.1 (d.piece m)) ∧
      ∀ n, (d.out n).isSome → n = m := by
  obtain ⟨p, hp, hu⟩ := h
  obtain ⟨h1, h2, h3, -⟩ := hd
  have key : ∀ n, (d.out n).isSome → ∃ l, IsPiece half (walls (sideOf s) fun _ : Fin 1 => x.2) (d.piece n) ∧ d.idx n = 0 ∧
      d.out n = some (l, pieceField γ x.1 (d.piece n)) := fun n hn => by
    obtain ⟨⟨l, g⟩, e⟩ := Option.isSome_iff_exists.1 hn
    obtain ⟨l', h, c, e1, e2, e3⟩ := h1 n l g e
    obtain ⟨hi, e4⟩ := S13C0.single_eq e1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
    exact ⟨l, e2, hi, by rw [e, e3]; rfl⟩
  obtain ⟨m, hm, -, -⟩ := h3 0 0 x.1 (fun _ => x.2) rfl p hp
  obtain ⟨l, k1, k2, k3⟩ := key m hm
  refine ⟨m, l, k1, k2, k3, fun n hn => ?_⟩
  obtain ⟨l', k1', k2', -⟩ := key n hn
  exact h2 n m hn hm (k2'.trans k2.symm) ((hu _ k1').trans (hu _ k1).symm)

theorem bankPos_one {r : RawChain HField} {m : ℕ} {l : ℝ} {g : HField} (hm : r m = some (l, g)) (h : ∀ n, (r n).isSome → n = m) (s : Side) (x : ℝ) :
    bankPos γ r s m x = bankLen γ g s (Ioc 0 x) := by
  have h1 : ∀ j, ¬ ((r j).isSome ∧ lab r j < lab r m) := fun j hj => by rw [h j hj.1] at hj; exact lt_irrefl _ hj.2
  unfold bankPos
  simp [h1, fieldAt, hm]

/-- **From one bead to chains.** -/
theorem firstCut_chain (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : γ ^ 2 / 2 ≤ a) (hb : γ ^ 2 / 2 ≤ b) (H : FirstCut γ a b) :
    HasLawOn (cutWedge γ a b) (fun r => (sector γ 0 r, sector γ 1 r)) ((wedge γ a).prod (wedge γ b)) ∧ CutMatches γ (cutWedge γ a b) := by
  have hk : 0 < γ ^ 2 / 2 := by have := hγ.1; positivity
  have ha0 := hk.trans_le ha
  have hb0 := hk.trans_le hb
  have hab : γ ^ 2 / 2 ≤ a + b := by linarith
  have hW := cutWedge_eq hγ ha0 hb0 hab
  obtain ⟨-, hP⟩ := prob_chord hγ ha0 hb0
  have hone : ∀ᵐ x ∂cutLaw γ a b, ∀ s, S13C0.GoodWalls (walls (sideOf s) fun _ : Fin 1 => x.2) ∧
      ∃ p, IsPiece half (walls (sideOf s) fun _ : Fin 1 => x.2) p ∧
        ∀ p', IsPiece half (walls (sideOf s) fun _ : Fin 1 => x.2) p' → p'.U = p.U :=
    ae_of_ae_map (μ := cutLaw γ a b) (f := Prod.snd) measurable_snd.aemeasurable (by
      unfold cutLaw; rw [Measure.map_snd_prod, measure_univ, one_smul]; exact one_piece hγ ha hb)
  have hsec : ∀ᵐ x ∂cutLaw γ a b, ∀ d : Side → CutData, IsCut γ (one x) d → ∃ (m : Side → ℕ) (l : Side → ℝ), ∀ s, IsPiece half (walls (sideOf s) fun _ : Fin 1 => x.2) ((d s).piece (m s)) ∧
      (d s).idx (m s) = 0 ∧ (d s).out (m s) = some (l s, pieceField γ x.1 ((d s).piece (m s))) ∧ ∀ n, ((d s).out n).isSome → n = m s := by
    filter_upwards [hone] with x hx d hd
    choose m l h using fun s => list_one (hd s) (hx s).2
    exact ⟨m, l, h⟩
  constructor
  · obtain ⟨Φ, hΦ, hq⟩ := H.law
    have hv : ∀ᵐ x ∂cutLaw γ a b, (sector γ 0 (one x), sector γ 1 (one x)) = Prod.map chainOne chainOne (Φ x) := by
      filter_upwards [hone, hsec, hq] with x h1 h2 h3
      have h4 := fun s : Side => S13C0.sector_chain (γ := γ) (r := one x) (S13C0.labelled_single _) (sideOf s) fun i l h c e => by
        obtain ⟨-, e'⟩ := S13C0.single_eq e
        obtain ⟨-, rfl⟩ := Prod.mk.inj e'
        exact (h1 s).1
      choose d hd using fun s => (h4 s).1
      obtain ⟨m, l, h⟩ := h2 d hd
      have h5 := fun s => ((h4 s).2 (d s) (hd s)).trans (plainBeads_one (h s).2.2.1 (h s).2.2.2)
      rw [h3 (fun s => (d s).piece (m s)) fun s => (h s).1]
      exact Prod.ext (h5 .left) (h5 .right)
    have hm : AEMeasurable (fun x => (sector γ 0 (one x), sector γ 1 (one x))) (cutLaw γ a b) :=
      ((measurable_chainOne.prodMap measurable_chainOne).comp_aemeasurable hΦ.1).congr (hv.mono fun _ h => h.symm)
    have hm' : AEMeasurable (fun r => (sector γ 0 r, sector γ 1 r)) (cutWedge γ a b) := by
      rw [hW]; exact embedding_one.aemeasurable_map_iff.2 hm
    refine ⟨hm', ?_⟩
    have e1 : (cutWedge γ a b).map (fun r => (sector γ 0 r, sector γ 1 r)) =
        (cutLaw γ a b).map fun x => (sector γ 0 (one x), sector γ 1 (one x)) := by
      rw [hW]
      exact AEMeasurable.map_map_of_aemeasurable (hW ▸ hm') measurable_one.aemeasurable
    have hba : IsProbabilityMeasure (beadLaw γ a) := by unfold beadLaw; infer_instance
    have hbb : IsProbabilityMeasure (beadLaw γ b) := by unfold beadLaw; infer_instance
    rw [e1, Measure.map_congr hv, wedge_eq ha, wedge_eq hb, Measure.map_prod_map _ _ measurable_chainOne measurable_chainOne, ← hΦ.2]
    exact (AEMeasurable.map_map_of_aemeasurable (measurable_chainOne.prodMap measurable_chainOne).aemeasurable hΦ.1).symm
  · have hreg : ∀ᵐ r ∂rawWedge γ (a + b), Sk13.RegChain γ r := by
      have h := MoT.GEN.ae_wedge_area_length hγ (show 0 < a + b by linarith)
      unfold rawWedge at h ⊢
      rw [ite_eq_left hab] at h ⊢
      have he : MeasurableEmbedding (RawChain.single : HField → RawChain HField) := embedding_single
      refine he.ae_map_iff.2 ((he.ae_map_iff.1 h).mono fun g h1 => ?_)
      have h2 : ∀ i, (RawChain.single g i).isSome → i = 0 := fun i hi => by by_contra h0; simp [RawChain.single, h0] at hi
      have h3 : ∀ i, (RawChain.single g i).isSome → ∀ j, ¬ ((RawChain.single g j).isSome ∧
          lab (RawChain.single g) j < lab (RawChain.single g) i) := fun i hi j hj => by
        rw [h2 i hi, h2 j hj.1] at hj; exact lt_irrefl _ hj.2
      refine ⟨S13C0.labelled_single g, fun i l h e => ⟨(h1 i l h e).1, (h1 i l h e).2.2.1⟩,
        fun i l h e => ⟨(h1 i l h e).2.1, (h1 i l h e).2.2.2⟩, fun i hi => ?_, fun i s hi => ?_⟩
      · simp [h3 i hi]
      · unfold prefixLen; simp [h3 i hi]
    have hO := MoT.S13O.n13_O hγ ha0 hb0 hreg
    have hc : cutAux γ a b (rawWedge γ (a + b)) = cutWedge γ a b := rfl
    rw [hc, hW] at hO
    unfold CutMatches
    rw [hW]
    refine embedding_one.ae_map_iff.2 ?_
    filter_upwards [embedding_one.ae_map_iff.1 hO, hsec, H.rules] with x h1 h2 h3
    refine ⟨h1.1, fun d hd => (h1.2 d hd).matches ?_⟩
    obtain ⟨m, l, h⟩ := h2 d hd
    have hM := h3 (fun s => (d s).piece (m s)) fun s => (h s).1
    have k := fun s t y => bankPos_one (γ := γ) (h s).2.2.1 (h s).2.2.2 t y
    refine ⟨⟨fun n y hn _ => ?_, fun n y hn _ => ?_, fun n n' y y' hn hn' hy hy' => ?_⟩, fun n l' g hg => ?_, fun n l' g hg => ?_⟩
    · rw [(h .left).2.2.2 n hn, k]; exact hM.finL y
    · rw [(h .right).2.2.2 n hn, k]; exact hM.finR y
    · rw [(h .left).2.2.2 n hn, (h .right).2.2.2 n' hn', k, k, (h .left).2.1, (h .right).2.1]
      simpa using hM.seam y hy y' hy'
    · obtain rfl := (h .left).2.2.2 n (by rw [hg]; rfl)
      rw [(h .left).2.2.1] at hg
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hg)
      exact hM.diffuseL
    · obtain rfl := (h .right).2.2.2 n (by rw [hg]; rfl)
      rw [(h .right).2.2.1] at hg
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hg)
      exact hM.diffuseR

/-- **11.6** from `S11C3.first_cut_aux`, `S11C4.first_cut_mirror`. -/
theorem join_11_6 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) :
    (HasLawOn (cutWedge γ w 2) (fun r => (sector γ 0 r, sector γ 1 r))
        ((wedge γ w).prod (wedge γ 2)) ∧ CutMatches γ (cutWedge γ w 2)) ∧
    HasLawOn (cutWedge γ 2 w) (fun r => (sector γ 0 r, sector γ 1 r))
        ((wedge γ 2).prod (wedge γ w)) ∧ CutMatches γ (cutWedge γ 2 w) := by
  have h2 : γ ^ 2 / 2 ≤ 2 := by nlinarith [hγ.1, hγ.2]
  exact ⟨firstCut_chain hγ hw.le h2 (MoT.S11C3.first_cut_aux hγ hw), firstCut_chain hγ h2 hw.le (MoT.S11C4.first_cut_mirror hγ hw)⟩

end MoT.Sk11
