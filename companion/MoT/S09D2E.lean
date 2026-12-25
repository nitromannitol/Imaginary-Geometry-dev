import MoT.S09D2C
import MoT.S09D2D
import MoT.AncBTest2
import MoT.Sk04JoinC
import MoT.Sk09Def

/-!
# Pieces 9d2 and 9e, part E: the lists of a family of good beads are a Borel function `lst` of its chain

`bTot`, `bNrm`, `BHas`: the gauge of part C on beads. `lst γ ε C`: the list of the chain `C` with cutoff `ε`. `list_eq`: for a family of fields
which follow the dilations and have a half-area scale, the list `nthBig` is `lst` of the chain. `shC`: a constant is added to all members.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09D2

open Anc Sk09

variable {γ : ℝ}

/-! ## The gauge on beads -/

theorem sameDisk_iff {p q : Dec hWin 0} : SameDisk γ p q ↔ ∃ s : ℝ, 0 < s ∧ q.1 = dl γ s p.1 :=
  ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, congrArg Prod.fst e⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, Prod.ext e (funext fun i => i.elim0)⟩⟩

/-- A function of the field which does not see the dilations is a function of the bead. -/
def onBead {Z : Type} (γ : ℝ) (f : HField → Z) (hf : ∀ h s, 0 < s → f (dl γ s h) = f h) : Bead γ → Z :=
  Quot.lift (fun p : Dec hWin 0 => f p.1) fun p q h => by
    obtain ⟨s, hs, e⟩ := sameDisk_iff.1 h
    show f p.1 = f q.1
    rw [e, hf _ s hs]

theorem measurable_onBead {Z : Type} [MeasurableSpace Z] {f : HField → Z} (hm : Measurable f) (hf : ∀ h s, 0 < s → f (dl γ s h) = f h) :
    Measurable (onBead γ f hf) := fun _ hB => (hm.comp measurable_fst) hB

def bTot (γ : ℝ) : Bead γ → ℝ≥0∞ := onBead γ (Tot γ) fun h _ hs => tot_dl h hs
def bNrm (γ : ℝ) : Bead γ → HField := onBead γ (nrm γ) fun h _ hs => nrm_dl h hs

theorem has_dl_iff (h : HField) {s : ℝ} (hs : 0 < s) : Has γ (dl γ s h) ↔ Has γ h := by
  refine ⟨fun H => ?_, has_dl hs⟩
  have := has_dl (inv_pos.2 hs) H
  rwa [dl_dl (inv_pos.2 hs) hs, mul_inv_cancel₀ hs.ne', dl_one] at this

def BHas (γ : ℝ) : Bead γ → Prop := onBead γ (Has γ) fun h _ hs => propext (has_dl_iff h hs)

theorem bTot_of (h : HField) : bTot γ (Bead.of γ h) = Tot γ h := rfl
theorem bNrm_of (h : HField) : bNrm γ (Bead.of γ h) = nrm γ h := rfl
theorem bHas_of (h : HField) : BHas γ (Bead.of γ h) ↔ Has γ h := Iff.rfl

theorem measurable_bTot (γ : ℝ) : Measurable (bTot γ) := measurable_onBead (measurable_tot γ) _
theorem measurable_bNrm (γ : ℝ) : Measurable (bNrm γ) := measurable_onBead (measurable_nrm γ) _
theorem measurableSet_bHas (γ : ℝ) : MeasurableSet {x | BHas γ x} := measurable_fst (measurableSet_has γ)

/-! ## The list of a chain -/

/-- The list `𝓛_ε` of a chain of beads. -/
def lst (γ ε : ℝ) : Chain (Bead γ) → ℕ → Option HField := chainList (bTot γ) (bNrm γ) ε

theorem measurable_lst (γ ε : ℝ) : Measurable (lst γ ε) := measurable_chainList (measurable_bTot γ) (measurable_bNrm γ) ε

theorem nthBig_eq {ι : Type} (ε : ℝ) (before : ι → ι → Prop) (f : ι → HField) :
    nthBig γ ε before f = nthB (fun h => qArea γ h univ) (halfChart γ) ε before f := rfl

/-- **The list of a family is the list of its chain.** The family `f` on `κ` is the part of the family `f'` on `ι` which contains all members of
area `> ε`. -/
theorem list_eq {ι κ : Type} {ε : ℝ} {before : ι → ι → Prop} {f' : ι → HField} (O : Ord before) (φ : κ → ι) (hφ : Function.Injective φ)
    (hr : ∀ k, Rule γ (f' (φ k))) (hh : ∀ k, Has γ (f' (φ k))) (hbig : ∀ i, ENNReal.ofReal ε < qArea γ (f' i) univ → i ∈ range φ)
    {R : RawChain (Bead γ)} (hR : ListsOf (fun k l => before (φ k) (φ l)) (fun k => Bead.of γ (f' (φ k))) R) :
    nthBig γ ε before f' = lst γ ε (Chain.mk R) := by
  have O' : Ord fun k l => before (φ k) (φ l) := by
    refine ⟨fun k => O.irrefl _, fun i j k => O.trans _ _ _, fun k l => ?_⟩
    rcases O.total (φ k) (φ l) with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl (hφ h)), Or.inr (Or.inr h)]
  unfold lst
  rw [chainList_mk, rawList_eq _ _ _ O' hR, nthBig_eq]
  refine (nthB_part O φ hφ (fun _ _ => Iff.rfl) (fun k => ?_) (fun k => ?_) hbig).symm
  · rw [bTot_of]; exact tot_eq (hr k)
  · rw [bNrm_of]; exact (halfChart_eq (hr k) (hh k)).symm

/-! ## The chain of a labelled collection -/

/-- A labelled collection lists its own entries. -/
theorem lists_self (r : RawChain HField) :
    ListsOf (Entry.before (r := r)) (fun i => Bead.of γ (Entry.field i)) (r.map (Bead.of γ)) := by
  have hs : ∀ n, ((r.map (Bead.of γ)) n).isSome ↔ (r n).isSome := fun n => by simp [RawChain.map]
  have hl : ∀ (n : ℕ) (h : ((r.map (Bead.of γ)) n).isSome), (((r.map (Bead.of γ)) n).get h) = (lab r n, Bead.of γ (fieldAt r n)) := by
    intro n h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hs n).1 h)
    simp [RawChain.map, lab, fieldAt, hx]
  refine ⟨Equiv.subtypeEquivRight hs, fun n => ?_, fun n m => ?_⟩
  · unfold Ent.obj; rw [hl]; rfl
  · unfold Ent.before; rw [hl, hl]; rfl

theorem ord_of_good {ι : Type} {before : ι → ι → Prop} {f : ι → HField} (G : GoodBeads γ before f) : Ord before := ⟨G.irrefl, G.trans, G.total⟩

/-- The list of a labelled collection of good beads is the list of its chain. -/
theorem rawBig_eq {r : RawChain HField} (G : GoodBeads γ (Entry.before (r := r)) Entry.field) (ε : ℝ) :
    rawBig γ ε r = lst γ ε (plainBeads γ r) :=
  list_eq (ord_of_good G) id Function.injective_id (fun k => rule_of_readings (G.read k))
    (fun k => has_of_half (rule_of_readings (G.read k)) (G.half k)) (fun i _ => ⟨i, rfl⟩) (lists_self r)

/-- All members of its chain have a half-area scale. -/
theorem all_has {r : RawChain HField} (G : GoodBeads γ (Entry.before (r := r)) Entry.field) : chainAll (BHas γ) (plainBeads γ r) := by
  obtain ⟨e, h1, -⟩ := lists_self (γ := γ) r
  refine (chainAll_mk _ _).2 fun i => ?_
  rw [h1 i]
  exact has_of_half (rule_of_readings (G.read _)) (G.half _)

/-! ## A constant added to all members -/

theorem dl_shift {s : ℝ} (hs : 0 < s) (h : HField) (t : ℝ) : dl γ s (shift h t) = shift (dl γ s h) t := Anc8.chg_shift (conf_mul_half hs) h t

theorem shift_shift {U : Window} (h : Fld U) (s t : ℝ) : shift (shift h s) t = shift h (s + t) := by
  refine DFunLike.ext _ _ fun φ => ?_
  simp only [S03F1.shift_eval]; ring

/-- The constant `t` added to a bead. -/
def shB (γ t : ℝ) : Bead γ → Bead γ := onBead γ (fun h => Bead.of γ (shift h t)) fun h s hs => by
  rw [← dl_shift hs]; exact ((of_eq_iff _ _).2 ⟨s, hs, rfl⟩).symm

theorem shB_of (t : ℝ) (h : HField) : shB γ t (Bead.of γ h) = Bead.of γ (shift h t) := rfl

theorem measurable_shB (γ t : ℝ) : Measurable (shB γ t) := measurable_onBead ((Bead.measurable_of γ).comp (Sk04.measurable_shift t)) _

/-- Change of the members of a chain. -/
def chainMap {X Y : Type} (f : X → Y) : Chain X → Chain Y := Quotient.map (RawChain.map f) fun _ _ h => Sk04.sameChain_map f h

theorem chainMap_mk {X Y : Type} (f : X → Y) (R : RawChain X) : chainMap f (Chain.mk R) = Chain.mk (R.map f) := rfl

theorem measurable_chainMap {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y} (hf : Measurable f) : Measurable (chainMap f) :=
  fun _ hB => (Chain.measurable_mk.comp (RawChain.measurable_map hf)) hB

theorem map_map' {X Y Z : Type} (f : X → Y) (g : Y → Z) (r : RawChain X) : (r.map f).map g = r.map (g ∘ f) := by
  funext n; simp only [RawChain.map, Option.map_map]; rfl

/-- **The wedge does not see the constant**: the shifted chain has the law of the wedge. -/
theorem law_shift (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : 0 < w) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {C : Ω → Chain (Bead γ)}
    (hC : HasLawOn P C (wedge γ w)) (t : ℝ) : HasLawOn P (fun ω => chainMap (shB γ t) (C ω)) (wedge γ w) := by
  have hm := measurable_chainMap (measurable_shB γ t)
  refine ⟨hm.comp_aemeasurable hC.1, ?_⟩
  have e : chainMap (shB γ t) ∘ plainBeads γ = fun r => plainBeads γ (r.map fun h => shift h t) := by
    funext r
    show chainMap (shB γ t) (Chain.mk (r.map (Bead.of γ))) = Chain.mk ((r.map fun h => shift h t).map (Bead.of γ))
    rw [chainMap_mk, map_map', map_map']; rfl
  have h1 := (Sk04.wedge_shift hγ hw t).2
  rw [← e, ← Measure.map_map hm (measurable_plainBeads γ)] at h1
  have h2 := AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hC.1
  rw [hC.2] at h2
  exact h2.symm.trans h1

/-- The members of a shifted family. -/
theorem lists_shift {ι : Type} {before : ι → ι → Prop} {f : ι → HField} {t : ℝ} {R : RawChain (Bead γ)}
    (h : ListsOf before (fun i => Bead.of γ (f i)) R) : ListsOf before (fun i => Bead.of γ (shift (f i) t)) (R.map (shB γ t)) := by
  obtain ⟨e, h1, h2⟩ := h
  have hs : ∀ n, ((R.map (shB γ t)) n).isSome ↔ (R n).isSome := fun n => by simp [RawChain.map]
  have hl : ∀ (n : ℕ) (h : ((R.map (shB γ t)) n).isSome) (h' : (R n).isSome),
      (((R.map (shB γ t)) n).get h) = (((R n).get h').1, shB γ t ((R n).get h').2) := fun n h h' => by simp [RawChain.map]
  refine ⟨(Equiv.subtypeEquivRight hs).trans e, fun n => ?_, fun n m => ?_⟩
  · unfold Ent.obj
    rw [hl _ _ ((hs _).1 n.2)]
    show shB γ t (Ent.obj (⟨n.1, (hs _).1 n.2⟩ : Ent R)) = _
    rw [h1]; rfl
  · unfold Ent.before
    rw [hl _ _ ((hs _).1 n.2), hl _ _ ((hs _).1 m.2)]
    exact h2 ⟨n.1, (hs _).1 n.2⟩ ⟨m.1, (hs _).1 m.2⟩

/-! ## Good fields and constants -/

theorem rule_of_good (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Sk03.AreaGood γ h) : Rule γ h := fun _ hs B hB hm =>
  (S03A4.area_chart hγ H (conf_mul_half hs)).2 B hB hm

/-- A constant multiplies the area. -/
theorem area_shift (hγ : γ ∈ Ioo 0 2) {U : Window} {h : Fld U} (H : Sk03.AreaGood γ h) (t : ℝ) (B : Set ℂ) :
    Sk03.AreaGood γ (shift h t) ∧ qArea γ (shift h t) B = ENNReal.ofReal (Real.exp (γ * t)) * qArea γ h B := by
  obtain ⟨h1, h2⟩ := S03A2M.area_add hγ H (u := fun _ => t) continuousOn_const
  refine ⟨h1, ?_⟩
  show qArea γ (h + regular U fun _ => t) B = _
  rw [h2, withDensity_const]; rfl

attribute [local irreducible] Tot Mass gau

theorem has_shift (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Sk03.AreaGood γ h) (K : Has γ h) (t : ℝ) : Has γ (shift h t) := by
  have r1 := rule_of_good hγ H
  have r2 := rule_of_good hγ (area_shift hγ H t univ).1
  set c := ENNReal.ofReal (Real.exp (γ * t))
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hc1 : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hT : Tot γ (shift h t) = c * Tot γ h := by rw [tot_eq r2, tot_eq r1, (area_shift hγ H t univ).2]
  have hM : ∀ r, Mass γ (shift h t) r = c * Mass γ h r := fun r => by rw [mass_eq r2, mass_eq r1, (area_shift hγ H t _).2]
  have hg : gau γ (shift h t) = gau γ h := by
    unfold gau
    refine iSup_congr fun q => ?_
    have hi : c * Mass γ h q < c * (Tot γ h / 2) ↔ Mass γ h q < Tot γ h / 2 := ENNReal.mul_lt_mul_iff_right hc0 hc1
    rw [hM, hT, mul_div_assoc]
    by_cases hq : 0 < (q : ℝ) ∧ Mass γ h q < Tot γ h / 2
    · rw [ite_eq_left hq, ite_eq_left ⟨hq.1, hi.2 hq.2⟩]
    · rw [ite_eq_right hq, ite_eq_right fun h => hq ⟨h.1, hi.1 h.2⟩]
  refine ⟨hg ▸ K.1, hg ▸ K.2.1, ?_⟩
  rw [hg, hM, hT, K.2.2, mul_div_assoc]

end MoT.S09D2
