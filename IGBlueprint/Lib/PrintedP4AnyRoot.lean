import IGBlueprint.Lib.PrintedP4AnyStops
import IGBlueprint.Lib.PrintedP4AnyRec
import IGBlueprint.Lib.PrintedP4AnyMix

/-! IG IV Theorem 1.8 in the upper half plane, stops in any order, with boundary gaps below π. It
follows from version 3 applied to the running maxima of the stops of each line: these draw the same
set, and their record determines the record of the given stops almost surely, because each given
stop is a stopping time of its line and the earlier pieces. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ}

/-! ### Two records which determine each other -/

theorem readSigma_eq_of_factor {H H' : Type} [MeasurableSpace H] [MeasurableSpace H']
    (P : Measure Ω) (F : Ω → H) (F' : Ω → H') (U : H → H') (W : H' → H) (hU : Measurable U)
    (hW : Measurable W) (hUF : ∀ ω, F' ω = U (F ω)) (hWF : ∀ᵐ ω ∂P, W (F' ω) = F ω) :
    readSigma P F = readSigma P F' := by
  ext A
  rw [N21_2FinK.mem_readSigma, N21_2FinK.mem_readSigma]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨C, hC, h⟩
    refine ⟨W ⁻¹' C, hW hC, ?_⟩
    filter_upwards [h, hWF] with ω h1 h2
    rw [h1, mem_preimage, h2]
  · rintro ⟨C, hC, h⟩
    refine ⟨U ⁻¹' C, hU hC, h.mono fun ω h1 => ?_⟩
    rw [h1, mem_preimage, hUF]

/-! ### The entry with the later stop -/

/-- The stop of an entry. -/
def stopKey : Ent → EReal := Sum.elim (fun p => (p.1 : EReal)) fun p => p.1

def later (a b : Ent) : Ent := if stopKey a < stopKey b then b else a

theorem measurable_stopKey : Measurable stopKey :=
  (measurable_coe_ennreal_ereal.comp measurable_fst).sumElim measurable_fst

theorem measurable_foldl_later (l : List (Fin N)) (a : (Fin N → Ent) → Ent) (ha : Measurable a) :
    Measurable fun x => l.foldl (fun acc i => later acc (x i)) (a x) := by
  induction l generalizing a with
  | nil => exact ha
  | cons i l ih =>
    exact ih (fun x => later (a x) (x i)) (Measurable.ite
      (measurableSet_lt (measurable_stopKey.comp ha)
        (measurable_stopKey.comp (measurable_pi_apply i))) (measurable_pi_apply i) ha)

theorem foldl_later {α : Type} [LinearOrder α] (E : α → Ent)
    (hE : ∀ a b, stopKey (E a) < stopKey (E b) ↔ a < b) (s : Fin N → α) (x : Fin N → Ent)
    (l : List (Fin N)) (hx : ∀ i ∈ l, x i = E (s i)) (a : α) :
    l.foldl (fun acc i => later acc (x i)) (E a) = E (l.foldl (fun m i => max m (s i)) a) := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    have e : later (E a) (x i) = E (max a (s i)) := by
      rw [hx i List.mem_cons_self]
      unfold later
      split_ifs with h
      · rw [max_eq_right ((hE _ _).1 h).le]
      · rw [max_eq_left (not_lt.1 (mt (hE _ _).2 h))]
    rw [List.foldl_cons, List.foldl_cons, e]
    exact ih (fun j hj => hx j (List.mem_cons_of_mem _ hj)) _

theorem foldl_max_le_iff {α : Type} [LinearOrder α] (s : Fin N → α) (l : List (Fin N)) (a c : α) :
    l.foldl (fun m i => max m (s i)) a ≤ c ↔ a ≤ c ∧ ∀ i ∈ l, s i ≤ c := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => simp [ih, and_assoc]

theorem foldl_max_eq_sup {α : Type} [LinearOrder α] [OrderBot α] (s : Fin N → α)
    (S : Finset (Fin N)) (j : Fin N) (hj : j ∈ S) :
    S.toList.foldl (fun m i => max m (s i)) (s j) = S.sup s := by
  refine eq_of_forall_ge_iff fun c => ?_
  rw [foldl_max_le_iff, Finset.sup_le_iff]
  simp only [Finset.mem_toList]
  exact ⟨fun h => h.2, fun h => ⟨h j hj, h⟩⟩

/-! ### The pieces of one line up to a given one -/

def upTo (ξ : Fin N → Fin p ⊕ Fin q) (j : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun l => l ≤ j ∧ ξ l = ξ j

theorem mem_upTo {ξ : Fin N → Fin p ⊕ Fin q} {j l : Fin N} :
    l ∈ upTo ξ j ↔ l ≤ j ∧ ξ l = ξ j := by
  simp [upTo]

theorem self_mem_upTo (ξ : Fin N → Fin p ⊕ Fin q) (j : Fin N) : j ∈ upTo ξ j :=
  mem_upTo.2 ⟨le_rfl, rfl⟩

theorem upTo_mono {ξ : Fin N → Fin p ⊕ Fin q} {j l : Fin N} (h : j ≤ l) (e : ξ j = ξ l) :
    upTo ξ j ⊆ upTo ξ l := fun m hm => by
  obtain ⟨h1, h2⟩ := mem_upTo.1 hm
  exact mem_upTo.2 ⟨h1.trans h, h2.trans e⟩

theorem aemeasurable_runSup {α : Type} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [SecondCountableTopology α] [LinearOrder α] [OrderClosedTopology α] [OrderBot α]
    {P : Measure Ω} (s : Fin N → Ω → α) (S : Finset (Fin N)) (hs : ∀ l, AEMeasurable (s l) P) :
    AEMeasurable (fun ω => S.sup fun l => s l ω) P := by
  have e : (fun ω => S.sup fun l => s l ω) = S.sup s :=
    funext fun ω => (Finset.sup_apply _ _ _).symm
  rw [e]
  exact Finset.sup_induction (p := fun f : Ω → α => AEMeasurable f P) aemeasurable_const
    (fun f hf g hg => hf.sup hg) fun l _ => hs l

/-! ### The set drawn by one piece -/

/-- The trace of an interior line stopped at `r`. -/
def raySet (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (r : EReal) (ω : Ω) : Set ℂ :=
  if r = ⊤ then rayAll z γ k θ ω
  else if r = ⊥ then ∅
  else raySeen z γ k θ (fun _ => r.toReal) ω

omit [MeasurableSpace Ω] in
theorem raySet_mono (z : ℂ) (γ : Ω → Ray) (k θ : ℝ) (ω : Ω) {r s : EReal} (h : r ≤ s) :
    raySet z γ k θ r ω ⊆ raySet z γ k θ s ω := by
  by_cases hr : r = ⊥
  · have e : raySet z γ k θ r ω = ∅ := by
      unfold raySet
      rw [ite_eq_right (hr ▸ bot_ne_top), ite_eq_left hr]
    rw [e]
    exact empty_subset _
  by_cases hs : s = ⊤
  · have e : raySet z γ k θ s ω = rayAll z γ k θ ω := ite_eq_left hs
    rw [e]
    unfold raySet
    split_ifs
    · exact Subset.rfl
    · exact closure_mono (image_mono inter_subset_left)
  have hrt : r ≠ ⊤ := fun c => hs (top_le_iff.1 (c ▸ h))
  have hsb : s ≠ ⊥ := fun c => hr (le_bot_iff.1 (c ▸ h))
  unfold raySet
  rw [ite_eq_right hrt, ite_eq_right hr, ite_eq_right hs, ite_eq_right hsb]
  exact closure_mono (image_mono (inter_subset_inter_right _
    (Iic_subset_Iic.2 (EReal.toReal_le_toReal h hr hs))))

/-! ### The theorem -/

/-- Version 3 gives the statement with the stops in any order. -/
theorem anyStopsFor_of_full2For (Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop)
    (H₀ : CommutationHalfPlaneFull2For Gap) : CommutationHalfPlaneAnyStopsFor Gap := by
  intro Ω _ P _ k b h hk hb hh hlaw p q x φ z θ η ζ γ hη hγ hind hgap N ξ σ ρ hm hζ
    rec₁ before hzero hsl hsr zs C hzs hC record geo seen all rest others
  let σ' : Fin N → Ω → ℝ≥0∞ := fun j ω => (upTo ξ j).sup fun l => σ l ω
  let ρ' : Fin N → Ω → EReal := fun j ω => (upTo ξ j).sup fun l => ρ l ω
  have hσσ : ∀ j ω, σ j ω ≤ σ' j ω := fun j ω =>
    Finset.le_sup (f := fun l => σ l ω) (self_mem_upTo ξ j)
  have hρρ : ∀ j ω, ρ j ω ≤ ρ' j ω := fun j ω =>
    Finset.le_sup (f := fun l => ρ l ω) (self_mem_upTo ξ j)
  -- the record with the later stops
  let R : Ω → Fin N → Ent := rec2 η ζ z γ k θ ξ σ ρ
  let R' : Ω → Fin N → Ent := rec2 η ζ z γ k θ ξ σ' ρ'
  let U : (Fin N → Ent) → (Fin N → Ent) := fun x j =>
    (upTo ξ j).toList.foldl (fun acc i => later acc (x i)) (x j)
  have hU : Measurable U := measurable_pi_iff.2 fun j =>
    measurable_foldl_later _ _ (measurable_pi_apply j)
  have hline : ∀ i ω l, ξ l = .inl i →
      R ω l = .inl (σ l ω, linePast (η i) (ζ i) (σ l ω) ω) := fun i ω l e => by
    show Sum.elim _ _ (ξ l) = _
    rw [e]
    rfl
  have hray : ∀ i ω l, ξ l = .inr i →
      R ω l = .inr (ρ l ω, rayLog (z i) (γ i) k (θ i) (ρ l ω) ω) := fun i ω l e => by
    show Sum.elim _ _ (ξ l) = _
    rw [e]
    rfl
  have hline' : ∀ i ω l, ξ l = .inl i →
      R' ω l = .inl (σ' l ω, linePast (η i) (ζ i) (σ' l ω) ω) := fun i ω l e => by
    show Sum.elim _ _ (ξ l) = _
    rw [e]
    rfl
  have hray' : ∀ i ω l, ξ l = .inr i →
      R' ω l = .inr (ρ' l ω, rayLog (z i) (γ i) k (θ i) (ρ' l ω) ω) := fun i ω l e => by
    show Sum.elim _ _ (ξ l) = _
    rw [e]
    rfl
  have hUR : ∀ ω, R' ω = U (R ω) := fun ω => funext fun j => by
    have hmem : ∀ l ∈ (upTo ξ j).toList, ξ l = ξ j := fun l hl =>
      (mem_upTo.1 (Finset.mem_toList.1 hl)).2
    rcases hj : ξ j with i | i
    · let E : ℝ≥0∞ → Ent := fun s => .inl (s, linePast (η i) (ζ i) s ω)
      have key := foldl_later E (fun _ _ => EReal.coe_ennreal_lt_coe_ennreal_iff)
        (fun l => σ l ω) (R ω) (upTo ξ j).toList
        (fun l hl => hline i ω l ((hmem l hl).trans hj)) (σ j ω)
      rw [foldl_max_eq_sup _ _ _ (self_mem_upTo ξ j)] at key
      rw [hline' i ω j hj]
      show E (σ' j ω) = List.foldl _ (R ω j) _
      rw [hline i ω j hj]
      exact key.symm
    · let E : EReal → Ent := fun r => .inr (r, rayLog (z i) (γ i) k (θ i) r ω)
      have key := foldl_later E (fun _ _ => Iff.rfl)
        (fun l => ρ l ω) (R ω) (upTo ξ j).toList
        (fun l hl => hray i ω l ((hmem l hl).trans hj)) (ρ j ω)
      rw [foldl_max_eq_sup _ _ _ (self_mem_upTo ξ j)] at key
      rw [hray' i ω j hj]
      show E (ρ' j ω) = List.foldl _ (R ω j) _
      rw [hray i ω j hj]
      exact key.symm
  -- the given record is recovered from it
  have hcont : ∀ i, ∀ᵐ ω ∂P, ContinuousOn (η i ω) {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ i ω} :=
    fun i => ae_line_continuous (hη i)
  have hfine : ∀ i, ∀ᵐ ω ∂P, N28_2Fin.Fine (around hWin (z i)) (γ i ω) :=
    fun i => ae_ray_fine hk hb (hγ i)
  have hstep : ∀ j, ∃ V : ({l : Fin N // l < j} → Ent) × Ent → Ent, Measurable V ∧
      ∀ᵐ ω ∂P, V (fun l => R ω l.1, R' ω j) = R ω j := by
    intro j
    rcases hj : ξ j with i | i
    · have hC : ∀ t : ℚ≥0, ∃ C : Set (({l : Fin N // l < j} → Ent) × (ℝ≥0∞ × (ℚ≥0 → ℂ))),
          MeasurableSet C ∧ ∀ᵐ ω ∂P, σ j ω ≤ ((t : ℝ≥0) : ℝ≥0∞) ↔
            ((fun l : {l : Fin N // l < j} => R ω l.1),
              linePast (η i) (ζ i) ((t : ℝ≥0) : ℝ≥0∞) ω) ∈ C := fun t =>
        N21_2FinK.known_iff.1 (hsl j i hj _)
      choose C hCm hCa using hC
      refine ⟨backL C, measurable_backL C hCm, ?_⟩
      filter_upwards [ae_all_iff.2 hCa, hcont i] with ω h1 h2
      rw [hline' i ω j hj, hline i ω j hj]
      exact backL_eq (η i) (ζ i) ω h2 C _ _ _ (hσσ j ω) h1
    · have hC : ∀ t : ℚ, ∃ C : Set (({l : Fin N // l < j} → Ent) × (ℚ → ℂ)),
          MeasurableSet C ∧ ∀ᵐ ω ∂P, ρ j ω ≤ ((t : ℝ) : EReal) ↔
            ((fun l : {l : Fin N // l < j} => R ω l.1),
              rayPast (z i) (γ i) k (θ i) t ω) ∈ C := fun t =>
        N21_2FinK.known_iff.1 (hsr j i hj _)
      choose C hCm hCa using hC
      refine ⟨backR C, measurable_backR C hCm, ?_⟩
      filter_upwards [ae_all_iff.2 hCa, hfine i] with ω h1 h2
      rw [hray' i ω j hj, hray i ω j hj]
      exact backR_eq (z i) (γ i) k (θ i) ω h2 C _ _ _ (hρρ j ω) h1
  choose V hVm hVa using hstep
  obtain ⟨W, hW, hloc, hWR⟩ := exists_back R R' V hVm hVa
  have hsig : readSigma P R = readSigma P R' :=
    readSigma_eq_of_factor P R R' U W hU hW hUR hWR
  -- the earlier given entries from the earlier later ones
  let ext : (j : Fin N) → ({l : Fin N // l < j} → Ent) → (Fin N → Ent) := fun j y m =>
    if hm : m < j then y ⟨m, hm⟩ else .inr (⊥, 0)
  let Wb : (j : Fin N) → ({l : Fin N // l < j} → Ent) → ({l : Fin N // l < j} → Ent) :=
    fun j y l => W (ext j y) l.1
  have hext : ∀ j, Measurable (ext j) := fun j => measurable_pi_iff.2 fun m => by
    by_cases hm : m < j
    · simp only [ext, dite_eq_left hm]
      exact measurable_pi_apply _
    · simp only [ext, dite_eq_right hm]
      exact measurable_const
  have hWb : ∀ j, Measurable (Wb j) := fun j => measurable_pi_iff.2 fun l =>
    (measurable_pi_apply _).comp (hW.comp (hext j))
  have hWbR : ∀ j, ∀ᵐ ω ∂P, Wb j (fun l => R' ω l.1) = fun l => R ω l.1 := fun j => by
    filter_upwards [hWR] with ω hω
    funext l
    rw [← hω]
    refine hloc _ _ _ fun m hm => ?_
    simp only [ext, dite_eq_left (hm.trans_lt l.2)]
  have hearlier : ∀ (j : Fin N) (Q : Fin N → Ent → Prop), (∀ l, MeasurableSet {e | Q l e}) →
      MeasurableSet {y : {l : Fin N // l < j} → Ent | ∀ l : {l : Fin N // l < j},
        l.1 ∈ upTo ξ j → Q l.1 (Wb j y l)} := by
    intro j Q hQ
    have e : {y : {l : Fin N // l < j} → Ent | ∀ l : {l : Fin N // l < j},
        l.1 ∈ upTo ξ j → Q l.1 (Wb j y l)} =
        ⋂ (l : {l : Fin N // l < j}) (_ : l.1 ∈ upTo ξ j), 
          (fun y => Wb j y l) ⁻¹' {e | Q l.1 e} := by
      ext y
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [e]
    exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      ((measurable_pi_apply l).comp (hWb j)) (hQ l.1)
  have hsplit : ∀ (j : Fin N) (Q : Fin N → Prop),
      (∀ l ∈ upTo ξ j, Q l) ↔ Q j ∧ ∀ l : {l : Fin N // l < j}, l.1 ∈ upTo ξ j → Q l.1 := by
    intro j Q
    refine ⟨fun h => ⟨h j (self_mem_upTo ξ j), fun l hl => h _ hl⟩, fun h l hl => ?_⟩
    rcases (mem_upTo.1 hl).1.lt_or_eq with c | c
    · exact h.2 ⟨l, c⟩ hl
    · exact c ▸ h.1
  -- the hypotheses of version 3 for the later stops
  have hm' : ∀ j, AEMeasurable (σ' j) P ∧ AEMeasurable (ρ' j) P := fun j =>
    ⟨aemeasurable_runSup σ _ fun l => (hm l).1, aemeasurable_runSup ρ _ fun l => (hm l).2⟩
  have hζ' : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ' j ω ≤ ζ i ω := by
    intro j i hj
    have : ∀ᵐ ω ∂P, ∀ l, ξ l = .inl i → σ l ω ≤ ζ i ω := ae_all_iff.2 fun l => by
      by_cases hl : ξ l = .inl i
      · exact (hζ l i hl).mono fun ω hω _ => hω
      · exact ae_of_all _ fun _ c => absurd c hl
    filter_upwards [this] with ω hω
    exact Finset.sup_le fun l hl => hω l ((mem_upTo.1 hl).2.trans hj)
  have hmono' : ∀ j l, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, σ' j ω ≤ σ' l ω ∧ ρ' j ω ≤ ρ' l ω :=
    fun j l h e => ae_of_all _ fun ω =>
      ⟨Finset.sup_mono (upTo_mono h.le e), Finset.sup_mono (upTo_mono h.le e)⟩
  have hzero' : ∀ j i, ξ j = .inr i → Known P (observed (fun ω (l : {l : Fin N // l < j}) =>
      R' ω l.1)) {ω | ρ' j ω = ⊥} := by
    intro j i hj
    obtain ⟨D, hD, ha⟩ := N21_2FinK.known_iff.1 (hzero j i hj)
    refine N21_2FinK.known_iff.2 ⟨{y | Wb j y ∈ D ∧ ∀ l : {l : Fin N // l < j},
      l.1 ∈ upTo ξ j → stopKey (Wb j y l) = ⊥}, (hWb j hD).inter
      (hearlier j (fun _ e => stopKey e = ⊥) fun _ =>
        measurable_stopKey (measurableSet_singleton _)), ?_⟩
    filter_upwards [ha, hWbR j] with ω h1 h2
    have hk' : ∀ l : {l : Fin N // l < j}, l.1 ∈ upTo ξ j → stopKey (R ω l.1) = ρ l.1 ω := by
      intro l hl
      rw [hray i ω _ ((mem_upTo.1 hl).2.trans hj)]
      rfl
    show ρ' j ω = ⊥ ↔ _ ∧ _
    rw [h2]
    rw [show (ρ' j ω = ⊥) = ((upTo ξ j).sup (fun l => ρ l ω) = ⊥) from rfl,
      Finset.sup_eq_bot_iff, hsplit j fun l => ρ l ω = ⊥]
    exact and_congr h1 (forall_congr' fun l => imp_congr_right fun hl => by rw [hk' l hl])
  have hsl' : ∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P (observed (fun ω =>
      ((fun l : {l : Fin N // l < j} => R' ω l.1), linePast (η i) (ζ i) t ω)))
      {ω | σ' j ω ≤ t} := by
    intro j i hj t
    obtain ⟨D, hD, ha⟩ := N21_2FinK.known_iff.1 (hsl j i hj t)
    refine N21_2FinK.known_iff.2 ⟨{y | (Wb j y.1, y.2) ∈ D ∧ ∀ l : {l : Fin N // l < j},
      l.1 ∈ upTo ξ j → stopKey (Wb j y.1 l) ≤ (t : EReal)},
      ((((hWb j).comp measurable_fst).prodMk measurable_snd) hD).inter
      (measurable_fst (hearlier j (fun _ e => stopKey e ≤ (t : EReal)) fun _ =>
        measurableSet_le measurable_stopKey measurable_const)), ?_⟩
    filter_upwards [ha, hWbR j] with ω h1 h2
    have hk' : ∀ l : {l : Fin N // l < j}, l.1 ∈ upTo ξ j →
        stopKey (R ω l.1) = (σ l.1 ω : EReal) := by
      intro l hl
      rw [hline i ω _ ((mem_upTo.1 hl).2.trans hj)]
      rfl
    show σ' j ω ≤ t ↔ _ ∧ _
    rw [h2, show (σ' j ω ≤ t) = ((upTo ξ j).sup (fun l => σ l ω) ≤ t) from rfl,
      Finset.sup_le_iff, hsplit j fun l => σ l ω ≤ t]
    exact and_congr h1 (forall_congr' fun l => imp_congr_right fun hl => by
      rw [hk' l hl, EReal.coe_ennreal_le_coe_ennreal_iff])
  have hsr' : ∀ j i, ξ j = .inr i → ∀ t : ℝ, Known P (observed (fun ω =>
      ((fun l : {l : Fin N // l < j} => R' ω l.1), rayPast (z i) (γ i) k (θ i) t ω)))
      {ω | ρ' j ω ≤ (t : EReal)} := by
    intro j i hj t
    obtain ⟨D, hD, ha⟩ := N21_2FinK.known_iff.1 (hsr j i hj t)
    refine N21_2FinK.known_iff.2 ⟨{y | (Wb j y.1, y.2) ∈ D ∧ ∀ l : {l : Fin N // l < j},
      l.1 ∈ upTo ξ j → stopKey (Wb j y.1 l) ≤ (t : EReal)},
      ((((hWb j).comp measurable_fst).prodMk measurable_snd) hD).inter
      (measurable_fst (hearlier j (fun _ e => stopKey e ≤ (t : EReal)) fun _ =>
        measurableSet_le measurable_stopKey measurable_const)), ?_⟩
    filter_upwards [ha, hWbR j] with ω h1 h2
    have hk' : ∀ l : {l : Fin N // l < j}, l.1 ∈ upTo ξ j → stopKey (R ω l.1) = ρ l.1 ω := by
      intro l hl
      rw [hray i ω _ ((mem_upTo.1 hl).2.trans hj)]
      rfl
    show ρ' j ω ≤ t ↔ _ ∧ _
    rw [h2, show (ρ' j ω ≤ t) = ((upTo ξ j).sup (fun l => ρ l ω) ≤ (t : EReal)) from rfl,
      Finset.sup_le_iff, hsplit j fun l => ρ l ω ≤ (t : EReal)]
    exact and_congr h1 (forall_congr' fun l => imp_congr_right fun hl => by rw [hk' l hl])
  obtain ⟨hR', M, hharm, hgreen, hfun, hcl, -⟩ := H₀ Ω P k b h hk hb hh hlaw p q x φ z θ η ζ γ hη
    hγ hind hgap N ξ σ' ρ' hm' hζ' hmono' hzero' hsl' hsr' zs C hzs hC
  have hfold : ∀ (j : Fin N) (ω : Ω), Sum.elim (fun i => lineSeen (η i) (σ' j) ω)
      (fun i => if ρ' j ω = ⊤ then rayAll (z i) (γ i) k (θ i) ω
        else if ρ' j ω = ⊥ then ∅
        else raySeen (z i) (γ i) k (θ i) (fun ω => (ρ' j ω).toReal) ω) (ξ j)
      = seen2 η z γ k θ ξ σ' ρ' j ω := fun _ _ => rfl
  -- the set drawn is the same
  let at' : Fin p ⊕ Fin q → ℝ≥0∞ → EReal → Ω → Set ℂ := fun c s r ω =>
    Sum.elim (fun i => closure (η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s}))
      (fun i => raySet (z i) (γ i) k (θ i) r ω) c
  have hat : ∀ (s : Fin N → Ω → ℝ≥0∞) (r : Fin N → Ω → EReal) j ω,
      seen2 η z γ k θ ξ s r j ω = at' (ξ j) (s j ω) (r j ω) ω := by
    intro s r j ω
    unfold seen2
    dsimp only [at']
    rcases ξ j with i | i <;> rfl
  have hup : ∀ j ω, seen2 η z γ k θ ξ σ ρ j ω ⊆ seen2 η z γ k θ ξ σ' ρ' j ω := by
    intro j ω
    rw [hat, hat]
    rcases ξ j with i | i
    · exact closure_mono (image_mono fun t ht => le_trans ht (hσσ j ω))
    · exact raySet_mono _ _ _ _ _ (hρρ j ω)
  have hdown : ∀ j ω, ∃ l, ξ l = ξ j ∧ seen2 η z γ k θ ξ σ' ρ' j ω = seen2 η z γ k θ ξ σ ρ l ω := by
    intro j ω
    have hne : (upTo ξ j).Nonempty := ⟨j, self_mem_upTo ξ j⟩
    rcases hj : ξ j with i | i
    · obtain ⟨l, hl, e⟩ := Finset.exists_mem_eq_sup (upTo ξ j) hne fun l => σ l ω
      have hlj : ξ l = .inl i := (mem_upTo.1 hl).2.trans hj
      refine ⟨l, hlj, ?_⟩
      rw [hat, hat, hj, hlj]
      show closure _ = closure _
      rw [show σ' j ω = σ l ω from e]
    · obtain ⟨l, hl, e⟩ := Finset.exists_mem_eq_sup (upTo ξ j) hne fun l => ρ l ω
      have hlj : ξ l = .inr i := (mem_upTo.1 hl).2.trans hj
      refine ⟨l, hlj, ?_⟩
      rw [hat, hat, hj, hlj]
      show raySet _ _ _ _ _ _ = raySet _ _ _ _ _ _
      rw [show ρ' j ω = ρ l ω from e]
  have hunion : ∀ (Q : Fin p ⊕ Fin q → Prop) ω,
      (⋃ (l) (_ : Q (ξ l)), seen2 η z γ k θ ξ σ' ρ' l ω)
        = ⋃ (l) (_ : Q (ξ l)), seen2 η z γ k θ ξ σ ρ l ω := by
    intro Q ω
    refine Subset.antisymm (iUnion₂_subset fun l hl => ?_) (iUnion₂_mono fun l _ => hup l ω)
    obtain ⟨m, hm1, hm2⟩ := hdown l ω
    rw [hm2]
    exact subset_iUnion₂_of_subset (i := m) (hm1.symm ▸ hl) Subset.rfl
  have hall : ∀ ω, (⋃ j, seen2 η z γ k θ ξ σ' ρ' j ω) = all ω := fun ω => by
    have h1 := hunion (fun _ => True) ω
    simp only [iUnion_true] at h1
    exact h1
  have hrest : rest2 η z γ k θ ξ σ' ρ' = rest := funext fun ω => by
    show H \ _ = H \ all ω
    rw [hall]
  have hothers : ∀ j ω, others2 η z γ k θ ξ σ' ρ' j ω = others j ω := fun j ω =>
    hunion (fun c => c ≠ ξ j) ω
  have hR : AEMeasurable R P := (hW.comp_aemeasurable (show AEMeasurable R' P from hR')).congr hWR
  have hgreenR : GreenGiven P (readSigma P R) h M rest := by
    rw [hsig, ← hrest]
    exact hgreen
  refine ⟨hR, M, ?_, hgreenR, fun χ => ?_, ?_,
    any_mixture P hk hb hη hγ hζ M hR hgreenR⟩
  · rw [← hrest]
    exact hharm
  · obtain ⟨F, hF, ha⟩ := hfun χ
    refine ⟨fun r => F (U r), hF.comp hU, ha.mono fun ω hω => hω.trans ?_⟩
    show F (R' ω) = F (U (R ω))
    rw [hUR]
  · filter_upwards [hcl] with ω hω
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hω
    have er : H \ (⋃ j, seen2 η z γ k θ ξ σ' ρ' j ω) = rest ω := by
      rw [hall]
    -- the last piece of a line has the latest stop of that line
    have hlast : ∀ j, ∃ j', ξ j' = ξ j ∧ (∀ l, ξ l = ξ j' → l ≤ j') ∧
        (∀ l, ξ l = ξ j → σ l ω ≤ σ' j' ω ∧ ρ l ω ≤ ρ' j' ω) ∧
        ((∀ l, ξ l = ξ j → σ l ω ≤ σ j ω) → σ' j' ω = σ j ω) ∧
        ((∀ l, ξ l = ξ j → ρ l ω ≤ ρ j ω) → ρ' j' ω = ρ j ω) := by
      intro j
      let S : Finset (Fin N) := Finset.univ.filter fun l => ξ l = ξ j
      have hS : S.Nonempty := ⟨j, by simp [S]⟩
      have hj' : ξ (S.max' hS) = ξ j := by
        have := S.max'_mem hS
        simpa [S] using this
      have hmem : ∀ l, ξ l = ξ j → l ∈ upTo ξ (S.max' hS) := fun l e =>
        mem_upTo.2 ⟨S.le_max' l (by simp [S, e]), e.trans hj'.symm⟩
      have hmem' : ∀ l ∈ upTo ξ (S.max' hS), ξ l = ξ j := fun l hl => (mem_upTo.1 hl).2.trans hj'
      refine ⟨S.max' hS, hj', fun l e => (mem_upTo.1 (hmem l (e.trans hj'))).1,
        fun l e => ⟨Finset.le_sup (f := fun m => σ m ω) (hmem l e),
          Finset.le_sup (f := fun m => ρ m ω) (hmem l e)⟩, fun h => ?_, fun h => ?_⟩
      · exact le_antisymm (Finset.sup_le fun l hl => h l (hmem' l hl))
          (Finset.le_sup (f := fun m => σ m ω) (hmem j rfl))
      · exact le_antisymm (Finset.sup_le fun l hl => h l (hmem' l hl))
          (Finset.le_sup (f := fun m => ρ m ω) (hmem j rfl))
    have key : ∀ Q : Set ℂ → Prop, Q (H \ ⋃ j, seen2 η z γ k θ ξ σ' ρ' j ω) → Q (rest ω) :=
      fun Q h => er ▸ h
    refine ⟨fun j i hj u hu hlt => ?_, fun j i hj u hu hmem => ?_, fun y hy hb' => ?_,
      fun j i hj hl => ?_, fun j i hj hl => ?_, fun i hbot hz => ?_⟩
    · exact key (fun Z => BankedIn k (M ω) (Passage.ray hWin (z i) (γ i ω) k (θ i)) Z u)
        (c1 j i hj u hu (hlt.trans_le (hρρ j ω)))
    · exact key (fun Z => BankedIn k (M ω)
        (boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))) Z u)
        (c2 j i hj u hu (image_mono (fun t ht => lt_of_lt_of_le ht (hσσ j ω)) hmem))
    · have hy' : y ∈ {y : ℝ | (y : ℂ) ∉ ⋃ j, seen2 η z γ k θ ξ σ' ρ' j ω} := by
        show (y : ℂ) ∉ _
        rw [hall]
        exact fun c => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 c
          exact hy j hj
      exact key (fun Z => Tendsto (hvalue (M ω)) (𝓝[Z] (y : ℂ)) (𝓝 (b.value y)))
        (c3 y (fun j c => hy' (mem_iUnion.2 ⟨j, c⟩)) hb')
    · obtain ⟨j', e, hmax, -, -, hρe⟩ := hlast j
      have hρ' : ρ' j' ω = ρ j ω := hρe hl
      intro A s hs hI hoff
      have eo : others2 η z γ k θ ξ σ' ρ' j' ω = others j ω := by
        rw [hothers]
        show (⋃ (l) (_ : ξ l ≠ ξ j'), seen l ω) = ⋃ (l) (_ : ξ l ≠ ξ j), seen l ω
        rw [e]
      have h4 := c4 j' i (e.trans hj) hmax s (hρ'.trans hs) hI
        (by exact fun c => hoff (eo ▸ c))
      simp only [hfold] at h4
      rw [show (⋃ (l) (_ : ξ l ≠ ξ j'), seen2 η z γ k θ ξ σ' ρ' l ω) = others j ω from eo,
        er, e] at h4
      exact h4
    · obtain ⟨j', e, hmax, -, hσe, -⟩ := hlast j
      have hσ' : σ' j' ω = σ j ω := hσe hl
      intro t ht htζ hoff
      have eo : others2 η z γ k θ ξ σ' ρ' j' ω = others j ω := by
        rw [hothers]
        show (⋃ (l) (_ : ξ l ≠ ξ j'), seen l ω) = ⋃ (l) (_ : ξ l ≠ ξ j), seen l ω
        rw [e]
      have h5 := c5 j' i (e.trans hj) hmax t (hσ' ▸ ht) htζ
      simp only [hfold] at h5
      change (∀ v : ℝ≥0, σ' j' ω < v → v ≤ t →
        η i ω v ∈ H ∧ η i ω v ∉ others2 η z γ k θ ξ σ' ρ' j' ω) → ∃ n, ∃ a c : ℝ≥0,
          σ' j' ω < a ∧ a < t ∧ t < c ∧ (c : ℝ≥0∞) < ζ i ω ∧
          (∀ v ∈ Icc a c, η i ω v ∈ H ∧ η i ω v ∉ others2 η z γ k θ ξ σ' ρ' j' ω) ∧
          joinedBy (Passage.ray hWin (zs n) (C (ξ j') n ω) k (φ i))
            (H \ ⋃ j, seen2 η z γ k θ ξ σ' ρ' j ω) (linePiece (η i ω) a c) at h5
      rw [hσ', eo, er, e] at h5
      exact h5 hoff
    · have hbot' : ∀ j, ξ j = .inr i → ρ' j ω = ⊥ := fun j hj =>
        Finset.sup_eq_bot_iff _ _ |>.2 fun l hl => hbot l ((mem_upTo.1 hl).2.trans hj)
      have h6 := c6 i hbot' (by simp only [hfold, hall]; exact hz)
      simp only [hfold, hall] at h6
      exact h6

/-- IG IV Theorem 1.8 in the upper half plane, stops in any order, boundary gaps below π. -/
theorem commutationHalfPlaneAnyStopsNarrow_holds : CommutationHalfPlaneAnyStopsNarrow :=
  anyStopsFor_of_full2For _ commutationHalfPlaneFull2Narrow_holds

end IGBlueprint.PrintedIV
