import IGBlueprint.Lib.PrintedP4AnyRoot
import IGBlueprint.Lib.PrintedP18Stops

/-!
# IG IV, Theorem 1.8: the running maxima of the stops of each line

The hypotheses `Full2Hyp` ask the stops of one line to be in time order. The stops of Theorem 1.8
may be in any order. The running maxima of the stops of each line are stopping times again, are in
time order, and draw the same sets. The proof is the first part of the proof of
`anyStopsFor_of_full2For`, made a theorem of its own so that the last sentence can use it too.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ}

/-- **The later stops.** For all lines and stops of Theorem 1.8 with gaps below π, the running maxima
`σ'`, `ρ'` satisfy the hypotheses `Full2Hyp`, and the set left and the set drawn by the other lines
are the same. -/
theorem exists_full2_runMax (P : Measure Ω) [IsProbabilityMeasure P] (S : P18.Lines p q N Ω)
    (hS : S.legal (fun _ x φ => BoundaryNarrow x φ) P) :
    ∃ (σ' : Fin N → Ω → ℝ≥0∞) (ρ' : Fin N → Ω → EReal),
      Full2Hyp P S.k S.b S.h S.x S.φ S.z S.θ S.η S.ζ S.γ S.ξ σ' ρ' ∧
      (∀ j ω, ρ' j ω = (upTo S.ξ j).sup fun l => S.ρ l ω) ∧
      (∀ ω, rest2 S.η S.z S.γ S.k S.θ S.ξ σ' ρ' ω = S.rest ω) ∧
      ∀ j ω, others2 S.η S.z S.γ S.k S.θ S.ξ σ' ρ' j ω = S.others (S.ξ j) ω := by
  obtain ⟨hk, hb, hh, hlaw, hη, hγ, hind, hgap, hm, hζ, hzero0, hsl0, hsr0, -, -⟩ := hS
  obtain ⟨k, b, h, x, φ, z, θ, η, ζ, γ, ξ, σ, ρ, zs, C⟩ := S
  have hzero : ∀ j i, ξ j = .inr i → Known P (observed (fun ω (l : {l : Fin N // l < j}) =>
      rec2 η ζ z γ k θ ξ σ ρ ω l.1)) {ω | ρ j ω = ⊥} := hzero0
  have hsl : ∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P (observed (fun ω =>
      ((fun l : {l : Fin N // l < j} => rec2 η ζ z γ k θ ξ σ ρ ω l.1),
        linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t} := hsl0
  have hsr : ∀ j i, ξ j = .inr i → ∀ t : ℝ, Known P (observed (fun ω =>
      ((fun l : {l : Fin N // l < j} => rec2 η ζ z γ k θ ξ σ ρ ω l.1),
        rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ (t : EReal)} := hsr0
  let all : Ω → Set ℂ := fun ω => ⋃ j, seen2 η z γ k θ ξ σ ρ j ω
  let rest : Ω → Set ℂ := fun ω => H \ all ω
  let others : Fin N → Ω → Set ℂ := fun j ω =>
    ⋃ (l) (_ : ξ l ≠ ξ j), seen2 η z γ k θ ξ σ ρ l ω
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
  -- the hypotheses `Full2Hyp` for the later stops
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
  refine ⟨σ', ρ', ⟨hk, hb, hh, hlaw, hη, hγ, hind, hgap, hm', hζ', hmono', hzero', hsl', hsr'⟩,
    fun _ _ => rfl, fun ω => ?_, hothers⟩
  exact congrFun hrest ω

end IGBlueprint.PrintedIV
