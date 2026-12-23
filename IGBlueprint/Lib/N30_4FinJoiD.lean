import IGBlueprint.Lib.N30_4FinJoiC

/-!
# Node 30.4, `OneMoreJoin`: components after adding a continuum, and reading from countable data

`Pcs A p`: finitely many closed sets `A i`, each empty or connected with the marked point `p i`. `comp_add`,
`comp_new`: the components of the marked points in the union with one more continuum `B`. `recovers_fac`: a
function which is determined by countable data read from `Z` is read from `Z`. `rd_disj`: whether a
compact set meets a piece is read from the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinJoi

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_2Cpl IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv
  IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_4Fin

/-! ### Components -/

section Top

variable {k : ℕ} {A : Fin k → Set ℂ} {p : Fin k → ℂ} {B : Set ℂ} {i j : Fin k}

/-- Closed pieces with marked points. -/
structure Pcs (A : Fin k → Set ℂ) (p : Fin k → ℂ) : Prop where
  closed : ∀ i, IsClosed (A i)
  conn : ∀ i, (A i).Nonempty → IsPreconnected (A i) ∧ p i ∈ A i

/-- The marked point `p i` lies in the component of `q` in the union of the pieces and `B`. -/
def Cc (A : Fin k → Set ℂ) (B : Set ℂ) (w q : ℂ) : Prop := w ∈ connectedComponentIn ((⋃ i, A i) ∪ B) q

theorem Cc.symm {w q : ℂ} (h : Cc A B w q) : Cc A B q w := by
  unfold Cc at *
  have h1 : q ∈ (⋃ i, A i) ∪ B := connectedComponentIn_nonempty_iff.1 ⟨w, h⟩
  rw [← connectedComponentIn_eq h]; exact mem_connectedComponentIn h1

theorem Cc.trans {u v w : ℂ} (h : Cc A B u v) (h' : Cc A B v w) : Cc A B u w := by
  unfold Cc at *
  rwa [connectedComponentIn_eq h']

theorem Cc.of_piece (h : Pcs A p) {w q : ℂ} (hw : w ∈ A i) (hq : q ∈ A i) : Cc A B w q :=
  (h.conn i ⟨w, hw⟩).1.subset_connectedComponentIn hq
    ((subset_iUnion A i).trans subset_union_left) hw

theorem Cc.of_new (hB : IsPreconnected B) {w q : ℂ} (hw : w ∈ B) (hq : q ∈ B) : Cc A B w q :=
  hB.subset_connectedComponentIn hq subset_union_right hw

theorem Cc.mono {C : Set ℂ} (hBC : B ⊆ C) {w q : ℂ} (h : Cc A B w q) : Cc A C w q :=
  connectedComponentIn_mono _ (union_subset_union_right _ hBC) h

/-- The component of the piece `i` meets `B`. -/
def Hits (A : Fin k → Set ℂ) (p : Fin k → ℂ) (B : Set ℂ) (i : Fin k) : Prop :=
  ∃ i', Cc A ∅ (p i) (p i') ∧ (A i' ∩ B).Nonempty

/-- If the component of `p i` does not meet `B`, it does not change. -/
theorem comp_off (h : Pcs A p) (hB : IsClosed B) (hi : (A i).Nonempty) (hn : ¬ Hits A p B i) {w : ℂ}
    (hw : Cc A B w (p i)) : ∃ i', Cc A ∅ (p i) (p i') ∧ w ∈ A i' := by
  let S : Set ℂ := ⋃ i', ⋃ (_ : (A i').Nonempty ∧ Cc A ∅ (p i) (p i')), A i'
  let T : Set ℂ := (⋃ i', ⋃ (_ : ¬ Cc A ∅ (p i) (p i')), A i') ∪ B
  have hS : IsClosed S := isClosed_iUnion_of_finite fun i' => isClosed_iUnion_of_finite fun _ => h.closed i'
  have hT : IsClosed T :=
    (isClosed_iUnion_of_finite fun i' => isClosed_iUnion_of_finite fun _ => h.closed i').union hB
  have hcov : connectedComponentIn ((⋃ i, A i) ∪ B) (p i) ⊆ S ∪ T := by
    refine (connectedComponentIn_subset _ _).trans ?_
    rintro y (hy | hy)
    · obtain ⟨i', hy⟩ := mem_iUnion.1 hy
      by_cases hc : Cc A ∅ (p i) (p i')
      · exact Or.inl (mem_iUnion₂.2 ⟨i', ⟨⟨y, hy⟩, hc⟩, hy⟩)
      · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨i', hc, hy⟩))
    · exact Or.inr (Or.inr hy)
  have hpi : p i ∈ A i := (h.conn i hi).2
  have hself : Cc A ∅ (p i) (p i) := Cc.of_piece h hpi hpi
  have hpS : p i ∈ S := mem_iUnion₂.2 ⟨i, ⟨hi, hself⟩, hpi⟩
  have hpc : p i ∈ connectedComponentIn ((⋃ i, A i) ∪ B) (p i) :=
    mem_connectedComponentIn (Or.inl (mem_iUnion.2 ⟨i, hpi⟩))
  rcases hcov hw with hw' | hw'
  · obtain ⟨i', hi', hwi⟩ := mem_iUnion₂.1 hw'
    exact ⟨i', hi'.2, hwi⟩
  · exfalso
    obtain ⟨y, -, hyS, hyT⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn S T hS hT hcov
      ⟨_, hpc, hpS⟩ ⟨w, hw, hw'⟩
    obtain ⟨i', hi', hyi⟩ := mem_iUnion₂.1 hyS
    rcases hyT with hyT | hyB
    · obtain ⟨i'', hi'', hyi'⟩ := mem_iUnion₂.1 hyT
      refine hi'' (hi'.2.trans ((Cc.of_piece h (h.conn i' ⟨y, hyi⟩).2 hyi).trans ?_))
      exact Cc.of_piece h hyi' (h.conn i'' ⟨y, hyi'⟩).2
    · exact hn ⟨i', hi'.2, y, hyi, hyB⟩

/-- **The marked points in the component of the new continuum.** -/
theorem comp_new (h : Pcs A p) (hB : IsClosed B) (hBc : IsPreconnected B) (hi : (A i).Nonempty) {q : ℂ} (hq : q ∈ B) :
    Cc A B (p i) q ↔ Hits A p B i := by
  constructor
  · intro h1
    by_contra hn
    obtain ⟨i', h2, h3⟩ := comp_off h hB hi hn h1.symm
    exact hn ⟨i', h2, q, h3, hq⟩
  · rintro ⟨i', h1, y, hy, hyB⟩
    exact (h1.mono (empty_subset B)).trans ((Cc.of_piece h (h.conn i' ⟨y, hy⟩).2 hy).trans (Cc.of_new hBc hyB hq))

/-- **The components of the marked points after adding a continuum.** -/
theorem comp_add (h : Pcs A p) (hB : IsClosed B) (hBc : IsPreconnected B) (hi : (A i).Nonempty) (hj : (A j).Nonempty) :
    Cc A B (p i) (p j) ↔ Cc A ∅ (p i) (p j) ∨ (Hits A p B i ∧ Hits A p B j) := by
  constructor
  · intro h1
    have key : ∀ {i j : Fin k}, (A i).Nonempty → (A j).Nonempty → Cc A B (p i) (p j) → ¬ Hits A p B i →
        Cc A ∅ (p i) (p j) := fun {i j} hi hj h1 hn => by
      obtain ⟨i', h2, h3⟩ := comp_off h hB hi hn h1.symm
      exact h2.trans (Cc.of_piece h (h.conn i' ⟨_, h3⟩).2 h3)
    by_cases h2 : Hits A p B i
    · by_cases h3 : Hits A p B j
      · exact Or.inr ⟨h2, h3⟩
      · exact Or.inl (key hj hi h1.symm h3).symm
    · exact Or.inl (key hi hj h1 h2)
  · rintro (h1 | ⟨h1, h2⟩)
    · exact h1.mono (empty_subset B)
    · obtain ⟨i', -, y, -, hy⟩ := id h1
      exact ((comp_new h hB hBc hi hy).2 h1).trans ((comp_new h hB hBc hj hy).2 h2).symm

end Top

/-! ### Reading from the record -/

instance : MeasurableSingletonClass (Option ℤ) := ⟨fun o => by
  cases o with
  | none => exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  | some c => exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨{c}, measurableSet_singleton c, image_singleton.symm⟩)⟩

section Read

variable {Ω X C Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace C] [MeasurableSpace Y]
  {P : Measure Ω}

/-- **A function which is determined by countable data** is read where the data are read. -/
theorem recovers_fac [Countable C] [MeasurableSingletonClass C] [Nonempty Y] {Z : Ω → X} {f : Ω → C} {G : Ω → Y}
    (h : Recovers P Z f) (g : Ω → Prop) (hg : ∀ᵐ x ∂P, g x) (hG : ∀ x y, g x → g y → f x = f y → G x = G y) :
    Recovers P Z G := by
  obtain ⟨hZ, φ, hφ, he⟩ := h
  let H : C → Y := fun c => if h : ∃ x, g x ∧ f x = c then G h.choose else Classical.arbitrary Y
  refine ⟨hZ, H ∘ φ, (measurable_of_countable H).comp hφ, ?_⟩
  filter_upwards [he, hg] with x h1 h2
  have h3 : ∃ y, g y ∧ f y = f x := ⟨x, h2, rfl⟩
  show H (φ (Z x)) = _
  rw [h1]
  show (if h : ∃ y, g y ∧ f y = f x then G h.choose else _) = _
  rw [dite_eq_left h3]
  exact hG _ _ h3.choose_spec.1 h2 h3.choose_spec.2

theorem recovers_pi {ι : Type} [Countable ι] {Y : ι → Type} [∀ i, MeasurableSpace (Y i)] {Z : Ω → X} {f : ∀ i, Ω → Y i}
    (hZ : AEMeasurable Z P) (h : ∀ i, Recovers P Z (f i)) : Recovers P Z fun x i => f i x := by
  choose _ φ hφ he using h
  exact ⟨hZ, fun z i => φ i z, measurable_pi_iff.2 hφ, (ae_all_iff.2 he).mono fun x hx => funext hx⟩

end Read

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω}

omit [MeasurableSpace Ω] in
theorem thick_iff {C K L : Set ℂ} (hC : IsCompact C) (hK : IsClosed K) (h : closure L = K) :
    Disjoint C K ↔ ∃ N : ℕ, ¬ (Metric.thickening (1 / ((N : ℝ) + 1)) C ∩ L).Nonempty := by
  constructor
  · intro hd
    obtain ⟨δ, hδ, h1⟩ := hC.exists_thickening_subset_open hK.isOpen_compl (disjoint_left.1 hd)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, ?_⟩
    rintro ⟨y, hy, hyL⟩
    exact h1 (Metric.thickening_mono hN.le _ hy) (h ▸ subset_closure hyL)
  · rintro ⟨N, hN⟩
    refine disjoint_left.2 fun y hy hyK => hN ?_
    rw [← h] at hyK
    exact mem_closure_iff.1 hyK _ Metric.isOpen_thickening
      (Metric.self_subset_thickening Nat.one_div_pos_of_nat _ hy)

/-- **Whether a compact set meets a piece** is read from the record. -/
theorem rd_disj [NeZero n] (h : Geo P r) {C : Set ℂ} (hC : IsCompact C) (i : Fin m) :
    Rd P r.Z {x | Disjoint C (r.pieces x i)} := by
  have hE := measurable_entry (α := Entry n) (i : ℕ)
  refine ⟨{L | (entry L i).2.1 = .seed} ∪ ⋃ N : ℕ, {L | Meets d.z (Metric.thickening (1 / ((N : ℝ) + 1)) C) (entry L i)}ᶜ,
    (((measurable_fst.comp measurable_snd).comp hE) measurableSet_seed).union (MeasurableSet.iUnion fun N =>
      (hE (measurableSet_meets d.z Metric.isOpen_thickening.measurableSet)).compl), ?_⟩
  filter_upwards [ae_reg h.fit] with x hx
  have e1 : entry (r.Z x) i = rep1 d.b.U d.z (r.γ x) .geometric 0 (r.s x i) := entry_run r x i
  show Disjoint C (r.pieces x i) ↔ ((entry (r.Z x) i).2.1 = .seed ∨ r.Z x ∈ ⋃ N : ℕ, _)
  rw [e1]
  show _ ↔ (r.s x i).atCut = .seed ∨ _
  by_cases ha : (r.s x i).atCut = .seed
  · have h1 : r.pieces x i = ∅ := ite_eq_right (not_not.2 ha)
    rw [h1]; exact iff_of_true (disjoint_empty _) (Or.inl ha)
  · have h1 : r.pieces x i = (r.s x i).seen d.b.U d.z (r.γ x) := ite_eq_left ha
    have h2 := entry_closure (U := d.b.U) (z := d.z) (γ := r.γ x) (r.s x i) ((r.s x i).index d.b.U d.z (r.γ x)) false
      (hx.full i) (hx.fits i) (hx.rg _).nest
    have h3 : closure (seenR d.z (rep1 d.b.U d.z (r.γ x) .geometric 0 (r.s x i))) = (r.s x i).seen d.b.U d.z (r.γ x) :=
      subset_antisymm (closure_minimal (h2.1.trans (hx.closed_seen i).closure_eq.subset) (hx.closed_seen i)) h2.2
    rw [or_iff_right ha, h1, thick_iff hC (hx.closed_seen i) h3]
    simp only [mem_iUnion, mem_compl_iff, mem_ofPred_eq, ← meets_iff, e1]

end IGBlueprint.Lib.N30_4FinJoi
