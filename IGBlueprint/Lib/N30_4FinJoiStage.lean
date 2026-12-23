import IGBlueprint.Lib.N30_4FinJoiDefs
import IGBlueprint.Lib.N30_4FinJoiB
import IGBlueprint.Lib.N30_3FinGeo

/-!
# Node 30.4, `OneMoreJoin`: the stages before a join

`adv`: the stages which add the cuts `A 0, …, A (j-1)` of one ray to a run. `adv_geo`: they are geometric and
compact, as each cut is decided by its own older record. `adv_Z`: their records are lists of entries of the
records of the cuts. `same_of_union`: a closed set which is off all components except one does not join
components. `stagesExist` puts these together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinJoi

open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_3Fin
  IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_4Fin

/-! ### Components -/

/-- **A closed set off the other components** does not join components. -/
theorem same_of_union {m : ℕ} {S : Fin m → Prop} {E : Fin m → Set ℂ} {c : Fin m → ℂ}
    (hE : ∀ i, S i → IsCompact (E i) ∧ IsConnected (E i) ∧ c i ∈ E i) (h0 : ∀ i, ¬ S i → E i = ∅) {u : Fin m}
    {D : Set ℂ} (hD : IsClosed D)
    (hdis : ∀ i, S i → c i ∉ connectedComponentIn (⋃ l, E l) (c u) → Disjoint D (E i)) {i v : Fin m}
    (hi : S i) (hv : S v) (h : c i ∈ connectedComponentIn ((⋃ l, E l) ∪ D) (c v)) :
    c i ∈ connectedComponentIn (⋃ l, E l) (c v) := by
  set H := ⋃ l, E l with hH
  let same : Fin m → Prop := fun l => c l ∈ connectedComponentIn H (c u)
  let N : Set ℂ := D ∪ ⋃ l, ⋃ (_ : S l ∧ same l), E l
  let R : Set ℂ := ⋃ l, ⋃ (_ : S l ∧ ¬ same l), E l
  have hsub : ∀ l, E l ⊆ H := fun l => subset_iUnion E l
  have hN : IsClosed N := hD.union (isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun hl =>
    (hE l hl.1).1.isClosed)
  have hR : IsClosed R := isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun hl =>
    (hE l hl.1).1.isClosed
  have hmN : ∀ l, S l → same l → c l ∈ N := fun l hl hs => Or.inr (mem_iUnion₂.2 ⟨l, ⟨hl, hs⟩, (hE l hl).2.2⟩)
  have hmR : ∀ l, S l → ¬ same l → c l ∈ R := fun l hl hs => mem_iUnion₂.2 ⟨l, ⟨hl, hs⟩, (hE l hl).2.2⟩
  have hNR : ∀ y, y ∈ N → y ∉ R := by
    intro y hy hyR
    obtain ⟨l', ⟨hl', hs'⟩, hy'⟩ := mem_iUnion₂.1 hyR
    rcases hy with hy | hy
    · exact disjoint_left.1 (hdis l' hl' hs') hy hy'
    · obtain ⟨l, ⟨hl, hs⟩, hy⟩ := mem_iUnion₂.1 hy
      refine hs' ?_
      show c l' ∈ connectedComponentIn H (c u)
      rw [connectedComponentIn_eq hs]
      exact ((hE l hl).2.1.union ⟨y, hy, hy'⟩ (hE l' hl').2.1).isPreconnected.subset_connectedComponentIn
        (Or.inl (hE l hl).2.2) (union_subset (hsub l) (hsub l')) (Or.inr (hE l' hl').2.2)
  have hcov : H ∪ D ⊆ N ∪ R := by
    rintro y (hy | hy)
    · obtain ⟨l, hy⟩ := mem_iUnion.1 hy
      have hl : S l := by
        by_contra hl
        rw [h0 l hl] at hy; exact hy
      by_cases hs : same l
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨l, ⟨hl, hs⟩, hy⟩))
      · exact Or.inr (mem_iUnion₂.2 ⟨l, ⟨hl, hs⟩, hy⟩)
    · exact Or.inl (Or.inl hy)
  set K := connectedComponentIn (H ∪ D) (c v) with hK
  have hKc : IsPreconnected K := isPreconnected_connectedComponentIn
  have hKs : K ⊆ N ∪ R := (connectedComponentIn_subset _ _).trans hcov
  have hvK : c v ∈ K := mem_connectedComponentIn (Or.inl (hsub v (hE v hv).2.2))
  have hor : (K ∩ N).Nonempty → (K ∩ R).Nonempty → False := fun h1 h2 => by
    obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_closed_iff.1 hKc N R hN hR hKs h1 h2
    exact hNR y hy1 hy2
  by_cases hs : same v
  · have hnR : ∀ y ∈ K, y ∉ R := fun y hy hyR => hor ⟨_, hvK, hmN v hv hs⟩ ⟨y, hy, hyR⟩
    have hsi : same i := by
      by_contra hsi
      exact hnR _ h (hmR i hi hsi)
    rw [← connectedComponentIn_eq hs]
    exact hsi
  · have hnN : ∀ y ∈ K, y ∉ N := fun y hy hyN => hor ⟨y, hy, hyN⟩ ⟨_, hvK, hmR v hv hs⟩
    have hKH : K ⊆ H := fun y hy => by
      obtain ⟨l, -, hyl⟩ := mem_iUnion₂.1 ((hKs hy).resolve_left (hnN y hy))
      exact hsub l hyl
    exact hKc.subset_connectedComponentIn hvK hKH h

/-! ### The stages -/

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}

/-- The requests of `r`, and the first cuts. -/
def reqs (r : SurveyRun d m Ω) (l : Ω → Fin n) (A : ℕ → Ω → RayCut) : ∀ j : ℕ, Ω → Schedule n (m + j)
  | 0 => r.s
  | j + 1 => fun x => (Fin.snoc (reqs r l A j x) ⟨l x, A j x, false⟩ : Schedule n (m + j + 1))

/-- The stages. -/
def adv (r : SurveyRun d m Ω) (l : Ω → Fin n) (A : ℕ → Ω → RayCut) : Advances r := ⟨fun j => m + j, reqs r l A⟩

variable {r : SurveyRun d m Ω} {l : Ω → Fin n} {A : ℕ → Ω → RayCut} {x : Ω}

omit [MeasurableSpace Ω] in
theorem adv_succ (j : ℕ) : (adv r l A).stage (j + 1) = snocRun ((adv r l A).stage j) l (A j) := rfl

omit [MeasurableSpace Ω] in
/-- A request of a stage is a request of `r` or one of the cuts. -/
theorem exists_reqs (p : Request n → Prop) (j : ℕ) :
    (∃ i, p ((adv r l A).requests j x i)) ↔ (∃ i, p (r.s x i)) ∨ ∃ q < j, p ⟨l x, A q x, false⟩ := by
  induction j with
  | zero => exact ⟨Or.inl, fun h => h.resolve_right fun ⟨q, hq, _⟩ => absurd hq (Nat.not_lt_zero q)⟩
  | succ j ih =>
    have h1 : (∃ i, p ((adv r l A).requests (j + 1) x i)) ↔
        (∃ i, p ((adv r l A).requests j x i)) ∨ p ⟨l x, A j x, false⟩ := by
      show (∃ i : Fin (m + j + 1), p ((Fin.snoc (reqs r l A j x) ⟨l x, A j x, false⟩ : Schedule n (m + j + 1)) i)) ↔ _
      rw [Fin.exists_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rfl
    rw [h1, ih, or_assoc]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (⟨q, hq, h⟩ | h)
      · exact ⟨q, hq.trans (Nat.lt_succ_self j), h⟩
      · exact ⟨j, Nat.lt_succ_self j, h⟩
    · rintro ⟨q, hq, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
      · exact Or.inl ⟨q, hq, h⟩
      · exact Or.inr h

omit [MeasurableSpace Ω] in
theorem adv_next (j : ℕ) :
    (List.ofFn ((adv r l A).requests j x)).IsPrefix (List.ofFn ((adv r l A).requests (j + 1) x)) := by
  show _ <+: List.ofFn (Fin.snoc (reqs r l A j x) ⟨l x, A j x, false⟩ : Schedule n (m + j + 1))
  rw [ofFn_snoc]
  exact List.prefix_append _ _

omit [MeasurableSpace Ω] in
theorem adv_pre (j : ℕ) : (List.ofFn (r.s x)).IsPrefix (List.ofFn ((adv r l A).requests j x)) := by
  induction j with
  | zero => exact List.prefix_refl _
  | succ j ih => exact ih.trans (adv_next j)

omit [MeasurableSpace Ω] in
/-- **The records of the stages.** -/
theorem adv_Z [NeZero n] (j : ℕ) : ((adv r l A).stage j).Z x =
    r.Z x ++ (List.range j).map fun q => entry ((snocRun r l (A q)).Z x) m := by
  induction j with
  | zero => simp; rfl
  | succ j ih =>
    have h1 : ((adv r l A).stage (j + 1)).Z x =
        ((adv r l A).stage j).Z x ++ [rep1 d.b.U d.z (r.γ x) .geometric 0 ⟨l x, A j x, false⟩] :=
      Z_snoc (r := (adv r l A).stage j) x
    rw [h1, ih, List.range_succ, List.map_append, List.append_assoc]
    simp only [List.map_cons, List.map_nil, entry_snocZ]

/-- **The stages are geometric and compact.** -/
theorem adv_geo [NeZero n] (hr : Geo P r) (hA : ∀ q, Geo P (snocRun r l (A q))) (j : ℕ) :
    Geo P ((adv r l A).stage j) := by
  induction j with
  | zero => exact hr
  | succ j ih =>
    have hk := Kn.of_geometric (hA j).2.1 (hA j).2.2
    have hZ := aemeasurable_record_geometric ih.2.1
    have hAm : AEMeasurable (A j) P := by
      refine (((measurable_fst.comp measurable_snd).comp (measurable_entry m)).comp_aemeasurable
        (aemeasurable_record_geometric (hA j).2.1)).congr (ae_of_all _ fun x => ?_)
      show (entry ((snocRun r l (A j)).Z x) m).2.1 = A j x
      rw [entry_snocZ]; rfl
    have hk' : Kn P ((adv r l A).stage j) l (A j) := hk.mono (r := r) (r' := (adv r l A).stage j) rfl hZ
      (fun M => M.take m) (N25_1Fin.measurable_take m) (ae_of_all _ fun x => by
        rw [adv_Z, List.take_append_of_le_length (length_Z x).ge, List.take_of_length_le (length_Z x).le])
    refine ⟨hr.1, ?_, ?_⟩
    · rw [adv_succ]
      exact hk'.geometric ih.2.1 (aem_rec ih.1 hZ (aem_right hk.lab) hAm)
    · filter_upwards [ih.2.2, hk.full] with x h1 h2
      show Schedule.noFull (Fin.snoc (reqs r l A j x) ⟨l x, A j x, false⟩ : Schedule n (m + j + 1))
      refine Fin.lastCases ?_ fun i => ?_
      · rw [Fin.snoc_last]; exact h2
      · rw [Fin.snoc_castSucc]; exact h1 i

/-- The records of the stages are read from the records of the cuts. -/
theorem adv_records [NeZero n] (hA : ∀ q, AEMeasurable (snocRun r l (A q)).Z P) :
    Recovers P (fun x q => (snocRun r l (A q)).Z x) (adv r l A).records := by
  refine ⟨aemeasurable_pi_iff.2 hA, fun w j => (w 0).take m ++ (List.range j).map fun q => entry (w q) m,
    measurable_pi_iff.2 fun j => ?_, ae_of_all _ fun x => funext fun j => ?_⟩
  · induction j with
    | zero =>
      simp only [List.range_zero, List.map_nil, List.append_nil]
      exact (N25_1Fin.measurable_take m).comp (measurable_pi_apply 0)
    | succ j ih =>
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc]
      exact measurable_append ih ((measurable_entry m).comp (measurable_pi_apply j))
  · show ((snocRun r l (A 0)).Z x).take m ++ _ = ((adv r l A).stage j).Z x
    rw [adv_Z, take_snocZ]

omit [MeasurableSpace Ω] in
/-- **The plates of the stages.** -/
theorem mem_plates (j : ℕ) {i : Fin m} (hi : r.active x i) (y : ℂ) : y ∈ (adv r l A).plates x j i ↔
    (∃ i', (r.s x i').label = (r.s x i).label ∧ y ∈ r.pieces x i') ∨
      ∃ q < j, l x = (r.s x i).label ∧ A q x ≠ .seed ∧ y ∈ (A q x).pointsSeen d.b.U (d.z (l x)) (r.γ x (l x)) := by
  have h1 : (adv r l A).plates x j i = ⋃ k, ⋃ (_ : ((adv r l A).requests j x k).label = (r.s x i).label),
      ((adv r l A).stage j).pieces x k := ite_eq_left hi
  have h2 : ∀ {m' : ℕ} (ρ : SurveyRun d m' Ω) (k : Fin m'), y ∈ ρ.pieces x k ↔
      (ρ.s x k).atCut ≠ .seed ∧ y ∈ (ρ.s x k).seen d.b.U d.z (ρ.γ x) := fun ρ k => by
    unfold SurveyRun.pieces
    by_cases hk : ρ.active x k
    · rw [ite_eq_left hk]; exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩
    · rw [ite_eq_right hk]; exact ⟨fun h => absurd h (notMem_empty y), fun h => absurd h.1 hk⟩
  rw [h1, mem_iUnion₂]
  simp only [h2, exists_prop]
  exact exists_reqs (x := x) (fun a => a.label = (r.s x i).label ∧ a.atCut ≠ .seed ∧ y ∈ a.seen d.b.U d.z (r.γ x)) j

/-- **Stages before a join, from cuts of one ray.** -/
theorem stagesExist : StagesExist := by
  intro n m d Ω _ P r u A hr hu hA hdis
  have hP : IsProbabilityMeasure P := hr.1.2.2.2.2.1
  obtain ⟨x₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have hn : NeZero n := ⟨fun h => (h ▸ (r.s x₀ u).label).elim0⟩
  set l : Ω → Fin n := fun x => (r.s x u).label with hl
  have hgeo := adv_geo hr hA
  have hfull : ∀ᵐ x ∂P, ∀ q, A q x ≠ .full := ae_all_iff.2 fun q =>
    (Kn.of_geometric (hA q).2.1 (hA q).2.2).full
  refine ⟨adv r l A, ⟨fun j => (hgeo j).2, ?_⟩, adv_records fun q => aemeasurable_record_geometric (hA q).2.1, ?_⟩
  · filter_upwards [hu, hdis, hfull, (N30_2FinG.ae_rays hr.1).2,
      stage_geo P r hr.1 hr.2.1 hr.2.2 (hu.mono fun x hx => ⟨u, hx⟩)] with x h1 h2 h3 h4 h5 j
    refine ⟨adv_pre j, adv_next j, fun k hk => ?_, fun i v hi hv hiv => ⟨hi, hv, ?_⟩⟩
    · rcases (exists_reqs (r := r) (l := l) (A := A) (x := x) (fun a => a.atCut ≠ .seed ∧
        a.label = ((adv r l A).requests j x k).label) j).1 ⟨k, hk, rfl⟩ with ⟨i, hi, hil⟩ | ⟨q, -, -, hq⟩
      · exact ⟨i, hi, hil.symm⟩
      · exact ⟨u, h1, hq.symm⟩
    · let D : Set ℂ := ⋃ q : Fin j, ⋃ (_ : A q x ≠ .seed), (A q x).pointsSeen d.b.U (d.z (l x)) (r.γ x (l x))
      have hD : IsClosed D := isClosed_iUnion_of_finite fun q => isClosed_iUnion_of_finite fun hq => by
        rcases cut_cases (h3 q) with h | ⟨s, h⟩
        · exact absurd h hq
        · rw [h]; exact (cut_seen (h4 (l x)) s).1.isClosed
      have hU : (⋃ k, (adv r l A).plates x j k) = (⋃ k, r.pieces x k) ∪ D := by
        ext y
        simp only [mem_iUnion, mem_union, D, exists_prop]
        constructor
        · rintro ⟨i, hy⟩
          have hia : r.active x i := by
            by_contra hia
            rw [show (adv r l A).plates x j i = ∅ from ite_eq_right hia] at hy
            exact hy
          rcases (mem_plates j hia y).1 hy with ⟨i', -, h⟩ | ⟨q, hq, -, h6, h7⟩
          · exact Or.inl ⟨i', h⟩
          · exact Or.inr ⟨⟨q, hq⟩, h6, h7⟩
        · rintro (⟨i, hy⟩ | ⟨q, h6, h7⟩)
          · have hia : r.active x i := by
              by_contra hia
              rw [h5.2.1 i hia] at hy; exact hy
            exact ⟨i, (mem_plates j hia y).2 (Or.inl ⟨i, rfl, hy⟩)⟩
          · exact ⟨u, (mem_plates j h1 y).2 (Or.inr ⟨q, q.2, rfl, h6, h7⟩)⟩
      rw [hU] at hiv
      refine same_of_union (S := r.active x) (c := r.anchor x) (u := u)
        (fun k hk => ⟨(h5.1 k hk).1, (h5.1 k hk).2.1, (h5.1 k hk).2.2.1⟩) h5.2.1 hD (fun k hk hks => ?_) hi hv hiv
      refine disjoint_left.2 fun y hy hyk => ?_
      obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy
      exact disjoint_left.1 (h2 q hq k hk fun h => hks h.2.2) hyq hyk
  · refine ae_of_all _ fun x i hi y => ?_
    rw [mem_iUnion]
    simp only [mem_plates _ hi]
    constructor
    · rintro ⟨t, h | ⟨q, -, h6, h7, h8⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨h6.symm, q, h7, h8⟩
    · rintro (h | ⟨h6, q, h7, h8⟩)
      · exact ⟨0, Or.inl h⟩
      · exact ⟨q + 1, Or.inr ⟨q, Nat.lt_succ_self q, h6.symm, h7, h8⟩⟩

end IGBlueprint.Lib.N30_4FinJoi
