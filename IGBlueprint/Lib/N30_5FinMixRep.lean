import IGBlueprint.Lib.N30_5FinMixRepCut

/-!
# Node 30.5, `Rep`: relative integers for a schedule which is geometric on an event

The event is split into countably many cases which are read from the record: the number of a window which the new ray has not
left at its time, and the atom of the time, if it is one. In each case the request is on the event equal to a compact
geometric request (`exists_cut`): at an atom the time is constant, and otherwise `τ < t` and `τ ≤ t` are the same. After the
last request the relative integers are read by `rel_ord` (node 30.4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_3FinTd
  IGBlueprint.Lib.N30_4FinJoi IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_5FinHel

variable {n k : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {ρ : SurveyRun d k Ω}

theorem TestAt.mono {E E' : Set Ω} {j : Fin k} (h : TestAt P ρ E j) (hE : E' ⊆ E) : TestAt P ρ E' j := by
  obtain ⟨l, b, h1, h2⟩ := h.ex
  refine ⟨l, b, h1.mono fun x hx h => hx (hE h), fun q => ?_⟩
  obtain ⟨B, hB, h3⟩ := h2 q
  exact ⟨B, hB, h3.mono fun x hx h => hx (hE h)⟩

omit [MeasurableSpace Ω] in
/-- One more request which agrees. -/
theorem ag_snoc {j : Fin k} {s : Ω → Schedule n j} {l : Ω → Fin n} {c : Ω → RayCut} {x : Ω} (h : Ag ρ j.2.le s x)
    (hl : (ρ.s x j).label = l x) (hc : (ρ.s x j).atCut = c x) :
    Ag ρ (Nat.succ_le_of_lt j.2) (snocRun (wth ρ s) l c).s x := by
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [snoc_last, show Fin.castLE (Nat.succ_le_of_lt j.2) (Fin.last (j : ℕ)) = j from Fin.ext rfl]
    exact ⟨hl.symm, hc.symm⟩
  · rw [snoc_s]
    exact h i

/-- The cases of the time of the request `j`: the window which is not left, and the atom. -/
def casD (d : Survey n) [NeZero n] (j : ℕ) (C : Set ℝ) (i : ℕ × Option C) : Set (Reports n) :=
  (fun L => entry L j) ⁻¹' ((OutE d.b.U d.z (Wx d.b.U d.z) i.1)ᶜ ∩
    (fun e => tcv e.2.1) ⁻¹' (i.2.elim Cᶜ fun a => {(a : ℝ)}))

theorem measurableSet_casD [NeZero n] (j : ℕ) {C : Set ℝ} (hC : C.Countable) (i : ℕ × Option C) :
    MeasurableSet (casD d j C i) := by
  have h1 : Measurable fun e : Entry n => tcv e.2.1 := measurable_tcv.comp (measurable_fst.comp measurable_snd)
  refine measurable_entry j ((measurableSet_OutE _ _ _ _).compl.inter (h1 ?_))
  rcases i with ⟨N, _ | a⟩
  · exact hC.measurableSet.compl
  · exact measurableSet_singleton _

/-- In one case the time is decided at every real time: an atom is constant, and otherwise `τ < t` and `τ ≤ t` are the same. -/
theorem case_dec {X : Type} [MeasurableSpace X] {Z : ℝ → Ω → X} (hm : ∀ s t, s ≤ t → ∀ A, Rd P (Z s) A → Rd P (Z t) A)
    {E E' : Set Ω} (hE : E' ⊆ E) {τ : Ω → ℝ} {A : ℚ → Set Ω} (hB : ∀ q : ℚ, Rd P (Z q) (A q))
    (hA : ∀ q : ℚ, ∀ᵐ x ∂P, x ∈ E → (τ x ≤ q ↔ x ∈ A q)) {C : Set ℝ} (hC : ∀ t ∉ C, ∀ᵐ x ∂P, x ∈ E → τ x ≠ t)
    (o : Option C) (ho : ∀ᵐ x ∂P, x ∈ E' → τ x ∈ o.elim Cᶜ fun a => {(a : ℝ)}) :
    ∃ B : ℝ → Set Ω, (∀ t, Rd P (Z t) (B t)) ∧ ∀ t : ℝ, ∀ᵐ x ∂P, x ∈ E' → (x ∈ B t ↔ τ x ≤ t) := by
  cases o with
  | some a =>
    refine ⟨fun t => {_x | (a : ℝ) ≤ t}, fun t => Rd.const _, fun t => ?_⟩
    filter_upwards [ho] with x e1 hx
    rw [show τ x = a from e1 hx]
  | none =>
    refine ⟨fun t => ⋃ q : {q : ℚ // (q : ℝ) < t}, A q, fun t => Rd.iUnion fun q =>
      hm _ _ q.2.le _ (hB q), fun t => ?_⟩
    have h6 : ∀ᵐ x ∂P, x ∈ E' → τ x ≠ t := by
      by_cases htC : t ∈ C
      · exact ho.mono fun x e1 hx h => e1 hx (h ▸ htC)
      · exact (hC t htC).mono fun x e1 hx => e1 (hE hx)
    filter_upwards [ae_all_iff.2 hA, h6] with x e1 e2 hx
    rw [mem_iUnion]
    constructor
    · rintro ⟨q, hq⟩
      exact ((e1 q (hE hx)).2 hq).trans q.2.le
    · intro h
      obtain ⟨q, g1, g2⟩ := exists_rat_btwn (lt_of_le_of_ne h (e2 hx))
      exact ⟨⟨q, g2⟩, (e1 q (hE hx)).1 g1.le⟩

/-- **The cases of one request** cover the event, and in each case the request is a compact geometric one. -/
theorem cases_cut [NeZero n] {a : Fin k} {E : Set Ω} {s : Ω → Schedule n a} (hg : Geo P (wth ρ s))
    (hag : ∀ᵐ x ∂P, x ∈ E → Ag ρ a.2.le s x) {l : Fin n}
    (h1 : ∀ᵐ x ∂P, x ∈ E → (ρ.s x a).label = l ∧ (ρ.s x a).atCut ≠ .seed ∧ (ρ.s x a).atCut ≠ .full ∧
      (ρ.s x a).atCut.valid (around d.b.U (d.z l)) (ρ.γ x l))
    (h2 : ∀ q : ℚ, ∃ B : Set (Reports n), MeasurableSet B ∧ ∀ᵐ x ∂P, x ∈ E → (ρ.s x a).atCut ≠ .seed →
      (tcv (ρ.s x a).atCut ≤ q ↔ (ρ.Z x).take a ++ [rep1 d.b.U d.z (ρ.γ x) .geometric 0 ⟨l, .cut q, false⟩] ∈ B)) :
    ∃ C : Set ℝ, C.Countable ∧ (∀ᵐ x ∂P, x ∈ E → ∃ i, ρ.Z x ∈ casD d a C i) ∧
      ∀ i, ∃ c : Ω → RayCut, Kn P (wth ρ s) (fun _ => l) c ∧
        ∀ᵐ x ∂P, x ∈ E ∩ ρ.Z ⁻¹' casD d a C i → (ρ.s x a).atCut = c x := by
  have hP : IsProbabilityMeasure P := hg.1.2.2.2.2.1
  have hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (ρ.γ x i) := (N30_2FinG.ae_rays hg.1).2
  have hZ : AEMeasurable (wth ρ s).Z P := aemeasurable_record_geometric hg.2.1
  choose B hB hBe using h2
  let τ : Ω → ℝ := fun x => tcv (ρ.s x a).atCut
  -- the request on the event
  have h3 : ∀ᵐ x ∂P, x ∈ E → (ρ.s x a).atCut = .cut (τ x) ∧
      entry (ρ.Z x) a = rep1 d.b.U d.z (ρ.γ x) .geometric 0 ⟨l, .cut (τ x), false⟩ ∧
      (τ x : EReal) < life (around d.b.U (d.z l)) (ρ.γ x l) := by
    filter_upwards [h1, hrg] with x e1 e2 hx
    obtain ⟨g1, g2, g3, g4⟩ := e1 hx
    have g6 : (ρ.s x a).atCut = .cut (τ x) := cut_of g3 g2
    refine ⟨g6, ?_, ?_⟩
    · rw [← g6, ← g1]; exact entry_Zj x a
    · rw [g6] at g4
      exact (live_iff (e2 l) _).1 g4
  let A : ℚ → Set Ω := fun q => (snocRun (wth ρ s) (fun _ => l) fun _ => .cut q).Z ⁻¹' B q
  have hA : ∀ q : ℚ, ∀ᵐ x ∂P, x ∈ E → (τ x ≤ q ↔ x ∈ A q) := fun q => by
    filter_upwards [hBe q, h1, hag] with x e1 e2 e3 hx
    refine (e1 hx (e2 hx).2.1).trans ?_
    show _ ↔ (snocRun (wth ρ s) (fun _ => l) fun _ => .cut q).Z x ∈ B q
    rw [Z_snoc, (e3 hx).rec]
    exact Iff.rfl
  obtain ⟨C, hC, hCe⟩ := exists_atoms (fun q => (aem_rec hg.1 hZ aemeasurable_const
    aemeasurable_const).nullMeasurableSet_preimage (hB q)) hA
  refine ⟨C, hC, ?_, fun ⟨N, o⟩ => ?_⟩
  · -- the cases cover the event
    filter_upwards [h3, hrg] with x e1 e2 hx
    obtain ⟨-, g1, g2⟩ := e1 hx
    obtain ⟨N, hN⟩ := lt_iSup_iff.1 g2
    have g3 : entry (ρ.Z x) a ∉ OutE d.b.U d.z (Wx d.b.U d.z) N := by
      rw [g1, mem_OutE e2 (exit_Wx hg.1), ex_Wx e2]
      exact not_le.2 (EReal.coe_lt_coe_iff.1 hN)
    by_cases h : τ x ∈ C
    · refine ⟨(N, some ⟨τ x, h⟩), g3, ?_⟩
      show tcv (entry (ρ.Z x) a).2.1 = τ x
      rw [g1]; rfl
    · refine ⟨(N, none), g3, ?_⟩
      show tcv (entry (ρ.Z x) a).2.1 ∉ C
      rw [g1]; exact h
  · -- one case
    have h4 : ∀ᵐ x ∂P, x ∈ E ∩ ρ.Z ⁻¹' casD d a C (N, o) →
        τ x < ex d.b.U d.z (Wx d.b.U d.z) (ρ.γ x) l N ∧ τ x ∈ o.elim Cᶜ fun a => {(a : ℝ)} := by
      filter_upwards [h3, hrg] with x e1 e2 hx
      obtain ⟨-, g1, -⟩ := e1 hx.1
      obtain ⟨g2, g3⟩ := hx.2
      change entry (ρ.Z x) a ∉ OutE d.b.U d.z (Wx d.b.U d.z) N at g2
      change tcv (entry (ρ.Z x) a).2.1 ∈ (o.elim Cᶜ fun a => {(a : ℝ)} : Set ℝ) at g3
      rw [g1] at g2 g3
      rw [mem_OutE e2 (exit_Wx hg.1)] at g2
      exact ⟨not_le.1 g2, g3⟩
    obtain ⟨B', hB', hBe'⟩ := case_dec (Z := fun t => (snocRun (wth ρ s) (fun _ => l) fun _ => .cut t).Z)
      (fun a b hab A h => rec_mono (r := wth ρ s) hrg hab h) inter_subset_left (fun q => Rd.pre (hB q)) hA hCe o
      (h4.mono fun x hx h => (hx h).2)
    obtain ⟨c, hc, hce⟩ := exists_cut hg l N _ τ B' hB' hBe' (h4.mono fun x hx h => (hx h).1)
    refine ⟨c, hc, ?_⟩
    filter_upwards [hce, h3] with x e1 e2 hx
    rw [(e2 hx.1).1, e1 hx]

/-- **The induction over the requests** which are decided on the event. -/
theorem rep_aux (ho : d.ordinary) (ρ : SurveyRun d k Ω) : ∀ (i j : ℕ) (hj : j ≤ k), k = j + i → ∀ (E : Set Ω)
    (s : Ω → Schedule n j), Geo P (wth ρ s) → (∀ᵐ x ∂P, x ∈ E → Ag ρ hj s x) →
    (∀ a : Fin k, j ≤ a → TestAt P ρ E a) →
    ∃ F : Reports n → Fin k → Fin k → Option ℤ, Measurable F ∧ ∀ᵐ x ∂P, x ∈ E → F (ρ.Z x) = rel ρ x
  | 0, j, hj, hk, E, s, hg, hag, _ => by
    obtain rfl : k = j := hk
    obtain ⟨-, F, hF, hFe⟩ := rel_ord ho k (wth ρ s) hg
    refine ⟨F, hF, ?_⟩
    filter_upwards [hFe, hag] with x h1 h2 hx
    have h3 : (wth ρ s).Z x = ρ.Z x := by
      rw [(h2 hx).rec]
      exact List.take_of_length_le (length_Z x).le
    rw [← h3, ← rel_congr (h2 hx)]
    exact h1
  | i + 1, j, hj, hk, E, s, hg, hag, ht => by
    let a : Fin k := ⟨j, by omega⟩
    obtain ⟨l, b, h1, h2⟩ := (ht a le_rfl).ex
    have hn : NeZero n := ⟨fun h => (h ▸ l).elim0⟩
    -- the next steps, for a part of the event
    have next : ∀ (E' : Set Ω), E' ⊆ E → ∀ c : Ω → RayCut, Kn P (wth ρ s) (fun _ => l) c →
        (∀ᵐ x ∂P, x ∈ E' → (ρ.s x a).atCut = c x) →
        ∃ F : Reports n → Fin k → Fin k → Option ℤ, Measurable F ∧ ∀ᵐ x ∂P, x ∈ E' → F (ρ.Z x) = rel ρ x := by
      intro E' hE' c hc hce
      refine rep_aux ho ρ i (j + 1) a.2 (by omega) E' (snocRun (wth ρ s) (fun _ => l) c).s (hc.geo hg) ?_
        fun a' ha' => (ht a' (by omega)).mono hE'
      filter_upwards [h1, hag, hce] with x e1 e2 e3 hx
      exact ag_snoc (j := a) (e2 (hE' hx)) (e1 (hE' hx)).1 (e3 hx)
    cases b with
    | true =>
      refine next E Subset.rfl (fun _ => .seed) ⟨⟨aemeasurable_record_geometric hg.2.1, fun _ => l, measurable_const,
        ae_of_all _ fun _ => rfl⟩, (Rd.const True).congr (ae_of_all _ fun x => by simp), fun t => (Rd.const True).congr
          (ae_of_all _ fun x => by simp [Bef]), ae_of_all _ fun x => by simp, ae_of_all _ fun x => trivial⟩ ?_
      exact h1.mono fun x hx h => of_decide_eq_true (hx h).2.1
    | false =>
      obtain ⟨C, hC, h3, h4⟩ := cases_cut (a := a) hg hag (h1.mono fun x hx h =>
        ⟨(hx h).1, of_decide_eq_false (hx h).2.1, (hx h).2.2⟩) h2
      have hCc : Countable C := hC.to_subtype
      refine glue_cases (D := casD d a C) (measurableSet_casD a hC) h3 fun i => ?_
      obtain ⟨c, hc, hce⟩ := h4 i
      exact next _ inter_subset_left c hc hce

/-- **Relative integers on an event.** -/
theorem rep (d : Survey n) : Rep d := by
  intro ho k₀ k hk Ω _ P ρ E hg ht
  exact rep_aux ho ρ (k - k₀) k₀ hk (by omega) E (cutRun ρ hk).s hg
    (ae_of_all _ fun x _ i => ⟨rfl, rfl⟩) ht

end IGBlueprint.Lib.N30_5FinMix
