import IGBlueprint.Lib.N30_5FinMixEnt

/-!
# Node 30.5, `RelMixed`: the times of the finite requests are read from the codes

`tests`: the rational tests of a geometric schedule. `SjD`: the test of one time, in terms of the codes and of the older
times. `times`: the times are measurable functions of the near stages and of the complete rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_4FinJoi IGBlueprint.Lib.N30_5FinFam
  IGBlueprint.Lib.N30_3FinTd

variable {n m : ℕ} {d : Survey n} {Ω : Type} {r : SurveyRun d m Ω} {x : Ω} {k : ℕ}

/-- The value of the test number `j` at the time `q` for the sample `x`. -/
def TestX (r : SurveyRun d m Ω) (D : Fin m → ℚ → Set (Reports n)) (x : Ω) : Prop :=
  ∀ (j : Fin m) (q : ℚ), (r.s x j).atCut.byTime (around d.b.U (d.z (r.s x j).label)) (r.γ x (r.s x j).label) q ↔
    (r.Z x).take j ++ [rep1 d.b.U d.z (r.γ x) .geometric 0 ⟨(r.s x j).label, .cut q, true⟩] ∈ D j q

theorem tests [MeasurableSpace Ω] {P : Measure Ω} (hr : r.geometric P) :
    ∃ D : Fin m → ℚ → Set (Reports n), (∀ j q, MeasurableSet (D j q)) ∧ ∀ᵐ x ∂P, TestX r D x := by
  choose D hD hDe using fun (j : Fin m) (q : ℚ) => known_iff.1 ((hr.2 j).2.2.2 (q : ℝ))
  refine ⟨D, hD, ae_all_iff.2 fun j => ae_all_iff.2 fun q => ?_⟩
  filter_upwards [hDe j q] with x hx
  refine Iff.trans hx (iff_of_eq (congrArg (· ∈ D j q) ?_))
  show Request.report d.b.U d.z (r.γ x) ((List.ofFn (r.s x)).take j ++ [⟨(r.s x j).label, .cut q, true⟩]) .geometric =
    (Request.report d.b.U d.z (r.γ x) (List.ofFn (r.s x)) .geometric).take j ++ _
  rw [report_geometric, report_geometric, List.map_append, List.map_take]; rfl

variable (lab : Fin m → Fin n) (kd : Fin m → Fin 3)

/-- The record of the mixed run, from the codes `p = (v, c)` and the times. -/
def lst (d : Survey n) (p : Cod n × Cod n) (t : Fin m → ℝ) : Reports n :=
  List.ofFn fun i => eX lab kd p.2 (cE d p.1 (lab i) (t i)) i

/-- The test of the time number `j`. -/
def SjD (d : Survey n) (k : ℕ) (D : Fin m → ℚ → Set (Reports n)) (T : Fin m → Cod n × Cod n → ℝ) (j : Fin m) (q : ℚ) :
    Set (Cod n × Cod n) :=
  {p | exC d (lab j) k (p.1 (lab j) k) ≤ q ∨ (lst lab kd d p fun i => T i p).take j ++ [cE d p.1 (lab j) q] ∈ D j q}

variable {lab kd}

theorem lst_congr (p : Cod n × Cod n) {t t' : Fin m → ℝ} {j : ℕ} (h : ∀ i : Fin m, (i : ℕ) < j → kd i = 1 → t i = t' i) :
    (lst lab kd d p t).take j = (lst lab kd d p t').take j := by
  refine List.ext_getElem (by simp [lst]) fun i h1 h2 => ?_
  have h3 : i < j := by simp only [List.length_take] at h1; omega
  simp only [List.getElem_take, lst, List.getElem_ofFn]
  unfold eX
  split_ifs with h4
  · rw [h _ h3 h4]
  · rfl
  · rfl

theorem measurable_lst {β : Type} [MeasurableSpace β] {p : β → Cod n × Cod n} {t : β → Fin m → ℝ} [NeZero n] (hp : Measurable p)
    (ht : ∀ i, Measurable fun b => t b i) : Measurable fun b => lst lab kd d (p b) (t b) :=
  measurable_ofFn fun i => (measurable_eX i).comp ((measurable_snd.comp hp).prodMk
    ((measurable_cE (lab i)).comp ((measurable_fst.comp hp).prodMk (ht i))))

theorem measurableSet_SjD [NeZero n] {D : Fin m → ℚ → Set (Reports n)} (hD : ∀ j q, MeasurableSet (D j q))
    {T : Fin m → Cod n × Cod n → ℝ} (hT : ∀ i, Measurable (T i)) (j : Fin m) (q : ℚ) :
    MeasurableSet (SjD lab kd d k D T j q) := by
  refine MeasurableSet.union (measurableSet_le ((measurable_exC _ _).comp ((measurable_cod _ _).comp measurable_fst))
    measurable_const) (measurable_append ((measurable_take _).comp (measurable_lst measurable_id hT)) ?_ (hD j q))
  exact (measurable_cE (lab j)).comp (measurable_fst.prodMk measurable_const)

/-- The labels and the kinds are the given ones, and the finite requests stop before the exit number `k`. -/
def Nr (r : SurveyRun d m Ω) (lab : Fin m → Fin n) (kd : Fin m → Fin 3) (k : ℕ) (x : Ω) : Prop :=
  Pat r lab kd (fun x i => tcv (r.s x i).atCut) x ∧ ∀ i, kd i = 1 → tcv (r.s x i).atCut < et d (r.γ x) (lab i) k

/-- What is read from the sample: the near stages and the complete rays. -/
def pX (r : SurveyRun d m Ω) (lab : Fin m → Fin n) (kd : Fin m → Fin 3) (k : ℕ) (x : Ω) : Cod n × Cod n :=
  (nc k (r.γ x), cc d (Lf lab kd) (r.γ x))

theorem mem_SjD (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) (H : Nr r lab kd k x) {D : Fin m → ℚ → Set (Reports n)}
    (hD : TestX r D x) {T : Fin m → Cod n × Cod n → ℝ} {j : Fin m} (hj : kd j = 1)
    (hT : ∀ i < j, kd i = 1 → T i (pX r lab kd k x) = tcv (r.s x i).atCut) (q : ℚ) :
    pX r lab kd k x ∈ SjD lab kd d k D T j q ↔ tcv (r.s x j).atCut ≤ q := by
  have e1 : exC d (lab j) k ((pX r lab kd k x).1 (lab j) k) = et d (r.γ x) (lab j) k := exC_nc hg k _
  have h0 := H.2 j hj
  by_cases hq : et d (r.γ x) (lab j) k ≤ q
  · exact iff_of_true (Or.inl (e1.trans_le hq)) (h0.le.trans hq)
  · have h1 := hD j q
    rw [H.1.cut hj, H.1.hl j] at h1
    refine Iff.trans ?_ h1.symm
    have e2 : (r.Z x).take j = (lst lab kd d (pX r lab kd k x) fun i => T i (pX r lab kd k x)).take j := by
      rw [Z_mix hg H.1 fun i hi => (H.2 i hi).le]
      exact lst_congr (d := d) (pX r lab kd k x) fun i hi h => (hT i hi h).symm
    rw [e2, ← cE_eq hg (not_le.1 hq).le true]
    exact ⟨fun h => h.resolve_left fun h => hq (e1.symm.trans_le h), Or.inr⟩

/-- **The times are read from the codes.** -/
theorem times [NeZero n] [MeasurableSpace Ω] {P : Measure Ω} (hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
    {D : Fin m → ℚ → Set (Reports n)} (hD : ∀ j q, MeasurableSet (D j q)) (hDe : ∀ᵐ x ∂P, TestX r D x)
    (lab : Fin m → Fin n) (kd : Fin m → Fin 3) (k : ℕ) :
    ∃ T : Fin m → Cod n × Cod n → ℝ, (∀ i, Measurable (T i)) ∧
      ∀ᵐ x ∂P, Nr r lab kd k x → ∀ i, kd i = 1 → T i (pX r lab kd k x) = tcv (r.s x i).atCut := by
  suffices key : ∀ j : ℕ, ∃ T : Fin m → Cod n × Cod n → ℝ, (∀ i, Measurable (T i)) ∧
      ∀ᵐ x ∂P, Nr r lab kd k x → ∀ i : Fin m, (i : ℕ) < j → kd i = 1 → T i (pX r lab kd k x) = tcv (r.s x i).atCut by
    obtain ⟨T, h1, h2⟩ := key m
    exact ⟨T, h1, h2.mono fun x hx H i => hx H i i.2⟩
  intro j
  induction j with
  | zero => exact ⟨fun _ _ => 0, fun _ => measurable_const, ae_of_all _ fun x _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ j ih =>
    obtain ⟨T, h1, h2⟩ := ih
    by_cases hj : j < m
    · obtain ⟨f, hf, hfe⟩ := exists_real fun q => measurableSet_SjD (lab := lab) (kd := kd) (d := d) (k := k) hD h1 ⟨j, hj⟩ q
      refine ⟨Function.update T ⟨j, hj⟩ f, fun i => ?_, ?_⟩
      · by_cases hi : i = ⟨j, hj⟩
        · rw [hi, Function.update_self]; exact hf
        · rw [Function.update_of_ne hi]; exact h1 i
      · filter_upwards [hrg, hDe, h2] with x a1 a2 a3 H i hi hk
        by_cases hi' : i = ⟨j, hj⟩
        · subst hi'
          rw [Function.update_self]
          exact hfe _ _ fun q => mem_SjD a1 H a2 hk (fun i h => a3 H i h) q
        · rw [Function.update_of_ne hi']
          exact a3 H i (lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) fun h => hi' (Fin.ext h)) hk
    · exact ⟨T, h1, h2.mono fun x hx H i hi => hx H i (lt_of_lt_of_le i.2 (not_lt.1 hj))⟩

end IGBlueprint.Lib.N30_5FinMix
