import IGBlueprint.Lib.N30_3FinAdvE

/-!
# Node 30.3: advancing the last request by successive exits (`AdvStep`)

The last cut at the step `q` is the given cut, truncated at the greatest exit of the windows `W k`,
`k < q`, which are used on the older record. Its record is read from the record of every later step
(`recovers_tr`), and it is adapted to the geometric records (`geometric_tr`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3FinAdv

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_2Cpl IGBlueprint.Lib.N30_3Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-! ### Schedules with one more request -/

theorem ofFn_snoc (s : Schedule n m) (a : Request n) :
    List.ofFn (Fin.snoc s a : Schedule n (m + 1)) = List.ofFn s ++ [a] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp

theorem take_snoc (s : Schedule n m) (a : Request n) (j : Fin m) :
    (List.ofFn (Fin.snoc s a : Schedule n (m + 1))).take j = (List.ofFn s).take j := by
  rw [ofFn_snoc, List.take_append_of_le_length (by simp [j.2.le])]

theorem report_snoc (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (l : RequestList n) (a : Request n) :
    Request.report U z γ (l ++ [a]) .geometric =
      Request.report U z γ l .geometric ++ [rep1 U z γ .geometric 0 a] := by
  rw [report_geometric, report_geometric, List.map_append]; rfl

theorem record_snoc (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m) (a : Request n) :
    Schedule.record U z γ (Fin.snoc s a : Schedule n (m + 1)) .geometric =
      Schedule.record U z γ s .geometric ++ [rep1 U z γ .geometric 0 a] := by
  unfold Schedule.record
  rw [ofFn_snoc, report_snoc]

/-- The rule of `Schedule.adapted` for one request. -/
def Rule (U : Window) (z : Fin n → ℂ) (P : Measure Ω) (γ : Ω → Fin n → Ray) (I : Ω → Fin n)
    (c : Ω → RayCut) (b : Ω → Bool) (p : Ω → RequestList n) : Prop :=
  (∀ᵐ x ∂P, (c x).valid (around U (z (I x))) (γ x (I x))) ∧
  Recovers P (fun x => Request.report U z (γ x) (p x) .geometric) (fun x => (I x, decide (c x = .seed))) ∧
  Recovers P (fun x => Request.report U z (γ x) (p x ++ [⟨I x, c x, true⟩]) .geometric) b ∧
  ∀ t : ℝ, Known P (observed (fun x => Request.report U z (γ x) (p x ++ [⟨I x, .cut t, true⟩]) .geometric))
    {x | (c x).byTime (around U (z (I x))) (γ x (I x)) t}

theorem adapted_snoc {U : Window} {z : Fin n → ℂ} {P : Measure Ω} {γ : Ω → Fin n → Ray}
    {s : Ω → Schedule n m} {a : Ω → Request n} :
    Schedule.adapted U z P γ (fun x => (Fin.snoc (s x) (a x) : Schedule n (m + 1))) .geometric ↔
      AEMeasurable (fun x => (Fin.snoc (s x) (a x) : Schedule n (m + 1))) P ∧
      (∀ j : Fin m, Rule U z P γ (fun x => (s x j).label) (fun x => (s x j).atCut)
        (fun x => (s x j).showMark) fun x => (List.ofFn (s x)).take j) ∧
      Rule U z P γ (fun x => (a x).label) (fun x => (a x).atCut) (fun x => (a x).showMark)
        fun x => List.ofFn (s x) := by
  have h : Schedule.adapted U z P γ (fun x => (Fin.snoc (s x) (a x) : Schedule n (m + 1))) .geometric ↔
      AEMeasurable (fun x => (Fin.snoc (s x) (a x) : Schedule n (m + 1))) P ∧
      ∀ j : Fin (m + 1), Rule U z P γ
        (fun x => ((Fin.snoc (s x) (a x) : Schedule n (m + 1)) j).label)
        (fun x => ((Fin.snoc (s x) (a x) : Schedule n (m + 1)) j).atCut)
        (fun x => ((Fin.snoc (s x) (a x) : Schedule n (m + 1)) j).showMark)
        fun x => (List.ofFn (Fin.snoc (s x) (a x) : Schedule n (m + 1))).take j := Iff.rfl
  rw [h, Fin.forall_fin_succ']
  have h1 : ∀ x, (List.ofFn (Fin.snoc (s x) (a x) : Schedule n (m + 1))).take m = List.ofFn (s x) :=
    fun x => by rw [ofFn_snoc, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, take_snoc, Fin.val_last, h1]

/-! ### The record of the truncated request -/

variable {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω} {l : Ω → Fin n} {c : Ω → RayCut}
  {W : ℕ → Fin n → Window} {G : ℕ → Fin n → Set (Reports n)}

omit [MeasurableSpace Ω] in
theorem Z_snoc (x : Ω) : (snocRun r l c).Z x =
    r.Z x ++ [rep1 d.b.U d.z (r.γ x) .geometric 0 ⟨l x, c x, false⟩] := record_snoc _ _ _ _ _

omit [MeasurableSpace Ω] in
theorem length_Z (x : Ω) : (r.Z x).length = m := by
  show (Schedule.record _ _ _ _ _).length = m
  simp [Schedule.record, Request.report]

/-- The truncated cuts. -/
def cu (r : SurveyRun d m Ω) (l : Ω → Fin n) (W : ℕ → Fin n → Window) (G : ℕ → Fin n → Set (Reports n))
    (c : Ω → RayCut) (q : ℕ) (x : Ω) : RayCut :=
  tr (gd G (r.Z x) (l x)) (ex d.b.U d.z W (r.γ x) (l x)) (c x) q

section Rec

variable [NeZero n]

omit [MeasurableSpace Ω] [NeZero n] in
/-- The older record. -/
theorem take_Z (x : Ω) (a : Request n) :
    (r.Z x ++ [rep1 d.b.U d.z (r.γ x) .geometric 0 a]).take m = r.Z x := by
  rw [List.take_append_of_le_length (length_Z x).ge, List.take_of_length_le (length_Z x).le]

omit [MeasurableSpace Ω] in
theorem entry_Z (x : Ω) (a : Request n) :
    entry (r.Z x ++ [rep1 d.b.U d.z (r.γ x) .geometric 0 a]) m = rep1 d.b.U d.z (r.γ x) .geometric 0 a := by
  unfold entry
  rw [List.getElem?_append_right (length_Z x).le, length_Z]
  simp

/-- The record with the last request truncated. -/
def Ph (U : Window) (z : Fin n → ℂ) (W : ℕ → Fin n → Window) (G : ℕ → Fin n → Set (Reports n)) (m q : ℕ)
    (M : Reports n) : Reports n := M.take m ++ [Ps U z W G q (M.take m, entry M m)]

theorem measurable_Ph {U : Window} {z : Fin n → ℂ} (hG : ∀ k i, MeasurableSet (G k i)) (q : ℕ) :
    Measurable (Ph U z W G m q) :=
  measurable_append (measurable_take m) ((measurable_Ps U z W hG q).comp
    ((measurable_take m).prodMk (measurable_entry m)))

theorem recovers_tr (hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
    (hW : ∀ q i, exitWindow (W q i) (around d.b.U (d.z i))) (hG : ∀ k i, MeasurableSet (G k i))
    (hf : ∀ᵐ x ∂P, c x ≠ .full) (hZ : AEMeasurable (snocRun r l c).Z P) (q : ℕ) :
    Recovers P (snocRun r l c).Z (snocRun r l (cu r l W G c q)).Z := by
  refine ⟨hZ, Ph d.b.U d.z W G m q, measurable_Ph hG q, ?_⟩
  filter_upwards [hrg, hf] with x h1 h2
  rw [Z_snoc, Z_snoc]
  unfold Ph
  rw [take_Z, entry_Z, Ps_eq h1 hW h2 q]
  rfl

omit [NeZero n] in
theorem aem_right {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : Ω → X} {g : Ω → Y}
    (h : Recovers P f g) : AEMeasurable g P := by
  obtain ⟨h1, k, hk, h2⟩ := h
  exact (hk.comp_aemeasurable h1).congr h2

omit [NeZero n] in
theorem measurable_mk (b : Bool) : Measurable fun q : Fin n × RayCut => (⟨q.1, q.2, b⟩ : Request n) := by
  refine measurable_comap_iff.2 ?_
  exact measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

/-- The schedule with another last cut is measurable. -/
theorem aem_snoc {c' : Ω → RayCut}
    (hs : AEMeasurable (snocRun r l c).s P) (hZ : AEMeasurable (snocRun r l c').Z P) :
    AEMeasurable (snocRun r l c').s P := by
  have h0 : ∀ j, AEMeasurable (fun x => (snocRun r l c).s x j) P := aemeasurable_pi_iff.1 hs
  refine aemeasurable_pi_iff.2 fun j => ?_
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have hl : AEMeasurable l P := by
      refine (measurable_label.comp_aemeasurable (h0 (Fin.last m))).congr (ae_of_all _ fun x => ?_)
      show ((Fin.snoc (r.s x) _ : Schedule n (m + 1)) (Fin.last m)).label = l x
      rw [Fin.snoc_last]
    have hc : AEMeasurable c' P := by
      refine (((measurable_fst.comp measurable_snd).comp (measurable_entry m)).comp_aemeasurable hZ).congr
        (ae_of_all _ fun x => ?_)
      show (entry ((snocRun r l c').Z x) m).2.1 = c' x
      rw [Z_snoc, entry_Z]; rfl
    refine ((measurable_mk false).comp_aemeasurable (hl.prodMk hc)).congr (ae_of_all _ fun x => ?_)
    show _ = (Fin.snoc (r.s x) _ : Schedule n (m + 1)) (Fin.last m)
    rw [Fin.snoc_last]; rfl
  · refine (h0 j.castSucc).congr (ae_of_all _ fun x => ?_)
    show (Fin.snoc (r.s x) _ : Schedule n (m + 1)) j.castSucc =
      (Fin.snoc (r.s x) _ : Schedule n (m + 1)) j.castSucc
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

theorem live_mono {V : Window} {g : Ray} {s t : ℝ} (h : Ray.live V g t) (hst : s ≤ t) : Ray.live V g s :=
  h.imp fun _ hn => hst.trans hn

theorem valid_tr {V : Window} {g : Ray} {k : ℕ → Prop} {e : ℕ → ℝ} {c : RayCut} {q : ℕ}
    (hf : c ≠ .full) (h : c.valid V g) : (tr k e c q).valid V g := by
  have h1 := tr_le (g := k) (e := e) (c := c) (q := q)
  have h2 := tr_ne_full k e c q
  have h3 := tr_seed_iff (g := k) (e := e) (c := c) (q := q)
  generalize tr k e c q = c' at h1 h2 h3
  cases c' with
  | seed => trivial
  | full => exact absurd rfl h2
  | cut a =>
    cases c with
    | seed => exact absurd (h3.2 (Or.inl rfl)) (by simp)
    | full => exact absurd rfl hf
    | cut t => exact live_mono h (h1 (by simp))

theorem byTime_iff {V : Window} {g : Ray} {c : RayCut} (hf : c ≠ .full) (t : ℝ) :
    c.byTime V g t ↔ Bef c t := by
  cases c with
  | seed => simp [RayCut.byTime, Bef]
  | cut s => simp [RayCut.byTime, Bef, tcv]
  | full => exact absurd rfl hf

/-- **The truncated request is adapted to the geometric records.** -/
theorem geometric_tr (hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
    (hW : ∀ q i, exitWindow (W q i) (around d.b.U (d.z i))) (hG : ∀ k i, MeasurableSet (G k i))
    (hf : ∀ᵐ x ∂P, c x ≠ .full) (hg : (snocRun r l c).geometric P) (q : ℕ) :
    (snocRun r l (cu r l W G c q)).geometric P := by
  have hZ : AEMeasurable (snocRun r l c).Z P := aemeasurable_record_geometric hg
  have hZ' := aem_right (recovers_tr hrg hW hG hf hZ q)
  obtain ⟨hs, h1, hv, ⟨ho, f, hfm, hfe⟩, -, hk⟩ := adapted_snoc.1 hg
  refine adapted_snoc.2 ⟨aem_snoc hs hZ', h1, ?_, ⟨ho, fun L => ((f L).1, (f L).2 ||
    decide (∀ k < q, ¬ gd G L (f L).1 k)), ?_, ?_⟩, ⟨?_, fun _ => false, measurable_const, ae_of_all _
      fun _ => rfl⟩, fun t => ?_⟩
  · filter_upwards [hv, hf] with x h2 h3
    exact valid_tr h3 h2
  · have hl : Measurable fun L => (f L).1 := measurable_fst.comp hfm
    have hD : MeasurableSet {L | ∀ k < q, ¬ gd G L (f L).1 k} := by
      have : {L | ∀ k < q, ¬ gd G L (f L).1 k} = ⋂ k ∈ Iio q, {L | gd G L (f L).1 k}ᶜ := by
        ext L; simp
      rw [this]
      exact MeasurableSet.biInter (to_countable _) fun k _ =>
        (measurableSet_gd hG measurable_id hl k).compl
    refine hl.prodMk ((measurable_of_countable fun q : Bool × Bool => q.1 || q.2).comp
      ((measurable_snd.comp hfm).prodMk (measurable_to_bool ?_)))
    convert hD using 1
    ext L
    exact decide_eq_true_iff
  · filter_upwards [hfe] with x hx
    change f (r.Z x) = (l x, decide (c x = .seed)) at hx
    show ((f (r.Z x)).1, (f (r.Z x)).2 || decide (∀ k < q, ¬ gd G (r.Z x) (f (r.Z x)).1 k)) = _
    rw [hx]
    refine Prod.ext rfl ?_
    show (decide (c x = .seed) || decide (∀ k < q, ¬ gd G (r.Z x) (l x) k)) = decide (cu r l W G c q x = .seed)
    rw [← Bool.decide_or]
    exact decide_eq_decide.2 tr_seed_iff.symm
  · refine hZ'.congr (ae_of_all _ fun x => ?_)
    show (snocRun r l (cu r l W G c q)).Z x =
      Request.report d.b.U d.z (r.γ x) (List.ofFn (r.s x) ++ [⟨l x, cu r l W G c q x, true⟩]) .geometric
    rw [Z_snoc, report_snoc]
    rfl
  · obtain ⟨C, hC, hCe⟩ := known_iff.1 (hk t)
    refine known_iff.2 ⟨{M | ∀ k < q, gd G (M.take m) (entry M m).1 k → M ∈ C ∨
      entry M m ∈ OutE d.b.U d.z W k}, ?_, ?_⟩
    · have : {M : Reports n | ∀ k < q, gd G (M.take m) (entry M m).1 k → M ∈ C ∨
          entry M m ∈ OutE d.b.U d.z W k} = ⋂ k ∈ Iio q, {M | gd G (M.take m) (entry M m).1 k}ᶜ ∪
            (C ∪ (fun M => entry M m) ⁻¹' OutE d.b.U d.z W k) := by
        ext M
        simp only [mem_ofPred_eq, mem_iInter, mem_Iio, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
      rw [this]
      exact MeasurableSet.biInter (to_countable _) fun k _ => (measurableSet_gd hG (measurable_take m)
        (measurable_fst.comp (measurable_entry m)) k).compl.union
          (hC.union ((measurable_entry m) (measurableSet_OutE d.b.U d.z W k)))
    · filter_upwards [hrg, hf, hCe] with x h2 h3 h4
      have h5 : Request.report d.b.U d.z (r.γ x) (List.ofFn (r.s x) ++ [⟨l x, .cut t, true⟩]) .geometric =
          r.Z x ++ [rep1 d.b.U d.z (r.γ x) .geometric 0 ⟨l x, .cut t, true⟩] := report_snoc _ _ _ _ _
      have h6 : Bef (c x) t ↔ Request.report d.b.U d.z (r.γ x)
          (List.ofFn (r.s x) ++ [⟨l x, .cut t, true⟩]) .geometric ∈ C := (byTime_iff h3 t).symm.trans h4
      have key : ∀ M, M = r.Z x ++ [rep1 d.b.U d.z (r.γ x) .geometric 0 ⟨l x, .cut t, true⟩] →
          (Bef (c x) t ↔ M ∈ C) → ((cu r l W G c q x).byTime (around d.b.U (d.z (l x))) (r.γ x (l x)) t ↔
            ∀ k < q, gd G (M.take m) (entry M m).1 k → M ∈ C ∨ entry M m ∈ OutE d.b.U d.z W k) := by
        rintro _ rfl h6
        refine (byTime_iff (tr_ne_full _ _ _ _) t).trans (tr_bef_iff.trans ?_)
        rw [take_Z, entry_Z]
        exact forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ =>
          or_congr h6 (mem_OutE h2 hW k t 0).symm
      exact key _ h5 h6

end Rec

/-- The entry shows whether the cut is before the exit. -/
theorem before_iff {U : Window} {z : Fin n → ℂ} {p : Seed} {g : Fin n → Ray} {i : Fin n} {b : Bool}
    (h : ∀ i, Rg p (around U (z i)) (g i)) (hW : ∀ q i, exitWindow (W q i) (around U (z i))) (q : ℕ)
    {a : RayCut} (hf : a ≠ .full) :
    (a = .seed ∨ tcv a < ex U z W g i q) ↔ (rep1 U z g .geometric 0 ⟨i, a, b⟩).2.1 = .seed ∨
      rep1 U z g .geometric 0 ⟨i, a, b⟩ ∉ OutE U z W q := by
  cases a with
  | seed => simp [rep1]
  | full => exact absurd rfl hf
  | cut s =>
    rw [mem_OutE h hW q s 0, not_le]
    simp [rep1, tcv]

omit [MeasurableSpace Ω] in
theorem within_iff {x : Ω} (h : ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) {c' : Ω → RayCut} {q : ℕ}
    (hW : ∀ q i, exitWindow (W q i) (around d.b.U (d.z i))) (hf : c' x ≠ .full)
    (hv : (c' x).valid (around d.b.U (d.z (l x))) (r.γ x (l x))) :
    x ∈ within r (W q) l c' ↔
      c' x = .seed ∨ tcv (c' x) < ex d.b.U d.z W (r.γ x) (l x) q := by
  show (c' x).pointsSeen _ _ _ ⊆ _ ↔ _
  generalize c' x = a at hf hv
  cases a with
  | seed =>
    refine ⟨fun _ => Or.inl rfl, fun _ => ?_⟩
    rintro _ rfl
    exact ⟨0, (hW q (l x)).1, zero_add _⟩
  | full => exact absurd rfl hf
  | cut s =>
    show (Ray.front _ _ _ s).finiteTrace ⊆ _ ↔ _
    rw [seen_sub_iff (h _) (hW q (l x)) hv]
    simp [tcv, ex]

/-- **Advancing the last request by successive exits.** -/
theorem adv_step : AdvStep := by
  intro n m Ω _ d P r l c hsa hg hcp W G hG hW
  have hP : IsProbabilityMeasure P := hsa.2.2.2.2.1
  obtain ⟨x₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : NeZero n := ⟨fun h => (h ▸ l x₀).elim0⟩
  obtain ⟨-, hrg⟩ := N30_2FinG.ae_rays hsa
  have hf : ∀ᵐ x ∂P, c x ≠ .full := hcp.mono fun x hx => by
    have h1 := hx (Fin.last m)
    change ((Fin.snoc (r.s x) _ : Schedule n (m + 1)) (Fin.last m)).atCut ≠ .full at h1
    rwa [Fin.snoc_last] at h1
  have hZ : AEMeasurable (snocRun r l c).Z P := aemeasurable_record_geometric hg
  have hR := fun q => recovers_tr hrg hW hG hf hZ q
  have hv := (adapted_snoc.1 hg).2.2.1
  have hsd := (adapted_snoc.1 hg).2.2.2.1
  refine ⟨cu r l W G c, fun q => ⟨geometric_tr hrg hW hG hf hg q, ?_, hR q, ?_⟩, fun x => ?_, fun q => ?_⟩
  · filter_upwards [hcp] with x hx i
    show ((Fin.snoc (r.s x) _ : Schedule n (m + 1)) i).atCut ≠ .full
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]; exact tr_ne_full _ _ _ _
    · have h1 := hx j.castSucc
      change ((Fin.snoc (r.s x) _ : Schedule n (m + 1)) j.castSucc).atCut ≠ .full at h1
      rw [Fin.snoc_castSucc] at h1 ⊢
      exact h1
  · have h1 := recovers_tr (c := cu r l W G c (q + 1)) hrg hW hG (ae_of_all _ fun x => tr_ne_full _ _ _ _)
      (aem_right (hR (q + 1))) q
    have h2 : cu r l W G (cu r l W G c (q + 1)) q = cu r l W G c q := funext fun x => tr_tr
    rwa [h2] at h1
  · exact tr_seed_iff.2 (Or.inr fun k hk => absurd hk (Nat.not_lt_zero k))
  · obtain ⟨-, f, hfm, hfe⟩ := hsd
    have hE := measurable_entry (α := Entry n) m
    refine ⟨{M | gd G (M.take m) (entry M m).1 q ∧ (f (M.take m)).2 = false ∧
      ((entry M m).2.1 = .seed ∨ entry M m ∉ OutE d.b.U d.z W q)}, ?_, ?_⟩
    · exact (measurableSet_gd hG (measurable_take m) (measurable_fst.comp hE) q).inter
        (((measurable_snd.comp (hfm.comp (measurable_take m))) (measurableSet_singleton false)).inter
          (((measurable_fst.comp measurable_snd).comp hE measurableSet_seed).union
            (hE (measurableSet_OutE d.b.U d.z W q)).compl))
    · filter_upwards [hrg, hf, hv, hfe] with x h1 h2 h3 h4
      have h5 : c x ≠ .seed ↔ (f (r.Z x)).2 = false := by
        have : f (r.Z x) = (l x, decide (c x = .seed)) := h4
        rw [this]; simp
      have hvt : (cu r l W G c q x).valid (around d.b.U (d.z (l x))) (r.γ x (l x)) := valid_tr h2 h3
      have hwi := within_iff (r := r) (l := l) (c' := cu r l W G c q) (q := q) h1 hW
        (tr_ne_full _ _ _ _) hvt
      have hD : ((snocRun r l (cu r l W G c q)).Z x ∈ {M | gd G (M.take m) (entry M m).1 q ∧
          (f (M.take m)).2 = false ∧ ((entry M m).2.1 = .seed ∨ entry M m ∉ OutE d.b.U d.z W q)}) ↔
          r.Z x ∈ G q (l x) ∧ c x ≠ .seed ∧ x ∈ within r (W q) l (cu r l W G c q) := by
        rw [mem_ofPred_eq, Z_snoc, take_Z, entry_Z, h5, hwi]
        exact and_congr_right fun _ => and_congr_right fun _ =>
          (before_iff h1 hW q (tr_ne_full _ _ _ _)).symm
      refine ⟨hD, fun hn => ?_, fun hy => ?_, fun hGq hwt q' hq' => ?_⟩
      · replace hn := fun h => hn (hD.2 h)
        by_cases hGq : gd G (r.Z x) (l x) q
        · by_cases hc : c x = .seed
          · exact (tr_seed_iff.2 (Or.inl hc)).trans (tr_seed_iff.2 (Or.inl hc)).symm
          · have h6 := not_or.1 fun h => hn ⟨hGq, hc, hwi.2 h⟩
            exact tr_succ_late h6.1 (not_lt.1 h6.2)
        · exact tr_succ_neg hGq
      · obtain ⟨hGq, hc, hw⟩ := hD.1 hy
        obtain ⟨h6, h7⟩ := tr_succ_early hc hGq ((hwi.1 hw).imp_right le_of_lt)
        have h8 : (cu r l W G c (q + 1) x).valid (around d.b.U (d.z (l x))) (r.γ x (l x)) :=
          valid_tr h2 h3
        refine ⟨h6, ?_⟩
        have h9 : cu r l W G c (q + 1) x ≠ .full := tr_ne_full _ _ _ _
        change tcv (cu r l W G c (q + 1) x) ≤ _ at h7
        generalize cu r l W G c (q + 1) x = a at h7 h8 h9
        cases a with
        | full => exact absurd rfl h9
        | seed =>
          rintro _ rfl
          exact ⟨0, subset_closure (hW q (l x)).1, zero_add _⟩
        | cut s => exact seen_sub_closure (h1 _) (hW q (l x)) h8 h7
      · have h6 := (within_iff (r := r) (l := l) (c' := c) (q := q) h1 hW h2 h3).1 hwt
        exact tr_full h2 hGq (h6.imp_right le_of_lt) hq'

end IGBlueprint.Lib.N30_3FinAdv
