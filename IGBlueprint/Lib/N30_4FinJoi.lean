import IGBlueprint.Lib.N30_4FinJoiI

/-!
# Node 30.4: one more request

`oneMoreJoin : OneMoreJoin d`. If the last request is a seed, it is first replaced by a short cut
(`Kn.fill`). The first stub (`init_stub`) and at most `m + 1` contacts (`step`) lead to the last cut (`reach`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinJoi

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv
  IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_4Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}
  {r : SurveyRun d m Ω} {l : Ω → Fin n} {a b c β : Ω → RayCut} {x : Ω}

section Pure

omit [MeasurableSpace Ω]

/-- The relative integers depend on the rays, the labels and the cuts only. -/
theorem mr_congr {r r' : SurveyRun d m Ω} (hγ : r.γ x = r'.γ x)
    (h : ∀ i, (r.s x i).label = (r'.s x i).label ∧ (r.s x i).atCut = (r'.s x i).atCut) : Mr r x = Mr r' x := by
  have h1 : ∀ i, r.active x i = r'.active x i := fun i => by unfold SurveyRun.active; rw [(h i).2]
  have h2 : ∀ i, r.anchor x i = r'.anchor x i := fun i => congrArg d.z (h i).1
  have h3 : ∀ i, r.pieces x i = r'.pieces x i := fun i => by
    unfold SurveyRun.pieces Request.seen
    simp only [h1 i, (h i).1, (h i).2, hγ]
  have h4 : ∀ i, idx r x i = idx r' x i := fun i => by
    unfold idx Request.index
    rw [(h i).1, (h i).2, hγ]
  have h5 : ∀ i j, r.sameComponent x i j ↔ r'.sameComponent x i j := fun i j => by
    unfold SurveyRun.sameComponent
    rw [h1, h1, h2, h2, iUnion_congr h3]
  funext i j
  unfold Mr
  by_cases h6 : r.sameComponent x i j
  · have h7 := (h5 i j).1 h6
    rw [ite_eq_left h6, ite_eq_left h7, J_sub h6.1 h6.2.1, J_sub h7.1 h7.2.1, h4, h4]
  · rw [ite_eq_right h6, ite_eq_right fun h => h6 ((h5 i j).2 h)]

/-- One more request which is a seed. -/
def pad (M : Fin m → Fin m → Option ℤ) (i j : Fin (m + 1)) : Option ℤ :=
  Fin.lastCases (motive := fun _ => Option ℤ) none
    (fun i => Fin.lastCases (motive := fun _ => Option ℤ) none (fun j => M i j) j) i

theorem mr_seed (hc : c x = .seed) : Mr (snocRun r l c) x = pad (Mr r x) := by
  have h0 : ¬ (snocRun r l c).active x (Fin.last m) := by rw [sn_active', hc]; simp
  have hU : (⋃ i, (snocRun r l c).pieces x i) = ⋃ i, r.pieces x i := by
    have h1 : (snocRun r l c).pieces x (Fin.last m) = ∅ := ite_eq_right h0
    ext y
    simp only [mem_iUnion, Fin.exists_fin_succ', sn_piece', h1, mem_empty_iff_false, or_false]
  have hS : ∀ i j : Fin m, (snocRun r l c).sameComponent x i.castSucc j.castSucc ↔ r.sameComponent x i j := fun i j => by
    unfold SurveyRun.sameComponent
    rw [sn_active, sn_active, sn_anchor, sn_anchor, hU]
  funext i j
  unfold Mr pad
  refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) j) i
  · rw [ite_eq_right fun h => h0 h.1, Fin.lastCases_last]
  · rw [ite_eq_right fun h => h0 h.2.1, Fin.lastCases_castSucc, Fin.lastCases_last]
  · rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    show _ = if r.sameComponent x i j then some (r.J x i - r.J x j) else none
    by_cases h : r.sameComponent x i j
    · have h' := (hS i j).2 h
      rw [ite_eq_left h, ite_eq_left h', J_sub h.1 h.2.1, J_sub h'.1 h'.2.1, sn_idx, sn_idx]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((hS i j).1 h')]

end Pure

/-- **The last cut is reached** from the first stub by finitely many contacts. -/
theorem reach (h30 : Input30_3) (ho : d.ordinary) (hr : Geo P r) (hc : Kn P r l c) (hc0 : ∀ᵐ x ∂P, c x ≠ .seed)
    (hrel : r.relativeKnown P) : (snocRun r l c).relativeKnown P := by
  have it : ∀ k : ℕ, ∃ b : Ω → RayCut, Kn P r l b ∧ (∀ᵐ x ∂P, b x ≠ .seed) ∧ (∀ᵐ x ∂P, tcv (b x) ≤ tcv (c x)) ∧
      (snocRun r l b).relativeKnown P ∧ ∀ᵐ x ∂P, b x = c x ∨ nn r l b x + k ≤ m := by
    intro k
    induction k with
    | zero =>
      obtain ⟨b, h1, h2, h3, h4⟩ := init_stub hr hc hc0 hrel
      refine ⟨b, h1, h2, h3, h4, ae_of_all _ fun x => Or.inr ?_⟩
      show nn r l b x ≤ m
      unfold nn
      exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
    | succ k ih =>
      obtain ⟨b, h1, h2, h3, h4, h5⟩ := ih
      obtain ⟨β, g1, g2, g3, g4, g5, g6⟩ := step h30 ho hr h1 hc h2 hc0 h3 h4
      refine ⟨β, g1, g2, g4, g5, ?_⟩
      filter_upwards [h5, g1.full, g2, g3, g4, g6, hc.full, hc0] with x e1 e2 e3 e4 e5 e6 e7 e8
      rcases e6 with e6 | e6
      · exact Or.inl e6
      rcases e1 with e1 | e1
      · refine Or.inl ?_
        rw [e1] at e4
        rw [cut_of e2 e3, cut_of e7 e8, le_antisymm e5 e4]
      · exact Or.inr (by omega)
  obtain ⟨b, -, -, -, ⟨h1, F, hF, hFe⟩, h5⟩ := it (m + 1)
  have hbc : ∀ᵐ x ∂P, b x = c x := h5.mono fun x hx => hx.resolve_right (by omega)
  have hZ : ∀ᵐ x ∂P, (snocRun r l b).Z x = (snocRun r l c).Z x := hbc.mono fun x hx => by rw [Z_snoc, Z_snoc, hx]
  refine ⟨h1.congr hZ, F, hF, ?_⟩
  filter_upwards [hFe, hbc, hZ] with x h2 h3 h4
  rw [← h4, h2]
  refine mr_congr rfl fun i => Fin.lastCases ?_ (fun i => ?_) i
  · rw [snoc_last, snoc_last]; exact ⟨rfl, h3⟩
  · rw [snoc_s, snoc_s]; exact ⟨rfl, rfl⟩

/-- A cut at the exit of a window in place of the seed. -/
def fill (r : SurveyRun d m Ω) (l : Ω → Fin n) (W : ℕ → Fin n → Window) (c : Ω → RayCut) (x : Ω) : RayCut :=
  if c x = .seed then .cut (ex d.b.U d.z W (r.γ x) (l x) 0) else c x

theorem Kn.fill [NeZero n] {W : ℕ → Fin n → Window} (hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i))
    (hW : ∀ k i, exitWindow (W k i) (around d.b.U (d.z i))) (h : Kn P r l c) : Kn P r l (fill r l W c) := by
  refine ⟨h.lab, (Rd.const False).congr (ae_of_all _ fun x => ?_), fun t => ?_, ?_, ?_⟩
  · show False ↔ N30_4FinJoi.fill r l W c x = .seed
    unfold N30_4FinJoi.fill
    split_ifs with h1 <;> simp [h1]
  · have h1 : Rd P (snocRun r l fun _ => .cut t).Z {x | c x = .seed} :=
      h.seed.comp (measurable_take m) (ae_of_all _ fun x => take_snocZ x)
    refine ((h1.inter (rd_exit hrg hW 0 t)).compl.inter (h1.compl.inter (h.time t)).compl).compl.congr
      (ae_of_all _ fun x => ?_)
    show ¬ (¬ (c x = .seed ∧ ex d.b.U d.z W (r.γ x) (l x) 0 ≤ t) ∧ ¬ (¬ c x = .seed ∧ Bef (c x) t)) ↔
      Bef (N30_4FinJoi.fill r l W c x) t
    unfold N30_4FinJoi.fill
    by_cases h2 : c x = .seed
    · simp [h2, Bef, tcv]
    · simp [h2]
  · filter_upwards [h.full] with x h1
    unfold N30_4FinJoi.fill
    split_ifs
    · simp
    · exact h1
  · filter_upwards [h.valid, hrg] with x h1 h2
    unfold N30_4FinJoi.fill
    split_ifs
    · exact live_xt (h2 (l x)) (hW 0 (l x))
    · exact h1

/-- **One more request**, the step `OneMoreJoin` of node 30.4. -/
theorem oneMoreJoin : OneMoreJoin d := by
  intro h30 ho m Ω _ P r hr hrel0
  have hr0 := hr.init
  have hs := hr0.1
  have hrg := (N30_2FinG.ae_rays hs).2
  have hsn : ∀ x, (Fin.snoc ((initRun r).s x) (r.s x (Fin.last m)) : Schedule n (m + 1)) = r.s x :=
    fun x => Fin.snoc_init_self _
  let l : Ω → Fin n := fun x => (r.s x (Fin.last m)).label
  let c : Ω → RayCut := fun x => (r.s x (Fin.last m)).atCut
  have hc : Kn P (initRun r) l c := by
    have hg : Schedule.adapted d.b.U d.z P (initRun r).γ
        (fun x => (Fin.snoc ((initRun r).s x) (r.s x (Fin.last m)) : Schedule n (m + 1))) .geometric := by
      rw [funext hsn]; exact hr.2.1
    obtain ⟨-, -, hv, ⟨ho, f, hf, hfe⟩, -, ht⟩ := adapted_snoc.1 hg
    have hfull : ∀ᵐ x ∂P, c x ≠ .full := hr.2.2.mono fun x hx => hx (Fin.last m)
    refine ⟨⟨ho, fun L => (f L).1, measurable_fst.comp hf, hfe.mono fun x hx => congrArg Prod.fst hx⟩,
      ⟨{L | (f L).2 = true}, (measurable_snd.comp hf) (measurableSet_singleton true), hfe.mono fun x hx => ?_⟩,
      fun t => ?_, hfull, hv⟩
    · have h1 : (f ((initRun r).Z x)).2 = decide (c x = .seed) := congrArg Prod.snd hx
      show c x = .seed ↔ (f ((initRun r).Z x)).2 = true
      rw [h1, decide_eq_true_iff]
    · obtain ⟨C, hC, hCe⟩ := known_iff.1 (ht t)
      refine ⟨C, hC, ?_⟩
      filter_upwards [hCe, hfull] with x h1 h2
      rw [← now_eq x t true]
      exact (byTime_iff h2 t).symm.trans h1
  have hn : NeZero n := ⟨fun h => (h ▸ hc.lab.2.choose []).elim0⟩
  obtain ⟨W, hW, -⟩ := exists_family d.b.U d.z fun i => (hs.2.2.2.2.2.2.1 i).1
  have hf := reach h30 ho hr0 (hc.fill hrg hW) (ae_of_all _ fun x => by unfold fill; split_ifs with h <;> simp [h]) hrel0
  obtain ⟨-, F₀, hF₀, e₀⟩ := hrel0
  obtain ⟨-, F₁, hF₁, e₁⟩ := hf
  refine ⟨hr.meas, fun L => if (entry L m).2.1 = .seed then pad (F₀ (L.take m)) else F₁ L, Measurable.ite
    (((measurable_fst.comp measurable_snd).comp (measurable_entry m)) measurableSet_seed)
    ((measurable_of_countable pad).comp (hF₀.comp (measurable_take m))) hF₁, ?_⟩
  filter_upwards [e₀, e₁] with x h0 h1
  have hZ : r.Z x = (snocRun (initRun r) l c).Z x := by
    have h2 := record_snoc d.b.U d.z (r.γ x) ((initRun r).s x) (r.s x (Fin.last m))
    rw [hsn] at h2
    rw [Z_snoc]; exact h2
  have hM : ∀ c' : Ω → RayCut, c' x = c x → Mr r x = Mr (snocRun (initRun r) l c') x := fun c' h =>
    mr_congr rfl fun i => Fin.lastCases (by rw [snoc_last, h]; exact ⟨rfl, rfl⟩) (fun i => by rw [snoc_s]; exact ⟨rfl, rfl⟩) i
  show _ = Mr r x
  have h2 : (entry (r.Z x) m).2.1 = c x := by rw [hZ, entry_snocZ]; rfl
  simp only [h2]
  by_cases h : c x = .seed
  · rw [ite_eq_left h, hM c rfl, mr_seed h, hZ, take_snocZ, h0]; rfl
  · have h3 : fill (initRun r) l W c x = c x := ite_eq_right h
    rw [ite_eq_right h, hM _ h3, hZ, show (snocRun (initRun r) l c).Z x = (snocRun (initRun r) l (fill (initRun r) l W c)).Z x by
      rw [Z_snoc, Z_snoc, h3], h1]
    rfl

end IGBlueprint.Lib.N30_4FinJoi
