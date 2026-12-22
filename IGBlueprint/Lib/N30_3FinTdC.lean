import IGBlueprint.Lib.N30_3FinTdB

/-!
# Node 30.3, `TiltDown`: one more request

The last request is prolonged by successive exits of windows on which one plate is flat. At such a step
the plate stays a plate, so the integrals of the weights do not change (`step_eq`). If the full request
has a plate, then it is reached after finitely many steps, and this is read from the truncated record.
So the integral for the full request is at most the integral without it (`one_req`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3FinTd

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv LQGMetric
  LQGMetric.MarkovHarm LQGMetric.MarkovZB

theorem lint_split {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : Set Ω} (f : Ω → ℝ≥0∞) (A : Set Ω)
    (hB : NullMeasurableSet B P) : ∫⁻ x in A ∩ B, f x ∂P + ∫⁻ x in A \ B, f x ∂P = ∫⁻ x in A, f x ∂P := by
  rw [← lintegral_add_measure, Measure.restrict_inter_add_sdiff₀ _ hB]

/-- The truncated cut is the cut if it is strictly before a used exit. -/
theorem tr_eq_self {g : ℕ → Prop} {e : ℕ → ℝ} {c : RayCut} {q q' : ℕ} (hf : c ≠ .full) (hq : q' < q)
    (hg : g q') (h : tr g e c q = .seed ∨ tcv (tr g e c q) < e q') : tr g e c q = c := by
  by_cases hc : c = .seed
  · rw [hc]; exact tr_seed_iff.2 (Or.inl rfl)
  have h1 : tr g e c q ≠ .seed := fun h1 => (tr_seed_iff.1 h1).elim hc fun h2 => h2 q' hq hg
  have h2 := h.resolve_left h1
  have h3 := tr_bef_iff.1 (Or.inr le_rfl : Bef (tr g e c q) (tcv (tr g e c q))) q' hq hg
  have h4 := (h3.resolve_right (not_le.2 h2)).resolve_left hc
  have h5 := le_antisymm (tr_le h1) h4
  have h6 := tr_ne_full g e c q
  generalize tr g e c q = c' at h1 h5 h6
  cases c' with
  | seed => exact absurd rfl h1
  | full => exact absurd rfl h6
  | cut a =>
    cases c with
    | seed => exact absurd rfl hc
    | full => exact absurd rfl hf
    | cut b => exact congrArg RayCut.cut h5

variable {n m k : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω}
  {ρ : SurveyRun d k Ω} {l : Ω → Fin n} {c : Ω → RayCut} {A : Set Ω}

section Read

variable [NeZero n]

omit [NeZero n] in
theorem rd_old (hA : Rd P ρ.Z A) : Rd P (snocRun ρ l c).Z A :=
  hA.comp (N25_1Fin.measurable_take k) (ae_of_all _ fun x => by rw [Z_snoc, take_Z])

/-- Whether the last cut is before an exit is read from the record. -/
theorem rd_in {W : ℕ → Fin n → Window} (hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (ρ.γ x i))
    (hW : ∀ q i, exitWindow (W q i) (around d.b.U (d.z i))) (hf : ∀ᵐ x ∂P, c x ≠ .full) (q : ℕ) :
    Rd P (snocRun ρ l c).Z
      {x | c x = .seed ∨ tcv (c x) < ex d.b.U d.z W (ρ.γ x) (l x) q} := by
  have hm := measurable_entry (α := Entry n) k
  refine ⟨{L | (entry L k).2.1 = .seed} ∪ {L | entry L k ∈ OutE d.b.U d.z W q}ᶜ,
    (((measurable_fst.comp measurable_snd).comp hm) measurableSet_seed).union
      (hm (measurableSet_OutE d.b.U d.z W q)).compl, ?_⟩
  filter_upwards [hrg, hf] with x h1 h2
  refine (before_iff (b := false) h1 hW q h2).trans ?_
  show _ ↔ (entry ((snocRun ρ l c).Z x) k).2.1 = .seed ∨
    entry ((snocRun ρ l c).Z x) k ∉ OutE d.b.U d.z W q
  rw [Z_snoc, entry_Z]

end Read

variable {v : ℕ → zsSub (d.b.U : Set ℂ)} {a : Charges m} {D : ℕ → Ω → ℝ≥0∞}
  {S : ∀ {m' : ℕ}, SurveyRun d m' Ω → Reports n → ℝ≥0∞}

/-- **One more request**: the integral of the weight goes down. -/
theorem Wt.one_req (H : Wt P r v a D S) (h : Ext P r ρ) (h' : Ext P r (snocRun ρ l c)) (hA : Rd P ρ.Z A) :
    ∫⁻ x in A, S (snocRun ρ l c) ((snocRun ρ l c).Z x) ∂P ≤ ∫⁻ x in A, S ρ (ρ.Z x) ∂P := by
  have hP : IsProbabilityMeasure P := H.smp.2.2.2.2.1
  obtain ⟨x₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : NeZero n := ⟨fun h => (h ▸ l x₀).elim0⟩
  have hzU : ∀ i, d.z i ∈ points d.b.U := fun i => (H.smp.2.2.2.2.2.2.1 i).1
  have hrg := ae_rg H.smp h
  have hfc : ∀ᵐ x ∂P, c x ≠ .full := h'.cpt.mono fun x hx => by
    have h1 := hx (Fin.last k); rwa [snoc_last] at h1
  have hvc : ∀ᵐ x ∂P, (c x).valid (around d.b.U (d.z (l x))) (ρ.γ x (l x)) := (ae_val h').mono fun x hx => by
    have h1 := hx (Fin.last k); rw [snoc_last] at h1; exact h1
  have hlc : ∀ᵐ x ∂P, c x ≠ .seed → ∃ i, r.active x i ∧ l x = (r.s x i).label := h'.lab.mono fun x hx => by
    have h1 := hx (Fin.last k); unfold SurveyRun.active at h1; rw [snoc_last] at h1; exact h1
  -- windows and events
  choose W hW hWc hWe using fun j => exists_fw (H.flat j) hzU
  have hHit : ∀ {k' : ℕ} (r' : SurveyRun d k' Ω), Ext P r r' → ∀ j, Rd P r'.Z (Hit r r' (v j).1 a) :=
    fun r' hr' j => rd_hit H.smp hr' (H.flat j)
  choose C hC hCe using hHit ρ h
  let W' : ℕ → Fin n → Window := fun q => W q.unpair.1 q.unpair.2
  let G : ℕ → Fin n → Set (Reports n) := fun q _ => C q.unpair.1
  have hW' : ∀ q i, exitWindow (W' q i) (around d.b.U (d.z i)) := fun q i => hW _ _ _
  have hG : ∀ q i, MeasurableSet (G q i) := fun q _ => hC _
  let e : Ω → ℕ → ℝ := fun x => ex d.b.U d.z W' (ρ.γ x) (l x)
  let cq : ℕ → Ω → RayCut := fun q => cu ρ l W' G c q
  let R : ℕ → SurveyRun d (k + 1) Ω := fun q => snocRun ρ l (cq q)
  have hcf : ∀ q x, cq q x ≠ .full := fun q x => tr_ne_full _ _ _ _
  have hE : ∀ q, Ext P r (R q) := fun q => ext_snoc h (geometric_tr hrg hW' hG hfc h'.geo q)
    (ae_of_all _ (hcf q)) (hlc.mono fun x hx hc => hx fun h1 => hc (tr_seed_iff.2 (Or.inl h1)))
  have hvq : ∀ᵐ x ∂P, ∀ q, (cq q x).valid (around d.b.U (d.z (l x))) (ρ.γ x (l x)) := by
    filter_upwards [hfc, hvc] with x h1 h2 q using valid_tr h1 h2
  have hrec : ∀ q, Recovers P (R (q + 1)).Z (R q).Z := fun q => by
    have h1 := recovers_tr (c := cq (q + 1)) hrg hW' hG (ae_of_all _ (hcf _)) (Ext.aemZ (hE (q + 1))) q
    have h2 : cu ρ l W' G (cq (q + 1)) q = cq q := funext fun x => tr_tr
    rwa [h2] at h1
  have hgd : ∀ᵐ x ∂P, ∀ q, x ∈ Hit r ρ (v q.unpair.1).1 a ↔ gd G (ρ.Z x) (l x) q :=
    ae_all_iff.2 fun q => hCe _
  have hpos := ae_pos H.pos h
  -- a request before the exit of a window has the plate of the window
  have hin : ∀ᵐ x ∂P, ∀ q (c' : RayCut), c' ≠ .full → c'.valid (around d.b.U (d.z (l x))) (ρ.γ x (l x)) →
      (c' = .seed ∨ tcv c' < e x q) →
        c'.pointsSeen d.b.U (d.z (l x)) (ρ.γ x (l x)) ⊆ Flat (v q.unpair.1).1 := by
    filter_upwards [hrg] with x h1 q c' h2 h3 h4
    exact (hWe q.unpair.1 d.p (ρ.γ x) h1 (l x) c' h2 h3).2 ⟨q.unpair.2, h4⟩
  -- the steps
  let I : ℕ → ℝ≥0∞ := fun q => ∫⁻ x in A, S (R q) ((R q).Z x) ∂P
  have hstep : ∀ q, I (q + 1) = I q := fun q => by
    let B : Set Ω := {x | x ∈ Hit r ρ (v q.unpair.1).1 a} ∩ {x | cq q x = .seed ∨ tcv (cq q x) < e x q}
    have hB : Rd P (R q).Z B := (rd_old (hHit ρ h _)).inter (rd_in hrg hW' (ae_of_all _ (hcf q)) q)
    have hB' : Rd P (R (q + 1)).Z B := hB.recovers (hrec q)
    have hAq : Rd P (R q).Z A := rd_old hA
    have hAq' : Rd P (R (q + 1)).Z A := rd_old hA
    have hBn := hB.null (Ext.aemZ (hE q))
    show ∫⁻ x in A, _ ∂P = ∫⁻ x in A, _ ∂P
    rw [← lint_split _ A hBn, ← lint_split (fun x => S (R q) ((R q).Z x)) A hBn]
    congr 1
    · rw [H.on_hit (hE (q + 1)) (hAq'.inter hB') q.unpair.1, H.on_hit (hE q) (hAq.inter hB) q.unpair.1]
      · filter_upwards [hpos, hin, hvq] with x h1 h2 h3 hx
        obtain ⟨-, h4, h5⟩ := hx
        exact (hit_snoc h1).2 ⟨h4, h2 q _ (hcf q x) (h3 q) h5⟩
      · filter_upwards [hpos, hrg, hvq, hgd] with x h1 h2 h3 h6 hx
        obtain ⟨-, h4, h5⟩ := hx
        refine (hit_snoc h1).2 ⟨h4, ?_⟩
        have h7 : Bef (cq (q + 1) x) (e x q) := tr_bef_iff.2 fun i hi hi' => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h8 | rfl
          · exact tr_bef_iff.1 (h5.imp_right le_of_lt : Bef (cq q x) (e x q)) i h8 hi'
          · exact Or.inr le_rfl
        have h8 := h3 (q + 1)
        have h9 := hcf (q + 1) x
        show (cq (q + 1) x).pointsSeen _ _ _ ⊆ _
        generalize cq (q + 1) x = c' at h7 h8 h9
        refine Subset.trans ?_ (hWc q.unpair.1 q.unpair.2 (l x))
        cases c' with
        | full => exact absurd rfl h9
        | seed =>
          rintro _ rfl
          exact ⟨0, subset_closure (hW' q (l x)).1, zero_add _⟩
        | cut s => exact seen_sub_closure (h2 _) (hW' q (l x)) h8 (h7.resolve_left (by simp))
    · have hAB := hAq.inter hB.compl
      have hAB' := hAq'.inter hB'.compl
      refine H.int_same (hE (q + 1)) (hE q) hAB' hAB (hHit _ (hE _)) (hHit _ (hE _)) ?_
      filter_upwards [hpos, hgd] with x h1 h2 hx j
      have h3 := hx.2
      have h4 : cq (q + 1) x = cq q x := by
        by_cases h5 : gd G (ρ.Z x) (l x) q
        · have h6 := not_or.1 fun h7 => h3 ⟨(h2 q).2 h5, h7⟩
          exact tr_succ_late h6.1 (not_lt.1 h6.2)
        · exact tr_succ_neg h5
      rw [hit_snoc h1, hit_snoc h1, h4]
  have hI : ∀ q, I q = ∫⁻ x in A, S ρ (ρ.Z x) ∂P := fun q => by
    induction q with
    | succ q ih => rw [hstep, ih]
    | zero =>
      refine H.int_same (hE 0) h (rd_old hA) hA (hHit _ (hE 0)) (hHit ρ h) ?_
      filter_upwards [hpos] with x h1 _ j
      have h2 : cq 0 x = .seed := tr_seed_iff.2 (Or.inr fun i hi => absurd hi (Nat.not_lt_zero i))
      rw [hit_snoc h1, h2]
      exact and_iff_left (singleton_subset_iff.2 (H.flat j (l x)))
  -- the events on which the full request is reached
  let E : ℕ → Set Ω := fun q => ⋃ q' : {q' // q' < q}, {x | x ∈ Hit r ρ (v (q' : ℕ).unpair.1).1 a} ∩
    {x | c x = .seed ∨ tcv (c x) < e x q'}
  have hE1 : ∀ q, Rd P (snocRun ρ l c).Z (E q) := fun q => Rd.iUnion fun q' =>
    (rd_old (hHit ρ h _)).inter (rd_in hrg hW' hfc q')
  have hEc : ∀ᵐ x ∂P, ∀ q, x ∈ E q → cq q x = c x := by
    filter_upwards [hfc, hgd] with x h1 h2 q hx
    obtain ⟨⟨q', hq'⟩, h3, h4⟩ := mem_iUnion.1 hx
    exact tr_full h1 ((h2 q').1 h3) (h4.imp_right le_of_lt) hq'
  have hE2 : ∀ q, Rd P (R q).Z (E q) := fun q => by
    have h1 : Rd P (R q).Z (⋃ q' : {q' // q' < q}, {x | x ∈ Hit r ρ (v (q' : ℕ).unpair.1).1 a} ∩
        {x | cq q x = .seed ∨ tcv (cq q x) < e x q'}) := Rd.iUnion fun q' =>
      (rd_old (hHit ρ h _)).inter (rd_in hrg hW' (ae_of_all _ (hcf q)) q')
    refine h1.congr ?_
    filter_upwards [hfc, hgd, hEc] with x h2 h3 h4
    constructor
    · intro hx
      obtain ⟨⟨q', hq'⟩, h5, h6⟩ := mem_iUnion.1 hx
      have h7 : cq q x = c x := tr_eq_self h2 hq' ((h3 q').1 h5) h6
      exact mem_iUnion.2 ⟨⟨q', hq'⟩, h5, h6.imp (fun h => h7.symm.trans h) fun h => h7 ▸ h⟩
    · intro hx
      have h7 := h4 q hx
      obtain ⟨⟨q', hq'⟩, h5, h6⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨⟨q', hq'⟩, h5, h6.imp (fun h => h7.trans h) fun h => h7.symm ▸ h⟩
  have hmono : Monotone E := fun p q hpq => iUnion_subset fun q' =>
    subset_iUnion_of_subset ⟨q', lt_of_lt_of_le q'.2 hpq⟩ Subset.rfl
  let f : Ω → ℝ≥0∞ := fun x => S (snocRun ρ l c) ((snocRun ρ l c).Z x)
  have hf : AEMeasurable f P := H.aem h'
  have hEn : ∀ q, NullMeasurableSet (E q) P := fun q => (hE1 q).null (Ext.aemZ h')
  have hsup : ∀ᵐ x ∂P, f x = ⨆ q, (E q).indicator f x := by
    filter_upwards [H.off _ h', hpos, hrg, hfc, hvc] with x h1 h2 h3 h4 h5
    by_cases hx : ∃ q, x ∈ E q
    · obtain ⟨q, hq⟩ := hx
      refine le_antisymm ?_ (iSup_le fun q => indicator_le_self _ _ _)
      refine le_trans ?_ (le_iSup _ q)
      rw [indicator_of_mem hq]
    · have h6 : f x = 0 := h1 fun j hj => hx (by
        obtain ⟨h7, h8⟩ := (hit_snoc h2).1 hj
        obtain ⟨i, hi⟩ := (hWe j d.p (ρ.γ x) h3 (l x) (c x) h4 h5).1 h8
        refine ⟨Nat.pair j i + 1, mem_iUnion.2 ⟨⟨Nat.pair j i, Nat.lt_succ_self _⟩, ?_, ?_⟩⟩
        · show x ∈ Hit r ρ (v (Nat.pair j i).unpair.1).1 a
          rw [Nat.unpair_pair]; exact h7
        · show c x = .seed ∨ tcv (c x) < xt _ (W (Nat.pair j i).unpair.1 (Nat.pair j i).unpair.2 (l x)) _
          rw [Nat.unpair_pair]; exact hi)
      rw [h6]
      refine (le_antisymm (iSup_le fun q => ?_) (zero_le)).symm
      rw [indicator_of_notMem fun h => hx ⟨q, h⟩]
  calc ∫⁻ x in A, f x ∂P = ∫⁻ x in A, ⨆ q, (E q).indicator f x ∂P :=
        lintegral_congr_ae (ae_restrict_of_ae hsup)
    _ = ⨆ q, ∫⁻ x in A, (E q).indicator f x ∂P := by
        refine lintegral_iSup' (fun q => (hf.indicator₀ (hEn q)).mono_measure Measure.restrict_le_self)
          (ae_of_all _ fun x p q hpq => ?_)
        exact indicator_le_indicator_of_subset (hmono hpq) (fun _ => zero_le) x
    _ ≤ ∫⁻ x in A, S ρ (ρ.Z x) ∂P := by
        refine iSup_le fun q => ?_
        have hEr : NullMeasurableSet (E q) (P.restrict A) :=
          (hEn q).mono_ac Measure.restrict_le_self.absolutelyContinuous
        rw [lintegral_indicator₀ hEr, Measure.restrict_restrict₀ hEr, inter_comm]
        have h1 : ∫⁻ x in A ∩ E q, f x ∂P = ∫⁻ x in A ∩ E q, S (R q) ((R q).Z x) ∂P := by
          refine H.int_same h' (hE q) ((rd_old hA).inter (hE1 q)) ((rd_old hA).inter (hE2 q))
            (hHit _ h') (hHit _ (hE q)) ?_
          filter_upwards [hpos, hEc] with x h2 h3 hx j
          have h4 := hx.2
          rw [hit_snoc h2, hit_snoc h2, h3 q h4]
        rw [h1]
        exact (lintegral_mono_set inter_subset_left).trans (hI q).le

end IGBlueprint.Lib.N30_3FinTd
