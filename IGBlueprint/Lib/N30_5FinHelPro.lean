import IGBlueprint.Lib.N30_5FinHelRec
import IGBlueprint.Lib.N30_3FinTd

/-!
# Node 30.5, `RelHeld`: the proposed requests for a list of answers

`Ag r s x`: at `x` the schedule `s` has the first requests of `r`. `Ans r j`: the integers of the first requests.
`held_label`, `proposal`: on an event on which the schedule agrees with a held run and the integers are given, the
next label is read from the geometric record, and the next cut is decided by it.
`late`: an event which is read from the record of `r` and is null for one list is null for the other list. So the
time proposed for one list is not before the time of the request, also for the other list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinHel

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_3FinTd
  IGBlueprint.Lib.N30_4FinJoi

variable {n m k : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {r : SurveyRun d m Ω}

/-- The run with the rays of `r` and another schedule. -/
def wth (r : SurveyRun d m Ω) (s : Ω → Schedule n k) : SurveyRun d k Ω := ⟨r.h, r.γ, s⟩

/-- The schedule has the first requests of `r`, without the marks. -/
def Ag (r : SurveyRun d m Ω) (hk : k ≤ m) (s : Ω → Schedule n k) (x : Ω) : Prop :=
  ∀ i : Fin k, (s x i).label = (r.s x (Fin.castLE hk i)).label ∧ (s x i).atCut = (r.s x (Fin.castLE hk i)).atCut

/-- The integers of the first requests. -/
def Ans (r : SurveyRun d m Ω) (hk : k ≤ m) (x : Ω) : Fin k → ℤ := Jv d.b.U d.z (r.γ x) ((cutRun r hk).s x)

omit [MeasurableSpace Ω] in
theorem Ag.rec {hk : k ≤ m} {s : Ω → Schedule n k} {x : Ω} (h : Ag r hk s x) : (wth r s).Z x = (r.Z x).take k :=
  (run_congr (r := r) (ρ := cutRun r hk) (ρ' := wth r s) rfl h).1.trans (Z_cut hk x)

omit [MeasurableSpace Ω] in
theorem entry_Zj [NeZero n] (x : Ω) (j : Fin m) :
    entry (r.Z x) j = rep1 d.b.U d.z (r.γ x) .geometric 0 ⟨(r.s x j).label, (r.s x j).atCut, false⟩ := by
  have h := entry_record d.b.U d.z (r.γ x) (r.s x) .geometric j
  rw [rep1_geo_ref _ 0] at h
  rw [rep1_geometric_mark]
  exact h

omit [MeasurableSpace Ω] in
theorem R_cut [NeZero n] (hk : k ≤ m) (x : Ω) : Request.report d.b.U d.z (r.γ x) ((List.ofFn (r.s x)).take k) .all =
    toR ((r.Z x).take k, Ans r hk x) := by
  rw [← Z_cut hk x]
  exact (congrArg (fun L => Request.report d.b.U d.z (r.γ x) L .all) (ofFn_cut (r.s x) hk).symm).trans
    (toR_eq d.b.U d.z (r.γ x) ((cutRun r hk).s x)).symm

/-- **The next label of a held run**, for given integers. -/
theorem held_label [NeZero n] (hh : r.held P) (j : Fin m) : ∃ f : Reports n × (Fin j → ℤ) → Fin n × Bool, Measurable f ∧
    ∀ᵐ x ∂P, f ((r.Z x).take j, Ans r j.2.le x) = ((r.s x j).label, decide ((r.s x j).atCut = .seed)) := by
  obtain ⟨-, f, hf, hfe⟩ := (hh.1.2 j).2.1
  refine ⟨f ∘ toR, hf.comp measurable_toR, hfe.mono fun x hx => ?_⟩
  rw [Function.comp, ← R_cut]
  exact hx

/-- The time of a request of `r`. -/
def tj (r : SurveyRun d m Ω) (j : Fin m) (x : Ω) : EReal :=
  tm (around d.b.U (d.z (r.s x j).label)) (r.γ x (r.s x j).label) (r.s x j).atCut

/-- **The proposed cut.** On an event on which the older requests, the label and the integers are given, the time of
the request is equal to a time which is decided by the geometric record. -/
theorem proposal [NeZero n] (hs : d.samples P r.h r.γ) (hh : r.held P) (j : Fin m) {s : Ω → Schedule n j}
    {l : Ω → Fin n} (hZ : AEMeasurable (wth r s).Z P) (hl : AEMeasurable l P) (E : Set Ω) (v : Fin j → ℤ)
    (hE : ∀ᵐ x ∂P, x ∈ E → Ag r j.2.le s x ∧ Ans r j.2.le x = v ∧ l x = (r.s x j).label ∧ (r.s x j).atCut ≠ .seed) :
    ∃ T : Ω → EReal, (∀ t : ℝ, Rd P (snocRun (wth r s) l fun _ => .cut t).Z {x | T x ≤ t}) ∧
      (∀ᵐ x ∂P, x ∈ E → T x = tj r j x) ∧ ∀ᵐ x ∂P, ⊥ < T x := by
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hrg := (N30_2FinG.ae_rays hs).2
  choose C hC hCe using fun t => known_iff.1 (hh.2 j t)
  let G : ℝ → Set (Reports n) := fun t => (fun M : Reports n => (toR (M.take j, v), [entry M j])) ⁻¹' C t
  have hG : ∀ t, MeasurableSet (G t) := fun t => by
    refine (Measurable.prodMk (measurable_toR.comp ((measurable_take _).prodMk measurable_const)) ?_) (hC t)
    refine measurable_list_of fun i => ?_
    rcases i with _ | i
    · exact measurable_some'.comp (measurable_entry j)
    · exact measurable_const
  have hGe : ∀ t : ℝ, ∀ᵐ x ∂P, x ∈ E → ((snocRun (wth r s) l fun _ => .cut t).Z x ∈ G t ↔ tj r j x ≤ t) := fun t => by
    filter_upwards [hE, hCe t, hrg] with x h1 h2 h3 hx
    obtain ⟨g1, g2, g3, g4⟩ := h1 hx
    refine Iff.trans ?_ ((h2.symm).trans (byTime_tm (h3 _) _ t))
    show (toR (((snocRun (wth r s) l fun _ => .cut t).Z x).take j, v),
      [entry ((snocRun (wth r s) l fun _ => .cut t).Z x) j]) ∈ C t ↔ _
    rw [take_snocZ, entry_snocZ, g1.rec, ← g2, ← R_cut, g3, report_geometric]
    rfl
  have hX : ∀ t : ℝ, AEMeasurable (snocRun (wth r s) l fun _ => .cut t).Z P := fun t =>
    aem_rec (r := wth r s) hs hZ hl aemeasurable_const
  have h0 : ∀ᵐ x ∂P, x ∈ E → ⊥ < tj r j x := hE.mono fun x h1 hx => bot_lt_tm _ (h1 hx).2.2.2
  exact exists_stop (Z := fun t => (snocRun (wth r s) l fun _ => .cut t).Z) hX
    (fun a b hab A h => rec_mono (r := wth r s) hrg hab h) E (tj r j)
    (fun t => (snocRun (wth r s) l fun _ => .cut t).Z ⁻¹' G t) (fun t => Rd.pre (hG t)) hGe h0

/-- The entries whose cut is after the time `q`. -/
def Aft (U : Window) (z : Fin n → ℂ) (q : ℝ) : Set (Entry n) :=
  {e | e.2.1 = .full}ᶜ ∩ {e | e.2.1 = .seed}ᶜ ∩ {e | q < tcv e.2.1} ∪
    {e | e.2.1 = .full} ∩ (fun e => ct U z (q, e)) ⁻¹' (Dd U z)ᶜ

theorem measurableSet_Aft (U : Window) (z : Fin n → ℂ) (q : ℝ) : MeasurableSet (Aft U z q) := by
  have hc : Measurable fun e : Entry n => e.2.1 := measurable_fst.comp measurable_snd
  have hf : MeasurableSet {e : Entry n | e.2.1 = .full} := hc measurableSet_fullCut
  have h0 : MeasurableSet {e : Entry n | e.2.1 = .seed} := hc measurableSet_seed
  exact ((hf.compl.inter h0.compl).inter (measurableSet_lt measurable_const (measurable_tcv.comp hc))).union
    (hf.inter (((measurable_ct U z).comp (measurable_const.prodMk measurable_id)) (measurableSet_Dd U z).compl))

theorem mem_Aft {p : Seed} {U : Window} {z : Fin n → ℂ} {γ : Fin n → Ray} {i : Fin n}
    (hN : ∀ i, Rg p (around U (z i)) (γ i)) (q : ℝ) (c : RayCut) (h0 : c ≠ .seed) :
    rep1 U z γ .geometric 0 ⟨i, c, false⟩ ∈ Aft U z q ↔ (q : EReal) < tm (around U (z i)) (γ i) c := by
  have h1 : (rep1 U z γ .geometric 0 ⟨i, c, false⟩).2.1 = c := rfl
  unfold Aft
  simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_preimage, h1]
  cases c with
  | seed => exact absurd rfl h0
  | cut s => simp [tm, tcv]
  | full =>
    rw [ct_any hN h0 (Or.inr rfl) false false, mem_Dd hN]
    simp [tm]

/-- **The time proposed for one list is not before the time of the request**, also for another list. -/
theorem late [NeZero n] (hs : d.samples P r.h r.γ) (j : Fin m) {s : Ω → Schedule n j} {l : Ω → Fin n} {T : Ω → EReal}
    (hT : ∀ t : ℝ, Rd P (snocRun (wth r s) l fun _ => .cut t).Z {x | T x ≤ t}) {A A' : Set Ω} (hA : A ⊆ A')
    {W : Set (Reports n)} (hW : MeasurableSet W)
    (hu : ∀ B, MeasurableSet B → (∀ᵐ x ∂P, x ∈ A → r.Z x ∉ B) → ∀ᵐ x ∂P, r.Z x ∈ W → r.Z x ∉ B)
    (hag : ∀ᵐ x ∂P, x ∈ A' → r.Z x ∈ W → Ag r j.2.le s x ∧ l x = (r.s x j).label)
    (hTA : ∀ᵐ x ∂P, x ∈ A → r.Z x ∈ W → (r.s x j).atCut ≠ .seed → T x = tj r j x) :
    ∀ᵐ x ∂P, x ∈ A' → r.Z x ∈ W → (r.s x j).atCut ≠ .seed → tj r j x ≤ T x := by
  have hrg := (N30_2FinG.ae_rays hs).2
  choose C hC hCe using fun q : ℚ => hT q
  let S : ℚ → Set (Reports n) := fun q => W ∩ ((fun L => entry L j) ⁻¹' {e | e.2.1 = .seed}ᶜ ∩
    ((fun L => entry L j) ⁻¹' Aft d.b.U d.z q ∩ (fun L => L.take j ++ [ct d.b.U d.z ((q : ℝ), entry L j)]) ⁻¹' C q))
  have hS : ∀ q, MeasurableSet (S q) := fun q => by
    have he : Measurable fun L : Reports n => entry L j := measurable_entry _
    have hc : Measurable fun e : Entry n => e.2.1 := measurable_fst.comp measurable_snd
    exact hW.inter ((he (hc measurableSet_seed).compl).inter ((he (measurableSet_Aft _ _ _)).inter
      ((measurable_append (measurable_take _) ((measurable_ct _ _).comp (measurable_const.prodMk he))) (hC q))))
  -- the meaning of the events
  have hm : ∀ᵐ x ∂P, x ∈ A' → r.Z x ∈ W → (r.s x j).atCut ≠ .seed → ∀ q : ℚ,
      r.Z x ∈ S q ↔ ((q : ℝ) : EReal) < tj r j x ∧ T x ≤ ((q : ℝ) : EReal) := by
    filter_upwards [hrg, hag, ae_all_iff.2 hCe] with x h1 h2 h3 hx hw h0 q
    obtain ⟨g1, g2⟩ := h2 hx hw
    have e1 := entry_Zj (r := r) x j
    have h4 : r.Z x ∈ S q ↔ ((q : ℝ) : EReal) < tj r j x ∧
        (r.Z x).take j ++ [ct d.b.U d.z ((q : ℝ), entry (r.Z x) j)] ∈ C q := by
      constructor
      · rintro ⟨-, -, h5, h6⟩
        refine ⟨?_, h6⟩
        rw [mem_preimage, e1, mem_Aft h1 _ _ h0] at h5
        exact h5
      · rintro ⟨h5, h6⟩
        refine ⟨hw, ?_, ?_, h6⟩
        · rw [mem_preimage, e1]; exact h0
        · rw [mem_preimage, e1, mem_Aft h1 _ _ h0]; exact h5
    rw [h4]
    refine and_congr_right fun h5 => ?_
    refine Iff.trans ?_ (h3 q).symm
    rw [Z_snoc, g1.rec, e1, ct_any h1 h0 (Or.inl h5.le) false false, g2]
    rfl
  have hn : ∀ q, ∀ᵐ x ∂P, r.Z x ∈ W → r.Z x ∉ S q := fun q => hu _ (hS q) (by
    filter_upwards [hm, hTA] with x h1 h2 hx h3
    have h0 : (r.s x j).atCut ≠ .seed := by
      have h4 := h3.2.1
      rw [mem_preimage, entry_Zj] at h4
      exact h4
    obtain ⟨h4, h5⟩ := (h1 (hA hx) h3.1 h0 q).1 h3
    rw [h2 hx h3.1 h0] at h5
    exact absurd h4 (not_lt.2 h5))
  filter_upwards [hm, ae_all_iff.2 hn] with x h1 h2 hx hw h0
  by_contra hlt
  obtain ⟨q, h3, h4⟩ := EReal.lt_iff_exists_rat_btwn.1 (not_le.1 hlt)
  exact h2 q hw ((h1 hx hw h0 q).2 ⟨h4, h3.le⟩)

end IGBlueprint.Lib.N30_5FinHel
