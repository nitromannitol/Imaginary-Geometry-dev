import IGBlueprint.Lib.N30_5FinHelPro
import IGBlueprint.Lib.N30_2FinA1Law

/-!
# Node 30.5, `RelHeld`: one more request of the geometric run for two lists

`step`: a geometric schedule which agrees with the first requests of a held run on two events `A`, `B` (two lists of
answers), over the records `W` which are possible for both lists, has one more such request. The label is read with
the first list, and the cut is the earlier one of the two proposed cuts.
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

/-- **One more request**, with a label and a seed read from the record and a cut decided by it. -/
theorem geo_ctm [NeZero n] {ρ : SurveyRun d k Ω} (hs : d.samples P ρ.h ρ.γ) (hg : ρ.geometric P)
    {g : Reports n → Fin n × Bool} (hm : Measurable g) {T : Ω → EReal} (hT0 : ∀ᵐ x ∂P, ⊥ < T x)
    (hT : ∀ t : ℝ, Rd P (snocRun ρ (fun x => (g (ρ.Z x)).1) fun _ => .cut t).Z {x | T x ≤ t}) :
    (snocRun ρ (fun x => (g (ρ.Z x)).1) fun x => ctm (g (ρ.Z x)).2
      (life (around d.b.U (d.z (g (ρ.Z x)).1)) (ρ.γ x (g (ρ.Z x)).1)) (T x)).geometric P := by
  have hrg := (N30_2FinG.ae_rays hs).2
  have hZ : AEMeasurable ρ.Z P := aemeasurable_record_geometric hg
  set l : Ω → Fin n := fun x => (g (ρ.Z x)).1 with hl
  set ζ : Ω → EReal := fun x => life (around d.b.U (d.z (l x))) (ρ.γ x (l x)) with hζ
  set c : Ω → RayCut := fun x => ctm (g (ρ.Z x)).2 (ζ x) (T x) with hc
  have hlm : AEMeasurable l P := (measurable_fst.comp hm).comp_aemeasurable hZ
  have hσm : AEMeasurable (fun x => (g (ρ.Z x)).2) P := (measurable_snd.comp hm).comp_aemeasurable hZ
  have hX : ∀ t : ℝ, AEMeasurable (snocRun ρ l fun _ => .cut t).Z P := fun t => aem_rec hs hZ hlm aemeasurable_const
  have hζm : AEMeasurable ζ P := aem_time fun t => (rd_dead hrg t).null (hX t)
  have hTm : AEMeasurable T P := aem_time fun t => (hT t).null (hX t)
  have hcm : AEMeasurable c P := aem_ctm hσm hζm hTm
  refine adapted_snoc.2 ⟨aemeasurable_pi_iff.2 fun j => ?_, hg.2, ?_, ⟨hZ, g, hm, ae_of_all _ fun x => ?_⟩,
    ⟨?_, fun _ => false, measurable_const, ae_of_all _ fun _ => rfl⟩, fun t => ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · refine ((measurable_mk false).comp_aemeasurable (hlm.prodMk hcm)).congr (ae_of_all _ fun x => ?_)
      exact (Fin.snoc_last (α := fun _ => Request n) _ _).symm
    · exact (aemeasurable_pi_iff.1 hg.1 j).congr (ae_of_all _ fun x =>
        (Fin.snoc_castSucc (α := fun _ => Request n) _ _ _).symm)
  · filter_upwards [hrg, hT0] with x h1 h2
    exact ctm_valid (h1 _) h2
  · refine Prod.ext rfl ?_
    show (g (ρ.Z x)).2 = decide (c x = .seed)
    have h1 : c x = .seed ↔ (g (ρ.Z x)).2 = true := ctm_seed
    by_cases h2 : (g (ρ.Z x)).2 = true
    · rw [h2, decide_eq_true (h1.2 h2)]
    · rw [decide_eq_false fun h => h2 (h1.1 h), Bool.eq_false_iff.2 h2]
  · refine (aem_rec hs hZ hlm hcm).congr (ae_of_all _ fun x => ?_)
    show (snocRun ρ l c).Z x = Request.report d.b.U d.z (ρ.γ x) (List.ofFn (ρ.s x) ++ [⟨l x, c x, true⟩]) .geometric
    rw [Z_snoc, report_snoc]
    rfl
  · have h1 : Rd P ρ.Z {x | (g (ρ.Z x)).2 = true} := Rd.pre (Z := ρ.Z) ((measurable_snd.comp hm) (measurableSet_singleton true))
    obtain ⟨C, hC, hCe⟩ := rd_union (rd_older (l := l) h1 fun _ => .cut t) (rd_union (hT t) (rd_dead (l := l) hrg t))
    refine known_iff.2 ⟨C, hC, ?_⟩
    filter_upwards [hrg, hT0, hCe] with x h2 h3 h4
    refine (ctm_byTime (h2 _) h3 t).trans (h4.trans (by rw [← now_eq x t true]; rfl))

/-- **One more request of the run for two lists of answers.** -/
theorem step [NeZero n] (hs : d.samples P r.h r.γ) (hh : r.held P) (j : Fin m) {A B : Set Ω} {v w : Fin j → ℤ}
    (hv : ∀ x ∈ A, Ans r j.2.le x = v) (hw : ∀ x ∈ B, Ans r j.2.le x = w) {W : Set (Reports n)} (hW : MeasurableSet W)
    (hA : ∀ S, MeasurableSet S → (∀ᵐ x ∂P, x ∈ A → r.Z x ∉ S) → ∀ᵐ x ∂P, r.Z x ∈ W → r.Z x ∉ S)
    (hB : ∀ S, MeasurableSet S → (∀ᵐ x ∂P, x ∈ B → r.Z x ∉ S) → ∀ᵐ x ∂P, r.Z x ∈ W → r.Z x ∉ S)
    {s : Ω → Schedule n j} (hg : (wth r s).geometric P)
    (hag : ∀ᵐ x ∂P, x ∈ A ∪ B → r.Z x ∈ W → Ag r j.2.le s x) :
    ∃ s' : Ω → Schedule n (j + 1), (wth r s').geometric P ∧
      ∀ᵐ x ∂P, x ∈ A ∪ B → r.Z x ∈ W → Ag r (Nat.succ_le_of_lt j.2) s' x := by
  have hrg := (N30_2FinG.ae_rays hs).2
  have hZ : AEMeasurable (wth r s).Z P := aemeasurable_record_geometric hg
  obtain ⟨f, hf, hfe⟩ := held_label hh j
  let g : Reports n → Fin n × Bool := fun L => f (L, v)
  have hm : Measurable g := hf.comp (measurable_id.prodMk measurable_const)
  let l : Ω → Fin n := fun x => (g ((wth r s).Z x)).1
  have hl : AEMeasurable l P := (measurable_fst.comp hm).comp_aemeasurable hZ
  -- the label and the seed
  have h1 : ∀ᵐ x ∂P, r.Z x ∈ W → g ((r.Z x).take j) = ((r.s x j).label, decide ((r.s x j).atCut = .seed)) := by
    have he : Measurable fun L : Reports n => entry L j := measurable_entry _
    have hS : MeasurableSet {L : Reports n | g (L.take j) = ((entry L j).1, decide ((entry L j).2.1 = .seed))} :=
      measurableSet_setOfPred.2 (N30_2FinA1.meas_eq (hm.comp (measurable_take _)) ((measurable_fst.comp he).prodMk
        (N30_2FinA1.meas_flag ((measurable_fst.comp measurable_snd).comp he))))
    have h2 := hA _ hS.compl (by
      filter_upwards [hfe] with x hx hxA
      refine not_not.2 ?_
      show f ((r.Z x).take j, v) = _
      rw [← hv x hxA, hx, entry_Zj]; rfl)
    filter_upwards [h2] with x hx hw
    have h3 := not_not.1 (hx hw)
    change g ((r.Z x).take j) = ((entry (r.Z x) j).1, decide ((entry (r.Z x) j).2.1 = .seed)) at h3
    rw [h3, entry_Zj]; rfl
  have h2 : ∀ᵐ x ∂P, x ∈ A ∪ B → r.Z x ∈ W → l x = (r.s x j).label ∧
      (g ((wth r s).Z x)).2 = decide ((r.s x j).atCut = .seed) := by
    filter_upwards [h1, hag] with x h3 h4 hx hw
    have h5 := h3 hw
    rw [← (h4 hx hw).rec] at h5
    exact ⟨congrArg Prod.fst h5, congrArg Prod.snd h5⟩
  -- the two times
  obtain ⟨T₁, a1, a2, a3⟩ := proposal hs hh j hZ hl {x | x ∈ A ∧ r.Z x ∈ W ∧ (r.s x j).atCut ≠ .seed} v (by
    filter_upwards [hag, h2] with x h3 h4 hx
    exact ⟨h3 (Or.inl hx.1) hx.2.1, hv x hx.1, (h4 (Or.inl hx.1) hx.2.1).1, hx.2.2⟩)
  obtain ⟨T₂, b1, b2, b3⟩ := proposal hs hh j hZ hl {x | x ∈ B ∧ r.Z x ∈ W ∧ (r.s x j).atCut ≠ .seed} w (by
    filter_upwards [hag, h2] with x h3 h4 hx
    exact ⟨h3 (Or.inr hx.1) hx.2.1, hw x hx.1, (h4 (Or.inr hx.1) hx.2.1).1, hx.2.2⟩)
  have h3 : ∀ᵐ x ∂P, x ∈ A ∪ B → r.Z x ∈ W → Ag r j.2.le s x ∧ l x = (r.s x j).label := by
    filter_upwards [hag, h2] with x h4 h5 hx hw using ⟨h4 hx hw, (h5 hx hw).1⟩
  have a4 : ∀ᵐ x ∂P, x ∈ A → r.Z x ∈ W → (r.s x j).atCut ≠ .seed → T₁ x = tj r j x :=
    a2.mono fun x hx e1 e2 e3 => hx ⟨e1, e2, e3⟩
  have b4 : ∀ᵐ x ∂P, x ∈ B → r.Z x ∈ W → (r.s x j).atCut ≠ .seed → T₂ x = tj r j x :=
    b2.mono fun x hx e1 e2 e3 => hx ⟨e1, e2, e3⟩
  have a5 := late hs j a1 subset_union_left hW hA h3 a4
  have b5 := late hs j b1 subset_union_right hW hB h3 b4
  let T : Ω → EReal := fun x => min (T₁ x) (T₂ x)
  have hT : ∀ t : ℝ, Rd P (snocRun (wth r s) l fun _ => .cut t).Z {x | T x ≤ t} := fun t =>
    (rd_union (a1 t) (b1 t)).congr (ae_of_all _ fun x => (min_le_iff (a := T₁ x) (b := T₂ x)).symm)
  have hT0 : ∀ᵐ x ∂P, ⊥ < T x := by filter_upwards [a3, b3] with x e1 e2 using lt_min e1 e2
  let c : Ω → RayCut := fun x => ctm (g ((wth r s).Z x)).2 (life (around d.b.U (d.z (l x))) (r.γ x (l x))) (T x)
  have hge : (snocRun (wth r s) l c).geometric P := geo_ctm (ρ := wth r s) hs hg hm hT0 hT
  refine ⟨(snocRun (wth r s) l c).s, hge, ?_⟩
  filter_upwards [hrg, (hh.1.2 j).1, hag, h2, a4, b4, a5, b5] with x e1 e2 e3 e4 e5 e6 e7 e8 hx hw
  obtain ⟨g1, g2⟩ := e4 hx hw
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [snoc_last]
    have hj : Fin.castLE (Nat.succ_le_of_lt j.2) (Fin.last (j : ℕ)) = j := Fin.ext rfl
    rw [hj]
    refine ⟨g1, ?_⟩
    show ctm (g ((wth r s).Z x)).2 (life (around d.b.U (d.z (l x))) (r.γ x (l x))) (T x) = _
    rw [g1, g2]
    by_cases h0 : (r.s x j).atCut = .seed
    · rw [h0]; exact ctm_seed.2 (by simp)
    · have h4 : T x = tj r j x := by
        refine le_antisymm ?_ (le_min (e7 hx hw h0) (e8 hx hw h0))
        exact hx.elim (fun h => (min_le_left _ _).trans (e5 h hw h0).le) fun h => (min_le_right _ _).trans (e6 h hw h0).le
      rw [h4]
      exact ctm_tm (e1 _) e2
  · rw [snoc_s]
    exact e3 hx hw i

end IGBlueprint.Lib.N30_5FinHel
