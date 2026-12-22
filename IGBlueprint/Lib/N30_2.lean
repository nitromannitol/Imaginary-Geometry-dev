import IGBlueprint.S30AccessData

/-!
# Node 30.2: the record without a positive observation

On the event where every request is the seed, the record carries no information on the field.
An adapted schedule can then only follow a deterministic list of seed requests, so either that
event is null or the record is almost surely constant. This gives the last clause of
`SurveyRun.marked`: `P₀.map (R, h) = (P₀.map R).prod (law of h)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N30_2

open IGBlueprint

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- The report of a list of seed requests does not depend on the rays. -/
lemma report_seeds (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (L : RequestList n)
    (e : Disclosure) (hL : ∀ r ∈ L, r.atCut = .seed) :
    Request.report U z γ L e =
      L.map (fun r => (r.label, r.atCut, r.shows e, (default : Ray))) := by
  unfold Request.report
  apply List.map_congr_left
  intro r hr
  simp [hL r hr]

lemma take_succ_ofFn (s : Schedule n m) (j : ℕ) (hj : j < m) :
    (List.ofFn s).take (j + 1) = (List.ofFn s).take j ++ [s ⟨j, hj⟩] := by
  rw [List.take_add_one, List.getElem?_ofFn]
  simp [hj]

/-- Along an adapted schedule, up to each step either some request is a.s. positive, or the
requests so far follow a.s. a fixed list of seed requests. -/
lemma seeds_or_positive {U : Window} {z : Fin n → ℂ} {P : Measure Ω} {γ : Ω → Fin n → Ray}
    {s : Ω → Schedule n m} {d : Disclosure} (hs : Schedule.adapted U z P γ s d) :
    ∀ j ≤ m, (∀ᵐ x ∂P, Schedule.positive (s x)) ∨
      ∃ L : RequestList n, (∀ r ∈ L, r.atCut = .seed) ∧
        ∀ᵐ x ∂P, (List.ofFn (s x)).take j = L := by
  intro j
  induction j with
  | zero => exact fun _ => Or.inr ⟨[], by simp, Eventually.of_forall fun x => by simp⟩
  | succ j ih =>
    intro hjm
    have hj : j < m := hjm
    rcases ih hj.le with hpos | ⟨L, hLs, hL⟩
    · exact Or.inl hpos
    obtain ⟨-, ⟨-, f, -, hf⟩, ⟨-, g, -, hg⟩, -⟩ := hs.2 ⟨j, hj⟩
    set R0 := L.map (fun r => (r.label, r.atCut, r.shows d, (default : Ray))) with hR0
    have hdec : ∀ᵐ x ∂P, f R0 = ((s x ⟨j, hj⟩).label, decide ((s x ⟨j, hj⟩).atCut = .seed)) := by
      filter_upwards [hf, hL] with x hx hLx
      rw [← hx]
      rw [hLx, report_seeds U z (γ x) L d hLs]
    rcases hb : (f R0).2 with _ | _
    · left
      filter_upwards [hdec] with x hx
      refine ⟨⟨j, hj⟩, fun h => ?_⟩
      have := congrArg Prod.snd hx
      rw [hb] at this
      simp [h] at this
    · right
      set i0 := (f R0).1 with hi0
      set L1 : RequestList n := L ++ [⟨i0, .seed, true⟩] with hL1
      have hL1s : ∀ r ∈ L1, r.atCut = .seed := by
        intro r hr
        rcases List.mem_append.mp hr with h | h
        · exact hLs r h
        · simp at h; rw [h]
      set R1 := L1.map (fun r => (r.label, r.atCut, r.shows d, (default : Ray))) with hR1
      have hreq : ∀ᵐ x ∂P, (s x ⟨j, hj⟩).label = i0 ∧ (s x ⟨j, hj⟩).atCut = .seed := by
        filter_upwards [hdec] with x hx
        refine ⟨(congrArg Prod.fst hx).symm, ?_⟩
        have := congrArg Prod.snd hx
        rw [hb] at this
        simpa using this.symm
      have hmark : ∀ᵐ x ∂P, (s x ⟨j, hj⟩).showMark = g R1 := by
        filter_upwards [hg, hL, hreq] with x hx hLx hrx
        rw [← hx]
        rw [hLx, hrx.1, hrx.2, report_seeds U z (γ x) _ d hL1s]
      refine ⟨L ++ [⟨i0, .seed, g R1⟩], ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with h | h
        · exact hLs r h
        · simp at h; rw [h]
      · filter_upwards [hL, hreq, hmark] with x hLx hrx hmx
        rw [take_succ_ofFn (s x) j hj, hLx]
        congr 2
        rw [← hrx.1, ← hrx.2, ← hmx]

/-- The seed-only clause of `SurveyRun.marked` (node 30.2). -/
theorem seedOnly_product {X : Type} [MeasurableSpace X] {U : Window} {z : Fin n → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m}
    {d : Disclosure} (hs : Schedule.adapted U z P γ s d) {h : Ω → X} (hh : AEMeasurable h P)
    (e : Disclosure) :
    let R := fun x => Schedule.record U z (γ x) (s x) e
    let P₀ := P.restrict {x | Schedule.positive (s x)}ᶜ
    P₀.map (fun x => (R x, h x)) = (P₀.map R).prod (P.map h) := by
  intro R P₀
  rcases seeds_or_positive hs m le_rfl with hpos | ⟨L, hLs, hL⟩
  · have h0 : P₀ = 0 := by
      exact Measure.restrict_eq_zero.mpr (ae_iff.mp hpos)
    rw [h0, Measure.map_zero, Measure.map_zero, Measure.zero_prod]
  · have hLx : ∀ᵐ x ∂P, List.ofFn (s x) = L := by
      filter_upwards [hL] with x hx
      rwa [List.take_of_length_le (by simp)] at hx
    have hneg : ∀ᵐ x ∂P, x ∈ {x | Schedule.positive (s x)}ᶜ := by
      filter_upwards [hLx] with x hx
      rintro ⟨i, hi⟩
      exact hi (hLs _ (hx ▸ List.mem_ofFn.mpr ⟨i, rfl⟩))
    have hP₀ : P₀ = P := Measure.restrict_eq_self_of_ae_mem hneg
    set c := L.map (fun r => (r.label, r.atCut, r.shows e, (default : Ray))) with hc
    have hR : R =ᵐ[P] fun _ => c := by
      filter_upwards [hLx] with x hx
      show Request.report U z (γ x) (List.ofFn (s x)) e = c
      rw [hx, report_seeds U z (γ x) L e hLs]
    have hRh : (fun x => (R x, h x)) =ᵐ[P] fun x => (c, h x) := by
      filter_upwards [hR] with x hx
      rw [hx]
    rw [hP₀, Measure.map_congr hRh, Measure.map_congr hR, Measure.map_const, measure_univ,
      one_smul, Measure.dirac_prod,
      AEMeasurable.map_map_of_aemeasurable measurable_prodMk_left.aemeasurable hh]
    rfl

/-- The seed-only clause of `SurveyRun.marked` in the form used by node 30.2: from the sampling
hypothesis and an adapted schedule (geometric or integer-dependent). -/
theorem seedOnly_of_samples (d : Survey n) {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m} (hf : d.samples P h γ)
    (hs : ∃ e', Schedule.adapted d.b.U d.z P γ s e') (e : Disclosure) :
    let R := fun x => Schedule.record d.b.U d.z (γ x) (s x) e
    let P₀ := P.restrict {x | Schedule.positive (s x)}ᶜ
    P₀.map (fun x => (R x, h x)) = (P₀.map R).prod d.b.law := by
  obtain ⟨-, -, -, hfam⟩ := hf
  obtain ⟨-, hP, ⟨hh, hlaw⟩, -⟩ := hfam
  obtain ⟨e', hs⟩ := hs
  have := @seedOnly_product n m Ω _ _ _ d.b.U d.z P hP γ s e' hs h hh e
  rw [hlaw] at this
  exact this

end IGBlueprint.Lib.N30_2
