import IGBlueprint.Lib.N37_2FinSrv

/-!
# Node 37.2: the survey run of the two rays

`rn`: the first ray is shown completely, then the second ray up to the stop. `legal`: this run is legal: the old answers may be used
with their integers, the new geometry comes without.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi
  N30_4FinCur

variable {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω]

/-- The survey of the two rays. -/
def sv (d : ConeSample p U Ω) (m : ℂ → ℝ) : Survey 2 := ⟨.proper U m, p, fun _ => 0, d.θ⟩

/-- The run: the first ray completely, then the second ray up to `S`. -/
def rn (d : ConeSample p U Ω) (m : ℂ → ℝ) (S : Ω → RayCut) : SurveyRun (sv d m) 2 Ω :=
  ⟨d.h, d.γ, fun x => ![⟨0, .full, true⟩, ⟨1, S x, true⟩]⟩

variable {d : ConeSample p U Ω} {m : ℂ → ℝ} {P : Measure Ω} {S : Ω → RayCut}

theorem samples_sv (hd : d.valid P m) : (sv d m).samples P d.h d.γ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hd
  refine ⟨h1, h2.2, Or.inr ⟨fun _ => rfl, d.θ 0, d.θ 1, h4, h5, h6, ?_⟩, h7⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> simp [sv]

theorem ne_top (hd : d.valid P m) : U ≠ ⊤ := hd.2.2.1.2.2.2.1

omit [MeasurableSpace Ω] in
theorem around_z (i : Fin 2) : around (sv d m).b.U ((sv d m).z i) = U := N25_6Fin.around_zero U

theorem ae_rg (hd : d.valid P m) : AEMeasurable d.γ P ∧ ∀ᵐ x ∂P, ∀ i, Rg p U (d.γ x i) := by
  obtain ⟨h1, h2⟩ := N30_2FinG.ae_rays (samples_sv hd)
  refine ⟨h1, h2.mono fun x hx i => ?_⟩
  have := hx i
  rwa [around_z] at this

theorem ae_rgl (hd : d.valid P m) : ∀ᵐ x ∂P, ∀ i, Reg U (d.γ x i) := by
  filter_upwards [ae_regular (samples_sv hd)] with x hx i
  have := hx i
  rwa [around_z] at this

/-- The shown part of a ray is measurable. -/
theorem aem_shown (hd : d.valid P m) (i : Fin 2) {c : Ω → RayCut} (hc : AEMeasurable c P) :
    AEMeasurable (fun x => shown (d.γ x i) (c x)) P := by
  obtain ⟨h1, h2⟩ := ae_rg hd
  have h3 : AEMeasurable (fun x => N30_2FinG.enM U (fun _ : Fin 2 => 0) (d.γ x, (⟨i, c x, false⟩ : Request 2))) P :=
    (N30_2FinG.measurable_enM U _).comp_aemeasurable
      (h1.prodMk ((measurable_mk false).comp_aemeasurable ((aemeasurable_const (b := i)).prodMk hc)))
  refine ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable h3).congr ?_
  filter_upwards [h2] with x hx
  show (N30_2FinG.enM U _ _).2.2.1 = _
  rw [N30_2FinG.enM_eq (fun i k => ((hx i).adm k).good)]
  rfl

theorem live_first (hd : d.valid P m) (i : Fin 2) (t : ℝ) :
    Known P (observed fun x => (RayCut.cut t).sample (d.γ x i)) {x | ¬ Ray.live U (d.γ x i) t} := by
  have := known_live (samples_sv hd) i t
  rwa [around_z] at this

/-- What is known from one observation is known from another one which determines it. -/
theorem known_of {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {F : Ω → A} {G : Ω → B} {f : B → A} (hf : Measurable f)
    (h : ∀ x, F x = f (G x)) {E : Set Ω} (hE : Known P (observed F) E) : Known P (observed G) E := by
  obtain ⟨C, hC, hCe⟩ := N22_1Fin.known_iff.1 hE
  exact N22_1Fin.known_iff.2 ⟨f ⁻¹' C, hf hC, hCe.mono fun x hx => by rw [hx, h x]; rfl⟩

theorem adapted_rn (hd : d.valid P m) (hs : d.stop P S) :
    Schedule.adapted (sv d m).b.U (sv d m).z P (rn d m S).γ (rn d m S).s .all := by
  have hU : (sv d m).b.U ≠ ⊤ := ne_top hd
  obtain ⟨s1, s2, s3, s4⟩ := hs
  have hent : Measurable fun g : Ray => ([(0, .full, true, g)] : Reports 2) :=
    measurable_single (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hfst : AEMeasurable d.first P := aem_shown (c := fun _ => .full) hd 0 aemeasurable_const
  refine ⟨?_, fun j => ?_⟩
  · refine aemeasurable_pi_iff.2 fun j => ?_
    fin_cases j
    · exact aemeasurable_const
    · exact (measurable_mk true).comp_aemeasurable ((aemeasurable_const (b := (1 : Fin 2))).prodMk s1)
  fin_cases j
  · refine ⟨ae_of_all _ fun _ => trivial, ⟨aemeasurable_const, fun _ => (0, false), measurable_const, ae_of_all _ fun x => ?_⟩,
      ⟨?_, fun _ => true, measurable_const, ae_of_all _ fun x => rfl⟩, fun t => ?_⟩
    · show ((0 : Fin 2), false) = (0, decide (RayCut.full = .seed))
      simp
    · refine (hent.comp_aemeasurable hfst).congr (ae_of_all _ fun x => ?_)
      show _ = Request.report _ _ _ _ _
      rw [report_all hU]; rfl
    · have h1 : {x | RayCut.full.byTime (around (sv d m).b.U ((sv d m).z 0)) (d.γ x 0) t} = {x | ¬ Ray.live U (d.γ x 0) t} := by
        rw [around_z]; rfl
      show Known P _ {x | RayCut.full.byTime (around (sv d m).b.U ((sv d m).z 0)) (d.γ x 0) t}
      rw [h1]
      refine known_of (f := fun L : Reports 2 => (entry L 0).2.2.2)
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry 0)))) (fun x => ?_) (live_first hd 0 t)
      show _ = (entry (Request.report _ _ _ _ _) 0).2.2.2
      rw [report_all hU]; rfl
  · have hold : ∀ x, Request.report (sv d m).b.U (sv d m).z ((rn d m S).γ x) ((List.ofFn ((rn d m S).s x)).take 1) .all =
        [(0, .full, true, d.first x)] := fun x => by rw [report_all hU]; rfl
    have hnow : ∀ x c, Request.report (sv d m).b.U (sv d m).z ((rn d m S).γ x) ((List.ofFn ((rn d m S).s x)).take 1 ++
        [⟨1, c, true⟩]) .all = [(0, .full, true, d.first x), (1, c, true, shown (d.second x) c)] := fun x c => by
      rw [report_all hU]; rfl
    refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, fun _ => true, measurable_const, ae_of_all _ fun x => rfl⟩, fun t => ?_⟩
    · filter_upwards [s2] with x hx
      show (S x).valid (around (sv d m).b.U ((sv d m).z 1)) _
      rw [around_z]; exact hx
    · exact (hent.comp_aemeasurable hfst).congr (ae_of_all _ fun x => (hold x).symm)
    · obtain ⟨C, hC, hCe⟩ := N22_1Fin.known_iff.1 s3
      refine ⟨fun L => (1, decide ((entry L 0).2.2.2 ∈ C)), measurable_const.prodMk (measurable_to_bool ?_), ?_⟩
      · have : Measurable fun L : Reports 2 => (entry L 0).2.2.2 :=
          measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry 0)))
        convert this hC using 1
        ext L; simp
      · filter_upwards [hCe] with x hx
        refine Prod.ext rfl ?_
        show decide ((entry (Request.report _ _ _ _ _) 0).2.2.2 ∈ C) = decide (S x = .seed)
        rw [hold]
        exact decide_eq_decide.2 hx.symm
    · have h2 := aem_shown hd 1 s1
      refine ((measurable_two (f := fun q : Ray × RayCut × Ray => ((0, .full, true, q.1) : Entry 2))
        (g := fun q => (1, q.2.1, true, q.2.2)) (by fun_prop) (by fun_prop)).comp_aemeasurable (hfst.prodMk (s1.prodMk h2))).congr
        (ae_of_all _ fun x => (hnow x (S x)).symm)
    · have h1 : {x | (S x).byTime (around (sv d m).b.U ((sv d m).z 1)) (d.γ x 1) t} = {x | (S x).byTime U (d.second x) t} := by
        rw [around_z]; rfl
      show Known P _ {x | (S x).byTime (around (sv d m).b.U ((sv d m).z 1)) (d.γ x 1) t}
      rw [h1]
      obtain ⟨C, hC, hCe⟩ := N22_1Fin.known_iff.1 (s4 t)
      have hF : Measurable fun L : Reports 2 => ((entry L 0).2.2.2, (entry L 1).2.2.2.addIndex (-idxv (evalU ((entry L 1).2.2.2 0, t)))) := by
        have h0 : ∀ j, Measurable fun L : Reports 2 => (entry L j).2.2.2 := fun j =>
          measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry j)))
        refine (h0 0).prodMk (Measurable.of_eval fun k => measurable_addIndexP.comp (Measurable.prodMk ?_ ((measurable_pi_apply k).comp (h0 1))))
        exact (measurable_idxv.comp (measurable_evalU.comp (((measurable_pi_apply 0).comp (h0 1)).prodMk measurable_const))).neg
      refine N22_1Fin.known_iff.2 ⟨_, hF hC, ?_⟩
      filter_upwards [hCe, ae_rgl hd] with x hx hr
      rw [hx]
      show _ ↔ _ ∈ C
      have e : Request.report (sv d m).b.U (sv d m).z ((rn d m S).γ x) ((List.ofFn ((rn d m S).s x)).take 1 ++
        [⟨1, .cut t, true⟩]) .all = _ := hnow x (.cut t)
      have h5 : evalU ((RayCut.cut t).sample (d.γ x 1) 0, t) = (d.γ x 1 0).U t := by
        have hc : Cont ((RayCut.cut t).sample (d.γ x 1) 0) := cont_absolute (hr 1).1 t
        unfold evalU
        rw [ite_eq_left hc]
        show (d.γ x 1 0).U (min t t) = _
        rw [min_self]
      have h6 : d.past x (.cut t) = (d.first x, ((RayCut.cut t).sample (d.second x)).addIndex (-idxv ((d.γ x 1 0).U t))) := by
        show (d.first x, ((RayCut.cut t).sample (d.γ x 1)).addIndex (-((RayCut.cut t).index U (d.γ x 1)))) = _
        rw [idx_cut (hr 1) t]; rfl
      have h7 : shown (d.second x) (.cut t) = (RayCut.cut t).sample (d.γ x 1) := by
        unfold shown; rw [ite_eq_right (by simp)]; rfl
      rw [h7] at e
      rw [h6, ← h5]
      exact iff_of_eq (congrArg (· ∈ C) (congrArg (fun L : Reports 2 =>
        ((entry L 0).2.2.2, (entry L 1).2.2.2.addIndex (-idxv (evalU ((entry L 1).2.2.2 0, t))))) e).symm)

end IGBlueprint.Lib.N37_2Fin
