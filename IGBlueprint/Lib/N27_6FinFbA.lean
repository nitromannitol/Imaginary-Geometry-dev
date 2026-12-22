import IGBlueprint.Lib.N27_6FinPla
import IGBlueprint.Lib.N37_2FinKer

/-!
# Node 27.6: the field given the whole ray

`one`: the survey run which shows one complete ray. `fibL`: given the whole maximal ray the field is Gaussian with the
Green covariance off the ray and a harmonic mean (nodes 30.5 and 37.1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi
  N30_4FinCur
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N37_2Fin (report_all origin_zero shown ray_zero known_live known_of)

/-- The survey of the maximal ray. -/
def sv1 (p : Seed) (U : Window) (m : ℂ → ℝ) : Survey 1 := ⟨.proper U m, p, fun _ => 0, fun _ => 0⟩

/-- The run: the complete ray. -/
def one (p : Seed) (U : Window) (m : ℂ → ℝ) : SurveyRun (sv1 p U m) 1 (Ray × Fld U) :=
  ⟨Prod.snd, fun x _ => x.1, fun _ _ => ⟨0, .full, true⟩⟩

variable {p : Seed} {U : Window} {m : ℂ → ℝ}

/-- The field of the maximal pair. -/
theorem max_snd (hp : p.good) (hU : properData U m) : (maximal p U m).map Prod.snd = gffLaw U m := by
  have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hU
  have h1 : (maximal p U m).map (N25_6Land.pr 0) = exitJoint p m (exhauster U 0) U := (hE.max.2.2 0).2
  have h2 : (exitJoint p m (exhauster U 0) U).map Prod.snd = gffLaw U m :=
    N22_1Fin.gff_map_eq hU (hE.pres _ (hE.ex.1 0).1).1
  rw [← h2, ← h1, Measure.map_map measurable_snd (N25_6Land.measurable_pr 0)]
  rfl

theorem samples_one (hp : p.good) (hq : p.q < 4) (hU : properData U m) :
    (sv1 p U m).samples (maximal p U m) Prod.snd fun x _ => x.1 := by
  have hσ : 0 < p.σ := N29_12Fin.σ_pos hp hq
  have hr : 0 < p.r := N21_3Fin.r_pos hp
  obtain ⟨hprob, hfine, -⟩ := rec_lawG hp hq hU 0 0
  have hstd := (max_std hp hq hU).1
  have hfits : (Background.proper U m).fits p :=
    ⟨.inl ⟨hU.1, hU.2.2.2.1, hU.2.2.2.2, rfl⟩, hU.2.1, fun h => absurd h hU.2.2.2.1⟩
  refine ⟨hp, hq, Or.inr ⟨fun _ => rfl, 0, p.r / p.σ / 2, le_rfl, by positivity, ?_, ?_⟩, hfits, hprob, ?_,
    fun _ => sample_max hU, ?_⟩
  · have := div_pos hr hσ
    show p.r / p.σ / 2 < p.r / p.σ
    linarith
  · rintro _ ⟨i, rfl⟩; exact Or.inl rfl
  · exact ⟨measurable_snd.aemeasurable, (max_snd hp hU).trans (ite_eq_right hU.2.2.2.1).symm⟩
  · have hne : Nonempty (MaxPair U) := nonempty_of_isProbabilityMeasure (maximal p U m)
    obtain ⟨κ, hκ, hg⟩ := N25_6Fin.exists_kernel hstd (measurable_snd (α := Ray) (β := Fld U)).aemeasurable
    have hm : Measurable fun x : MaxPair U => fun _ : Fin 1 => x.1 := Measurable.of_eval fun _ => measurable_fst
    refine ⟨_, N29_2.given_comp_output hg.given hm, ae_of_all _ fun h => ?_⟩
    have : IsProbabilityMeasure ((κ h).map fun x : MaxPair U => fun _ : Fin 1 => x.1) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 (hκ.isProbabilityMeasure h)
    exact iIndepFun.of_subsingleton

theorem adapted_one (hp : p.good) (hq : p.q < 4) (hU : properData U m) :
    Schedule.adapted (sv1 p U m).b.U (sv1 p U m).z (maximal p U m) (one p U m).γ (one p U m).s .all := by
  have hs := samples_one hp hq hU
  have hz : ∀ i, around (sv1 p U m).b.U ((sv1 p U m).z i) = U := fun i => N25_6Fin.around_zero U
  have hT : (sv1 p U m).b.U ≠ ⊤ := hU.2.2.2.1
  have hent : Measurable fun x : Ray × Fld U => ([(0, .full, true, x.1)] : Reports 1) :=
    measurable_single (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_fst)))
  refine ⟨aemeasurable_const, fun j => ?_⟩
  fin_cases j
  refine ⟨ae_of_all _ fun _ => trivial, ⟨aemeasurable_const, fun _ => (0, false), measurable_const, ae_of_all _ fun x => ?_⟩,
      ⟨?_, fun _ => true, measurable_const, ae_of_all _ fun x => rfl⟩, fun t => ?_⟩
  · show ((0 : Fin 1), false) = (0, decide (RayCut.full = .seed))
    simp
  · refine hent.aemeasurable.congr (ae_of_all _ fun x => ?_)
    show _ = Request.report _ _ _ _ _
    rw [report_all hT]; rfl
  · have h1 : {x : Ray × Fld U | RayCut.full.byTime (around (sv1 p U m).b.U ((sv1 p U m).z 0)) x.1 t} =
        {x | ¬ Ray.live (around (sv1 p U m).b.U ((sv1 p U m).z 0)) x.1 t} := rfl
    show Known _ _ {x : Ray × Fld U | RayCut.full.byTime (around (sv1 p U m).b.U ((sv1 p U m).z 0)) x.1 t}
    rw [h1]
    refine known_of (f := fun L : Reports 1 => (entry L 0).2.2.2)
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry 0)))) (fun x => ?_) (known_live hs 0 t)
    show _ = (entry (Request.report _ _ _ _ _) 0).2.2.2
    rw [report_all hT]; rfl

theorem legal_one (hp : p.good) (hq : p.q < 4) (hU : properData U m) : (one p U m).legal (maximal p U m) := by
  have hs := samples_one hp hq hU
  refine ⟨hs, Or.inr ⟨adapted_one hp hq hU, fun j t => ?_⟩⟩
  fin_cases j
  exact known_of measurable_snd (fun x => rfl) (N37_2Fin.known_live_geo hs 0 t)

theorem escapes_one (hp : p.good) (hq : p.q < 4) (hU : properData U m) : (one p U m).escapes (maximal p U m) :=
  Or.inr ((N37_1Fin.n37_1 p U _ ⟨hp.1, hq⟩ hp hU).mono fun _ hx _ _ => hx)

/-- The field given the whole ray: its law on the window `V` off the ray and its mean `M`, a harmonic function `g` on `V`. -/
structure FibL (U : Window) (γ : Ray) (μ : Measure (Fld U)) (V : Window) (g : ℂ → ℝ) (M : Fld U) : Prop where
  prob : IsProbabilityMeasure μ
  sub : V ≤ U
  pts : points V = points U \ Ray.rangeAt U 0 γ
  har : Harmonic (points V) g
  rep : Represents M (points V) g
  chr : ∀ φ : Test U, ∫ k, cis (k φ) ∂μ = charGaussian (M φ) (greenCov (points V) φ φ)

/-- **The field given the whole ray.** -/
theorem fibL (hp : p.good) (hq : p.q < 4) (hU : properData U m) {K : Ray → Measure (Fld U)}
    (hK : Given (maximal p U m) Prod.fst Prod.snd K) :
    ∀ᵐ γ ∂(maximal p U m).map Prod.fst, ∃ V g M, FibL U γ (K γ) V g M := by
  have hprob : IsProbabilityMeasure (maximal p U m) := (rec_lawG hp hq hU 0 0).1
  obtain ⟨hstd, hstdQ, -⟩ := max_std hp hq hU
  refine N22_1Fin.ae_map_of_ae' (p := fun γ => ∃ V g M, FibL U γ (K γ) V g M) measurable_fst hstd hstdQ ?_
  set P := maximal p U m with hP
  set r := one p U m with hr
  have hT : (sv1 p U m).b.U ≠ ⊤ := hU.2.2.2.1
  have hl := legal_one hp hq hU
  have he := escapes_one hp hq hU
  obtain ⟨⟨M, hM, -⟩, -⟩ := N30_5Fin.n30_5 (r := r) (P := P) hl he
  obtain ⟨-, -, -, -, h1, h2, h3, -⟩ := hM
  have hpos : P.restrict r.positive = P := Measure.restrict_eq_self_of_ae_mem (ae_of_all _ fun x =>
    ⟨0, by show RayCut.full ≠ .seed; simp⟩)
  rw [hpos] at h2 h3
  have hfield : r.field = Prod.snd := funext fun x => by
    have ho : r.origin x = 0 := origin_zero hT _ _ _
    show shift x.2 (-(r.origin x : ℝ) * p.r) = _
    rw [ho, Int.cast_zero, neg_zero, zero_mul, N21_2Fin.shift_zero]
  have hR : r.R = fun x => [(0, .full, true, x.1)] := funext fun x => by
    show Request.report _ _ _ _ _ = _
    rw [report_all hT]; rfl
  have hsig : readSigma P r.R = readSigma P Prod.fst := by
    rw [hR]
    refine le_antisymm (N26_1Fin.readSigma_mono (f := fun g : Ray => ([(0, .full, true, g)] : Reports 1)) ?_ (ae_of_all _ fun x => rfl))
      (N26_1Fin.readSigma_mono (f := fun L : Reports 1 => (entry L 0).2.2.2) ?_ (ae_of_all _ fun x => rfl))
    · exact measurable_single (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    · exact measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry 0)))
  rw [hfield, hsig] at h3
  have hcl := N30_5Fin.ae_rel (N30_5Fin.closedFull _ _) (r := r) (P := P) ⟨hl.1, adapted_one hp hq hU, he⟩
  have hpts : ∀ᵐ x ∂P, points (r.complement x) = points U \ Ray.rangeAt U 0 x.1 := hcl.mono fun x hx => by
    have h4 := hx.compl
    have h5 : (⋃ j, (r.s x j).seen (sv1 p U m).b.U (sv1 p U m).z (r.γ x)) = Ray.rangeAt U 0 x.1 := by
      ext w; simp only [mem_iUnion]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
    rw [h5] at h4
    exact h4
  have h6 := N27_3K1.fib_char (h := Prod.snd) hU.1.2 hK (hpts.mono fun x hx =>
    ⟨(r.complement x).isOpen, by show points (r.complement x) ⊆ _; rw [hx]; exact sdiff_subset⟩) h3
  filter_upwards [h6, hpts, h2, ae_of_ae_map measurable_fst.aemeasurable hK.2.2.2.1] with x a1 a2 a3 a4
  obtain ⟨g, a5, a6⟩ := a3
  exact ⟨r.complement x, g, M x, a4, by show points (r.complement x) ⊆ _; rw [a2]; exact sdiff_subset, a2, a5, a6, a1⟩

end IGBlueprint.Lib.N27_6Fin
