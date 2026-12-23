import IGBlueprint.Lib.N72_0FinMov
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N27_3K8Det

/-!
# Node 72.0: the reading of the local ray, with good values everywhere

`exists_nice`: the reading of `exists_reads` can be chosen so that every value is a ray with a simple logarithmic line up to its exit.
`read_line`: the line of a sample is the line of the value.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Loc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N27_3K8 (Ob h21 h22)

/-- A stopped ray with a simple logarithmic line. -/
structure Ln (p : Seed) (V : Window) (e : PlaneRay) : Prop where
  adm : Adm p V e
  ne : ∀ s ≤ e.exitTime V, e.η s ≠ 0
  cont : ContinuousOn e.tipLog (Iic (e.exitTime V))
  inj : InjOn e.tipLog (Iic (e.exitTime V))
  low : Tendsto (Complex.re ∘ e.tipLog) atBot atBot

variable {p : Seed} {U V O : Window} {γ : Ray} {θ : ℝ}

theorem ln_stop (hr : Rg p U γ) (hf : N28_2Fin.Fine U γ) (h0 : (0 : ℂ) ∈ points V) (hV : insideCompactly V U) :
    Ln p V (Ray.stop U V γ) := by
  have hp : ∀ t ≤ (Ray.stop U V γ).exitTime V, Ray.logPath U γ t = (Ray.stop U V γ).tipLog t := fun t ht => by
    rw [N27_3K8.logPath_stop hr h0 hV ht, N29_1.tipLog_absolute le_rfl]
  have hA := hf.logArc 0
  have hd : (deck 0 ∘ Ray.logPath U γ) = Ray.logPath U γ := funext fun t => by simp [deck]
  rw [hd] at hA
  have hI : Iic ((Ray.stop U V γ).exitTime V) ⊆ N25_6Fin.Alive U γ := fun t ht => hr.live_of_le h0 hV ht
  refine ⟨hr.adm_stop h0 hV, stop_ne hr hf h0 hV, ?_, ?_, ?_⟩
  · exact (hA.cont.mono hI).congr fun t ht => (hp t ht).symm
  · exact (hA.inj.mono hI).congr fun t ht => hp t ht
  · refine hA.far.congr' ?_
    filter_upwards [Iic_mem_atBot ((Ray.stop U V γ).exitTime V)] with t ht
    show (Ray.logPath U γ t).re = _
    rw [hp t ht]; rfl

/-- The field near the source, in any background, is dominated by the field of the disk with mean zero. -/
theorem loc_ac (hp : p.good) (hq : flowing p.q) (θ : ℝ) (hO : Ob (.proper dWin 0) 0 V O) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b : Background} (hb : b.fits p) {h : Ω → Fld b.U} {γ : Ω → Ray} (hl : HasLawOn P h b.law)
    (hs : RaySample b p P 0 θ h γ) (hOb : Ob b 0 V O) :
    P.map (fun x => restrictField O (h x)) ≪ (gffLaw dWin 0).map (restrictField O) := by
  obtain ⟨hG, hc, h0, ht, hm⟩ := N26_4Fin.disk_data
  have hU : properData dWin 0 := N26_4Fin.disk_data
  have hb' : (Background.proper dWin 0).fits p := N29_8Prop.properFits hU
  obtain ⟨F, hF, hs'⟩ := N72_0FinSrc.ray_known_of hp (N72_0FinSrc.plane_version (b := p.b) hq hp.2) hG ht hc hm h0
    (N72_0FinSrc.cps_disk (z := 0) (by rw [N25_6Fin.points_around ht, N40_2Rep.points_dWin])) θ
  have hΛ : IsProbabilityMeasure (gffLaw dWin 0) := N25_2.isProbabilityMeasure_gffLaw hG.2 (N24_3Fin.harm_loc hm)
  obtain ⟨Φ, hΦ, a1, -, -⟩ := N27_1Q10.exists_reading hp hb' (P := gffLaw dWin 0) (h := id) ⟨aemeasurable_id, Measure.map_id.trans (ite_eq_right ht).symm⟩ hs' hO
  obtain ⟨h₁, hh₁, he⟩ : ∃ h₁, Measurable h₁ ∧ h =ᵐ[P] h₁ := ⟨_, hl.1.measurable_mk, hl.1.ae_eq_mk⟩
  obtain ⟨Ψ, hΨ, b1, -, -⟩ := N27_1Q10.exists_reading hp hb hl hs hOb
  have hγ := hs.2.1
  have b2 : ∀ᵐ x ∂P, Ψ (hγ.mk γ x) = rayCode (Ray.stop (around b.U 0) V (γ x)) := by
    filter_upwards [b1, hγ.ae_eq_mk] with x x1 x2
    rw [← x2]; exact x1
  have hac := N27_3K8.code_ac hp hb hG ht hc hh₁ measurable_id (sample_congr hs he) hs' hOb hO (hΨ.comp hγ.measurable_mk) (hΦ.comp hF) b2 a1
  have h3 := hac.map (f := Prod.fst) measurable_fst
  have m1 : Measurable fun x => (restrictField O (h₁ x), (Ψ ∘ hγ.mk γ) x) := ((N25_2.measurable_restrictField hOb.le).comp hh₁).prodMk (hΨ.comp hγ.measurable_mk)
  have m2 : Measurable fun x : Fld dWin => (restrictField O (id x), (Φ ∘ F) x) := ((N25_2.measurable_restrictField hO.le).comp measurable_id).prodMk (hΦ.comp hF)
  rw [Measure.map_map measurable_fst m1, Measure.map_map measurable_fst m2] at h3
  have e1 : P.map (fun x => restrictField O (h x)) = P.map (fun x => restrictField O (h₁ x)) :=
    Measure.map_congr (he.mono fun x hx => by show restrictField O (h x) = restrictField O (h₁ x); rw [hx])
  rw [e1]
  exact h3

/-- **The reading, with good values.** -/
theorem exists_nice (hp : p.good) (hq : flowing p.q) (θ : ℝ) (hO : Ob (.proper dWin 0) 0 V O) :
    ∃ c, Reads p θ V O c ∧ ∀ φ, Ln p V (rayDecode (c φ)) := by
  classical
  obtain ⟨c, hc⟩ := exists_reads hp hq θ hO
  have hU : properData dWin 0 := N26_4Fin.disk_data
  have ht := hU.2.2.2.1
  obtain ⟨p1, p2, p3⟩ := max_sample hp hU θ
  have hf : (Background.proper dWin 0).fits p := N29_8Prop.properFits hU
  have hlaw : HasLawOn (maximal p dWin fun w => (0 : ℂ → ℝ) w + θ * p.σ) (fun x => shift x.2 (-(θ * p.σ))) (Background.proper dWin 0).law :=
    ⟨p2.1, p2.2.trans (ite_eq_right ht).symm⟩
  have a1 := hc.2 hf hlaw p3 hO
  have a2 := N27_1Q10.ae_rg1 hp hf p3
  have a4 := N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hq.2 hf p3
  have hU0 : around dWin 0 = dWin := N25_6Fin.around_zero dWin
  have hV : insideCompactly V dWin := ⟨hO.inO.1, hO.inO.2.trans (by rw [N25_6Fin.around_zero]; exact subset_closure.trans hO.inU.2)⟩
  have hsO : StandardBorelSpace (Fld O) := LQGMetric.standardBorelSpace_distOn O
  have b1 : ∀ᵐ y ∂maximal p dWin fun w => (0 : ℂ → ℝ) w + θ * p.σ, Rg p dWin y.1 := by
    filter_upwards [a2] with y y2
    have y2' : Rg p (around dWin 0) y.1 := y2
    rwa [hU0] at y2'
  have hR : AEMeasurable (fun y : MaxPair dWin => restrictField O (shift y.2 (-(θ * p.σ)))) (maximal p dWin fun w => (0 : ℂ → ℝ) w + θ * p.σ) :=
    (N25_2.measurable_restrictField hO.le).comp_aemeasurable p2.1
  have b2 : ∀ᵐ φ ∂(gffLaw dWin 0).map (restrictField O), Ln p V (rayDecode (c φ)) := by
    have e1 : (gffLaw dWin 0).map (restrictField O) = (maximal p dWin fun w => (0 : ℂ → ℝ) w + θ * p.σ).map
        fun y : MaxPair dWin => restrictField O (shift y.2 (-(θ * p.σ))) := by
      rw [← p2.2]
      exact AEMeasurable.map_map_of_aemeasurable (N25_2.measurable_restrictField hO.le).aemeasurable p2.1
    rw [e1]
    refine N27_3Fin.ae_map_std' (stdAe_max b1) hR ⟨Fld O, inferInstance, hsO, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩ ?_
    filter_upwards [a1, b1, a4] with y y1 y2 y4
    have y1' : rayCode (Ray.stop (around dWin 0) V y.1) = c (restrictField O (shift y.2 (-(θ * p.σ)))) := y1
    have y4' : N28_2Fin.Fine (around dWin 0) y.1 := y4
    rw [hU0] at y1' y4'
    show Ln p V (rayDecode (c (restrictField O (shift y.2 (-(θ * p.σ))))))
    rw [← y1', rayDecode_rayCode (y2.adm_stop hO.zero hV).good]
    exact ln_stop y2 y4' hO.zero hV
  have hΛ : IsProbabilityMeasure (gffLaw dWin 0) := N25_2.isProbabilityMeasure_gffLaw hU.1.2 (N24_3Fin.harm_loc hU.2.2.2.2)
  have hΛ' : IsProbabilityMeasure ((gffLaw dWin 0).map (restrictField O)) := (Measure.isProbabilityMeasure_map_iff (N25_2.measurable_restrictField hO.le).aemeasurable).2 hΛ
  obtain ⟨φ₀, hφ₀⟩ := b2.exists
  set N := toMeasurable ((gffLaw dWin 0).map (restrictField O)) {φ | ¬ Ln p V (rayDecode (c φ))} with hN
  have hN0 : (gffLaw dWin 0).map (restrictField O) N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 b2
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  refine ⟨fun φ => if φ ∈ N then c φ₀ else c φ, ⟨Measurable.ite hNm measurable_const hc.1, ?_⟩, fun φ => ?_⟩
  · intro Ω _ P _ b hb h γ hl hs hOb
    have h1 := loc_ac hp hq θ hO hb hl hs hOb hN0
    have h2 := ae_of_ae_map ((N25_2.measurable_restrictField hOb.le).comp_aemeasurable hl.1) (measure_eq_zero_iff_ae_notMem.1 h1)
    filter_upwards [hc.2 hb hl hs hOb, h2] with x x1 x2
    exact x1.trans (ite_eq_right x2).symm
  · show Ln p V (rayDecode (if φ ∈ N then c φ₀ else c φ))
    by_cases h : φ ∈ N
    · rw [ite_eq_left h]; exact hφ₀
    · rw [ite_eq_right h]
      by_contra h1
      exact h (subset_toMeasurable _ _ h1)

/-- **The line of a sample is the line of the value.** -/
theorem read_line (hp : p.good) {c : Fld O → RayPath} (hc : Reads p θ V O c) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Background} (hb : b.fits p) {h : Ω → Fld b.U} {γ : Ω → Ray} (hl : HasLawOn P h b.law) (hs : RaySample b p P 0 θ h γ) (hOb : Ob b 0 V O) :
    ∀ᵐ x ∂P, ∀ t ≤ (rayDecode (c (restrictField O (h x)))).exitTime V, Ray.live (around b.U 0) (γ x) t ∧
      Ray.logPath (around b.U 0) (γ x) t = (rayDecode (c (restrictField O (h x)))).tipLog t := by
  have hV : insideCompactly V (around b.U 0) := hOb.exit.2.2
  filter_upwards [hc.2 hb hl hs hOb, N27_1Q10.ae_rg1 hp hb hs] with x x1 x2
  rw [← x1, rayDecode_rayCode (x2.adm_stop hOb.zero hV).good]
  exact fun t ht => ⟨x2.live_of_le hOb.zero hV ht, by rw [N27_3K8.logPath_stop x2 hOb.zero hV ht, N29_1.tipLog_absolute le_rfl]⟩

end IGBlueprint.Lib.N72_0Fin.Loc
