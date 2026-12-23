import IGBlueprint.Lib.N53_4FinChn
import IGBlueprint.Lib.N46_3FinEnd
import IGBlueprint.Lib.N53_5FinTrc

/-!
# Node 53.4: the entrance in the strip: step 7

`Geo.ray`: the marks of one ray. `graph_end`: every clause of `inwardGraph`. `trace_end`: the law of the inverted projection.
`endStep`: step 7.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N53_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_3Fin (rpt ext_good ext_r r_pos ray_eq packed_lin phys_lin rpt_valid rpt_time rpt_drives rpt_separator version_ae graph_of_version ent_facts)

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {h : WPField p.r}

/-- The inversion reads only the regions and the two marks. -/
theorem inverts_iff {x : PlaneRay} : (chn K G p z h).inverts x ↔
    (N46_3Fin.chain (strp K p h) (drv (strp K p h)) (sep (strp K p h))).inverts x := Iff.rfl

/-- **The marks of one ray.** -/
theorem Geo.ray (H : Geo K p h) {x : PlaneRay} (hx : (chn K G p z h).inverts x) (hg : x.generated) :
    x.marksInward (lowStrip K p h.rep) ∧ (lowStrip K p h.rep).map expPacked = x.path.map invert := by
  obtain ⟨hw, hv⟩ := H.marks
  have hc := hw.1
  obtain ⟨j, h1, h2, h3⟩ := ray_eq H.valid hw hv (inverts_iff.1 hx) hg
  have h4 : (rpt (strp K p h)).packedPath = lowStrip K p h.rep := packed_lin H.ends hc
  refine ⟨⟨j, ?_⟩, ?_⟩
  · dsimp only
    rw [h1, h2, h3]
    exact ⟨h4, rpt_valid H.valid hc, rpt_time hc, rpt_drives hw, rpt_separator hc hv⟩
  · rw [← h4]; exact phys_lin H.valid hc h1

/-- **The clauses of the graph.** -/
theorem graph_end (hp : p.sector K) (hM : Mbl K p) (hG : ∀ᵐ h ∂wpField p.r, Geo K p h) {X : WPField p.r → PlaneRay}
    (hX : HasLawOn (wpField p.r) (fun h => (X h, exteriorCoordinate p K h)) (entrance (p.exteriorSeed K)))
    (hXi : ∀ᵐ h ∂wpField p.r, (chn K G p z h).inverts (X h)) : inwardGraph K p (lowStrip K p) := by
  have hq := ext_good hp
  obtain ⟨hV, hVe⟩ := version_ae hp hX
  have hPG := graph_of_version hq hV
  have hgen : ∀ᵐ g ∂wpField p.r, (X g).generated := by
    have := ent_facts hq
    rw [← hX.2] at this
    exact (ae_of_ae_map hX.1 this).mono fun g h => h.1
  refine ⟨hq, ?_, ext_r hp, ?_, hV, hPG, ⟨aemeasurable_id, ?_⟩, ?_, ?_, fun U m hU => ?_⟩
  · have h1 : chi p.q = -chi K := by rw [hp.2.1]; exact N41_1Fin.chi_dual (by linarith [hp.1])
    show 2 * chi K + ((p.exteriorSeed K).r / fullTurn - chi K) = p.r / fullTurn - chi p.q
    rw [ext_r hp, h1]; ring
  · rfl
  · exact ⟨hM.curve.mk _, hM.curve.measurable_mk, hM.curve.ae_eq_mk.mono fun g h => h.symm⟩
  · exact ⟨hX.1.congr (hVe.mono fun g e => Prod.ext e.symm rfl), by
      rw [← hX.2]; exact Measure.map_congr (hVe.mono fun g e => Prod.ext e rfl)⟩
  · filter_upwards [hVe, hgen, hXi, hG] with g h1 h2 h3 h4
    rw [h1]; exact h4.ray h3 h2
  · obtain ⟨n1, -, -, n2⟩ := N22_1Fin.n22_1_of (p.exteriorSeed K) U m hq hU
    exact ⟨n2 hPG, fun V O hV' hO hVO => ((n1 V hV').2.2 O hO hVO).2 hPG⟩

/-- The projection of a curve in the packed plane, inverted. -/
theorem map_two {c : Curve} (H : Ends c) : c.map (invert ∘ expPacked) = (c.map expPacked).map invert := by
  have h1 : c.trace ⊆ pt '' {w : ℂ | w ∈ N29_5Fin.Diam ∨ w = 1 ∨ w = -1} := by
    rintro _ ⟨u, hu, rfl⟩
    rcases N29_5Fin.Icc_cases hu with rfl | rfl | h
    · exact ⟨1, .inr (.inl rfl), H.start.symm⟩
    · exact ⟨-1, .inr (.inr rfl), H.finish.symm⟩
    · obtain ⟨w, hw⟩ := H.inner u h
      exact ⟨N29_5Fin.pk w, .inl (N29_5Fin.pk_mem w), hw.symm⟩
  have hE : ContinuousOn expPacked c.trace := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := h1 hx
    have h2 := N42_4Fin.expPacked_cont w hw
    have h3 : Tendsto expPacked (𝓝[pt '' {w : ℂ | w ∈ N29_5Fin.Diam ∨ w = 1 ∨ w = -1}] (pt w)) (𝓝 (expPacked (pt w))) := by
      rw [show 𝓝[pt '' {w : ℂ | w ∈ N29_5Fin.Diam ∨ w = 1 ∨ w = -1}] (pt w) = map pt (𝓝[{w : ℂ | w ∈ N29_5Fin.Diam ∨ w = 1 ∨ w = -1}] w) from
        (OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq _ _).symm]
      exact h2
    exact h3.mono_left (nhdsWithin_mono _ h1)
  have hK : IsCompact c.trace := isCompact_Icc.image (N17_2Window.continuous_run c)
  exact (N17_2Chart.map_map hK isCompact_univ subset_rfl hE (mapsTo_univ _ _) SphereTopology.continuous_invert.continuousOn).symm

/-- **The law of the inverted projection.** -/
theorem trace_end (hG : ∀ᵐ h ∂wpField p.r, Geo K p h) (hI : inwardGraph K p (lowStrip K p)) : conicalTraceLaw K p (lowStrip K p) := by
  obtain ⟨hq, -, -, -, -, -, -, hlaw, hae, -⟩ := hI
  have hX : AEMeasurable (fun h => planeVersion (p.exteriorSeed K) (exteriorCoordinate p K h)) (wpField p.r) :=
    measurable_fst.comp_aemeasurable hlaw.1
  have hXl : (wpField p.r).map (fun h => planeVersion (p.exteriorSeed K) (exteriorCoordinate p K h)) = (p.exteriorSeed K).rayLaw := by
    rw [← N24_5.Closed.map_fst_entrance hq, ← hlaw.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hlaw.1]
    rfl
  have hreg : ∀ᵐ e ∂(p.exteriorSeed K).rayLaw, e.path = N24_5.pathM e := by
    filter_upwards [(N24_5.planeLaw_rayLaw hq).2.1, (N20_1.n20_1_from_planeLaw _ _ _ hq.1 hq.2 (N20_0.exists_planeLaw hq.1 hq.2)).2] with e he ht
    exact N24_5.path_eq_pathM (N24_5.mem_regSet he.1 (N24_5.tendsto_cobounded_of_pt ht))
  have hreg' := ae_of_ae_map hX (hXl.symm ▸ hreg)
  have hZ : (fun x : WPField p.r => (lowStrip K p x.rep).map (invert ∘ expPacked)) =ᵐ[wpField p.r]
      fun x => N24_5.pathM (planeVersion (p.exteriorSeed K) (exteriorCoordinate p K x)) := by
    filter_upwards [hG, hae, hreg'] with x a1 a2 a3
    rw [map_two a1.ends, a2.2, N53_5Fin.map_inv_inv, a3]
  have hm := N24_5.measurable_pathM.comp_aemeasurable hX
  refine ⟨hm.congr hZ.symm, ?_⟩
  rw [Measure.map_congr hZ]
  refine (AEMeasurable.map_map_of_aemeasurable N24_5.measurable_pathM.aemeasurable hX).symm.trans ?_
  rw [hXl]
  exact (Measure.map_congr hreg).symm

/-- **Step 7.** -/
theorem endStep : EndStep := by
  intro K G p z _ hp hM hG X hX hXi
  have h1 := graph_end hp hM hG hX hXi
  exact ⟨h1, trace_end hG h1⟩

end IGBlueprint.Lib.N53_4Fin
