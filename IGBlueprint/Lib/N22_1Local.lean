import IGBlueprint.Lib.N22_1FinRs
import IGBlueprint.Lib.N22_1FinGraph
import IGBlueprint.Lib.N22_1FinExistsExit
import IGBlueprint.Lib.N24_5K
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N26_3FinStop

/-!
# Node 22.1: the graph of the plane coupling is local

If the whole-plane trace is a function of the whole field modulo `r`, the trace stopped on leaving
`V` is a function of the field modulo `r` on every window `O` around the closure of `V`
(`planeLocal`).

The path determines the stopped trace (`exists_ofPath`), so an event `B` of the stopped trace is an
event of the field. It also belongs to the past at the exit time (`measurableSet_exit`), hence its
indicator transforms under every Cameron--Martin direction off the closure of `V` as the constant
one does (`green_dir`). By `plane_local` it is an event of the field on `O`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Local

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {p : Seed} {V O : Window}

/-- The stopped trace only involves the path `η`. -/
theorem exitPath_of_eta {e e' : PlaneRay} (h : e.η = e'.η) : e.exitPath V = e'.exitPath V := by
  unfold PlaneRay.exitPath PlaneRay.prefixTo PlaneRay.exitTime
  rw [h]

theorem isProb_rayLaw (hp : p.good) : IsProbabilityMeasure p.rayLaw := by
  have := (isEntrance hp).2.1.1
  rw [← entrance_fst hp]
  refine ⟨?_⟩
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]

/-- The almost sure properties of the plane ray used here. -/
theorem ae_ray (hp : p.good) (h0 : (0 : ℂ) ∈ points V) (hVO : insideCompactly V O) :
    ∀ᵐ e ∂p.rayLaw, e ∈ Starts ∧ Leaves V e ∧ e.generated ∧
      Tendsto e.η atTop (Bornology.cobounded ℂ) := by
  filter_upwards [ae_rayLaw_starts hp, (n20_1 p.q p.ρ p.μ hp.1 hp.2).2] with e he ht
  refine ⟨he.1, leaves_of h0 (Starts.tendsto he.1) he.1.1.2.1 (he.2.2.2 V O hVO), he.2.1, ?_⟩
  rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact,
    ← OnePoint.comap_coe_nhds_infty]
  exact tendsto_comap_iff.2 ht

theorem stdAe_rayLaw (hp : p.good) : StdAe p.rayLaw :=
  stdAe_ray ((ae_rayLaw_starts hp).mono fun _ h => h.1.1)

/-- **The whole path determines the stopped trace.** -/
theorem exists_ofPath (hp : p.good) (h0 : (0 : ℂ) ∈ points V) (hVO : insideCompactly V O) :
    ∃ g : Curve → Curve, Measurable g ∧ ∀ᵐ e ∂p.rayLaw, exitCurve V e = g e.path := by
  have := isProb_rayLaw hp
  have hae := ae_ray hp h0 hVO
  exact N26_1Fin.inj_factor (stdAe_rayLaw hp) (F := fun e : PlaneRay => e.path)
    (G := exitCurve V) (c := id) (d := id)
    ⟨N24_5.pathM, N24_5.measurable_pathM,
      hae.mono fun e he => N24_5.path_eq_pathM (N24_5.mem_regSet he.2.2.1 he.2.2.2)⟩
    (measurable_exitCurve V).aemeasurable measurable_id measurable_id (ae_of_all _ fun _ => rfl)
    hae fun x hx y hy h => by
      rw [exitCurve_eq V hx.1, exitCurve_eq V hy.1]
      exact exitPath_of_eta (N24_5.eta_eq_of_path hx.2.2.1 hy.2.2.1 hx.2.2.2 hy.2.2.2 h)

/-- The record at the exit, read at rational times. -/
def code (V : Window) (e : PlaneRay) : ℝ × (ℚ → ℂ) :=
  (e.exitTime V, fun q => e.η (min (q : ℝ) (e.exitTime V)))

/-- **The record at the exit determines the stopped trace.** -/
theorem exists_ofCode (hp : p.good) (h0 : (0 : ℂ) ∈ points V) (hVO : insideCompactly V O) :
    ∃ g : ℝ × (ℚ → ℂ) → Curve, Measurable g ∧ ∀ᵐ e ∂p.rayLaw, exitCurve V e = g (code V e) := by
  have := isProb_rayLaw hp
  have hae := ae_ray hp h0 hVO
  have hT : AEMeasurable (fun e : PlaneRay => e.exitTime V) p.rayLaw :=
    aemeasurable_exitTime (hae.mono fun _ h => h.1.1) V
  have hcode : AEMeasurable (code V) p.rayLaw := by
    refine hT.prodMk ?_
    have h1 := N20_0.aemeasurable_plane_record (hae.mono fun e h => ⟨⟨h.1.1.1, h.1.1.2.1⟩,
      h.1.1.2.2⟩ : ∀ᵐ e ∂p.rayLaw, e ∈ N20_0.planeCont) hT p.ρ
    have h2 : Measurable fun z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord =>
        fun q : ℚ => (z.2.1 (q : ℝ)).2.2 :=
      measurable_pi_iff.2 fun q => measurable_snd.comp (measurable_snd.comp
        ((measurable_pi_apply (q : ℝ)).comp (measurable_fst.comp measurable_snd)))
    exact h2.comp_aemeasurable h1
  refine N26_1Fin.inj_factor (stdAe_rayLaw hp) hcode (G := exitCurve V) (c := id) (d := id)
    (measurable_exitCurve V).aemeasurable measurable_id measurable_id (ae_of_all _ fun _ => rfl)
    hae fun x hx y hy h => ?_
  have hTT : x.exitTime V = y.exitTime V := congrArg Prod.fst h
  have hq : ∀ q : ℚ, x.η (min (q : ℝ) (x.exitTime V)) = y.η (min (q : ℝ) (x.exitTime V)) :=
    fun q => by
      have h1 : x.η (min (q : ℝ) (x.exitTime V)) = y.η (min (q : ℝ) (y.exitTime V)) :=
        congrFun (congrArg Prod.snd h) q
      rwa [← hTT] at h1
  have hfun : (fun s : ℝ => x.η (min s (x.exitTime V))) = fun s => y.η (min s (x.exitTime V)) :=
    Rat.isDenseEmbedding_coe_real.dense.equalizer
      (hx.1.1.2.1.comp (continuous_id.min continuous_const))
      (hy.1.1.2.1.comp (continuous_id.min continuous_const)) (funext hq)
  rw [exitCurve_eq V hx.1, exitCurve_eq V hy.1]
  refine exitPath_congr hTT fun s hs => ?_
  have h1 := congrFun hfun s
  simpa only [min_eq_left (mem_Iic.1 hs)] using h1

theorem recordStop_exitTime (hp : p.good) (h0 : (0 : ℂ) ∈ points V) (hVO : insideCompactly V O) :
    RecordStop ((entrance p).map Prod.fst) PlaneRay.past fun e => e.exitTime V := by
  rw [entrance_fst hp]
  exact N26_3Fin.recordStop_exit h0 ((ae_ray hp h0 hVO).mono fun _ h => ⟨h.1, h.2.1⟩)

/-- **The events of the stopped trace belong to the past at the exit.** -/
theorem measurableSet_exit (hp : p.good) (h0 : (0 : ℂ) ∈ points V) (hVO : insideCompactly V O)
    {B : Set Curve} (hB : MeasurableSet B) :
    MeasurableSet[Fst (entrance p) fun e => e.exitTime V]
      {x : PlanePair p | exitCurve V x.1 ∈ B} := by
  obtain ⟨g, hg, hge⟩ := exists_ofCode hp h0 hVO
  rw [← entrance_fst hp] at hge
  have hrd : Measurable fun z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord =>
      ((z.1, fun q : ℚ => (z.2.1 (q : ℝ)).2.2) : ℝ × (ℚ → ℂ)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun q => measurable_snd.comp (measurable_snd.comp
      ((measurable_pi_apply (q : ℝ)).comp (measurable_fst.comp measurable_snd))))
  refine mem_readSigma.2 ⟨((measurable_exitCurve V).comp measurable_fst) hB, _,
    (hg.comp hrd) hB, ?_⟩
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hge] with x hx
  show exitCurve V x.1 ∈ B ↔ g (code V x.1) ∈ B
  rw [hx]

/-- **Node 22.1, locality of the plane graph.** If the whole-plane trace is a function of the whole
field modulo `r`, the trace stopped on leaving `V` is a function of the field modulo `r` on `O`. -/
theorem planeLocal_of_inside (hp : p.good) (h0 : (0 : ℂ) ∈ points V) (hVO : insideCompactly V O) :
    PlaneLocal p V O := by
  classical
  rintro ⟨-, f, hf, hfe⟩
  have hJ := (isEntrance hp).2.1
  have := hJ.1
  have hr := r_pos hp
  have hsnd := entrance_snd hp
  have hW := (isWPField_wpField hr).1
  have hpart := measurable_part hr O
  have hray := ae_ray hp h0 hVO
  rw [← entrance_fst hp] at hray
  have hray' := ae_of_ae_map measurable_fst.aemeasurable hray
  obtain ⟨g, hg, hge⟩ := exists_ofPath hp h0 hVO
  rw [← entrance_fst hp] at hge
  have hT : ∀ᵐ x ∂entrance p, exitCurve V x.1 = g (f x.2) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hge, hfe] with x h1 h2
    rw [h1, h2]; rfl
  obtain ⟨M, n, hM⟩ := exists_stopData hJ (recordStop_exitTime hp h0 hVO)
  -- each event of the stopped trace is an event of the field on `O`
  have key : ∀ B : Set Curve, MeasurableSet B → ∃ C : Set (ModField O p.r), MeasurableSet C ∧
      ∀ᵐ h ∂wpField p.r, h ∈ (fun h => g (f h)) ⁻¹' B ↔ h.part O ∈ C := by
    intro B hB
    set S : Set (PlanePair p) := {x | exitCurve V x.1 ∈ B}
    set S' : Set (WPField p.r) := (fun h => g (f h)) ⁻¹' B
    have hS' : MeasurableSet S' := (hg.comp hf) hB
    let w : PlanePair p → ℂ := S.indicator fun _ => 1
    let b : WPField p.r → ℂ := S'.indicator fun _ => 1
    have hb : Measurable b := measurable_const.indicator hS'
    have hwb : ∀ᵐ x ∂entrance p, b x.2 = w x := by
      filter_upwards [hT] with x hx
      have h1 : x.2 ∈ S' ↔ x ∈ S := by
        show g (f x.2) ∈ B ↔ exitCurve V x.1 ∈ B
        rw [hx]
      by_cases h : x ∈ S
      · rw [show w x = 1 from indicator_of_mem h _, show b x.2 = 1 from
          indicator_of_mem (h1.2 h) _]
      · rw [show w x = 0 from indicator_of_notMem h _, show b x.2 = 0 from
          indicator_of_notMem (fun h' => h (h1.1 h')) _]
    have hw : AEStronglyMeasurable[Fst (entrance p) fun e => e.exitTime V] w (entrance p) :=
      ((stronglyMeasurable_const (b := (1 : ℂ))).indicator
        (measurableSet_exit hp h0 hVO hB)).aestronglyMeasurable
    have hwC : ∀ᵐ x ∂entrance p, ‖w x‖ ≤ 1 := Eventually.of_forall fun x => by
      by_cases h : x ∈ S
      · rw [show w x = 1 from indicator_of_mem h _, norm_one]
      · rw [show w x = 0 from indicator_of_notMem h _, norm_zero]; exact zero_le_one
    have hbC : ∀ h, ‖b h‖ ≤ 1 := fun h => by
      by_cases h' : h ∈ S'
      · rw [show b h = 1 from indicator_of_mem h' _, norm_one]
      · rw [show b h = 0 from indicator_of_notMem h' _, norm_zero]; exact zero_le_one
    have hint : ∀ φ : LQGMetric.TestOn ⊤, resonant p.r φ →
        ∫ h, h.character φ * b h ∂wpField p.r =
          ∫ x, x.2.character φ * w x ∂entrance p := fun φ hφ => by
      have hm := N21_2Fin.measurable_character (V := ⊤) hr hφ
      rw [← hsnd, integral_map measurable_snd.aemeasurable
        (f := fun h : WPField p.r => h.character φ * b h) (hm.mul hb).aestronglyMeasurable]
      exact integral_congr_ae (hwb.mono fun x hx => by simp only [hx])
    have hK : IsCompact (closure (points V)) := hVO.1
    have hloc := plane_local (r := p.r) hr hK
      ⟨0, interior_mono subset_closure (V.isOpen.interior_eq.symm ▸ h0)⟩ hVO.2 (b := b)
      (MemLp.of_bound hb.aestronglyMeasurable 1 (Eventually.of_forall hbC)) fun θ χ hχ => by
        have h1 := green_dir hp hJ hM hw hwC θ (by
          filter_upwards [hray'] with x hx _
          exact θ.2.2.2.trans (compl_subset_compl.2 (trace_sub hx.1.1 hx.2.1 h0 le_rfl))) 1 hχ
        simp only [one_smul, one_pow, one_mul] at h1
        rw [hint _ hχ, hint _ (resonant_add hχ (resonant_of_mass (mass_lapT θ)))]
        exact h1
    obtain ⟨b', hb', hbb'⟩ := hloc
    obtain ⟨C, hC, hCe⟩ := hb'.measurable (measurableSet_singleton (1 : ℂ))
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbb'] with h hh
    have h1 : h.part O ∈ C ↔ b' h = 1 := by
      have : h ∈ (fun x : WPField p.r => x.part O) ⁻¹' C ↔ h ∈ b' ⁻¹' {1} := by rw [hCe]
      exact this
    rw [h1, ← hh]
    constructor
    · exact fun h' => indicator_of_mem h' _
    · intro h'
      by_contra hn
      rw [show b h = 0 from indicator_of_notMem hn _] at h'
      exact zero_ne_one h'
  obtain ⟨k, hk, hke⟩ := known_factor (P := wpField p.r) (F := fun h : WPField p.r => h.part O)
    (M := fun h => g (f h)) key
  rw [← hsnd] at hke
  refine ⟨(hpart.comp measurable_snd).aemeasurable, k, hk, ?_⟩
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hke, hT, hray'] with x h1 h2 h3
  rw [← exitCurve_eq V h3.1, h2, h1]

/-- The form asked for by `N22_1Fin.graphExit_of_plane`. -/
theorem planeLocal : ∀ (p : Seed), p.good → ∀ (U V O : Window), exitWindow V U → exitWindow O U →
    insideCompactly V O → PlaneLocal p V O :=
  fun _ hp _ _ _ hV _ hVO => planeLocal_of_inside hp hV.1 hVO

end IGBlueprint.Lib.N22_1Local
