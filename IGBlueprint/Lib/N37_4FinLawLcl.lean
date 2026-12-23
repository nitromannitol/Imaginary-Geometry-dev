import IGBlueprint.Lib.N2_2Hull
import IGBlueprint.Lib.N4_5T
import IGBlueprint.Lib.N15_6
import IGBlueprint.S02Field

/-!
# Node 37.4, SealStep: a chord which avoids a compact set is read from the field outside

`event_lim`: a decreasing sequence of events whose conditional probabilities are read from a smaller σ-algebra, with a limit which is known
from the larger one. `chord_local`: whether the chord avoids an open set `W` is read from the field off a compact set `K` inside `W`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib

/-- **A limit of events.** -/
theorem event_lim {Ω : Type} {ℋ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hℋ : ℋ ≤ mΩ) {E : Set Ω} {F : ℕ → Set Ω} (hE : MeasurableSet[ℋ] E) (hF : ∀ n, MeasurableSet (F n))
    (h1 : ∀ n, ∀ᵐ ω ∂P, ω ∈ E → ω ∈ F n) (h2 : ∀ n, ∀ᵐ ω ∂P, ω ∈ F (n + 1) → ω ∈ F n)
    (h3 : ∀ᵐ ω ∂P, (∀ n, ω ∈ F n) → ω ∈ E) :
    ∀ᵐ ω ∂P, ω ∈ E ↔ Tendsto (fun n => (P[(F n).indicator fun _ => (1 : ℝ) | ℋ]) ω) atTop (𝓝 1) := by
  set v : ℕ → Ω → ℝ := fun n => P[(F n).indicator fun _ => (1 : ℝ) | ℋ] with hv
  have iF : ∀ n, Integrable ((F n).indicator fun _ => (1 : ℝ)) P := fun n => (integrable_const 1).indicator (hF n)
  have iE : Integrable (E.indicator fun _ => (1 : ℝ)) P := (integrable_const 1).indicator (hℋ _ hE)
  have a1 : ∀ n, v (n + 1) ≤ᵐ[P] v n := fun n => condExp_mono (iF _) (iF _) (by
    filter_upwards [h2 n] with ω h
    by_cases h' : ω ∈ F (n + 1)
    · rw [indicator_of_mem h', indicator_of_mem (h h')]
    · rw [indicator_of_notMem h']; exact indicator_nonneg (fun _ _ => zero_le_one) _)
  have a2 : ∀ n, E.indicator (fun _ => (1 : ℝ)) ≤ᵐ[P] v n := fun n => by
    have h := condExp_mono (m := ℋ) (μ := P) iE (iF n) (by
      filter_upwards [h1 n] with ω h
      by_cases h' : ω ∈ E
      · rw [indicator_of_mem h', indicator_of_mem (h h')]
      · rw [indicator_of_notMem h']; exact indicator_nonneg (fun _ _ => zero_le_one) _)
    rwa [condExp_of_stronglyMeasurable hℋ (stronglyMeasurable_const.indicator hE) iE] at h
  have a3 : ∀ n, v n ≤ᵐ[P] fun _ => 1 := fun n => by
    have h := condExp_mono (m := ℋ) (μ := P) (iF n) (integrable_const (1 : ℝ))
      (ae_of_all _ fun ω => indicator_le_self' (fun _ _ => zero_le_one) ω)
    rwa [condExp_const hℋ] at h
  -- the limit of the conditional probabilities
  set L : Ω → ℝ := fun ω => ⨅ n, v n ω with hL
  have b1 : ∀ᵐ ω ∂P, Tendsto (fun n => v n ω) atTop (𝓝 (L ω)) ∧ E.indicator (fun _ => (1 : ℝ)) ω ≤ L ω := by
    filter_upwards [ae_all_iff.2 a1, ae_all_iff.2 a2] with ω c1 c2
    have hb : BddBelow (range fun n => v n ω) := ⟨_, by rintro _ ⟨n, rfl⟩; exact c2 n⟩
    exact ⟨tendsto_atTop_ciInf (antitone_nat_of_succ_le c1) hb, le_ciInf c2⟩
  have hE0 : ∀ ω, 0 ≤ E.indicator (fun _ => (1 : ℝ)) ω := fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω
  have c1 : Tendsto (fun n => ∫ ω, v n ω ∂P) atTop (𝓝 (∫ ω, L ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (stronglyMeasurable_condExp.mono hℋ).aestronglyMeasurable)
      (integrable_const 1) (fun n => ?_) (b1.mono fun ω h => h.1)
    filter_upwards [a2 n, a3 n] with ω c2 c3
    rw [Real.norm_eq_abs, abs_of_nonneg ((hE0 ω).trans c2)]; exact c3
  have c2 : Tendsto (fun n => ∫ ω, v n ω ∂P) atTop (𝓝 (∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂P)) := by
    have e : ∀ n, ∫ ω, v n ω ∂P = ∫ ω, (F n).indicator (fun _ => (1 : ℝ)) ω ∂P := fun n => integral_condExp hℋ
    simp only [e]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (iF n).aestronglyMeasurable) (integrable_const 1)
      (fun n => ae_of_all _ fun ω => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)]
      exact indicator_le_self' (fun _ _ => zero_le_one) ω
    · filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2, h3] with ω d1 d2 d3
      by_cases h : ω ∈ E
      · rw [indicator_of_mem h]
        exact tendsto_const_nhds.congr fun n => (indicator_of_mem (d1 n h) _).symm
      · rw [indicator_of_notMem h]
        obtain ⟨N, hN⟩ := not_forall.1 fun h' => h (d3 h')
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => ?_)
        have : ω ∉ F n := by
          induction n, hn using Nat.le_induction with
          | base => exact hN
          | succ n _ ih => exact fun h' => ih (d2 n h')
        exact (indicator_of_notMem this _).symm
  have iL : Integrable L P := by
    refine Integrable.of_bound (C := 1) (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (stronglyMeasurable_condExp.mono hℋ).aestronglyMeasurable) (b1.mono fun ω h => h.1)) ?_
    filter_upwards [b1, a3 0, ae_all_iff.2 a1] with ω d1 d2 d3
    rw [Real.norm_eq_abs, abs_of_nonneg ((hE0 ω).trans d1.2)]
    exact (Antitone.le_of_tendsto (antitone_nat_of_succ_le d3) d1.1 0).trans d2
  have d : (fun ω => L ω - E.indicator (fun _ => (1 : ℝ)) ω) =ᵐ[P] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae (b1.mono fun ω h => sub_nonneg.2 h.2) (iL.sub iE)).1 ?_
    rw [integral_sub iL iE, tendsto_nhds_unique c1 c2, sub_self]
  filter_upwards [b1, d] with ω d1 d2
  have d2 : L ω = E.indicator (fun _ => (1 : ℝ)) ω := sub_eq_zero.1 d2
  constructor
  · intro h
    have := d1.1
    rwa [d2, indicator_of_mem h] at this
  · intro h
    by_contra h'
    have := tendsto_nhds_unique h d1.1
    rw [d2, indicator_of_notMem h'] at this
    exact one_ne_zero this

/-- **A path meets an open set before the end of its life.** -/
theorem meets_early {a : Stage} (ha : a.generated) {t : ℕ → ℝ≥0∞} (hlt : ∀ n, t n < a.life) (hlim : Tendsto t atTop (𝓝 a.life))
    {W : Set ℂ} (hW : IsOpen W) (h : (a.path.finiteTrace ∩ W).Nonempty) : ∃ n, (a.track (t n).toNNReal ∩ W).Nonempty := by
  obtain ⟨z, hz, hzW⟩ := h
  have hend : a.life ≠ ⊤ → a.η a.life.toNNReal = z → ∃ n, (a.track (t n).toNNReal ∩ W).Nonempty := by
    intro hl he
    have h1 : Tendsto (fun n => (t n).toNNReal) atTop (𝓝 a.life.toNNReal) := (ENNReal.tendsto_toNNReal hl).comp hlim
    have h2 : Tendsto (fun n => a.η (t n).toNNReal) atTop (𝓝 z) := by
      rw [← he]
      refine Tendsto.comp (ha.1.2.1 a.life.toNNReal (by simp [ENNReal.coe_toNNReal hl])) ?_
      refine tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n => ?_⟩
      show (((t n).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life
      rw [ENNReal.coe_toNNReal (hlt n).ne_top]; exact (hlt n).le
    obtain ⟨n, hn⟩ := (h2.eventually (hW.mem_nhds hzW)).exists
    exact ⟨n, _, ⟨_, ⟨zero_le, le_rfl⟩, rfl⟩, hn⟩
  have h1 : pt z ∈ a.path.trace := hz
  rw [N9_2Path.trace_path ha] at h1
  obtain ⟨u, -, hu⟩ := h1
  unfold Stage.fromTime at hu
  split_ifs at hu with h2
  · set s := (u / (1 - u)).toNNReal
    have he : a.η s = z := OnePoint.coe_injective hu
    rcases lt_or_ge (s : ℝ≥0∞) a.life with hs | hs
    · obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hs)).exists
      refine ⟨n, z, ⟨s, ⟨zero_le, ?_⟩, he⟩, hzW⟩
      exact (ENNReal.le_toNNReal_of_coe_le hn.le (hlt n).ne_top)
    · exact hend (ne_top_of_le_ne_top ENNReal.coe_ne_top hs) ((ha.2.2.1 s hs).symm.trans he)
  · unfold Stage.endPoint at hu
    split_ifs at hu with h3
    · exact absurd hu.symm (OnePoint.coe_ne_infty _)
    · exact hend h3 (OnePoint.coe_injective hu)

open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField LQGMetric SupercriticalConformalCovariance.GM24 in
/-- **Whether the chord avoids `W` is read from the field off a compact subset of `W`.** -/
theorem chord_local {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W) (hWH : W ⊆ H)
    (hKW : K ⊆ W) {O : Window} (hO : points O = H \ K) :
    ∃ Γ : Set (Fld O), MeasurableSet Γ ∧ ∀ᵐ x ∂paired k w, restrictField O x.2 ∈ Γ ↔ Disjoint x.1.finiteTrace W := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  have hP : IsProbabilityMeasure e.law := hC.1
  have hhm : Measurable h := hC.2.1.2.1
  obtain ⟨-, r, hann, hstop⟩ := n2_2 k w hk.1 hw.1 e.law F X B h hC
  obtain ⟨R, hR, hRae⟩ := hann hw
  set S := N4_5L.runMax R with hSdef
  have hS := N4_5L.runMax_stop hR
  have hSl : ∀ n, ∀ᵐ ω ∂e.law, S n ω < (X ω).life := fun n => by
    filter_upwards [hRae] with ω hω
    exact N4_5L.runMax_lt (fun j => (hω.2.1 j).1) n
  have hSt : ∀ᵐ ω ∂e.law, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life) := by
    filter_upwards [hRae] with ω hω
    rw [show (fun n => S n ω) = fun n => R n ω from funext (N4_5L.runMax_eq hω.1)]
    exact hω.2.2
  have hOH : O ≤ hWin := fun z hz => (hO ▸ hz : z ∈ H \ K).1
  have hres : Measurable fun g : HField => restrictField O g := N2_3R.measurable_restrictField hOH
  -- the path is a function of the field
  have hpair : e.law.map (fun ω => ((X ω).path, h ω)) = paired k w := by
    have ha := N4_5K.aem_pair hk.1 hw.1
    rw [← hlaw] at ha
    unfold paired
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable ha (hXm.prodMk hhm).aemeasurable]
    rfl
  have hpm : AEMeasurable (fun ω => ((X ω).path, h ω)) e.law := by
    have ha := N4_5K.aem_pair hk.1 hw.1
    rw [← hlaw] at ha
    exact ha.comp_aemeasurable (hXm.prodMk hhm).aemeasurable
  have hgr := N15_6.fieldGraph_graphPath hk.1 hw.1
  have hpath : ∀ᵐ ω ∂e.law, graphPath k w (h ω) = (X ω).path := ae_of_ae_map hpm (hpair ▸ hgr.2)
  -- the centred field and the local sets
  have hu₀ := N2_2Integrand.mean_ext w k
  have hT := isHarmonicDistOn_smoothDist hu₀.1
  set c : e.space → HField := centredField h (w.mean k) with hc
  have hcm : Measurable c := measurable_centredField hhm (w.mean k)
  have hh0 : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens c e.law := isZeroBoundaryGFF_centredField hC.2.1 hu₀
  have hloc : ∀ n, ∃ A : e.space → Set ℂ, Measurable[_, hittingSigma] A ∧
      (A =ᵐ[e.law] fun ω => H ∩ (X ω).track (S n ω).toNNReal) ∧ IsAvoidanceLocal A c e.law := fun n => by
    have h1 := (hstop (S n) (hS n) (hSl n)).1.1
    obtain ⟨A, hA, hAK, hlocA⟩ := IsLocalSet.exists_measurable_version h1 hhm
    have hl0 : IsLocalSet A c e.law := IsLocalSet.sub_dist hlocA hT
    exact ⟨A, hA, hAK, ((isLocalSet_tfae hh0 hA hl0.2.1).out 1 4).2 hl0⟩
  choose A hAm hAe hAl using hloc
  let Wo : Opens ℂ := ⟨W, hW⟩
  obtain ⟨G, hG, hGd⟩ := exists_markovMap Wo hWH
  have hd := hGd hh0
  choose g hg hge using fun n => hAl n Wo G hWH hG hd
  -- the outer part of the field is read off `K`
  have hmc : Measurable[aeSigma (MeasurableSpace.comap (fun ω => restrictField O (h ω)) inferInstance) e.law] fun ω => markovCompl G (c ω) := by
    obtain ⟨K', hK', hKK', hKW'⟩ := exists_compact_between hK hW hKW
    obtain ⟨V, hV, hKV, hVW, hVc⟩ := exists_open_between_and_isCompact_closure hK' hW hKW'
    obtain ⟨χ, hχs, hχr, hχsupp, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV hK'.isClosed hKV
    refine (@measurable_distOn_iff _ _ (aeSigma (MeasurableSpace.comap (fun ω => restrictField O (h ω)) inferInstance) e.law) _).2
      fun Φ => ?_
    obtain ⟨Z, hZ, hZe⟩ := exists_measurable_markovCompl_germ hh0 hWH hd (O := (O : Set ℂ)) (χ := χ) hχs
      (fun z => hχr (mem_range_self z)) (by rw [HasCompactSupport, tsupport, hχsupp]; exact hVc)
      (by rw [tsupport, hχsupp]; exact hVW) (fun z hz => by
        show z ∈ points O
        rw [hO]
        refine ⟨hz.2, fun hzK => ?_⟩
        have h1 : tsupport (fun z => 1 - χ z) ⊆ (interior K')ᶜ := closure_minimal (fun y hy hy' =>
          hy (by show 1 - χ y = 0; rw [← (hχ1 y).1 (interior_subset hy'), sub_self])) isOpen_interior.isClosed_compl
        exact h1 hz.1 (hKK' hzK)) Φ
    have hle : fieldSigmaOn c (O : Set ℂ) ≤ MeasurableSpace.comap (fun ω => restrictField O (h ω)) inferInstance := iSup₂_le fun ψ hψ => by
      have h1 : (fun ω => c ω ψ) = (fun T : Fld O => T (asTest O ψ) - smoothDist upperHalfPlaneOpens (w.mean k) ψ) ∘
          fun ω => restrictField O (h ω) := funext fun ω => by
        have h2 : asTest hWin (asTest O ψ) = ψ := TestFunction.ext fun x => by
          have h3 : (asTest O ψ : ℂ → ℝ) = ψ := N2_3.coe_asTest ψ hψ
          rw [N2_3.coe_asTest _ ((asTest O ψ).tsupport_subset.trans hOH), h3]
        show h ω ψ - _ = restrictField O (h ω) (asTest O ψ) - _
        rw [N2_3R.restrictField_apply hOH, h2]
        rfl
      rw [h1, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (((measurable_distOn_apply _).sub measurable_const).comap_le)
    intro D hD
    exact ⟨Z ⁻¹' D, hle _ (hZ hD), by
      filter_upwards [hZe] with ω hω
      show (markovCompl G (c ω) Φ ∈ D) = (Z ω ∈ D)
      rw [← hω]⟩
  -- the event and its limit
  let D : Set Curve := {b | Disjoint b.finiteTrace W}
  have hDm : MeasurableSet D := by
    have h1 := (N4_5ZR.measurableSet_meet hW).compl
    convert h1 using 1
    ext b
    simp only [D, mem_ofPred_eq, mem_compl_iff, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
  let E : Set e.space := (fun ω => graphPath k w (h ω)) ⁻¹' D
  have hE : MeasurableSet[MeasurableSpace.comap c inferInstance] E := by
    refine ⟨(fun T : HField => graphPath k w (T - (-smoothDist upperHalfPlaneOpens (w.mean k)))) ⁻¹' D,
      (hgr.1.comp (measurable_sub_dist _)) hDm, ?_⟩
    ext ω
    show graphPath k w (h ω - _ - -_) ∈ D ↔ graphPath k w (h ω) ∈ D
    rw [sub_neg_eq_add, sub_add_cancel]
  have hF : ∀ n, MeasurableSet {ω | Disjoint (A n ω) W} := fun n => by
    have h1 := (hAm n (MeasurableSpace.measurableSet_generateFrom ⟨W, hW, hWH, rfl⟩)).compl
    convert h1 using 1
    ext ω
    show Disjoint (A n ω) W ↔ ¬ (A n ω ∩ W).Nonempty
    rw [not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
  have hAD : ∀ᵐ ω ∂e.law, ∀ n, Disjoint (A n ω) W ↔ Disjoint ((X ω).track (S n ω).toNNReal) W := by
    filter_upwards [ae_all_iff.2 hAe] with ω h1 n
    rw [h1 n]
    refine ⟨fun h2 => disjoint_left.2 fun z hz hzW => disjoint_left.1 h2 ⟨hWH hzW, hz⟩ hzW, fun h2 => h2.mono_left inter_subset_right⟩
  have hlim := event_lim (P := e.law) hcm.comap_le hE hF (fun n => by
      filter_upwards [hAD, hpath, hfg] with ω h1 h2 h3 h4
      refine (h1 n).2 (Disjoint.mono_left ?_ (h2 ▸ h4 : Disjoint (X ω).path.finiteTrace W))
      rintro _ ⟨s, -, rfl⟩; exact N4_5Q.mem_finiteTrace h3.2 s)
    (fun n => by
      filter_upwards [hAD, hSl (n + 1)] with ω h1 h2 h4
      refine (h1 n).2 (((h1 (n + 1)).1 h4).mono_left (image_mono (Icc_subset_Icc_right ?_)))
      exact ENNReal.toNNReal_mono h2.ne_top (N4_5L.runMax_le_succ R n ω))
    (by
      filter_upwards [hAD, hpath, hfg, ae_all_iff.2 hSl, hSt] with ω h1 h2 h3 h4 h5 h6
      show Disjoint (graphPath k w (h ω)).finiteTrace W
      rw [h2]
      by_contra h7
      obtain ⟨n, hn⟩ := meets_early h3.2 h4 h5 hW (not_disjoint_iff_nonempty_inter.1 h7)
      exact not_disjoint_iff_nonempty_inter.2 hn ((h1 n).1 (h6 n)))
  -- the event as an event of the field off `K`
  obtain ⟨E', ⟨Γ, hΓ, rfl⟩, hE'⟩ := hmc (measurableSet_tendsto (l := atTop) (𝓝 (1 : ℝ)) hg)
  refine ⟨Γ, hΓ, ?_⟩
  rw [← hpair]
  have hset : MeasurableSet {x : Curve × HField | restrictField O x.2 ∈ Γ ↔ x.1 ∈ D} := by
    have h1 : MeasurableSet {x : Curve × HField | restrictField O x.2 ∈ Γ} := (hres.comp measurable_snd) hΓ
    have h2 : MeasurableSet {x : Curve × HField | x.1 ∈ D} := measurable_fst hDm
    exact h1.iff h2
  refine (ae_map_iff hpm hset).2 ?_
  filter_upwards [hlim, hE'.mem_iff, ae_all_iff.2 hge, hpath] with ω h1 h2 h3 h4
  show restrictField O (h ω) ∈ Γ ↔ (X ω).path ∈ D
  rw [← h4]
  refine (Iff.trans h1 ?_ : graphPath k w (h ω) ∈ D ↔ _).symm
  refine Iff.trans ?_ h2
  show _ ↔ Tendsto (fun n => g n (markovCompl G (c ω))) atTop (𝓝 1)
  simp only [← h3]
  rfl

end IGBlueprint.Lib.N37_4Fin
