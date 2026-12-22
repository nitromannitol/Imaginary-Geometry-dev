import IGBlueprint.Lib.N27_3SlitChartDefs
import IGBlueprint.Lib.N27_3_HistCut
import IGBlueprint.Lib.N27_1FrozenRead

/-! Node 27.3, slit transfer: the chart of one ray at a disk stop, written as a measurable
function of the stopped history.

* `measurable_compactInverse`: the inverse of a continuous function on a compact set, at a point
  with a unique preimage, depends measurably on parameters.
* `measurable_firstHit`: the first time a continuous path meets a closed set is measurable.
* `exists_histChart`: the point of the listed nest which the opening at the stop sends to a point
  of the slit chart. The slit is read from the history itself. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1
open IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N22_1

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N24_5.sph_borel'

attribute [-instance] IGBlueprint.curveTopology in
theorem measurable_curve_ofRaw : Measurable Curve.ofRaw :=
  CurveBorel.continuous_ofRaw.measurable

/-- A compact inverse is measurable. Nothing is assumed where the preimage is not unique. -/
theorem measurable_compactInverse {Ω : Type*} [MeasurableSpace Ω] {K : Set ℂ} (hK : IsCompact K)
    (f : Ω → ℂ → ℂ) (y : Ω → ℂ) (hf : ∀ z ∈ K, Measurable fun ω => f ω z) (hy : Measurable y) :
    ∃ ψ : Ω → ℂ, Measurable ψ ∧ ∀ (ω : Ω) (ζ : ℂ), ContinuousOn (f ω) K → ζ ∈ K → f ω ζ = y ω →
      (∀ ζ' ∈ K, f ω ζ' = y ω → ζ' = ζ) → ψ ω = ζ := by
  rcases K.eq_empty_or_nonempty with hK0 | hK0
  · exact ⟨fun _ => 0, measurable_const, fun ω ζ _ hζ => absurd hζ (by simp [hK0])⟩
  haveI : Nonempty K := hK0.to_subtype
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
  let P : ℕ → Ω → ℕ → Prop := fun m ω n =>
    ‖f ω (d n) - y ω‖ < 1 / ((m : ℝ) + 1) ∨
      ((∀ n', ¬‖f ω (d n') - y ω‖ < 1 / ((m : ℝ) + 1)) ∧ n = 0)
  have hex (m : ℕ) (ω : Ω) : ∃ n, P m ω n := by
    by_cases h : ∃ n, ‖f ω (d n) - y ω‖ < 1 / ((m : ℝ) + 1)
    · exact h.imp fun n hn => Or.inl hn
    · exact ⟨0, Or.inr ⟨not_exists.1 h, rfl⟩⟩
  have hmeas (m n : ℕ) : MeasurableSet {ω | ‖f ω (d n) - y ω‖ < 1 / ((m : ℝ) + 1)} :=
    measurableSet_lt ((hf _ (d n).2).sub hy).norm measurable_const
  have hPm (m n : ℕ) : MeasurableSet {ω | P m ω n} := by
    have hnone : MeasurableSet {ω | ∀ n', ¬‖f ω (d n') - y ω‖ < 1 / ((m : ℝ) + 1)} := by
      have h : {ω | ∀ n', ¬‖f ω (d n') - y ω‖ < 1 / ((m : ℝ) + 1)}
          = ⋂ n', {ω | ‖f ω (d n') - y ω‖ < 1 / ((m : ℝ) + 1)}ᶜ := by
        ext ω; simp
      rw [h]
      exact MeasurableSet.iInter fun n' => (hmeas m n').compl
    exact (hmeas m n).union (hnone.inter (MeasurableSet.const _))
  let s : ℕ → Ω → ℂ := fun m ω => (d (Nat.find (hex m ω)) : ℂ)
  have hsm (m : ℕ) : Measurable (s m) :=
    (measurable_from_nat (f := fun n => (d n : ℂ))).comp (measurable_find (hex m) (hPm m))
  refine ⟨fun ω => limUnder atTop fun m => s m ω,
    (StronglyMeasurable.limUnder fun m => (hsm m).stronglyMeasurable).measurable,
    fun ω ζ hc hζ he huni => ?_⟩
  refine Tendsto.limUnder_eq (hK.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun m => (d (Nat.find (hex m ω))).2) fun a ha hcl => huni a ha ?_)
  have hclose (m : ℕ) : ‖f ω (s m ω) - y ω‖ < 1 / ((m : ℝ) + 1) := by
    have hsome : ∃ n, ‖f ω (d n) - y ω‖ < 1 / ((m : ℝ) + 1) := by
      have hcz : ContinuousWithinAt (f ω) K ζ := hc ζ hζ
      obtain ⟨δ, hδ, hδf⟩ := Metric.continuousWithinAt_iff.1 hcz (1 / ((m : ℝ) + 1))
        (by positivity)
      obtain ⟨n, hn⟩ := hd.exists_dist_lt (⟨ζ, hζ⟩ : K) hδ
      refine ⟨n, ?_⟩
      have := hδf (d n).2 (by rw [dist_comm]; exact hn)
      rwa [dist_eq_norm, he] at this
    rcases Nat.find_spec (hex m ω) with h | h
    · exact h
    · exact absurd hsome (not_exists.2 h.1)
  have hlim : Tendsto (fun m => f ω (s m ω)) atTop (𝓝 (y ω)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    exact squeeze_zero (fun _ => norm_nonneg _) (fun m => (hclose m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, hφ, hφa⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq hcl
  have h1 : Tendsto (fun m => f ω (s (φ m) ω)) atTop (𝓝 (f ω a)) := by
    refine (hc a ha).tendsto.comp ?_
    exact tendsto_nhdsWithin_iff.2
      ⟨hφa, Eventually.of_forall fun m => (d (Nat.find (hex (φ m) ω))).2⟩
  exact tendsto_nhds_unique h1 (hlim.comp hφ.tendsto_atTop)

/-- The first time a continuous path meets a closed set. -/
theorem measurable_firstHit {Ω : Type*} [MeasurableSpace Ω] (q : Ω → ℝ → ℂ)
    (hq : ∀ ω, Continuous (q ω)) (hm : ∀ x, Measurable fun ω => q ω x) {τ : Ω → ℝ}
    (hτ : Measurable τ) {F : Set ℂ} (hF : IsClosed F) :
    ∃ u : Ω → ℝ, Measurable u ∧ ∀ (ω : Ω) (u0 : ℝ) (z : ℂ), u0 ≤ τ ω → q ω u0 ∈ F →
      (∀ x < u0, q ω x ∉ F) → Tendsto (q ω) atBot (𝓝 z) → z ∉ F → u ω = u0 := by
  let M : ℚ → Ω → ℝ := fun a ω => ⨅ r : ℚ, infDist (q ω (min (r : ℝ) a)) F
  have hM (a : ℚ) : Measurable (M a) :=
    Measurable.iInf fun r => (continuous_infDist_pt F).measurable.comp (hm _)
  refine ⟨fun ω => ⨅ a : ℚ, if M a ω = 0 then (a : ℝ) else τ ω + 1,
    Measurable.iInf fun a => Measurable.ite (measurableSet_eq_fun (hM a) measurable_const)
      measurable_const (hτ.add_const 1), fun ω u0 z hu hmem hfirst hlim hz => ?_⟩
  have hne : F.Nonempty := ⟨_, hmem⟩
  have hbdd (a : ℚ) : BddBelow (range fun r : ℚ => infDist (q ω (min (r : ℝ) a)) F) :=
    ⟨0, forall_mem_range.2 fun _ => infDist_nonneg⟩
  have hdc : Continuous fun x => infDist (q ω x) F := (continuous_infDist_pt F).comp (hq ω)
  have hge (a : ℚ) (ha : u0 ≤ a) : M a ω = 0 := by
    refine le_antisymm ?_ (le_ciInf fun _ => infDist_nonneg)
    have hcl : u0 ∈ closure (range fun r : ℚ => min (r : ℝ) a) := by
      have h := (Rat.denseRange_cast (𝕜 := ℝ)).closure_range
      have hc : Continuous fun x : ℝ => min x a := continuous_id.min continuous_const
      have := mem_closure_image (s := range ((↑) : ℚ → ℝ)) (hc.continuousAt (x := u0))
        (by rw [h]; trivial)
      rw [← range_comp] at this
      rwa [min_eq_left ha] at this
    have hsub : closure (range fun r : ℚ => min (r : ℝ) a) ⊆
        {x | M a ω ≤ infDist (q ω x) F} :=
      closure_minimal (range_subset_iff.2 fun r => ciInf_le (hbdd a) r)
        (isClosed_le continuous_const hdc)
    have h0 : M a ω ≤ infDist (q ω u0) F := hsub hcl
    rwa [infDist_zero_of_mem hmem] at h0
  have hlt (a : ℚ) (ha : (a : ℝ) < u0) : M a ω ≠ 0 := by
    have hzpos : 0 < infDist z F := (hF.notMem_iff_infDist_pos hne).1 hz
    have hev : ∀ᶠ x in atBot, infDist z F / 2 < infDist (q ω x) F :=
      (((continuous_infDist_pt F).tendsto z).comp hlim).eventually (lt_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atBot.1 hev
    obtain ⟨c, hcpos, hc⟩ : ∃ c > 0, ∀ x ≤ (a : ℝ), c ≤ infDist (q ω x) F := by
      rcases le_or_gt N (a : ℝ) with hNa | hNa
      · obtain ⟨x0, hx0, hmin⟩ := (isCompact_Icc (a := N) (b := (a : ℝ))).exists_isMinOn
          (nonempty_Icc.2 hNa) hdc.continuousOn
        have hx0pos : 0 < infDist (q ω x0) F :=
          (hF.notMem_iff_infDist_pos hne).1 (hfirst x0 (lt_of_le_of_lt hx0.2 ha))
        refine ⟨min (infDist (q ω x0) F) (infDist z F / 2), lt_min hx0pos (by linarith),
          fun x hx => ?_⟩
        rcases le_or_gt x N with h | h
        · exact (min_le_right _ _).trans (hN x h).le
        · exact (min_le_left _ _).trans (hmin ⟨h.le, hx⟩)
      · exact ⟨infDist z F / 2, by linarith, fun x hx => (hN x (hx.trans hNa.le)).le⟩
    intro h0
    have : c ≤ M a ω := le_ciInf fun r => hc _ (min_le_right _ _)
    linarith
  have hlow (a : ℚ) : u0 ≤ if M a ω = 0 then (a : ℝ) else τ ω + 1 := by
    split_ifs with h
    · exact not_lt.1 fun hc => hlt a hc h
    · linarith
  refine le_antisymm ?_ (le_ciInf hlow)
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hb
  refine (ciInf_le ⟨u0, forall_mem_range.2 hlow⟩ a).trans ?_
  rw [if_pos (hge a ha1.le)]
  exact ha2.le

/-- The chart of the opening at a disk stop, composed backwards with the slit chart, is a
measurable function of the stopped history. -/
theorem exists_histChart (T : CapOpening.Template) (ρ : ℝ) (Φ : Curve → SphereMap)
    (hΦ : Measurable fun p : Curve × ℂ => localCoord (Φ p.1) p.2) (z : ℂ) {F : Set ℂ}
    (hF : IsClosed F) (hzF : z ∉ F) {K : Set ℂ} (hK : IsCompact K) :
    ∃ ψ : (ℝ × PlaneRay) × ℂ → ℂ, Measurable ψ ∧
      ∀ (e : PlaneRay), e.generated → e ∈ planeCont → ∀ (a : Passage) (τ u : ℝ), u ≤ τ →
        (∀ x ≤ τ, a.pos x = e.η x + z) → a.pos u ∈ F → (∀ x < u, a.pos x ∉ F) →
        ∀ w ζ : ℂ, ζ ∈ K →
          ContinuousOn (fun v => localCoord (e.inv τ)
            ((CapOpening.opening ρ T (τ, e.absolute τ)).f v)) K →
          MapsTo (CapOpening.opening ρ T (τ, e.absolute τ)).f K (closure D) →
          localCoord (e.inv τ) ((CapOpening.opening ρ T (τ, e.absolute τ)).f ζ)
            = localCoord (Φ (a.piece u τ)) w - z →
          (∀ ζ' ∈ K, localCoord (e.inv τ) ((CapOpening.opening ρ T (τ, e.absolute τ)).f ζ')
            = localCoord (Φ (a.piece u τ)) w - z → ζ' = ζ) →
          ψ ((τ, e.absolute τ), w) = ζ := by
  obtain ⟨Gc, hGcm, hGc⟩ := FieldRead.exists_prefixChartRead
  -- the path of the history and its first hit
  let q : ℝ × PlaneRay → ℝ → ℂ := fun c x => (planeContinuous c.2).η x + z
  have hqc (c : ℝ × PlaneRay) : Continuous (q c) :=
    (planeContinuous_cont c.2).1.2.add continuous_const
  have hqm {Ω : Type} [MeasurableSpace Ω] (R : Ω → ℝ × PlaneRay) (hR : Measurable R)
      (s : Ω → ℝ) (hs : Measurable s) : Measurable fun ω => q (R ω) (s ω) :=
    ((measurable_planeEval (measurable_planeContinuous.comp (measurable_snd.comp hR))
      (fun _ => planeContinuous_cont _) hs).2.2).add_const z
  have hqx (x : ℝ) : Measurable fun c : ℝ × PlaneRay => q c x := by
    exact ((measurable_planeEval (measurable_planeContinuous.comp measurable_snd)
      (fun c : ℝ × PlaneRay => planeContinuous_cont c.2)
      (measurable_const (a := x))).2.2).add_const z
  obtain ⟨um, hum, hu0⟩ := measurable_firstHit q hqc hqx measurable_fst hF
  -- the slit read from the history
  let raw : ℝ × PlaneRay → RawCurve := fun c =>
    ⟨fun s => pt (q c (um c + (c.1 - um c) * s)),
      OnePoint.continuous_coe.comp ((hqc c).comp (by fun_prop))⟩
  have hraw : Measurable raw := by
    refine ContinuousMap.measurable_iff_eval.2 fun s => ?_
    have hs : Measurable fun c : ℝ × PlaneRay => um c + (c.1 - um c) * (s : ℝ) :=
      hum.add ((measurable_fst.sub hum).mul_const _)
    exact OnePoint.continuous_coe.measurable.comp (hqm _root_.id measurable_id _ hs)
  let piece : ℝ × PlaneRay → Curve := fun c => Curve.ofRaw (raw c)
  have hpiece : Measurable piece := measurable_curve_ofRaw.comp hraw
  -- the opening map of the history, read from its prefix curve
  have hO : Measurable fun p : (ℝ × PlaneRay) × ℂ => (CapOpening.opening ρ T p.1).f p.2 := by
    have hfst : Measurable (Prod.fst : (ℝ × PlaneRay) × ℂ → ℝ × PlaneRay) := measurable_fst
    have hc := (CapOpening.measurable_cis_w (ρ := ρ) (T := fun _ => T)
      (ι := fun _ : ℝ × PlaneRay => 0)).comp hfst
    have hz : Measurable fun p : (ℝ × PlaneRay) × ℂ => (CapOpening.opening ρ T p.1).z :=
      measurable_const
    have hs : Measurable fun p : (ℝ × PlaneRay) × ℂ => star (CapOpening.opening ρ T p.1).z :=
      continuous_star.measurable.comp hz
    unfold Opening.f Opening.poleImage
    exact (((hc.mul hs).div hz).mul (measurable_snd.sub hz)).div (measurable_snd.sub hs)
  let g : (ℝ × PlaneRay) → ℂ → ℂ := fun c v =>
    value (Gc (prefixRead c, (CapOpening.opening ρ T c).f v))
  have hg (v : ℂ) : Measurable fun p : (ℝ × PlaneRay) × ℂ => g p.1 v := by
    have h1 : Measurable fun p : (ℝ × PlaneRay) × ℂ => (prefixRead p.1,
        (CapOpening.opening ρ T p.1).f v) :=
      (measurable_prefixRead.comp measurable_fst).prodMk
        (hO.comp (measurable_fst.prodMk measurable_const))
    exact N1_1.measurable_value.comp (hGcm.comp h1)
  have hy : Measurable fun p : (ℝ × PlaneRay) × ℂ => localCoord (Φ (piece p.1)) p.2 - z :=
    (hΦ.comp ((hpiece.comp measurable_fst).prodMk measurable_snd)).sub_const z
  obtain ⟨ψ, hψm, hψ⟩ := measurable_compactInverse hK
    (fun p : (ℝ × PlaneRay) × ℂ => g p.1) _ (fun v _ => hg v) hy
  refine ⟨ψ, hψm, fun e he hc a τ u huτ hpos hmem hfirst w ζ hζ hcont hmaps hval huni => ?_⟩
  set c : ℝ × PlaneRay := (τ, e.absolute τ) with hcdef
  have hac : e.absolute τ ∈ planeCont := CodedAE.cont_absolute hc τ
  have hpc : planeContinuous c.2 = e.absolute τ := if_pos hac
  have hqe (x : ℝ) (hx : x ≤ τ) : q c x = a.pos x := by
    show (planeContinuous c.2).η x + z = a.pos x
    rw [hpc, hpos x hx, StopAgree.absolute_eta_of_le hx]
  have hum' : um c = u := by
    refine hu0 c u z huτ (by rw [hqe u huτ]; exact hmem)
      (fun x hx => by rw [hqe x (hx.le.trans huτ)]; exact hfirst x hx) ?_ hzF
    have h := (FrozenRead.tendsto_eta_absolute (he 0).1 τ).add_const z
    rw [zero_add] at h
    refine h.congr fun x => ?_
    show (e.absolute τ).η x + z = (planeContinuous c.2).η x + z
    rw [hpc]
  have hpiecec : piece c = a.piece u τ := by
    symm
    refine N17_2Chart.ofFun_eq fun s => ?_
    have hle : u + (τ - u) * (s : ℝ) ≤ τ := by
      have := mul_le_of_le_one_right (sub_nonneg.2 huτ) s.2.2
      linarith
    show pt (q c (um c + (c.1 - um c) * (s : ℝ))) = pt (a.pos (u + (τ - u) * (s : ℝ)))
    rw [hum', hqe _ hle]
  have hgc : EqOn (g c) (fun v => localCoord (e.inv τ) ((CapOpening.opening ρ T c).f v)) K := by
    intro v hv
    have h := FrozenRead.chart_absolute hGc he hc (le_refl τ)
      ((CapOpening.opening ρ T c).f v) (hmaps hv)
    rw [StopAgree.inv_absolute le_rfl] at h
    exact congrArg value h
  refine hψ (c, w) ζ (hcont.congr hgc) hζ ?_ fun ζ' hζ' h => huni ζ' hζ' ?_
  · show g c ζ = localCoord (Φ (piece c)) w - z
    rw [hgc hζ, hpiecec]
    exact hval
  · change g c ζ' = localCoord (Φ (piece c)) w - z at h
    rwa [hgc hζ', hpiecec] at h

end IGBlueprint.Lib.N27_3
