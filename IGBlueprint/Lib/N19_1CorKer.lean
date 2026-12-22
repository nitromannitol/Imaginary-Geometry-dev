import IGBlueprint.Lib.N19_1CorPiece

/-!
# Node 19.1, corrected: the pieces of the past given its two walks

`past_pieces`: given the walks, the pieces of the past in the gaps of its walls are independent chords, each with a
filling word which reads `crit K` at points of the arc and the old weights at rational points of the old boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_1Cor

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Theorem14
open IGBlueprint.Lib.FlowLineLaw (drvPath)
open IGBlueprint.Lib.N16_1Fin (Nice)
open IGBlueprint.Lib.N15_1 (walksPast walk_right walk_left)
open IGBlueprint.Lib.N17_1Fin (lam_pos dual_pos' ordOf lam_shift frontier_unique chart_scale gap_common piece_eq
  chord_ext trace_of_finite measurable_drv dil_cont)

variable {K : ℝ} {w : Word} {x : ℝ} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

/-- The left walk only meets the old boundary beyond the landing gap. -/
theorem past_gap (hK : 4 < K) (hw : w.filling K) (hx : 0 < x)
    (F : N17_1Fin.Frame K (pastS K w x) (pastW K w x) P h X E) :
    ∀ᵐ ω ∂P, ∀ u : ℝ, u < 0 → (u : ℂ) ∈ boundaryWalkSet (dual K) (pastS K w x) E .left ω → u < -x⁻¹ := by
  filter_upwards [past_edge hK hw hx F, F.front hK] with ω he ⟨L, R, f, fL, _⟩ u hu hm
  by_contra h1
  rw [← fL] at hm
  exact he.gap u (not_lt.1 h1) hu (f.floorL.subset ⟨hm, ⟨u, hu.le, rfl⟩⟩).1

/-- **The pieces of the past given the two walks.** -/
theorem past_pieces (hK4 : 4 < K) (hw : w.filling K) (hx : 0 < x)
    (F : N17_1Fin.Frame K (pastS K w x) (pastW K w x) P h X E) :
    ∀ᵐ ω₀ ∂P, ∀ L R c₀ : Curve, frontierOrder L R c₀ →
      L.finiteTrace = boundaryWalkSet (dual K) (pastS K w x) E .left ω₀ →
      R.finiteTrace = boundaryWalkSet (dual K) (pastS K w x) E .right ω₀ →
      (∀ C : Chamber, C.gap L R → ∃ v, Reads K w x C.chart v ∧
        HasLawOn (condExpKernel P (walksPast (dual K) (pastS K w x) E) ω₀)
        (fun ω => C.piece ((X ω).path.map exchange)) (chordIn C.chart K v)) ∧
      ∀ (n : ℕ) (f : Fin n → Chamber), Function.Injective f → (∀ i, (f i).gap L R) →
        iIndepFun (fun i ω => (f i).piece ((X ω).path.map exchange))
          (condExpKernel P (walksPast (dual K) (pastS K w x) E) ω₀) := by
  have hK0 : 0 < K := by linarith
  have hk := N15_1.dual_pos hK4
  have hk4 := N15_1.dual_lt_four hK4
  have hζ : ∀ᵐ ω ∂P, (X ω).life = ⊤ := F.live.mono fun _ hl => hl.2.1
  have hcomp := IsCenteredCounterflowDriver.componentKernels hk hk4 (pastS K w x).value (pastS K w x).changes F.valid F.gff F.flow hζ E
    (fun s hs => (F.hist s hs).1) (fun s hs => (F.hist s hs).2)
  have hctx := N15_1.ae_context P (pastS K w x) h X E hK4 F.valid F.gff F.flow (F.live.mono fun _ hl => ⟨hl.2.1, hl.1⟩) F.hist
  have hnr := N15_1.relative_facts hk hk4 F.valid F.gff F.flow hζ
  have hlive : ∀ᵐ ω ∂P, Nice (X ω) ∧ ∀ t : ℝ≥0, 0 < t → (X ω).η t ≠ 0 := by
    filter_upwards [F.live, hnr] with ω h1 h2
    exact ⟨h1, h2.2.2 _ h1.trace⟩
  filter_upwards [hcomp, hctx, past_line hK4 hw hx F, past_gap hK4 hw hx F, CondKernelAe.ae_ae_condExpKernel (m := walksPast (dual K) (pastS K w x) E) hlive]
    with ω₀ hcomp ⟨⟨γR, γL, heR, heL, hfR, hfL⟩, hf⟩ hv hgap₀ hlive L R c₀ hfront hLe hRe
  set ν := condExpKernel P (walksPast (dual K) (pastS K w x) E) ω₀ with hν
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  obtain ⟨-, -, -, -, hB, hshape, -⟩ := hf γR γL heR heL hfR hfL
  have hpR := N15_1.properCurve_of_flow hfR
  have hpL := N15_1.properCurve_of_flow hfL
  have hR0 : γR 0 = 0 := hfR.2.2.1
  have hL0 : γL 0 = 0 := hfL.2.2.1
  have hco := hB.2.2.1
  -- the walls are the chords of the walks
  have hLc : L = N15_1.chordOf hpL := chord_ext hfront.1 (N15_1.chordOf_simple hpL) hfront.2.2.1
    (N15_1.chordOf_halfChord hpL hL0) (by rw [N15_1.chordOf_finiteTrace, heL, hLe])
  have hRc : R = N15_1.chordOf hpR := chord_ext hfront.2.1 (N15_1.chordOf_simple hpR) hfront.2.2.2.1
    (N15_1.chordOf_halfChord hpR hR0) (by rw [N15_1.chordOf_finiteTrace, heR, hRe])
  have hclR : IsClosed R.finiteTrace := by
    rw [hRe, ← heR]; exact GW3SidedProof.isClosed_range_of_isProperCurve hpR hR0
  have hclL : IsClosed L.finiteTrace := by
    rw [hLe, ← heL]; exact GW3SidedProof.isClosed_range_of_isProperCurve hpL hL0
  -- the charts
  have hcomp' : (∀ V ∈ betweenComponents R.finiteTrace L.finiteTrace, ∃ c : InteractingSLE.Chart,
      IsComponentChart R.finiteTrace L.finiteTrace V c) := by
    rw [hRe, hLe, walk_right, walk_left]; exact hcomp.1
  classical
  let cs : Set ℂ → InteractingSLE.Chart := fun V =>
    if hV : V ∈ betweenComponents R.finiteTrace L.finiteTrace then (hcomp' V hV).choose else default
  have hcs : ∀ V ∈ betweenComponents R.finiteTrace L.finiteTrace,
      IsComponentChart R.finiteTrace L.finiteTrace V (cs V) := fun V hV => by
    simp only [cs, dite_eq_left hV]
    exact (hcomp' V hV).choose_spec
  have hcs' := hcs
  rw [hRe, hLe, walk_right, walk_left] at hcs'
  obtain ⟨ℓ, hC, WC, ζC, hdata, hind⟩ := hcomp.2 cs hcs'
  rw [← walk_right, ← walk_left, ← hRe, ← hLe] at hdata
  -- one gap
  have hone : ∀ C : Chamber, C.gap L R → ∀ V ∈ betweenComponents R.finiteTrace L.finiteTrace, C.U = pt '' V →
      ∃ β : ℝ, 0 < β ∧ ∃ v : Word, v.ordered ∧ Reads K w x C.chart (N61_1.wdil β v) ∧
        AEMeasurable (fun ω => drvPath (fun t => WC V t ω) ⊤) ν ∧
        ν.map (fun ω => drvPath (fun t => WC V t ω) ⊤) = chordal K v ∧
        ∀ᵐ ω ∂ν, C.piece ((X ω).path.map exchange) =
          ((drvPath (fun t => WC V t ω) ⊤).map (dilation β)).map C.chart := by
    intro C hgap V hV hU
    have hVo : IsOpen V := GW4Reg.isOpen_of_mem_betweenComponents hclR hclL hV
    have hVR : ∀ z ∈ V, z ∉ R.finiteTrace := by
      obtain ⟨z, -, -, -, rfl⟩ := hV
      exact fun w hw hwR => (connectedComponentIn_subset _ _ hw).2 (Or.inl hwR)
    have hst : StripChart C.chart C.U C.enter C.leave := Classical.epsilon_spec hgap.1
    have hV' : V ∈ betweenComponents (range γR) (range γL) := by rw [heR, heL, ← hRe, ← hLe]; exact hV
    obtain ⟨s, t, u, v, hs⟩ := hshape.1 V hV'
    have hCe : C = N15_1.chamberOf γR V s u :=
      (N15_1.chord_gap_of hpL hpR hL0 hR0 hco hV' hs).2 C (by rw [← hLc, ← hRc]; exact hgap) hU
    have hlea : C.leave = pt (γR s) := by rw [hCe]; rfl
    have hch := hcs V hV
    obtain ⟨p₀, hp₀, -, -⟩ := hch.2.2.2.2.1 0
    rw [Complex.ofReal_zero] at hp₀
    have hp₀' : pt p₀ = C.leave := by
      rw [hlea, hshape.2.1 V hV' s t u v hs (cs V) (by rw [heR, heL, ← hRe, ← hLe]; exact hch) p₀ hp₀]
    obtain ⟨β, hβ, hsc⟩ := chart_scale (hU ▸ N15_7Fin.chart_exchange hst) hVo hclR hclL hVR
      (fun z h1 h2 h3 => gap_common hgap hfront.1 hfront.2.1 hfront.2.2.2.2.1
        (by rw [trace_of_finite hfront.2.2.2.1]; exact h1) (by rw [trace_of_finite hfront.2.2.1]; exact h2)
        (hU ▸ h3)) hch hp₀ hp₀'
    obtain ⟨-, -, ⟨bC, JC, hbC, hbd, hgC⟩, hWC, htr⟩ := hdata V hV
    -- the data
    have hends : ∀ x : ℝ, x ≠ 0 → ∀ p : ℂ, Tendsto (cs V).2.1 (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 p) →
        ¬ (p ∈ R.finiteTrace ∧ p ∈ L.finiteTrace) := by
      intro x hx p hp ⟨h1, h2⟩
      have h3 := N17_1Fin.value_not_end hst hβ hsc hx hp
      have hnb := N6_6.neBot_real x
      have hcl : p ∈ closure V := mem_closure_of_tendsto hp (by
        filter_upwards [self_mem_nhdsWithin] with z hz using hch.2.2.1 hz)
      have h4 : pt p ∈ frontier C.U := by
        have ho : IsOpen (pt '' V) := OnePoint.isOpenMap_coe V hVo
        rw [hU, ho.frontier_eq]
        refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hcl), ?_⟩
        rintro ⟨q, hq, e⟩
        exact hVR q hq (OnePoint.coe_injective e ▸ h1)
      exact (gap_common hgap hfront.1 hfront.2.1 hfront.2.2.2.2.1 h1 h2 h4).elim h3.1 h3.2
    have hrd : Reads K w x C.chart (N61_1.wdil β⁻¹ (cfW K ⟨bC, JC⟩)) := by
      refine comp_reads hK4 hw hx hst.2 (b := ⟨bC, JC⟩) hbC hβ (oL := ordOf (dual K) (pastS K w x) E .left ω₀)
        (oR := ordOf (dual K) (pastS K w x) E .right ω₀) L.finiteTrace R.finiteTrace (fun ξ hξJ hξ => ?_)
        (hRe.trans hv.ray) hv.ordR hv.ordL (fun p hp => hv.innL p (hLe ▸ hp)) fun u hu hm => hgap₀ u hu (hLe ▸ hm)
      obtain ⟨p, hp, hpR, hpL⟩ := hch.2.2.2.2.1 ξ
      have eL : ordOf (dual K) (pastS K w x) E .left ω₀ = ExplState.ordinarySet (dual K) (pastS K w x).value
          (pastS K w x).changes (boundaryWalkSpec (pastS K w x).value (pastS K w x).changes (Real.pi / 2) false)
          (fun i => E (boundaryWalkSpec (pastS K w x).value (pastS K w x).changes (Real.pi / 2) false) i ω₀) := by
        rw [ordOf, show -Side.left.sign * Real.pi / 2 = Real.pi / 2 by simp [Side.sign]]; rfl
      have eR : ordOf (dual K) (pastS K w x) E .right ω₀ = ExplState.ordinarySet (dual K) (pastS K w x).value
          (pastS K w x).changes (boundaryWalkSpec (pastS K w x).value (pastS K w x).changes (-(Real.pi / 2)) true)
          (fun i => E (boundaryWalkSpec (pastS K w x).value (pastS K w x).changes (-(Real.pi / 2)) true) i ω₀) := by
        rw [ordOf, show -Side.right.sign * Real.pi / 2 = -(Real.pi / 2) by simp [Side.sign]; ring]; rfl
      refine ⟨p, value_at hst hβ hsc hξ hp, fun h1 => ?_, fun h1 => ?_⟩
      · have h2 := (hbd ξ hξJ p hp).2 h1
        rw [lam_shift hK0, ← eL] at h2
        refine ⟨hpL h1, fun h => hends ξ hξ p hp ⟨h, hpL h1⟩, fun h => ?_, fun h => ?_⟩
        · rw [ite_eq_left h] at h2; exact h2
        · rw [ite_eq_right h] at h2; exact h2
      · have h2 := (hbd ξ hξJ p hp).1 h1
        rw [lam_shift hK0, ← eR] at h2
        refine ⟨hpR h1, fun h => ?_, fun h => ?_⟩
        · rw [ite_eq_left h] at h2; exact h2
        · rw [ite_eq_right h] at h2; exact h2
    have hleg : (cfW K ⟨bC, JC⟩).legal := by
      refine ⟨N5_2.word_ordered _ _ _ _, fun s r hr => ?_⟩
      have h1 := hrd.fill.1.2 s (β⁻¹ * r) (mul_nonneg (inv_pos.2 hβ).le hr)
      rw [N14_1.cum_wdil_div (inv_pos.2 hβ), mul_div_cancel_left₀ _ (inv_pos.2 hβ).ne'] at h1
      exact h1
    obtain ⟨q1, q2, q3⟩ := gen_counter hK4 (b := ⟨bC, JC⟩) hbC hgC hleg hWC
    refine ⟨β⁻¹, inv_pos.2 hβ, cfW K ⟨bC, JC⟩, hleg.1, hrd, q1, q2, ?_⟩
    filter_upwards [htr, q3, hlive] with ω h1 ⟨_, r, hr, hrW, hr0, hrp⟩ h2
    rw [hrp]
    exact piece_eq hU hVo hgap.1 (by rw [hlea]; exact OnePoint.coe_ne_infty _) hch hβ hsc h2.1 hr h2.2 hr0
      (hrW ▸ h1.2)
  have hmap : ∀ C : Chamber, C.gap L R → ∀ v : Word, v.ordered →
      AEMeasurable (fun c : Curve => c.map C.chart) (chordal K v) :=
    fun C hC v hv => N14_1.aemeasurable_map_chordal hK0 hv
      (show StripChart C.chart C.U C.enter C.leave from Classical.epsilon_spec hC.1).1.1.2
  have hdilm : ∀ {β : ℝ}, 0 < β → Measurable fun c : Curve => c.map (dilation β) := fun hβ =>
    N61_1.measurable_cmap (dil_cont hβ)
  constructor
  · intro C hC'
    obtain ⟨V, hV, hU⟩ := hC'.2.1
    obtain ⟨β, hβ, v, hvo, hrd, h1, h2, h3⟩ := hone C hC' V hV hU
    refine ⟨N61_1.wdil β v, hrd, ?_⟩
    have h4 : AEMeasurable (fun ω => (drvPath (fun t => WC V t ω) ⊤).map (dilation β)) ν :=
      (hdilm hβ).comp_aemeasurable h1
    have h5 : ν.map (fun ω => (drvPath (fun t => WC V t ω) ⊤).map (dilation β)) = chordal K (N61_1.wdil β v) := by
      rw [N61_1.chordal_wdil' hK0 hvo hβ, ← h2, AEMeasurable.map_map_of_aemeasurable (hdilm hβ).aemeasurable h1]
      rfl
    have h6 := hmap C hC' _ (N61_1.ordered_wdil hβ hvo)
    rw [← h5] at h6
    refine ⟨(h6.comp_aemeasurable h4).congr (h3.mono fun ω e => e.symm), ?_⟩
    rw [Measure.map_congr h3, chordIn, inChart, ← h5, AEMeasurable.map_map_of_aemeasurable h6 h4]
    rfl
  · intro n f hinj hgap
    choose V hV hU using fun i => (hgap i).2.1
    have hVi : Function.Injective fun i => (⟨V i, hV i⟩ : betweenComponents R.finiteTrace L.finiteTrace) := by
      intro i j hij
      have : V i = V j := congrArg Subtype.val hij
      exact hinj (frontier_unique hfront (hgap i) (hgap j) (by rw [hU, hU, this]))
    choose β hβ v hvo hrd h1 h2 h3 using fun i => hone (f i) (hgap i) (V i) (hV i) (hU i)
    have hind' : iIndepFun (fun (V : betweenComponents R.finiteTrace L.finiteTrace) ω =>
        (hC V ω, fun t => WC V t ω)) ν := by
      rw [hRe, hLe, walk_right, walk_left]; exact hind
    have h4 := hind'.precomp hVi
    have hm := fun i => hmap (f i) (hgap i) _ (N61_1.ordered_wdil (hβ i) (hvo i))
    have h5 := h4.comp (fun i x => (hm i).mk _ ((drvPath x.2 ⊤).map (dilation (β i)))) fun i =>
      (hm i).measurable_mk.comp ((hdilm (hβ i)).comp (measurable_drv.comp measurable_snd))
    refine h5.congr fun i => ?_
    have h7 := (hm i).ae_eq_mk
    have h9 := ae_of_ae_map ((hdilm (hβ i)).comp_aemeasurable (h1 i)) (p := fun c : Curve =>
      c.map (f i).chart = (hm i).mk _ c) (by
        have h10 : ν.map ((fun c : Curve => c.map (dilation (β i))) ∘ fun ω => drvPath (fun t => WC (V i) t ω) ⊤) =
          chordal K (N61_1.wdil (β i) (v i)) := by
            rw [N61_1.chordal_wdil' hK0 (hvo i) (hβ i), ← h2 i,
              AEMeasurable.map_map_of_aemeasurable (hdilm (hβ i)).aemeasurable (h1 i)]
        rw [h10]; exact h7)
    filter_upwards [h3 i, h9] with ω h8 h9
    exact (h8.trans h9).symm

end IGBlueprint.Lib.N19_1Cor
