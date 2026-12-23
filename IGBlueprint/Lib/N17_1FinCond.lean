import IGBlueprint.Lib.N17_1FinKern
import IGBlueprint.Lib.N15_1Components

/-!
# Node 17.1: the pieces of a counterflow given its two walks

`comp_kernel`: if the data of the field are `-Λ` on the connectors of the right walk and `Λ` on those of the left walk,
then given the walks the pieces of the counterflow in the gaps are independent critical chords.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Theorem14
open IGBlueprint.Lib.FlowLineLaw (flowWord drvPath)
open IGBlueprint.Lib.N16_1Fin (Nice)
open IGBlueprint.Lib.N15_1 (walksPast walk_right walk_left)

variable {K : ℝ}

/-- The ordinary points of a walk. -/
def ordOf {Ω : Type} (k : ℝ) (b : Steps) (E : History Ω) (s : Side) (ω : Ω) : Set ℂ :=
  let w := boundaryWalkSpec b.value b.changes (-s.sign * Real.pi / 2) (decide (s = .right))
  ExplState.ordinarySet k b.value b.changes w (fun i => E w i ω)

/-- The data of the field on the connectors of the two walks. -/
def Lined {Ω : Type} (K : ℝ) (b : Steps) (E : History Ω) (ω : Ω) : Prop :=
  (∀ p ∈ boundaryWalkSet (dual K) b E .right ω, p ∉ ordOf (dual K) b E .right ω →
    b.value p.re = -sleLambda K) ∧
  ∀ p ∈ boundaryWalkSet (dual K) b E .left ω, p ∉ boundaryWalkSet (dual K) b E .right ω →
    p ∉ ordOf (dual K) b E .left ω → b.value p.re = sleLambda K

theorem lam_shift (hK : 0 < K) :
    sleLambda (dual K) - Real.pi / 2 * QuantumZipper.chiC (dual K) = sleLambda K := by
  have h1 := lam_eq hK
  have h2 := chi_eq hK
  have : Real.pi / 2 * QuantumZipper.chiC (dual K) = (2 - dual K / 2) * sleLambda (dual K) / 2 := by
    rw [← h2]; ring
  rw [this, h1]; ring

theorem frontier_unique {L R c : Curve} (h : frontierOrder L R c) {C D : Chamber} (hC : C.gap L R)
    (hD : D.gap L R) (he : C.U = D.U) : C = D := by
  obtain ⟨V, hV, hU⟩ := hC.2.1
  obtain ⟨A, -, hu⟩ := h.2.2.2.2.2.2.1 V hV
  exact (hu C ⟨hC, hU⟩).trans (hu D ⟨hD, he ▸ hU⟩).symm

theorem pt_zero_real : pt 0 = realPt 0 := by simp [realPt]

/-- The value of an inverse chart at a real point is not an end of the chamber. -/
theorem value_not_end {C : Chamber} (hf : StripChart C.chart C.U C.enter C.leave)
    {ch : InteractingSLE.Chart} {β : ℝ} (hβ : 0 < β)
    (hsc : ∀ z ∈ QuantumZipper.H, pt (ch.2.1 z) = C.chart (exchange (pt (β * z)))) {x : ℝ} (hx : x ≠ 0)
    {p : ℂ} (hp : Tendsto ch.2.1 (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 p)) :
    pt p ≠ C.leave ∧ pt p ≠ C.enter := by
  have hne : (β : ℂ) * x ≠ 0 := by exact_mod_cast mul_ne_zero hβ.ne' hx
  have := N6_6.neBot_real x
  have hz := N9_8.realPt_mem_closure_half
  have e : exchange (pt (β * x)) = realPt (-(β * x)⁻¹) := by
    rw [N6_3.exchange_pt hne]; congr 1; push_cast; ring
  have h1 : Tendsto (fun z : ℂ => exchange (pt (β * z))) (𝓝[QuantumZipper.H] (x : ℂ))
      (𝓝[closure half] (realPt (-(β * x)⁻¹))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← e]
      exact ((N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp
        (continuous_const.mul continuous_id))).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      refine subset_closure (N17_2Raw.mapsTo_exchange_half ⟨_, ?_, rfl⟩)
      show 0 < ((β : ℂ) * z).im
      rw [Complex.im_ofReal_mul]; exact mul_pos hβ hz
  have h2 := tendsto_nhds_unique (((OnePoint.continuous_coe.tendsto p).comp hp).congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hsc z hz)) ((hf.1.1.2 _ (hz _)).tendsto.comp h1)
  have h3 : pt p = C.chart (realPt (-(β * x)⁻¹)) := h2
  rw [h3, ← hf.1.2.2, ← hf.1.2.1]
  refine ⟨fun h => OnePoint.coe_ne_infty _ (hf.2 (hz _) N17_2Chart.pole_mem h), fun h => ?_⟩
  rw [pt_zero_real] at h
  have := N9_8.realPt_injective (hf.2 (hz _) (hz 0) h)
  rw [neg_eq_zero, inv_eq_zero] at this
  exact mul_ne_zero hβ.ne' hx this

variable {b : Steps} {w : Word} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

/-- **The pieces of the counterflow given the two walks.** -/
theorem comp_kernel (hK : narrow K) (F : Frame K b w P h X E) (hv : ∀ᵐ ω ∂P, Lined K b E ω) :
    ∀ᵐ ω₀ ∂P, ∀ L R c₀ : Curve, frontierOrder L R c₀ →
      L.finiteTrace = boundaryWalkSet (dual K) b E .left ω₀ →
      R.finiteTrace = boundaryWalkSet (dual K) b E .right ω₀ →
      (∀ C : Chamber, C.gap L R → HasLawOn (condExpKernel P (walksPast (dual K) b E) ω₀)
        (fun ω => C.piece ((X ω).path.map exchange)) (inChart C.chart (adjLaw K (crit K) (crit K)))) ∧
      ∀ (n : ℕ) (f : Fin n → Chamber), Function.Injective f → (∀ i, (f i).gap L R) →
        iIndepFun (fun i ω => (f i).piece ((X ω).path.map exchange))
          (condExpKernel P (walksPast (dual K) b E) ω₀) := by
  have hK4 : 4 < K := hK.1
  have hK0 : 0 < K := by linarith
  have hk := N15_1.dual_pos hK4
  have hk4 := N15_1.dual_lt_four hK4
  have hζ : ∀ᵐ ω ∂P, (X ω).life = ⊤ := F.live.mono fun _ hl => hl.2.1
  have hcomp := IsCenteredCounterflowDriver.componentKernels hk hk4 b.value b.changes F.valid F.gff F.flow hζ E
    (fun s hs => (F.hist s hs).1) (fun s hs => (F.hist s hs).2)
  have hctx := N15_1.ae_context P b h X E hK4 F.valid F.gff F.flow (F.live.mono fun _ hl => ⟨hl.2.1, hl.1⟩) F.hist
  have hnr := N15_1.relative_facts hk hk4 F.valid F.gff F.flow hζ
  have hlive : ∀ᵐ ω ∂P, Nice (X ω) ∧ ∀ t : ℝ≥0, 0 < t → (X ω).η t ≠ 0 := by
    filter_upwards [F.live, hnr] with ω h1 h2
    exact ⟨h1, h2.2.2 _ h1.trace⟩
  filter_upwards [hcomp, hctx, hv, CondKernelAe.ae_ae_condExpKernel (m := walksPast (dual K) b E) hlive]
    with ω₀ hcomp ⟨⟨γR, γL, heR, heL, hfR, hfL⟩, hf⟩ hv hlive L R c₀ hfront hLe hRe
  set ν := condExpKernel P (walksPast (dual K) b E) ω₀ with hν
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
      ∃ β : ℝ, 0 < β ∧ AEMeasurable (fun ω => drvPath (fun t => WC V t ω) ⊤) ν ∧
        ν.map (fun ω => drvPath (fun t => WC V t ω) ⊤) = adjLaw K (crit K) (crit K) ∧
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
      have h3 := value_not_end hst hβ hsc hx hp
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
    have hneg : ∀ x < 0, x ∉ JC → bC x = sleLambda K := by
      intro x hx hxJ
      obtain ⟨p, hp, -, hpL⟩ := hch.2.2.2.2.1 x
      rw [(hbd x hxJ p hp).2 hx, lam_shift hK0]
      split_ifs with ho
      · rfl
      · refine hv.2 p (hLe ▸ hpL hx) (fun h => hends x hx.ne p hp ⟨hRe ▸ h, hpL hx⟩) fun h => ho ?_
        rwa [ordOf, show -Side.left.sign * Real.pi / 2 = Real.pi / 2 by simp [Side.sign]] at h
    have hpos : ∀ x > 0, x ∉ JC → bC x = -sleLambda K := by
      intro x hx hxJ
      obtain ⟨p, hp, hpR, -⟩ := hch.2.2.2.2.1 x
      rw [(hbd x hxJ p hp).1 hx, lam_shift hK0]
      split_ifs with ho
      · rfl
      · refine hv.1 p (hRe ▸ hpR hx) fun h => ho ?_
        rwa [ordOf, show -Side.right.sign * Real.pi / 2 = -(Real.pi / 2) by simp [Side.sign]; ring] at h
    obtain ⟨q1, q2, q3⟩ := crit_counter hK hbC hgC hneg hpos hWC
    refine ⟨β⁻¹, inv_pos.2 hβ, q1, q2, ?_⟩
    filter_upwards [htr, q3, hlive] with ω h1 ⟨_, r, hr, hrW, hr0, hrp⟩ h2
    rw [hrp]
    exact piece_eq hU hVo hgap.1 (by rw [hlea]; exact OnePoint.coe_ne_infty _) hch hβ hsc h2.1 hr h2.2 hr0
      (hrW ▸ h1.2)
  have hmap : ∀ C : Chamber, C.gap L R → AEMeasurable (fun c : Curve => c.map C.chart) (adjLaw K (crit K) (crit K)) :=
    fun C hC => N14_1.aemeasurable_map_chordal hK0 (N3_2.ordered_adj _ _)
      (show StripChart C.chart C.U C.enter C.leave from Classical.epsilon_spec hC.1).1.1.2
  have hdilm : ∀ {β : ℝ}, 0 < β → Measurable fun c : Curve => c.map (dilation β) := fun hβ =>
    N61_1.measurable_cmap (dil_cont hβ)
  constructor
  · intro C hC'
    obtain ⟨V, hV, hU⟩ := hC'.2.1
    obtain ⟨β, hβ, h1, h2, h3⟩ := hone C hC' V hV hU
    have h4 : AEMeasurable (fun ω => (drvPath (fun t => WC V t ω) ⊤).map (dilation β)) ν :=
      (hdilm hβ).comp_aemeasurable h1
    have h5 : ν.map (fun ω => (drvPath (fun t => WC V t ω) ⊤).map (dilation β)) = adjLaw K (crit K) (crit K) := by
      have := N16_1Fin.adj_dil (b := crit K) (a := crit K) hK0 hβ
      rw [← h2, AEMeasurable.map_map_of_aemeasurable (hdilm hβ).aemeasurable h1] at this
      rw [← h2]; exact this
    have h6 := hmap C hC'
    rw [← h5] at h6
    refine ⟨(h6.comp_aemeasurable h4).congr (h3.mono fun ω e => e.symm), ?_⟩
    rw [Measure.map_congr h3, inChart, ← h5, AEMeasurable.map_map_of_aemeasurable h6 h4]
    rfl
  · intro n f hinj hgap
    choose V hV hU using fun i => (hgap i).2.1
    have hVi : Function.Injective fun i => (⟨V i, hV i⟩ : betweenComponents R.finiteTrace L.finiteTrace) := by
      intro i j hij
      have : V i = V j := congrArg Subtype.val hij
      exact hinj (frontier_unique hfront (hgap i) (hgap j) (by rw [hU, hU, this]))
    choose β hβ h1 h2 h3 using fun i => hone (f i) (hgap i) (V i) (hV i) (hU i)
    have hind' : iIndepFun (fun (V : betweenComponents R.finiteTrace L.finiteTrace) ω =>
        (hC V ω, fun t => WC V t ω)) ν := by
      rw [hRe, hLe, walk_right, walk_left]; exact hind
    have h4 := hind'.precomp hVi
    have h5 := h4.comp (fun i x => (hmap (f i) (hgap i)).mk _ ((drvPath x.2 ⊤).map (dilation (β i)))) fun i =>
      (hmap (f i) (hgap i)).measurable_mk.comp ((hdilm (hβ i)).comp (measurable_drv.comp measurable_snd))
    refine h5.congr fun i => ?_
    have h6 : ν.map (fun ω => (drvPath (fun t => WC (V i) t ω) ⊤).map (dilation (β i))) =
        adjLaw K (crit K) (crit K) := by
      have := N16_1Fin.adj_dil (b := crit K) (a := crit K) hK0 (hβ i)
      rw [← h2 i, AEMeasurable.map_map_of_aemeasurable (hdilm (hβ i)).aemeasurable (h1 i)] at this
      rw [← h2 i]; exact this
    have h7 := (hmap (f i) (hgap i)).ae_eq_mk
    have h9 := ae_of_ae_map ((hdilm (hβ i)).comp_aemeasurable (h1 i)) (p := fun c : Curve =>
      c.map (f i).chart = (hmap (f i) (hgap i)).mk _ c) (by
        have h10 : ν.map ((fun c : Curve => c.map (dilation (β i))) ∘ fun ω => drvPath (fun t => WC (V i) t ω) ⊤) =
          adjLaw K (crit K) (crit K) := h6
        rw [h10]; exact h7)
    filter_upwards [h3 i, h9] with ω h8 h9
    exact (h8.trans h9).symm

end IGBlueprint.Lib.N17_1Fin
