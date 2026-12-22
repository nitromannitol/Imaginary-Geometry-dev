import IGBlueprint.Lib.N15_8FinPull
import IGBlueprint.Lib.N27_4FinPock

/-!
# Node 15.8: the two arms of the strip field

`exists_pocketField`: a Borel reading of the field in the left pocket of a landed path. `arms_law`: the
two arms of the field of the outgoing word have the law `stripArms`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N4_5J

local notation "I" => unitInterval

variable {k : ℝ}

/-! ### A Borel reading of the field in the pocket -/

/-- The coordinate and the argument of the chart of the left pocket. -/
def lcoord (c : Curve) (z : ℂ) : ℂ := coordOf (wallChart .left c) z
def larg (c : Curve) (z : ℂ) : ℝ := argObs .left (wallChart .left c) z

section Read

variable {c : Curve} {q : Pocket} (h : Inc c q)
include h

theorem lcoord_eq {z : ℂ} (hz : 0 ≤ z.im) : lcoord c z = localCoord q.chart z := by
  unfold lcoord
  rw [coordOf_eq _ hz, h.fill]

theorem larg_eq {z : ℂ} (hz : z ∈ QuantumZipper.H) : larg c z = q.arg z := by
  unfold larg
  rw [← h.side]
  exact argObs_eq h.spec.1 (by rw [h.side, h.fill]; exact fun _ _ => rfl) hz

theorem read_facts : DifferentiableOn ℂ (lcoord c) (points hWin) ∧ InjOn (lcoord c) (points hWin) ∧
    MapsTo (lcoord c) (points hWin) (points hWin) ∧ ContinuousOn (larg c) (points hWin) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := pocket_facts h.spec.1
  have key : EqOn (lcoord c) (localCoord q.chart) QuantumZipper.H := fun z hz =>
    lcoord_eq h (show (0 : ℝ) < z.im from hz).le
  exact ⟨h1.congr key, h3.congr key.symm, h2.congr key.symm, h5.congr fun z hz => larg_eq h hz⟩

theorem read_field (g : HField) :
    pullAdd hWin (lcoord c) (fun z => -chi k * larg c z) g = q.inPocket k g := by
  rw [inPocket_eq]
  refine N4_6FieldRead.pullAdd_congr_on g (fun z hz => lcoord_eq h ?_) fun z hz => ?_
  · exact (show (0 : ℝ) < z.im from hz).le
  · show -chi k * larg c z = -chi k * q.arg z
    rw [larg_eq h hz]

end Read

theorem meas_lcoord (z : ℂ) : Measurable fun c => lcoord c z :=
  measurable_coordOf.comp ((measurable_wallChart .left).prodMk measurable_const)

theorem meas_larg (z : ℂ) : Measurable fun c => larg c z :=
  Measurable.comp (g := fun q : BankMap × ℂ => argObs .left q.1 q.2)
    (f := fun c => (wallChart .left c, z)) (measurable_argObs .left)
    ((measurable_wallChart .left).prodMk measurable_const)

section Meas

variable {S : Set Curve}

open scoped Classical in
/-- The chart of the pocket on `S`, extended by the identity. -/
def ecoord (S : Set Curve) (c : Curve) (z : ℂ) : ℂ := if c ∈ S then lcoord c z else z

open scoped Classical in
def earg (k : ℝ) (S : Set Curve) (c : Curve) (z : ℂ) : ℝ := if c ∈ S then -chi k * larg c z else 0

theorem ecoord_in {c : Curve} (hc : c ∈ S) : ecoord S c = lcoord c := funext fun _ => ite_eq_left hc
theorem ecoord_out {c : Curve} (hc : c ∉ S) : ecoord S c = id := funext fun _ => ite_eq_right hc
theorem earg_in {c : Curve} (hc : c ∈ S) : earg k S c = fun z => -chi k * larg c z :=
  funext fun _ => ite_eq_left hc
theorem earg_out {c : Curve} (hc : c ∉ S) : earg k S c = fun _ => 0 := funext fun _ => ite_eq_right hc

attribute [local irreducible] lcoord larg pullAdd

theorem meas_ecoord (hS : MeasurableSet S) (z : ℂ) : Measurable fun c => ecoord S c z := by
  unfold ecoord
  exact Measurable.ite (p := fun c => c ∈ S) hS (meas_lcoord z) measurable_const

theorem meas_earg (hS : MeasurableSet S) (z : ℂ) : Measurable fun c => earg k S c z := by
  unfold earg
  exact Measurable.ite (p := fun c => c ∈ S) hS ((meas_larg z).const_mul _) measurable_const

theorem ext_facts (hl : ∀ c ∈ S, landed c) (c : Curve) :
    DifferentiableOn ℂ (ecoord S c) (points hWin) ∧ InjOn (ecoord S c) (points hWin) ∧
      MapsTo (ecoord S c) (points hWin) (points hWin) ∧
      ContinuousOn (earg k S c) (points hWin) := by
  by_cases hc : c ∈ S
  · rw [ecoord_in hc, earg_in hc]
    have h := read_facts (exists_inc (hl c hc))
    exact ⟨h.1, h.2.1, h.2.2.1, continuousOn_const.mul h.2.2.2⟩
  · rw [ecoord_out hc, earg_out hc]
    exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _, continuousOn_const⟩

/-- **A Borel reading of the field in the pocket of a landed path.** -/
theorem exists_pocketField (hS : MeasurableSet S) (hl : ∀ c ∈ S, landed c) :
    ∃ Φ : Curve × HField → HField, Measurable Φ ∧
      ∀ c ∈ S, ∀ g, Φ (c, g) = (incident c (-1)).inPocket k g := by
  have hm : Measurable fun p : HField × Curve =>
      pullAdd hWin (ecoord S p.2) (earg k S p.2) p.1 :=
    N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) (ecoord S) (earg k S)
      (fun c => (ext_facts (k := k) hl c).1) (fun c => (ext_facts (k := k) hl c).2.1)
      (fun c => (ext_facts (k := k) hl c).2.2.1) (fun z _ => meas_ecoord hS z)
      (fun c => (ext_facts hl c).2.2.2) (fun z _ => meas_earg hS z)
  refine ⟨(fun p : HField × Curve => pullAdd hWin (ecoord S p.2) (earg k S p.2) p.1) ∘ Prod.swap,
    hm.comp measurable_swap, fun c hc g => ?_⟩
  simp only [Function.comp_apply, Prod.swap_prod_mk]
  rw [ecoord_in hc, earg_in hc]
  exact read_field (exists_inc (hl c hc)) g

end Meas

/-! ### The law of the two arms -/

/-- A conditional law which is constant after a joint reading gives a product. -/
theorem given_const {Ω X Y Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (h : Given P F G K) {Λ : Measure Z} [IsProbabilityMeasure Λ]
    {ψ : X × Y → Z} (hψ : Measurable ψ)
    (hK : ∀ᵐ x ∂P.map F, (K x).map (fun y => ψ (x, y)) = Λ) :
    P.map (fun ω => (F ω, ψ (F ω, G ω))) = (P.map F).prod Λ := by
  have hm : AEMeasurable (fun ω => (F ω, G ω)) P := h.1.prodMk h.2.1
  have hm1 : AEMeasurable (fun ω => (F ω, ψ (F ω, G ω))) P := h.1.prodMk (hψ.comp_aemeasurable hm)
  have p1 : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff h.1).2 inferInstance
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply_of_aemeasurable hm1 (hs.prod ht)]
  have hT : MeasurableSet {z : X × Y | z.1 ∈ s ∧ ψ z ∈ t} := (measurable_fst hs).inter (hψ ht)
  have h7 := (N8_1Fin.given_lint h (Λ := {z : X × Y | z.1 ∈ s ∧ ψ z ∈ t}.indicator 1)
    ((measurable_one.indicator hT).comp_aemeasurable hm)).2.2
  have e1 : ∫⁻ ω, {z : X × Y | z.1 ∈ s ∧ ψ z ∈ t}.indicator (1 : X × Y → ENNReal) (F ω, G ω) ∂P =
      P ((fun ω => (F ω, ψ (F ω, G ω))) ⁻¹' s ×ˢ t) := by
    have e2 := lintegral_map' (μ := P) (f := {z : X × Y | z.1 ∈ s ∧ ψ z ∈ t}.indicator 1)
      ((measurable_one.indicator hT).aemeasurable) hm
    rw [← e2, lintegral_indicator_one hT, Measure.map_apply_of_aemeasurable hm hT]
    rfl
  rw [← e1, ← h7]
  have e3 : ∀ᵐ ω ∂P, ∫⁻ y, {z : X × Y | z.1 ∈ s ∧ ψ z ∈ t}.indicator (1 : X × Y → ENNReal) (F ω, y)
      ∂K (F ω) = s.indicator (fun _ => Λ t) (F ω) := by
    filter_upwards [ae_of_ae_map h.1 hK] with ω hω
    have hsec : Measurable fun y => ψ (F ω, y) := hψ.comp measurable_prodMk_left
    by_cases hs' : F ω ∈ s
    · rw [indicator_of_mem hs', ← hω, Measure.map_apply hsec ht, ← lintegral_indicator_one (hsec ht)]
      refine lintegral_congr fun y => ?_
      by_cases h2 : ψ (F ω, y) ∈ t
      · rw [indicator_of_mem (show (F ω, y) ∈ {z : X × Y | z.1 ∈ s ∧ ψ z ∈ t} from ⟨hs', h2⟩),
          indicator_of_mem (show y ∈ (fun y => ψ (F ω, y)) ⁻¹' t from h2)]; rfl
      · rw [indicator_of_notMem (show (F ω, y) ∉ {z : X × Y | z.1 ∈ s ∧ ψ z ∈ t} from fun h => h2 h.2),
          indicator_of_notMem (show y ∉ (fun y => ψ (F ω, y)) ⁻¹' t from h2)]
    · rw [indicator_of_notMem hs', ← lintegral_zero (μ := K (F ω))]
      refine lintegral_congr fun y => ?_
      exact indicator_of_notMem (fun h => hs' h.1) _
  rw [lintegral_congr_ae e3]
  have e4 := lintegral_map' (μ := P) (f := s.indicator fun _ => Λ t)
    ((measurable_const.indicator hs).aemeasurable) h.1
  rw [← e4, lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- The second arm of a path and a field. -/
def armTwo (k : ℝ) (z : Curve × HField) : Curve :=
  (graphPath k (incoming k z.1) (pullAdd hWin (fun x => -x⁻¹) (fun x => 2 * chi k * x.arg)
    ((incident z.1 (-1)).inPocket k z.2))).map (incomingChart z.1)

theorem through_zero (g : HField) : pullAdd hWin (fun x => -x⁻¹) (fun x => 2 * chi k * x.arg) g =
    through 0 0 (chi k) g := by
  have e1 : mv 0 0 = fun x : ℂ => -x⁻¹ := by
    funext x; simp [mv]
  have e2 : (fun z : ℂ => -chi k * tw 0 z) = fun x : ℂ => 2 * chi k * x.arg := by
    funext x
    unfold tw
    rw [Complex.ofReal_zero, add_zero]
    ring
  show _ = pullAdd hWin (mv 0 0) (fun z => -chi k * tw 0 z) g
  rw [e1, e2]

/-- **The two arms of the field of the outgoing word.** -/
theorem arms_law (hk : flowing k) (hO : ∀ᵐ c ∂chordal k (outgoing k), landed c) :
    HasLawOn ((outgoing k).field k)
      (fun g => (graphPath k (outgoing k) g, armTwo k (graphPath k (outgoing k) g, g))) (stripArms k) := by
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have hord := out_ordered (k := k)
  have hready : (outgoing k).ready := N15_6P.outgoing_ready hk.1 hk.2
  have hfst := N15_6.paired_fst hk.1 hord
  have p0 : IsProbabilityMeasure (paired k (outgoing k)) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 (by
      rw [hfst]; exact StageLaw.isProbabilityMeasure_chordal hk.1 hord)
  have p1 : IsProbabilityMeasure (chordal k (outgoing k)) :=
    StageLaw.isProbabilityMeasure_chordal hk.1 hord
  have p2 := endw_prob (k := k) hk.1 zero_le_one
  have p3 := N7_1F.isProb_word k (endw k 1)
  -- a Borel set of landed paths
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hO)
  have hl : ∀ c ∈ Nᶜ, landed c := fun c hc => by
    by_contra h
    exact hc (hNsub h)
  have hS : ∀ᵐ c ∂chordal k (outgoing k), c ∈ Nᶜ := by
    rw [ae_iff]; simpa using hN0
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_pocketField (k := k) hNm.compl hl
  set ψ : Curve × HField → HField := fun z => through 0 0 (chi k) (Φ z) with hψd
  have hψ : Measurable ψ := (measurable_through (chi k)).comp hΦ
  -- the field in the pocket is independent of the first arm
  obtain ⟨K, hG, hKP⟩ := N4_5ConditionalAll.C2 hko hready
  have hprod := given_const hG (Λ := (endw k 1).field k) hψ (by
    have hS' := hS
    rw [← hfst] at hS'
    filter_upwards [hKP, hG.2.2.2.1, hS'] with c h1 h2 h3
    have hi := exists_inc (hl c h3)
    have hw := pocket_word hi (h1.1 _ (eligible_of hi))
    have hmq : Measurable ((incident c (-1)).inPocket k) := (h1.1 _ (eligible_of hi)).1
    have e : (fun y => ψ (c, y)) = through 0 0 (chi k) ∘ (incident c (-1)).inPocket k := by
      funext y
      show through 0 0 (chi k) (Φ (c, y)) = _
      rw [hΦe c h3]; rfl
    rw [e, ← Measure.map_map (measurable_through (chi k)) hmq, hw, turned_zero hk.1])
  rw [hfst] at hprod
  -- the graph map of the second arm
  have hgm : Measurable (graphPath k (endw k 1)) :=
    (N15_6.fieldGraph_graphPath hk.1 (endw_ordered zero_le_one)).1
  have hgl := N15_6.hasLawOn_graphPath hk.1 (endw_ordered (k := k) zero_le_one)
  set T : Curve × HField → Arms := fun z => (z.1, inread (z.1, graphPath k (endw k 1) z.2)) with hTd
  have hT : Measurable T := measurable_fst.prodMk
    (measurable_inread.comp (measurable_fst.prodMk (hgm.comp measurable_snd)))
  have hTl : ((chordal k (outgoing k)).prod ((endw k 1).field k)).map T = stripArms k := by
    rw [strip_eq hk.1 hO]
    have e : T = (fun z : Curve × Curve => (z.1, inread z)) ∘ Prod.map id (graphPath k (endw k 1)) := rfl
    rw [e, ← Measure.map_map (measurable_fst.prodMk measurable_inread) (measurable_id.prodMap hgm),
      ← Measure.map_prod_map _ _ measurable_id hgm, Measure.map_id, hgl.2]
  -- the two arms on the coupled space
  have hsub : ∀ᵐ z ∂paired k (outgoing k), (graphPath k (endw k 1) (ψ z)).trace ⊆ closure half := by
    have h1 : ∀ᵐ g ∂(endw k 1).field k, (graphPath k (endw k 1) g).trace ⊆ closure half := by
      refine ae_of_ae_map hgl.1 (p := fun c => c.trace ⊆ closure half) ?_
      rw [hgl.2]; exact endw_sub hk.1 zero_le_one
    have h2 : ∀ᵐ z ∂(chordal k (outgoing k)).prod ((endw k 1).field k),
        (graphPath k (endw k 1) z.2).trace ⊆ closure half := Measure.quasiMeasurePreserving_snd.ae h1
    rw [← hprod] at h2
    exact ae_of_ae_map (measurable_fst.prodMk hψ).aemeasurable h2
  have harm : ∀ᵐ z ∂paired k (outgoing k), (z.1, armTwo k z) = T (z.1, ψ z) := by
    have hS' := hS
    rw [← hfst] at hS'
    filter_upwards [hsub, ae_of_ae_map measurable_fst.aemeasurable hS'] with z h1 h2
    have hi := exists_inc (hl _ h2)
    refine Prod.ext rfl ?_
    show armTwo k z = inread (z.1, graphPath k (endw k 1) (ψ z))
    rw [inread_eq hi h1]
    unfold armTwo
    rw [incoming_eq hi, through_zero, ← hΦe _ h2]
  have hpair : (paired k (outgoing k)).map (fun z => T (z.1, ψ z)) = stripArms k := by
    rw [← hTl, ← hprod, Measure.map_map hT (measurable_fst.prodMk hψ)]
    rfl
  -- the path as a function of the field
  have hgo := N15_6.fieldGraph_graphPath hk.1 hord
  have hsnd := N37_3.paired_snd hk.1 hord
  have hm0 : Measurable fun g => T (graphPath k (outgoing k) g, ψ (graphPath k (outgoing k) g, g)) :=
    hT.comp (hgo.1.prodMk (hψ.comp (hgo.1.prodMk measurable_id)))
  have hae : (fun g => (graphPath k (outgoing k) g, armTwo k (graphPath k (outgoing k) g, g)))
      =ᵐ[(outgoing k).field k]
      fun g => T (graphPath k (outgoing k) g, ψ (graphPath k (outgoing k) g, g)) := by
    have h1 := N5_2Fin.ae_graph hk.1 hord (Q := fun z => (z.1, armTwo k z) = T (z.1, ψ z)) harm
    exact h1
  refine ⟨hm0.aemeasurable.congr hae.symm, ?_⟩
  rw [Measure.map_congr hae, ← hsnd, Measure.map_map hm0 measurable_snd, ← hpair]
  refine Measure.map_congr ?_
  filter_upwards [hgo.2] with z hz
  show T (graphPath k (outgoing k) z.2, ψ (graphPath k (outgoing k) z.2, z.2)) = T (z.1, ψ z)
  rw [hz]

end IGBlueprint.Lib.N15_8Fin
