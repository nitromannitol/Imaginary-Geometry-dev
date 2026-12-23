import IGBlueprint.Lib.N57_2FinGoo
import IGBlueprint.Lib.N57_2FinCev

/-!
# Node 57.2: the late cells under a law of the later field

`meas_cov`: the field of a valid cell is a measurable function. `cells`: if the later field has the law of the plain cells, then the images of the late
cells are good and their fields are independent.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (Cu)
open IGBlueprint (jointGraph)
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq measurable_mapOn)

variable {K : ℝ} {v : ℂ} {Z Z' B : BankPair} {C : Chamber} {c : OneCut}

theorem cht_of (hv : v ∈ H) {d : RoundCell} (hf : Z.fits C d.f) (hU : C.U ⊆ half) (hj : InjOn (coverDisk v) C.U) : Cht v d (localCoord d.f) := by
  have hUi : C.U = d.f '' half := (N38_1Fin.frontier_strip hf.1).2.2
  have mU : ∀ z ∈ H, d.f (pt z) ∈ C.U := fun z hz => hUi ▸ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have he : ∀ z ∈ H, d.f (pt z) = pt (localCoord d.f z) := fun z hz =>
    (pt_value fun e => N17_2Comp.pole_not_mem_half (e ▸ hU (mU z hz))).symm
  have hm : MapsTo (localCoord d.f) H H := fun z hz => by
    obtain ⟨w, hw, e⟩ := hU (mU z hz)
    rw [he z hz] at e
    rwa [← OnePoint.coe_injective e]
  refine ⟨he, hm, (N17_2Chart.conformal (fun hp => N17_2Comp.pole_not_mem_half (hU hp)) hf.1).1, fun z hz w hw e => ?_⟩
  have e2 : coverIn v (d.f (pt z)) = coverIn v (d.f (pt w)) := by
    rw [he z hz, he w hw, coverIn_pt (hm hz), coverIn_pt (hm hw)]; exact congrArg pt e
  have e3 : coverDisk v (d.f (pt z)) = coverDisk v (d.f (pt w)) := N36_2Fin.inj_toHalf hv e2
  exact OnePoint.coe_injective (hf.1.2 (subset_closure ⟨z, hz, rfl⟩) (subset_closure ⟨w, hw, rfl⟩) (hj (mU z hz) (mU w hw) e3))

/-- **The field of a valid cell is measurable.** -/
theorem meas_cov (hv : v ∈ H) {d : RoundCell} {w : Word} (hd : d.coverValid K w v Z C) (hU : C.U ⊆ half) (hj : InjOn (coverDisk v) C.U) :
    Measurable (d.coverField K v) := by
  have hq := hd.2.2.2.2
  have hG := (cht_of hv hd.1 hU hj).conf hv
  have h0 : ContinuousOn (fun z : ℂ => (d.projected v).arg z - π + 2 * (gi v (localCoord d.f z)).arg) H := by
    refine (hq.1.sub continuousOn_const).add (continuousOn_const.mul ?_)
    exact arg_contH.comp hG.hol.continuousOn fun z hz => hG.maps hz
  have h1 := N29_2.measurable_pullAdd_chartFamily (Ω := Unit) (U := hWin) (V := hWin) (fun _ z => gi v (localCoord d.f z))
    (fun _ z => -chi (dual K) * ((d.projected v).arg z - π + 2 * (gi v (localCoord d.f z)).arg))
    (fun _ => hG.hol) (fun _ => hG.inj) (fun _ => hG.maps) (fun _ _ => measurable_const)
    (fun _ => continuousOn_const.mul h0) fun _ _ => measurable_const
  have h2 : Measurable fun g : HField => -g := N7_1F.measurable_neg_fld
  have e : d.coverField K v = fun g => signedIn (dual K) (coordField hWin (fun z => gi v (localCoord d.f z))
      (fun z => (d.projected v).arg z - π + 2 * (gi v (localCoord d.f z)).arg) (chi (dual K)) (-g)) :=
    funext (coverField_eq (cht_of hv hd.1 hU hj) hv hq.1)
  rw [e]
  have h3 : Measurable (signedIn (dual K)) := by
    rw [funext (N42_3Fin.signedIn_eq (dual K))]
    exact InteractingSLE.Sec7.StripSysField.measurable_returnField _ _
  exact h3.comp (h1.comp (h2.prodMk (measurable_const (a := ()))))

/-- The curve of a cell is in the piece: a measurable event. -/
theorem meas_chd {d : RoundCell} (hm : Measurable (d.coverField K v)) (hc : ContinuousOn d.f (closure half)) {X : HField → Curve} (hX : Measurable X) :
    MeasurableSet {g | C.piece (X g) = mapOn (d.f ∘ exchange) (closure half) (Gc K (d.coverField K v g))} :=
  measurableSet_eq_fun ((N17_1Fin.measurable_piece _).comp hX)
    ((measurable_mapOn isClosed_closure.isCompact (hc.comp N17_2Rev.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange)).comp ((meas_Gc K).comp hm))

/-- **The images of the late cells.** -/
theorem cells (hK : narrow K) (L : Loc c Z Z' B) (hsub : B.disks ⊆ Z'.disks) (w : Word) {μ : Measure HField} {G : HField → HField}
    (hG : AEMeasurable G μ) {d' : Chamber → RoundCell} (hd' : coverGraphs K .bare c.v Z' d' (μ.map G)) {X : HField → Curve}
    (hF : ∀ᵐ g ∂μ, G g = c.field K g)
    (hX : ∀ C ∈ B.disks, ∀ᵐ g ∂μ, (C.image (Ph c.r.W c.t)).piece (X g) = (C.piece (fullLift K .bare c.v (G g))).map (Ph c.r.W c.t)) :
    ∃ d : Chamber → RoundCell, (∀ C ∈ (fun C : Chamber => C.image (Ph c.r.W c.t)) '' B.disks, (d C).coverValid K w c.u Z C ∧
        ((d C).projected c.u).genuine c.u = ∅ ∧ Gd K μ (d C) c.u C X) ∧
      iIndepFun (fun C : ((fun C : Chamber => C.image (Ph c.r.W c.t)) '' B.disks) => (d C.1).coverField K c.u) μ := by
  have hv' := L.cu.v_mem
  obtain ⟨⟨hA, hI⟩, -, hT, -⟩ := hd'
  -- the plain cells are good
  have hgood : ∀ C ∈ B.disks, Gd K (μ.map G) (d' C) c.v C (fullLift K .bare c.v) := fun C hC => by
    have hV := (hA C (hsub hC)).1
    have hg : ((d' C).projected c.v).genuine c.v = ∅ := genuine_empty hK hV.2.2.2.1 fun p => chart_count hv' hV.1.1.2 p
    exact good_of hK hV.2.2.2.1 hg (hA C (hsub hC)).2 (hT.mono fun g hg => hg C (hsub hC))
  have hcell : ∀ C ∈ B.disks, ∃ (d : RoundCell) (a : ℝ) (ha : 0 < a), d.coverValid K w c.u Z (C.image (Ph c.r.W c.t)) ∧ (d.projected c.u).genuine c.u = ∅ ∧
      Gd K μ d c.u (C.image (Ph c.r.W c.t)) X ∧
      ∀ g, d.coverField K c.u g = dilField (inv_pos.2 (inv_pos.2 ha)) ((d' C).coverField K c.v (c.field K g)) := fun C hC => by
    have hV := (hA C (hsub hC)).1
    obtain ⟨d, a, ha, h1, -, h3, h4, h5⟩ := cell_tr hK L hC hV w
    refine ⟨d, a, ha, h1, h3, ?_, h5⟩
    have hco : ContinuousOn (d' C).f (closure half) := hV.1.1.1.1.2
    have hin : (d' C).f '' closure half ⊆ closure half := by
      have hUi : C.U = (d' C).f '' half := (N38_1Fin.frontier_strip hV.1.1).2.2
      refine (hco.image_closure).trans (closure_mono ?_)
      rw [← hUi]; exact (L.disk C hC).1
    exact (hgood C hC).tr hK hG ((Ph_cont L.gen).mono hin) hco ha h4 (hF.mono fun g hg => by rw [h5 g, hg]) (hX C hC)
  have hne : Nonempty RoundCell := ⟨d' ⟨∅, pole, pole⟩⟩
  choose! D a ha h1 h2 h3 h4 using hcell
  let p : Chamber → Chamber := fun C => if h : ∃ E ∈ B.disks, E.image (Ph c.r.W c.t) = C then h.choose else C
  have hp : ∀ C ∈ (fun C : Chamber => C.image (Ph c.r.W c.t)) '' B.disks, p C ∈ B.disks ∧ (p C).image (Ph c.r.W c.t) = C := fun C hC => by
    have h : ∃ E ∈ B.disks, E.image (Ph c.r.W c.t) = C := hC
    have e : p C = h.choose := dite_eq_left h
    rw [e]; exact h.choose_spec
  refine ⟨fun C => D (p C), fun C hC => ?_, ?_⟩
  · obtain ⟨m, e⟩ := hp C hC
    have q1 := h1 _ m
    have q3 := h3 _ m
    rw [e] at q1 q3
    exact ⟨q1, h2 _ m, q3⟩
  · let q : ((fun C : Chamber => C.image (Ph c.r.W c.t)) '' B.disks) → Z'.disks := fun C => ⟨p C.1, hsub (hp C.1 C.2).1⟩
    have hq : Function.Injective q := fun C E e => Subtype.ext (by
      have : p C.1 = p E.1 := congrArg Subtype.val e
      rw [← (hp C.1 C.2).2, ← (hp E.1 E.2).2, this])
    have i1 := hI.precomp hq
    have i2 := i1.comp (fun C => dilField (inv_pos.2 (inv_pos.2 (ha _ (hp C.1 C.2).1)))) fun C => measurable_dilField _
    -- back to the law `μ`
    have hm : ∀ C : ((fun C : Chamber => C.image (Ph c.r.W c.t)) '' B.disks), AEMeasurable ((d' (p C.1)).coverField K c.v) (μ.map G) :=
      fun C => (hgood _ (hp C.1 C.2).1).law.1
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at i2 ⊢
    intro S sets hs
    have h5 := i2 S (sets := sets) hs
    have hset : ∀ C : ((fun C : Chamber => C.image (Ph c.r.W c.t)) '' B.disks), C ∈ S → μ.map G ((dilField (inv_pos.2 (inv_pos.2 (ha _ (hp C.1 C.2).1))) ∘ (d' (p C.1)).coverField K c.v) ⁻¹' sets C) =
        μ ((D (p C.1)).coverField K c.u ⁻¹' sets C) := fun C hC => by
      rw [Measure.map_apply₀ hG (((measurable_dilField _).comp_aemeasurable (hm C)).nullMeasurableSet_preimage (hs C hC))]
      refine measure_congr ?_
      filter_upwards [hF] with g hg
      refine propext ?_
      show dilField _ ((d' (p C.1)).coverField K c.v (G g)) ∈ sets C ↔ (D (p C.1)).coverField K c.u g ∈ sets C
      rw [h4 _ (hp C.1 C.2).1 g, hg]
    have hint : μ.map G (⋂ C ∈ S, (dilField (inv_pos.2 (inv_pos.2 (ha _ (hp C.1 C.2).1))) ∘ (d' (p C.1)).coverField K c.v) ⁻¹' sets C) =
        μ (⋂ C ∈ S, (D (p C.1)).coverField K c.u ⁻¹' sets C) := by
      rw [Measure.map_apply₀ hG (S.nullMeasurableSet_biInter fun C hC =>
        ((measurable_dilField _).comp_aemeasurable (hm C)).nullMeasurableSet_preimage (hs C hC))]
      refine measure_congr ?_
      filter_upwards [hF] with g hg
      refine propext ?_
      show g ∈ G ⁻¹' _ ↔ g ∈ _
      simp only [mem_preimage, mem_iInter, Function.comp_apply]
      refine forall_congr' fun C => forall_congr' fun hC => ?_
      rw [h4 _ (hp C.1 C.2).1 g, hg]
    rw [← hint]
    exact h5.trans (Finset.prod_congr rfl hset)

end IGBlueprint.Lib.N57_2Fin
