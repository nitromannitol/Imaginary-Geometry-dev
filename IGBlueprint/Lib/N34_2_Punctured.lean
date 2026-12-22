import IGBlueprint.S34InwardData
import IGBlueprint.Lib.N29_1GivenBank
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N22_1MaxGraph
import IGBlueprint.S24Window
import IGBlueprint.S21Radial
import IGBlueprint.Lib.N20_0RecordWord
import IGBlueprint.Lib.N21_2Inward
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_1DiskMarginal
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N21_2GivenRecode
import IGBlueprint.Lib.N21_2GivenExhaust
import IGBlueprint.Lib.N21_2EntranceWindow
import IGBlueprint.Lib.N21_2WindowUnique
import IGBlueprint.Lib.N21_3Center
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N20_0TraceRead
import IGBlueprint.Lib.N21_2SequenceUnique
import IGBlueprint.Lib.N4_7Reg
import IGBlueprint.S04Path
import IGBlueprint.Lib.N21_3Third
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N34_2_Angles
import IGBlueprint.Lib.N34_2_Reader
import IGBlueprint.Lib.N34_2_Inverse
import IGBlueprint.Lib.N34_2_InvertedChart
import IGBlueprint.Lib.N34_2_ChartLaw
import IGBlueprint.Lib.N34_2_WholeRegular
import IGBlueprint.Lib.N34_2_EarlyKernel
import IGBlueprint.Lib.N34_2_Reciprocal
import IGBlueprint.Lib.N34_2_Tail
import IGBlueprint.Lib.N34_2_Phase
import IGBlueprint.Lib.N34_2_VisitLevels
import IGBlueprint.Lib.N34_2_SurveyProbability
import IGBlueprint.Lib.N34_2_LevelRead
import IGBlueprint.Lib.N34_2_TailRead
import IGBlueprint.Lib.N34_2_DiskKernel
import IGBlueprint.Lib.N34_2_KernelMarginal
import IGBlueprint.Lib.N34_2_KernelPaths
import IGBlueprint.Lib.N34_2_Winner
import IGBlueprint.Lib.N34_2_WinnerLimit
import IGBlueprint.Lib.N34_2_Compose
import IGBlueprint.Lib.N34_2_Rechart
import IGBlueprint.Lib.N34_2_InteriorBV
import IGBlueprint.Lib.N34_2_ItoBound
import IGBlueprint.Lib.N34_2_Occupation
import IGBlueprint.Lib.N34_2_NoEndpointDrift
import IGBlueprint.Lib.N34_2_First
import IGBlueprint.Lib.N34_2_Window

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N34_2
open IGBlueprint IGBlueprint.Lib
variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

set_option maxHeartbeats 1000000 in
/-- Card 39: the punctured field. -/
theorem Punctured (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r) (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (hR : d.restarts P) (X : Ω → PlaneRay) (hx : HasLawOn P X p.rayLaw)
    (ha : ∀ᵐ x ∂P, (X x).generated ∧ ((X x).U,(X x).X) = (fun x : Ω =>
      let e := d.e x
      (fun s => -e.w s + (fracTurn (-e.w 0)+e.w 0),fun s => e.w s-e.v s)) x) :
    HasLawOn P (fun x => (X x, (fun x => reduceField p.r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-(d.h x).rep))) x))
      ((entrance p).map (fun x => (x.1,x.2.part deletedPlane))) := by
  have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  have hr0 : 0 < p.r := Lib.N21_2.seed_r_pos hp
  let W : ℕ → IGBlueprint.Window := N21_2.entranceWindow
  have hle : ∀ n, W n ≤ deletedPlane := by
    intro n z hz
    have h0 : z ∈ ⋃ m : ℕ, points (N21_2.entranceWindow m) := Set.mem_iUnion.2 ⟨n, hz⟩
    rw [N21_2.entranceWindow_union] at h0
    show z ∈ interior (({0} : Set ℂ)ᶜ)
    rw [isOpen_compl_singleton.interior_eq]
    exact h0
  have hmono : ∀ n m, n ≤ m → W n ≤ W m := fun n m h => N21_2.entranceWindow_mono h
  have hne : ∀ n, (points (W n)).Nonempty := by
    intro n
    refine ⟨(10:ℂ), ?_⟩
    change 5*Real.exp (-(n:ℝ)) < ‖(10:ℂ)‖
    have h1 : Real.exp (-(n:ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg n))
    have h2 : ‖(10:ℂ)‖ = 10 := by exact_mod_cast Complex.norm_natCast 10
    rw [h2]; linarith
  have hned : (points deletedPlane).Nonempty := (hne 0).imp fun z hz => hle 0 hz
  have hval : ∀ {U V : IGBlueprint.Window} (h : V ≤ U) (χ : Test V) (z : ℂ), asTest U χ z = χ z := by
    intro U V h χ z
    rw [Lib.N2_3R.asTest_eq h]
    simp [Lib.N2_3R.incl, TestFunction.monoCLM_apply, h]
  have hrr : ∀ {U V Z : IGBlueprint.Window} (h1 : Z ≤ V) (h2 : V ≤ U) (g : Fld U),
      restrictField Z (restrictField V g) = restrictField Z g := by
    intro U V Z h1 h2 g
    apply DFunLike.ext
    intro χ
    rw [Lib.N2_3R.restrictField_apply h1, Lib.N2_3R.restrictField_apply h2,
      Lib.N2_3R.restrictField_apply (h1.trans h2)]
    refine congrArg g (DFunLike.ext _ _ fun z => ?_)
    rw [hval h2, hval h1, hval (h1.trans h2)]
  let φ : Test deletedPlane := asTest deletedPlane N21_2.entranceAnchor
  have hφ : mass φ = 1 := by
    rw [Lib.N21_2.mass_asTest (hle 0), N21_2.mass_entranceAnchor]
  have hφn : ∀ n, asTest deletedPlane (N21_2.entranceAnchorAt n) = φ := by
    intro n
    refine DFunLike.ext _ _ fun z => ?_
    change asTest deletedPlane (N21_2.entranceAnchorAt n) z = asTest deletedPlane N21_2.entranceAnchor z
    rw [hval (hle n), hval (hle 0)]
    exact hval (hmono 0 n (Nat.zero_le n)) _ _
  -- the parts of a field on the punctured plane
  have hpp : ∀ n (g : Fld deletedPlane),
      (reduceField p.r g).part (W n) = reduceField p.r (restrictField (W n) g) :=
    fun n g => Lib.N21_2.part_reduce hr0 (hle n) hφ g
  have hpm : ∀ n m, n ≤ m → ∀ a : ModField deletedPlane p.r,
      (a.part (W m)).part (W n) = a.part (W n) := by
    intro n m h a
    show (reduceField p.r (restrictField (W m) a.rep)).part (W n) =
      reduceField p.r (restrictField (W n) a.rep)
    rw [Lib.N21_2.part_reduce hr0 (hmono n m h) (N21_2.mass_entranceAnchorAt m),
      hrr (hmono n m h) (hle m)]
  have hmp : ∀ n, Measurable (fun a : ModField deletedPlane p.r => a.part (W n)) :=
    fun n => Lib.N22_1.measurable_mod_part hr0 (hle n) hned
  letI : MeasurableSpace (∀ n, N21_2.PlaneCode × ModField (W n) p.r) :=
    @MeasurableSpace.pi ℕ (fun n => N21_2.PlaneCode × ModField (W n) p.r) (fun n =>
      @Prod.instMeasurableSpace N21_2.PlaneCode (ModField (W n) p.r) inferInstance inferInstance)
  let Φ : PlaneRay × ModField deletedPlane p.r → ∀ n, N21_2.PlaneCode × ModField (W n) p.r :=
    fun y n => (N21_2.encodePlane y.1, y.2.part (W n))
  have hΦ : Measurable Φ := Measurable.of_eval fun n =>
    (N21_2.measurable_encodePlane.comp measurable_fst).prodMk ((hmp n).comp measurable_snd)
  -- a measurable left inverse on continuous rays
  let G : Fld deletedPlane → ∀ n, Fld (W n) := fun g n => restrictField (W n) g
  have hG : Measurable G := Measurable.of_eval fun n => Lib.N2_3R.measurable_restrictField (hle n)
  have hGi : Function.Injective G := by
    intro g g' h
    apply DFunLike.ext
    intro χ
    have hcov : tsupport χ ⊆ ⋃ n : ℕ, points (W n) := by
      intro z hz
      rw [N21_2.entranceWindow_union]
      have h1 : z ∈ points deletedPlane := χ.tsupport_subset hz
      change z ∈ interior (({0} : Set ℂ)ᶜ) at h1
      exact interior_subset h1
    obtain ⟨t, ht⟩ := χ.hasCompactSupport.elim_finite_subcover (fun n : ℕ => points (W n))
      (fun n => (W n).isOpen) hcov
    let N := t.sup id
    have hN : tsupport χ ⊆ points (W N) := by
      intro z hz
      obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.1 (ht hz)
      exact hmono n N (Finset.le_sup (f := id) hn) hzn
    let ψ : Test (W N) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hN⟩
    have hψ : asTest deletedPlane ψ = χ := DFunLike.ext _ _ fun z => hval (hle N) ψ z
    have h' := congrArg (fun k : Fld (W N) => k ψ) (congrFun h N)
    simpa only [G, Lib.N2_3R.restrictField_apply (hle N), hψ] using h'
  letI := upgradeStandardBorel (Fld deletedPlane)
  have hGe : MeasurableEmbedding G := hG.measurableEmbedding hGi
  obtain ⟨Ei, hEi, hEG⟩ := hGe.exists_measurable_extend (g := id) measurable_id (fun _ => ⟨0⟩)
  let Ψ : (∀ n, N21_2.PlaneCode × ModField (W n) p.r) → PlaneRay × ModField deletedPlane p.r :=
    fun s => (N21_2.decodePlane (s 0).1,
      reduceField p.r (Ei (fun n => N21_2.anchorLift hr0 (N21_2.mass_entranceAnchorAt n) (s n).2)))
  have hΨ : Measurable Ψ := by
    refine (N21_2.measurable_decodePlane.comp (measurable_fst.comp (measurable_pi_apply 0))).prodMk ?_
    refine (show Measurable (reduceField (U := deletedPlane) p.r) from fun _ h => h).comp
      (hEi.comp (Measurable.of_eval fun n => ?_))
    exact (N21_2.measurable_anchorLift hr0 _).comp (measurable_snd.comp (measurable_pi_apply n))
  have hΨΦ : ∀ y : PlaneRay × ModField deletedPlane p.r, y.1 ∈ N20_0.planeCont → Ψ (Φ y) = y := by
    intro y hy
    have hlift : (fun n => N21_2.anchorLift hr0 (N21_2.mass_entranceAnchorAt n) (y.2.part (W n))) =
        G (N21_2.anchorLift hr0 hφ y.2) := by
      funext n
      set g := N21_2.anchorLift hr0 hφ y.2 with hg
      have hgy : reduceField p.r g = y.2 := N21_2.reduce_anchorLift hr0 hφ y.2
      have hgm : g φ ∈ Ico 0 p.r := by
        obtain ⟨k, hk⟩ := Quot.exists_rep y.2
        have e : g = N21_2.anchorField p.r φ k := by rw [hg, ← hk]; rfl
        rw [e]
        exact N21_2.anchorField_mem hr0 hφ k
      have h1 : y.2.part (W n) = reduceField p.r (restrictField (W n) g) := by
        rw [← hpp n g, hgy]
      rw [h1, N21_2.anchorLift_reduce]
      have h2 : restrictField (W n) g (N21_2.entranceAnchorAt n) = g φ := by
        rw [Lib.N2_3R.restrictField_apply (hle n), hφn]
      have h3 : ⌊g φ / p.r⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]
        exact ⟨div_nonneg hgm.1 hr0.le, (div_lt_one hr0).2 hgm.2⟩
      change N21_2.anchorField p.r (N21_2.entranceAnchorAt n) (restrictField (W n) g) =
        restrictField (W n) g
      unfold N21_2.anchorField
      rw [h2, h3]
      apply DFunLike.ext
      intro χ
      rw [Lib.N21_2.shift_apply_window]
      simp
    refine Prod.ext (N21_2.decodePlane_encode hy) ?_
    change reduceField p.r (Ei (fun n => N21_2.anchorLift hr0 (N21_2.mass_entranceAnchorAt n)
      (y.2.part (W n)))) = y.2
    rw [hlift, show Ei (G (N21_2.anchorLift hr0 hφ y.2)) = N21_2.anchorLift hr0 hφ y.2 from
      congrFun hEG _]
    exact N21_2.reduce_anchorLift hr0 hφ y.2
  -- the two sequence laws
  let k' : Ω → ModField deletedPlane p.r := fun x =>
    reduceField p.r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-(d.h x).rep))
  change HasLawOn P (fun x => (X x, k' x))
    ((entrance p).map (fun x => (x.1,x.2.part deletedPlane)))
  have hw : ∀ n, HasLawOn P (fun x => (X x, (k' x).part (W n)))
      ((entrance p).map (fun x => (x.1,x.2.part (W n)))) :=
    fun n => Window hp hK hr P d hd hR X hx ha n
  have htop : (points (⊤ : IGBlueprint.Window)).Nonempty := ⟨0, trivial⟩
  let g₀ : PlanePair p → PlaneRay × ModField deletedPlane p.r :=
    fun r => (r.1, r.2.part deletedPlane)
  have hg₀ : Measurable g₀ :=
    measurable_fst.prodMk ((Lib.N22_1.measurable_mod_part hr0 le_top htop).comp measurable_snd)
  have hwpart : ∀ n, Measurable (fun r : PlanePair p => (r.1, r.2.part (W n))) := fun n =>
    measurable_fst.prodMk ((Lib.N22_1.measurable_mod_part hr0 le_top htop).comp measurable_snd)
  have hpw : ∀ n (a : WPField p.r), (a.part deletedPlane).part (W n) = a.part (W n) := by
    intro n a
    show (reduceField p.r (restrictField deletedPlane a.rep)).part (W n) =
      reduceField p.r (restrictField (W n) a.rep)
    rw [hpp, hrr (hle n) le_top]
  have hcont : ∀ᵐ r ∂entrance p, r.1 ∈ N20_0.planeCont := by
    have hray : ∀ᵐ e ∂p.rayLaw, e.generated ∧ Continuous e.X := by
      filter_upwards [(N21_3.rayLaw_planeLaw p hp).2.1] with e he
      exact ⟨he.1, he.2.1⟩
    have := ae_of_ae_map (μ := entrance p) measurable_fst.aemeasurable (hE.1.1.symm ▸ hray)
    filter_upwards [this] with r h
    have hc := N20_0.continuous_of_generated h.1
    exact ⟨⟨hc.1, hc.2⟩, h.2⟩
  have hXc : ∀ᵐ x ∂P, X x ∈ N20_0.planeCont := by
    have hray : ∀ᵐ e ∂p.rayLaw, e.generated ∧ Continuous e.X := by
      filter_upwards [(N21_3.rayLaw_planeLaw p hp).2.1] with e he
      exact ⟨he.1, he.2.1⟩
    have := ae_of_ae_map (μ := P) hx.1 (hx.2.symm ▸ hray)
    filter_upwards [this] with x h
    have hc := N20_0.continuous_of_generated h.1
    exact ⟨⟨hc.1, hc.2⟩, h.2⟩
  let S : Ω → ∀ n, N21_2.PlaneCode × ModField (W n) p.r := fun x => Φ (X x, k' x)
  have hSn : ∀ n, AEMeasurable (fun x => S x n) P := fun n =>
    (N21_2.measurable_encodePlane.comp measurable_fst |>.prodMk measurable_snd).comp_aemeasurable
      (hw n).1
  have hS : AEMeasurable S P := AEMeasurable.of_eval hSn
  have hΦg : Measurable (Φ ∘ g₀) := hΦ.comp hg₀
  have hmarg : ∀ n, (P.map S).map (fun s => s n) = ((entrance p).map (Φ ∘ g₀)).map (fun s => s n) := by
    intro n
    have henc : Measurable (fun y : PlaneRay × ModField (W n) p.r => (N21_2.encodePlane y.1, y.2)) :=
      (N21_2.measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply n).aemeasurable hS,
      Measure.map_map (measurable_pi_apply n) hΦg]
    have e1 : (fun s : ∀ n, N21_2.PlaneCode × ModField (W n) p.r => s n) ∘ S =
        (fun y : PlaneRay × ModField (W n) p.r => (N21_2.encodePlane y.1, y.2)) ∘
          (fun x => (X x, (k' x).part (W n))) := rfl
    have e2 : (fun s : ∀ n, N21_2.PlaneCode × ModField (W n) p.r => s n) ∘ (Φ ∘ g₀) =
        (fun y : PlaneRay × ModField (W n) p.r => (N21_2.encodePlane y.1, y.2)) ∘
          (fun r : PlanePair p => (r.1, r.2.part (W n))) := by
      funext r
      exact Prod.ext rfl (hpw n r.2)
    rw [e1, e2, ← AEMeasurable.map_map_of_aemeasurable henc.aemeasurable (hw n).1, (hw n).2,
      Measure.map_map henc (hwpart n)]
  have hprob : IsProbabilityMeasure (entrance p) := by
    haveI := (N21_3.rayLaw_planeLaw p hp).1
    have h1 : IsProbabilityMeasure ((entrance p).map Prod.fst) := by rw [hE.1.1]; infer_instance
    exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  have hfin : IsFiniteMeasure (P.map S) := by
    refine ⟨?_⟩
    have h1 := congrArg (fun m => m univ) (hmarg 0)
    simp only [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ, preimage_univ] at h1
    rw [h1, Measure.map_apply hΦg MeasurableSet.univ, preimage_univ]
    exact measure_lt_top _ _
  -- coherence of the sequences
  let T : Set (∀ n, N21_2.PlaneCode × ModField (W n) p.r) :=
    {s | ∀ n m, n ≤ m → ((s m).1, (s m).2.part (W n)) = s n}
  have hTm : MeasurableSet T := by
    have hmW : ∀ n m, n ≤ m → Measurable (fun a : ModField (W m) p.r => a.part (W n)) :=
      fun n m h => Lib.N22_1.measurable_mod_part hr0 (hmono n m h) (hne m)
    have e : T = ⋂ n, ⋂ m, ⋂ (_ : n ≤ m), ({s | (s m).1 = (s n).1} ∩
        {s | ((s m).2.part (W n)).rep = (s n).2.rep}) := by
      ext s
      simp only [T, mem_setOf_eq, mem_iInter, mem_inter_iff]
      refine forall₃_congr fun n m h => ?_
      constructor
      · intro h'
        exact ⟨congrArg Prod.fst h', congrArg (fun a : N21_2.PlaneCode × ModField (W n) p.r => a.2.rep) h'⟩
      · intro h'
        refine Prod.ext h'.1 ?_
        have a1 := (Lib.N21_2.rep_spec_window hr0 (N21_2.mass_entranceAnchorAt n)
          ((s m).2.part (W n))).1
        have a2 := (Lib.N21_2.rep_spec_window hr0 (N21_2.mass_entranceAnchorAt n) (s n).2).1
        exact a1.symm.trans ((congrArg (reduceField p.r) h'.2).trans a2)
    rw [e]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => MeasurableSet.iInter fun h => ?_
    letI := upgradeStandardBorel (Fld (W n))
    have hrep := Lib.N29_1.measurable_rep_window (U := W n) (hne n) hr0
    exact (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply m))
      (measurable_fst.comp (measurable_pi_apply n))).inter
      (measurableSet_eq_fun
        (hrep.comp ((hmW n m h).comp (measurable_snd.comp (measurable_pi_apply m))))
        (hrep.comp (measurable_snd.comp (measurable_pi_apply n))))
  have hTΦ : ∀ y : PlaneRay × ModField deletedPlane p.r, Φ y ∈ T := by
    intro y n m h
    exact Prod.ext rfl (hpm n m h y.2)
  have hseq : P.map S = (entrance p).map (Φ ∘ g₀) := by
    refine N21_2.compatible_sequence_unique (P := P.map S) (Q := (entrance p).map (Φ ∘ g₀))
      (fun n m (a : N21_2.PlaneCode × ModField (W m) p.r) => (a.1, a.2.part (W n)))
      (fun n m h => measurable_fst.prodMk
        ((Lib.N22_1.measurable_mod_part hr0 (hmono n m h) (hne m)).comp measurable_snd)) ?_ ?_ hmarg
    · exact (ae_map_iff hS hTm).2 (ae_of_all _ fun x => hTΦ _)
    · exact (ae_map_iff hΦg.aemeasurable hTm).2 (ae_of_all _ fun r => hTΦ _)
  have hback : (Ψ ∘ S) =ᵐ[P] fun x => (X x, k' x) := by
    filter_upwards [hXc] with x h
    exact hΨΦ (X x, k' x) h
  have hF : AEMeasurable (fun x => (X x, k' x)) P := (hΨ.comp_aemeasurable hS).congr hback
  refine ⟨hF, ?_⟩
  rw [← Measure.map_congr hback, ← AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable hS, hseq,
    Measure.map_map hΨ hΦg]
  refine Measure.map_congr ?_
  filter_upwards [hcont] with r h
  exact hΨΦ (g₀ r) h

end IGBlueprint.Lib.N34_2
