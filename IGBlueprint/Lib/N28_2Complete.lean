import IGBlueprint.Lib.N28_2BridgeDefs
import IGBlueprint.Lib.N27_5ReadLaw
import IGBlueprint.Lib.N27_5SeedFields
import IGBlueprint.Lib.N27_5_ExtendRead
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N27_1RouteReader

/-! The plane field, read through a sheet near the small window, extends to a field of
the reserved disk with every almost sure property. The sheet need not exist on the disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5 LQGMetric InteractingSLE.GFF

theorem sheet_read_ac {p : Seed} (hp : p.good) {V O N : Window} (hV : Disk V)
    (hOV : insideCompactly O V) (hON : insideCompactly O N) {l : Sheet} (hl : l.«over» N) :
    AEMeasurable (fun x : PlanePair p => l.field O p x.2.rep) (entrance p) ∧
      (entrance p).map (fun x : PlanePair p => l.field O p x.2.rep) ≪
        (diskLaw0 V).map (restrictField O) := by
  have hr := N21_2.seed_r_pos hp
  have hOVle : O ≤ V := subset_closure.trans hOV.2
  have hVadm : ZBAdmissible V := (disk_facts hV).2.1
  obtain ⟨c0, ρ0, hρ0, hball⟩ := hV
  have hVne : (points V).Nonempty := by rw [hball]; exact ⟨c0, mem_ball_self hρ0⟩
  have hVbd : Bornology.IsBounded (points V) := by rw [hball]; exact isBounded_ball
  -- the insertion, cut off inside the disk and the domain of the sheet
  set ins : ℂ → ℝ := l.insertion p with hins
  have hharm : Harmonic (points (N ⊓ V)) ins := by
    intro w hw
    have han : AnalyticAt ℂ l.log w := hl.1.analyticAt (N.isOpen.mem_nhds hw.1)
    have h1 := (han.harmonicAt_im).const_smul (c := -p.A)
    have h2 := (han.harmonicAt_re).const_smul (c := p.b)
    have h3 := h1.sub h2
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 h3
    simp [hins, Sheet.insertion]
  have hONV : closure (points O) ⊆ points (N ⊓ V) := fun w hw => ⟨hON.2 hw, hOV.2 hw⟩
  obtain ⟨f, hf0, hfg⟩ := N25_2.exists_cutoff (V := O) (W := N ⊓ V) hOV.1 hONV hharm
  have hf : f ∈ QuantumZipper.zeroSpace (points V) :=
    ⟨hf0.1, hf0.2.1, hf0.2.2.trans fun w hw => hw.2⟩
  set c : Fld O := restrictDist O (regular V f) with hc
  have hfV : LocallyIntegrableOn f (points V) :=
    hf.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have hinsO : LocallyIntegrableOn ins (points O) :=
    (hfV.mono_set hOVle).congr
      ((ae_restrict_iff' O.isOpen.measurableSet).2 (ae_of_all _ fun z hz => hfg z hz))
  have hreg : regular O ins = c := by
    refine N25_2.fld_ext fun φ => ?_
    show regular O ins φ = regular V f (testIncl O V φ)
    rw [N25_2.regular_apply hinsO, N25_2.regular_apply hfV]
    congr 1
    funext z
    rw [coe_testIncl hOVle]
    by_cases hz : z ∈ points O
    · rw [hfg z hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h)), mul_zero,
        mul_zero]
  have hH : Measurable (fun x : PlanePair p => x.2.rep) :=
    (N21_2.measurable_rep hr).comp measurable_snd
  have hlaw : (entrance p).map (fun x : PlanePair p => x.2.rep) =
      (wpField p.r).map ModField.rep := by
    rw [← N24_5.map_snd_entrance hp, Measure.map_map (N21_2.measurable_rep hr) measurable_snd]
    rfl
  have heq : (fun x : PlanePair p => l.field O p x.2.rep) =
      (fun T : Fld O => T + c) ∘ restrictDist O ∘ fun x : PlanePair p => x.2.rep := by
    funext x
    show restrictField O x.2.rep + regular O ins = restrictDist O x.2.rep + c
    rw [N25_2.restrictField_eq le_top, hreg]
  have hR : Measurable (restrictDist O : Fld ⊤ → Fld O) := measurable_restrictDist O
  have hRV : Measurable (restrictDist O : Fld V → Fld O) := measurable_restrictDist O
  have hadd : Measurable (fun T : Fld O => T + c) := N25_2.measurable_add_fld c
  have hm : Measurable (fun x : PlanePair p => l.field O p x.2.rep) := by
    rw [heq]
    exact hadd.comp (hR.comp hH)
  refine ⟨hm.aemeasurable, ?_⟩
  set ν : Measure (Fld O) := (gffLaw V fun _ => 0).map (restrictDist O) with hν
  have hνeq : (diskLaw0 V).map (restrictField O) = ν := by
    have e : (restrictField O : Fld V → Fld O) = restrictDist O :=
      funext fun T => N25_2.restrictField_eq hOVle T
    rw [hν, e]
    rfl
  have hstepA : ((entrance p).map (fun x : PlanePair p => x.2.rep)).map (restrictDist O) ≪ ν := by
    rw [hlaw]
    exact plane_read_ac hr hVbd hVne hOV
  have hstepB : ν.map (fun T => T + c) ≪ ν := by
    have := N25_2.isProbabilityMeasure_gffLaw hVadm (m := fun _ => 0) locallyIntegrableOn_zero
    have hcm := N25_2.equivalent_shift_zb hVadm hVne
      (N25_2.isZeroBoundaryGFF_gffLaw_zero hVadm) ⟨f, hf⟩
    rw [Measure.map_id] at hcm
    have h1 := (N25_2.equivalent_map hRV hcm).1
    have e : ((gffLaw V fun _ => 0).map (· + regular V f)).map (restrictDist O) =
        ν.map (fun T => T + c) := by
      rw [hν, Measure.map_map hRV (N25_2.measurable_add_fld _), Measure.map_map hadd hRV]
      congr 1
    rwa [e] at h1
  rw [hνeq, heq, ← Measure.map_map hadd (hR.comp hH), ← Measure.map_map hR hH]
  exact (hstepA.map hadd).trans hstepB

theorem complete {p : Seed} (hp : p.good) {F : Frame} (hv : F.valid p)
    {A : Fld F.V → Prop} (hA : ∀ᵐ f ∂diskLaw0 F.V, A f) :
    ∀ᵐ x ∂entrance p, ∃ f, A f ∧ F.Near p x f := by
  obtain ⟨hD, hOV, -, -, ⟨N, hON, hNl⟩, -, -⟩ := hv
  obtain ⟨hm, hac⟩ := sheet_read_ac hp hD hOV hON hNl
  have hOVle : F.O ≤ F.V := subset_closure.trans hOV.2
  have hVadm : ZBAdmissible F.V := (disk_facts hD).2.1
  haveI : IsProbabilityMeasure (diskLaw0 F.V) :=
    N25_2.isProbabilityMeasure_gffLaw hVadm (m := fun _ => 0) locallyIntegrableOn_zero
  haveI : MeasurableEq (Fld F.O) := N27_1.RouteReader.measurableEq_of_standardBorel _
  have hL : Measurable (restrictField F.O : Fld F.V → Fld F.O) := by
    have e : (restrictField F.O : Fld F.V → Fld F.O) = restrictDist F.O :=
      funext fun T => N25_2.restrictField_eq hOVle T
    rw [e]
    exact measurable_restrictDist F.O
  filter_upwards [extend_read hL hm hac hA] with x hx
  obtain ⟨f, h1, h2⟩ := hx.exists
  exact ⟨f, h2, h1⟩

end IGBlueprint.Lib.N28_2
