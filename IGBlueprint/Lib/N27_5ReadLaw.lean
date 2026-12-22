import IGBlueprint.Lib.N27_5CaptureDefs
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N22_1CMCore
import IGBlueprint.Lib.N22_1PlaneLocal
import IGBlueprint.Lib.N22_1UnpinnedLaw
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N21_2Anchor
import IGBlueprint.Lib.N28_3ReplicaFamily

/-! 27.5, capture: the law of the field of one view, read in a disk
compactly inside a larger disk, is absolutely continuous with respect
to the Dirichlet field of the larger disk. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.GFF

/-- A lift of the plane field, seen in a disk, is absolutely continuous
with respect to the Dirichlet field on a larger bounded window. -/
theorem plane_read_ac {r : ℝ} (hr : 0 < r) {D U : Window}
    (hUb : Bornology.IsBounded (points U)) (hUne : (points U).Nonempty)
    (hDU : insideCompactly D U) :
    ((wpField r).map ModField.rep).map (restrictDist D) ≪
      (gffLaw U fun _ => 0).map (restrictDist D) := by
  obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
  letI := hP₀
  have hφ : mass (unitTest ⊤) = 1 := N21_2.mass_unitTest
  have h1 := N22_1.unpinned_eq_model (P := P₀) (h := h₀) hh₀ hr hφ
  have h2 := (N22_1.unpinned_local_equiv hUb hUne hDU (P := P₀) (h := h₀) hh₀).1
  refine Measure.AbsolutelyContinuous.trans ?_ h2
  refine Measure.AbsolutelyContinuous.map ?_ (measurable_restrictDist D)
  rw [← h1]
  refine Measure.AbsolutelyContinuous.trans ?_
    (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.2 hr).ne')
  have e : (fun g : WPField r =>
      shift (N21_2.anchorLift hr hφ g) (((0 : ℤ) : ℝ) * r)) = ModField.rep := by
    funext g
    obtain ⟨f, rfl⟩ := Quot.exists_rep g
    rw [Int.cast_zero, zero_mul, N21_2.shift_zero]
    exact (N21_2.rep_reduce hr f).symm
  rw [← e]
  exact Measure.absolutelyContinuous_of_le
    (Measure.le_sum (fun n : ℤ => (wpField r).map
      (fun g => shift (N21_2.anchorLift hr hφ g) ((n : ℝ) * r))) 0)

/-- The disk read of one view is measurable in the sample point and its
law is absolutely continuous with respect to the disk field. -/
theorem read_law {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {O D U : Window} (hU : Disk U)
    (hDU : insideCompactly D U) (hUO : insideCompactly U O) {d : View Ω}
    (hd : d.valid P k O) :
    AEMeasurable (fun x => restrictField D (d.read O x)) P ∧
      P.map (fun x => restrictField D (d.read O x)) ≪
        (diskLaw0 U).map (restrictField D) := by
  obtain ⟨⟨bU, bm, bg⟩, p, l, θ, h, γ⟩ := d
  obtain ⟨hgood, -, hfits, hlaw, -, hOU, hover⟩ := hd
  dsimp only at hgood hfits hlaw hOU hover h
  have hDUs : points D ⊆ points U := subset_closure.trans hDU.2
  have hUOs : points U ⊆ points O := subset_closure.trans hUO.2
  have hDO : D ≤ O := hDUs.trans hUOs
  have hDb : D ≤ bU := hDO.trans hOU
  have hUbU : U ≤ bU := hUOs.trans hOU
  have hDUle : D ≤ U := hDUs
  obtain ⟨c0, ρ0, hρ0, hball⟩ := hU
  have hUne : (points U).Nonempty := by
    rw [hball]; exact ⟨c0, mem_ball_self hρ0⟩
  have hUbd : Bornology.IsBounded (points U) := by rw [hball]; exact isBounded_ball
  have hUadm : ZBAdmissible U := by
    refine N22_1.zbAdmissible_of_disjoint_ball (c := c0 + ((ρ0 + 2 : ℝ) : ℂ))
      one_pos ?_
    rw [hball]
    refine ball_disjoint_ball ?_
    rw [dist_self_add_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  -- the deterministic insertion, cut off inside `U`
  set ins : ℂ → ℝ := l.insertion p with hins
  have hcontO : ContinuousOn ins (points O) := by
    have hc := hover.1.continuousOn
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hc)).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hc)))
  have hharm : Harmonic (points U) ins := by
    intro w hw
    have han : AnalyticAt ℂ l.log w :=
      hover.1.analyticAt (O.isOpen.mem_nhds (hUOs hw))
    have h1 := (han.harmonicAt_im).const_smul (c := -p.A)
    have h2 := (han.harmonicAt_re).const_smul (c := p.b)
    have h3 := h1.sub h2
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 h3
    simp [hins, Sheet.insertion]
  obtain ⟨f, hf, hfg⟩ := N25_2.exists_cutoff (V := D) (W := U) hDU.1 hDU.2 hharm
  set c : Fld D := restrictDist D (regular U f) with hc
  have hfU : LocallyIntegrableOn f (points U) :=
    hf.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have hinsO : LocallyIntegrableOn ins (points O) :=
    hcontO.locallyIntegrableOn O.isOpen.measurableSet
  have hreg : restrictDist D (regular O ins) = c := by
    refine N25_2.fld_ext fun φ => ?_
    show regular O ins (testIncl D O φ) = regular U f (testIncl D U φ)
    rw [N25_2.regular_apply hinsO, N25_2.regular_apply hfU]
    congr 1
    funext z
    rw [coe_testIncl hDO, coe_testIncl hDUle]
    by_cases hz : z ∈ points D
    · rw [hfg z hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h)), mul_zero,
        mul_zero]
  have heq : (fun x => restrictField D
      ((⟨⟨bU, bm, bg⟩, p, l, θ, h, γ⟩ : View Ω).read O x)) =
      (fun T : Fld D => T + c) ∘ restrictDist D ∘ h := by
    funext x
    show restrictField D (restrictField O (h x) + regular O ins) =
      restrictDist D (h x) + c
    rw [N25_2.restrictField_eq hDO, N25_2.restrictDist_add,
      N25_2.restrictField_eq hOU, N25_2.restrictDist_restrictDist hDO hOU, hreg]
  have hR : Measurable (restrictDist D : Fld bU → Fld D) :=
    measurable_restrictDist D
  have hRU : Measurable (restrictDist D : Fld U → Fld D) :=
    measurable_restrictDist D
  have haddD : Measurable (fun T : Fld D => T + c) := N25_2.measurable_add_fld c
  have hm : AEMeasurable (fun x => restrictField D
      ((⟨⟨bU, bm, bg⟩, p, l, θ, h, γ⟩ : View Ω).read O x)) P := by
    rw [heq]
    exact (haddD.comp hR).comp_aemeasurable hlaw.1
  refine ⟨hm, ?_⟩
  set ν : Measure (Fld D) := (gffLaw U fun _ => 0).map (restrictDist D) with hν
  have hνeq : (diskLaw0 U).map (restrictField D) = ν := by
    have e : (restrictField D : Fld U → Fld D) = restrictDist D :=
      funext fun T => N25_2.restrictField_eq hDUle T
    rw [hν, e]
    rfl
  have hstepA : (P.map h).map (restrictDist D) ≪ ν := by
    rw [hlaw.2]
    rcases hfits.1 with ⟨hG, hne, hmh, -⟩ | ⟨htop, -, -⟩
    · dsimp only at hG hne hmh
      have he : (⟨bU, bm, bg⟩ : Background).law = gffLaw bU bm := by
        change (if bU = ⊤ then bg.planeLaw bU else gffLaw bU bm) = gffLaw bU bm
        rw [if_neg hne]
      rw [he]
      have h1 := (N25_2.proper_equiv_ref (U := bU) (W := U) (V := D) hG.2 hmh hUbU
        hDU.1 hDU.2 hUne).1
      have e1 : (restrictField D : Fld bU → Fld D) = restrictDist D :=
        funext fun T => N25_2.restrictField_eq hDb T
      have e2 : (restrictField D : Fld U → Fld D) = restrictDist D :=
        funext fun T => N25_2.restrictField_eq hDUle T
      rw [e1, e2] at h1
      exact h1
    · dsimp only at htop
      subst htop
      have hg : bg = .turns p.r := hfits.2.2 rfl
      subst hg
      have he : (⟨⊤, bm, .turns p.r⟩ : Background).law =
          (wpField p.r).map ModField.rep := by
        rw [← N28_3.plane_background_law hgood]
        change (if (⊤ : Window) = ⊤ then (Gauge.turns p.r).planeLaw ⊤ else gffLaw ⊤ bm) =
          (if (⊤ : Window) = ⊤ then (Gauge.turns p.r).planeLaw ⊤
            else gffLaw ⊤ (fun _ => 0))
        rw [if_pos rfl, if_pos rfl]
      rw [he]
      exact plane_read_ac (N21_2.seed_r_pos hgood) hUbd hUne hDU
  have hstepB : ν.map (fun T => T + c) ≪ ν := by
    have := N25_2.isProbabilityMeasure_gffLaw hUadm (m := fun _ => 0)
      locallyIntegrableOn_zero
    have hcm := N25_2.equivalent_shift_zb hUadm hUne
      (N25_2.isZeroBoundaryGFF_gffLaw_zero hUadm) ⟨f, hf⟩
    rw [Measure.map_id] at hcm
    have h1 := (N25_2.equivalent_map hRU hcm).1
    have e : ((gffLaw U fun _ => 0).map (· + regular U f)).map (restrictDist D) =
        ν.map (fun T => T + c) := by
      rw [hν, Measure.map_map hRU (N25_2.measurable_add_fld _),
        Measure.map_map haddD hRU]
      congr 1
    rwa [e] at h1
  rw [hνeq, heq, ← Function.comp_assoc,
    ← AEMeasurable.map_map_of_aemeasurable (haddD.comp hR).aemeasurable hlaw.1,
    ← Measure.map_map haddD hR]
  exact (hstepA.map haddD).trans hstepB

end IGBlueprint.Lib.N27_5
