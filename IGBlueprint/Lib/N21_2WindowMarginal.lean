import IGBlueprint.Lib.N21_2CutCharLimit
import IGBlueprint.Lib.N21_2EntranceWindow
import IGBlueprint.Lib.N21_2WindowUnique
import IGBlueprint.Lib.N21_2PhysicalCut

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem measurable_character_window {U : Window} {r : ℝ} (hr : 0<r)
    {φ ψ : Test U} (hφ : mass φ=1) : Measurable (fun h : ModField U r=>h.character ψ) :=
  (show Measurable cis from by unfold cis;fun_prop).comp ((measurable_distOn_apply ψ).comp (measurable_rep_window hr hφ))

theorem wpField_isWP (p : Seed) (hp : p.good) : IsWPField (wpField p.r) :=
  Classical.epsilon_spec (exists_isWPField_seed hp)

theorem part_wpField_char (p : Seed) (hp : p.good) (n : ℕ)
    (φ : Test (entranceWindow n)) (hφ : resonant p.r φ) :
    ∫ x : WPField p.r,(x.part (entranceWindow n)).character φ ∂wpField p.r=
      if mass φ=0 then charGaussian 0 (planeCov (asTest ⊤ φ) (asTest ⊤ φ)) else 0 := by
  have hr := seed_r_pos hp
  have hm : mass (asTest ⊤ φ)=mass φ := mass_asTest le_top φ
  have hres : resonant p.r (asTest ⊤ φ) := by simpa only [resonant,hm] using hφ
  have he (x : WPField p.r) : (x.part (entranceWindow n)).character φ=x.character (asTest ⊤ φ) := by
    unfold ModField.part
    rw [character_reduce_window hr (mass_entranceAnchorAt n) hφ, N2_3R.restrictField_apply le_top]
    rfl
  simp_rw [he,(wpField_isWP p hp).2 _ hres,hm]

/-- A consistent family of physical cut laws on one exterior
window has exactly the corresponding whole-plane GFF marginal. -/
theorem entrance_window_marginal (p : Seed) (hp : p.good) (n : ℕ)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    (Q : ℕ→Measure (PlaneRay×DiskField)) [∀ m,IsProbabilityMeasure (Q m)]
    (hQ : ∀ m,(Q m).map Prod.fst=p.rayLaw)
    (hG : ∀ m,Given (Q m) (fun x=>x.1.record p.ρ (-((m+n):ℝ)))
      (fun x=>(x.1.inward (-((m+n):ℝ)),x.2)) (fun z=>L z.2.2))
    (ν : Measure (ModField (entranceWindow n) p.r)) [IsProbabilityMeasure ν]
    (hLaw : ∀ m,(Q m).map (fun x=>reduceField p.r
      (pullAdd (entranceWindow n) (x.1.jCoord (-((m+n):ℝ))) (x.1.chartTerm p (-((m+n):ℝ))) x.2))=ν) :
    ν=(wpField p.r).map (fun x=>x.part (entranceWindow n)) := by
  have hr := seed_r_pos hp
  have hPL := N21_3.rayLaw_planeLaw p hp
  letI := hPL.1
  let s (m : ℕ) := -((m+n):ℝ)
  have hs : Tendsto s atTop atBot := by
    simpa [s,Function.comp_def,Nat.cast_add] using (tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat n)))
  have hV (m : ℕ) (e : PlaneRay) (he : e.generated) : points (entranceWindow n)⊆e.exterior (s m) := by
    intro z hz
    simpa [s,Nat.cast_add] using entranceWindow_subset_exterior he (m+n) (entranceWindow_mono (Nat.le_add_left n m) hz)
  let part (x : WPField p.r) := x.part (entranceWindow n)
  have hPart : Measurable part := by
    have hred : Measurable (reduceField (U:=entranceWindow n) p.r) := fun _ h=>h
    exact hred.comp ((N2_3R.measurable_restrictField le_top).comp
      (measurable_rep_window hr (mass_asTest (U:=⊤) le_top entranceAnchor ▸ mass_entranceAnchor)))
  letI : IsProbabilityMeasure (wpField p.r) := (wpField_isWP p hp).1
  letI : IsProbabilityMeasure ((wpField p.r).map part) := (Measure.isProbabilityMeasure_map_iff hPart.aemeasurable).2 inferInstance
  change ν=(wpField p.r).map part
  apply modField_unique_of_characters hr (mass_entranceAnchorAt n)
  intro φ hφ
  have h0 : (0:ℂ)∉tsupport φ := fun h=>by
    have hz := φ.tsupport_subset h
    change 5*Real.exp (-(n:ℝ))<‖(0:ℂ)‖ at hz
    simp at hz
    linarith [Real.exp_pos (-(n:ℝ))]
  have hChar (m : ℕ) := plane_cut_char p hp (s m) hL (hQ m) (hG m) (hV m) φ
  have hlim := cutChar_integral_tendsto p hp φ h0 s hs hV (fun m=>(hChar m).1)
  have hχ : Measurable (fun x : ModField (entranceWindow n) p.r=>x.character φ) :=
    measurable_character_window hr (mass_entranceAnchorAt n)
  have hInt (m : ℕ) : ∫ x,x.character φ ∂ν =
      ∫ e,charGaussian (cutMean p e (s m) φ) (cutCov e (s m) φ)∂p.rayLaw := by
    have ha := aemeasurable_exterior_pull hp (hQ m) (s m) (entranceWindow n) (hV m)
    have hred : Measurable (reduceField (U:=entranceWindow n) p.r) := fun _ h=>h
    have ham : AEMeasurable (fun x : PlaneRay×DiskField=>reduceField p.r (pullAdd (entranceWindow n) (x.1.jCoord (s m)) (x.1.chartTerm p (s m)) x.2)) (Q m) := hred.comp_aemeasurable ha
    rw [← hLaw m,integral_map ham hχ.aestronglyMeasurable]
    simp_rw [character_reduce_window hr (mass_entranceAnchorAt n) hφ]
    exact (hChar m).2
  have hlim' := hlim.congr (fun m=>(hInt m).symm)
  have he : (∫ x,x.character φ ∂ν)=if mass φ=0 then charGaussian 0 (planeCov (asTest ⊤ φ) (asTest ⊤ φ)) else 0 :=
    tendsto_const_nhds_iff.mp hlim'
  rw [he,integral_map hPart.aemeasurable hχ.aestronglyMeasurable]
  exact (part_wpField_char p hp n φ hφ).symm

end IGBlueprint.Lib.N21_2
