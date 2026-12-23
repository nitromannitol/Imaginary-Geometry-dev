import IGBlueprint.Lib.N77_1FinKerWin
import IGBlueprint.Lib.N21_3Fin
import IGBlueprint.Lib.N24_5Closed

/-!
# Node 77.1: the entrance law is measurable in the coefficient

`meas_ent`: the joint law of the coded ray and of the field is a measurable function of the coefficient. The laws of the coded
ray with all window fields are measurable (`meas_seq`, by cylinders), and the field is read from the window fields by one Borel
function, because the law of the field does not depend on the coefficient.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N21_2Fin

variable {q ρ : ℝ}

instance {W : Window} : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W
instance {W : Window} : Nonempty (Fld W) := ⟨0⟩

/-- **The window laws are measurable in the coefficient.** -/
theorem meas_winLaw (F : DiskFam q ρ) (hq : 0 < q) (hρ : -2 < ρ) (n : ℕ) :
    ∃ L : ℝ → Measure (RayCode × Fld (farWin n)), Measurable L ∧ ∀ β, ∀ [Fact (sd q ρ β).good],
      winLaw (at' F.K β) (sd q ρ β) n = L β := by
  obtain ⟨G,hG,hGe⟩ := exists_ext (fineSet (-(n:ℝ))) (winAt q ρ n) (meas_winAt q ρ n)
  have hB : ∀ β, IsProbabilityMeasure (baseKer F hq hρ (-(n:ℝ)) β) := fun β => by
    have : Fact (sd q ρ β).good := ⟨sd_good hq hρ β⟩
    rw [baseKer_eq]; infer_instance
  refine ⟨_,meas_map (baseKer F hq hρ (-(n:ℝ))).measurable hB hG,fun β hβ => ?_⟩
  have hc : Measurable fun y => G (β,y) := hG.comp measurable_prodMk_left
  have hL := DiskFam.ker (ρ := ρ) hq β
  have hK := F.eq' β
  have ht := aem_toBase (at' F.K β) (p := sd q ρ β) (-(n:ℝ))
  show _ = (baseKer F hq hρ (-(n:ℝ)) β).map fun y => G (β,y)
  rw [baseKer_eq,←jt_base (at' F.K β) hL hK (-(n:ℝ)),AEMeasurable.map_map_of_aemeasurable hc.aemeasurable ht]
  unfold winLaw
  refine Measure.map_congr ((ae_jt (at' F.K β) (-(n:ℝ)) (ae_fine hβ.out)).mono fun x hx => ?_)
  have h1 : rayAt (-(n:ℝ)) (toBase (sd q ρ β) (-(n:ℝ)) x) = x.1 := rayAt_base hx ρ _ x.2
  have h2 : (β,toBase (sd q ρ β) (-(n:ℝ)) x) ∈ fineSet (-(n:ℝ)) := by
    show FineRay (rayAt (-(n:ℝ)) (toBase (sd q ρ β) (-(n:ℝ)) x)); rw [h1]; exact hx
  show (encodeRay x.1,winField (sd q ρ β) n x) = G (β,toBase (sd q ρ β) (-(n:ℝ)) x)
  rw [hGe _ h2]
  unfold winAt
  simp only [h1]
  rfl

/-- All window fields of a plane field. -/
def wins (q ρ : ℝ) (g : PlaneField) (n : ℕ) : Fld (farWin n) := winRestr (sd q ρ 0) n g

theorem meas_wins (q ρ : ℝ) : Measurable (wins q ρ) := Measurable.of_eval fun n => measurable_winRestr n

/-- The period, for every coefficient. -/
theorem pos_r (hq : 0 < q) (hρ : -2 < ρ) : 0 < (sd q ρ 0).r := N21_2.seed_r_pos (sd_good hq hρ 0)

/-- The glued law has measurable windows, hence measurable sequences. -/
theorem meas_seq (hq : 0 < q) (hρ : -2 < ρ) {J : ℝ → Measure (PlaneRay × WPField (sd q ρ 0).r)}
    (hJ : ∀ β, IsProbabilityMeasure (J β))
    (h : ∀ n, Measurable fun β => (J β).map fun x => (encodeRay x.1,winRestr (sd q ρ 0) n x.2.rep)) :
    Measurable fun β => (J β).map fun x => (encodeRay x.1,wins q ρ x.2.rep) := by
  have hr := pos_r hq hρ
  have hrep : Measurable fun x : PlaneRay × WPField (sd q ρ 0).r => x.2.rep := (measurable_rep hr).comp measurable_snd
  have hm : Measurable fun x : PlaneRay × WPField (sd q ρ 0).r => (encodeRay x.1,wins q ρ x.2.rep) :=
    (measurable_encodeRay.comp measurable_fst).prodMk ((meas_wins q ρ).comp hrep)
  have hP : ∀ β, IsProbabilityMeasure ((J β).map fun x => (encodeRay x.1,wins q ρ x.2.rep)) := fun β =>
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  let S (x : RayCode × (∀ n, Fld (farWin n))) (n : ℕ) : RayCode × Fld (farWin n) := (x.1,x.2 n)
  have hS : ∀ n, Measurable fun x => S x n := fun n => measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)
  -- events that read finitely many windows
  let C : Set (Set (RayCode × (∀ n, Fld (farWin n)))) := {A | MeasurableSet A ∧ ∃ N, ∃ B : Set (RayCode × (∀ n : Finset.range N, Fld (farWin n))),
    MeasurableSet B ∧ A = (fun x => (x.1,fun n => x.2 n)) ⁻¹' B}
  have hred : ∀ N, Measurable fun x : RayCode × (∀ n, Fld (farWin n)) => (x.1,fun n : Finset.range N => x.2 n) := fun N =>
    measurable_fst.prodMk (Measurable.of_eval fun n => (measurable_pi_apply (n:ℕ)).comp measurable_snd)
  have hle : ∀ {M N : ℕ} (h : M ≤ N), Measurable fun y : RayCode × (∀ n : Finset.range N, Fld (farWin n)) =>
      (y.1,fun n : Finset.range M => y.2 ⟨n,Finset.range_mono h n.2⟩) := fun h => measurable_fst.prodMk
    (Measurable.of_eval fun n => (measurable_pi_apply _).comp measurable_snd)
  have hpi : IsPiSystem C := by
    rintro _ ⟨hA,M,B,hB,rfl⟩ _ ⟨hA',N,D,hD,rfl⟩ -
    exact ⟨hA.inter hA',max M N,_ ⁻¹' B ∩ _ ⁻¹' D,(hle (le_max_left M N) hB).inter (hle (le_max_right M N) hD),rfl⟩
  have hgen : (inferInstance : MeasurableSpace (RayCode × (∀ n, Fld (farWin n)))) = MeasurableSpace.generateFrom C := by
    refine le_antisymm (fun s hs => ?_) (MeasurableSpace.generateFrom_le fun A hA => hA.1)
    have hid : Measurable[MeasurableSpace.generateFrom C] (fun x : RayCode × (∀ n, Fld (farWin n)) => (x.1,x.2)) := by
      let _ : MeasurableSpace (RayCode × (∀ n, Fld (farWin n))) := MeasurableSpace.generateFrom C
      refine @Measurable.prodMk _ _ _ _ _ _ _ _ (fun B hB => MeasurableSpace.measurableSet_generateFrom ⟨measurable_fst hB,0,
        Prod.fst ⁻¹' B,measurable_fst hB,rfl⟩) (@Measurable.of_eval _ _ _ _ _ _ fun n B hB =>
        MeasurableSpace.measurableSet_generateFrom ⟨((measurable_pi_apply n).comp measurable_snd) hB,n+1,
          (fun y => y.2 ⟨n,Finset.mem_range.2 n.lt_succ_self⟩) ⁻¹' B,((measurable_pi_apply _).comp measurable_snd) hB,rfl⟩)
    exact hid hs
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen hpi ?_
  rintro _ ⟨-,N,B,hB,rfl⟩
  -- the first windows are read from the window `N`
  let T : RayCode × Fld (farWin N) → RayCode × (∀ n : Finset.range N, Fld (farWin n)) := fun y =>
    (y.1,fun n => canon (sd q ρ 0).r (restrictField (farWin n) y.2))
  have hT : Measurable T := measurable_fst.prodMk (Measurable.of_eval fun n => (measurable_canon _).comp
    ((measurable_restrict (farWin_mono (Finset.mem_range.1 n.2).le)).comp measurable_snd))
  have key : ∀ β, ((J β).map fun x => (encodeRay x.1,wins q ρ x.2.rep)) ((fun x => (x.1,fun n : Finset.range N => x.2 n)) ⁻¹' B) =
      ((J β).map fun x => (encodeRay x.1,winRestr (sd q ρ 0) N x.2.rep)) (T ⁻¹' B) := fun β => by
    have hw : Measurable fun x : PlaneRay × WPField (sd q ρ 0).r => (encodeRay x.1,winRestr (sd q ρ 0) N x.2.rep) :=
      (measurable_encodeRay.comp measurable_fst).prodMk ((measurable_winRestr N).comp hrep)
    rw [Measure.map_apply hm (hred N hB),Measure.map_apply hw (hT hB)]
    congr 1
    ext x
    have : (fun n : Finset.range N => wins q ρ x.2.rep n) =
        fun n : Finset.range N => canon (sd q ρ 0).r (restrictField (farWin n) (winRestr (sd q ρ 0) N x.2.rep)) :=
      funext fun n => by
        unfold wins winRestr
        rw [canon_restrict_canon hr (farWin_mono (Finset.mem_range.1 n.2).le),
          restrict_restrict (farWin_mono (Finset.mem_range.1 n.2).le) le_top]
    show (encodeRay x.1,fun n : Finset.range N => wins q ρ x.2.rep n) ∈ B ↔ (encodeRay x.1,_) ∈ B
    rw [this]
  simp only [key]
  exact (Measure.measurable_coe (hT hB)).comp (h N)

end IGBlueprint.Lib.N77_1Fin
