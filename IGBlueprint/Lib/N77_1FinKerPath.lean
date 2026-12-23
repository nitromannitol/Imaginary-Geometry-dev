import IGBlueprint.Lib.N77_1FinKerRay

/-!
# Node 77.1: the law of the driver and the separator is measurable in the coefficient

`meas_rayUX`. After the time `-n` the paths are read from the inward path (`readUX_inward`); its law is the law of the initial
word followed by the disk kernel (`inward_law`). The events after some time `-n` generate the product sigma field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N21_2Fin

variable {q ρ : ℝ}

/-- The constant of the seed does not depend on the coefficient. -/
abbrev sC (q ρ : ℝ) : ℝ := (sd q ρ 0).C

/-- A choice of the disk kernels. -/
structure DiskFam (q ρ : ℝ) where
  K : Kernel (ℝ × CircleWord) DiskPair
  prob : IsMarkovKernel K
  eq : ∀ β a, a.ordered → K (β,a) = diskK q β (sC q ρ) a

theorem exists_fam (hq : 0 < q) (ρ : ℝ) : Nonempty (DiskFam q ρ) := by
  obtain ⟨K,h1,h2⟩ := exists_disk hq (sC q ρ)
  exact ⟨⟨K,h1,h2⟩⟩

namespace DiskFam
variable (F : DiskFam q ρ)

instance : IsMarkovKernel F.K := F.prob

theorem eq' (β : ℝ) : ∀ a : CircleWord, a.ordered → at' F.K β a = diskK q β (sC q ρ) a := F.eq β

omit F in
theorem ker (hq : 0 < q) (β : ℝ) : DiskKernels (sd q ρ β).q (sd q ρ β).b (sd q ρ β).C (diskK q β (sC q ρ)) :=
  RepDisk.diskKernels_diskK hq

end DiskFam

theorem markov_wordKer (hq : 0 < q) (hρ : -2 < ρ) (t : ℝ) : IsMarkovKernel (wordKer q ρ t hq hρ) := ⟨fun β => by
  have : Fact (sd q ρ β).good := ⟨sd_good hq hρ β⟩
  have h : AEMeasurable (fun e : PlaneRay => e.initial ρ t) (sd q ρ β).rayLaw :=
    measurable_word.comp_aemeasurable (aem_record (sd_good hq hρ β) (τ := fun _ => t) aemeasurable_const)
  exact (Measure.isProbabilityMeasure_map_iff h).2 inferInstance⟩

/-- **The law of the inward path.** -/
theorem inward_law (hq : 0 < q) (hρ : -2 < ρ) (F : DiskFam q ρ) (β s : ℝ) :
    (sd q ρ β).rayLaw.map (fun e => e.inward s) = ((wordKer q ρ s hq hρ ⊗ₖ F.K) β).map fun x => x.2.1 := by
  have : Fact (sd q ρ β).good := ⟨sd_good hq hρ β⟩
  have := markov_wordKer hq hρ s
  have hr := aem_record (sd_good hq hρ β) (τ := fun _ => s) aemeasurable_const
  have hi := aem_inward (sd_good hq hρ β) (τ := fun _ => s) aemeasurable_const
  have h := (ray_givenL (at' F.K β) (DiskFam.ker (ρ := ρ) hq β) (F.eq' β) (recordStop_time _ s)).map_eq
  ext B hB
  rw [Measure.map_apply_of_aemeasurable hi hB,Measure.map_apply measurable_snd.fst hB]
  have h1 : (sd q ρ β).rayLaw ((fun e => e.inward s) ⁻¹' B) =
      (sd q ρ β).rayLaw.map (fun e => (e.record ρ s,e.inward s)) (univ ×ˢ B) := by
    rw [Measure.map_apply_of_aemeasurable (hr.prodMk hi) (MeasurableSet.univ.prod hB)]
    congr 1; ext e; simp
  rw [h1,h,Measure.compProd_apply (MeasurableSet.univ.prod hB),Kernel.compProd_apply (measurable_snd.fst hB)]
  have h2 : ∀ z : PlaneRecord, ((wordK (at' F.K β)).map Prod.fst) z (Prod.mk z ⁻¹' (univ ×ˢ B)) =
      F.K (β,word z) (Prod.fst ⁻¹' B) := fun z => by
    rw [Kernel.map_apply' _ measurable_fst _ ((measurable_prodMk_left : Measurable (Prod.mk z : Radial → PlaneRecord × Radial)) (MeasurableSet.univ.prod hB))]
    congr 1; ext y; simp
  simp_rw [h2]
  have hm : Measurable fun a : CircleWord => F.K (β,a) (Prod.fst ⁻¹' B) :=
    (F.K.measurable_coe (measurable_fst hB)).comp measurable_prodMk_left
  refine (lintegral_map' (f := fun z : PlaneRecord => F.K (β,word z) (Prod.fst ⁻¹' B)) (hm.comp measurable_word).aemeasurable hr).trans ?_
  exact (lintegral_map' (f := fun a : CircleWord => F.K (β,a) (Prod.fst ⁻¹' B)) (g := fun e : PlaneRay => e.initial ρ s)
    hm.aemeasurable (measurable_word.comp_aemeasurable hr)).symm

/-- The paths of the ray. -/
def rayUX (q ρ β : ℝ) : Measure ((ℝ → ℝ) × (ℝ → ℝ)) := (sd q ρ β).rayLaw.map fun e => (e.U,e.X)

theorem prob_rayUX (hq : 0 < q) (hρ : -2 < ρ) (β : ℝ) : IsProbabilityMeasure (rayUX q ρ β) := by
  have : Fact (sd q ρ β).good := ⟨sd_good hq hρ β⟩
  exact (Measure.isProbabilityMeasure_map_iff (measurable_planeU.prodMk measurable_planeX).aemeasurable).2 inferInstance

theorem clamp_law (hq : 0 < q) (hρ : -2 < ρ) (F : DiskFam q ρ) (β : ℝ) (n : ℕ) :
    (rayUX q ρ β).map (clampUX n) = ((wordKer q ρ (-(n:ℝ)) hq hρ ⊗ₖ F.K) β).map fun x => readUX n x.2.1 := by
  have : Fact (sd q ρ β).good := ⟨sd_good hq hρ β⟩
  have hi := aem_inward (sd_good hq hρ β) (τ := fun _ => -(n:ℝ)) aemeasurable_const
  have h := congrArg (Measure.map (readUX n)) (inward_law hq hρ F β (-(n:ℝ)))
  rw [Measure.map_map (meas_readUX n) measurable_snd.fst,
    AEMeasurable.map_map_of_aemeasurable (meas_readUX n).aemeasurable hi] at h
  unfold rayUX
  rw [Measure.map_map (meas_clampUX n) (measurable_planeU.prodMk measurable_planeX)]
  refine Eq.trans (Measure.map_congr ?_) h
  filter_upwards [ae_fine (sd_good hq hρ β)] with e he
  exact (readUX_inward he.2.2 n).symm

theorem clamp_clamp {m n : ℕ} (h : m ≤ n) (x : (ℝ → ℝ) × (ℝ → ℝ)) : clampUX m (clampUX n x) = clampUX m x := by
  have hmn : -(n:ℝ) ≤ -(m:ℝ) := neg_le_neg (Nat.cast_le.2 h)
  have e : ∀ t : ℝ, max (max t (-(m:ℝ))) (-(n:ℝ)) = max t (-(m:ℝ)) := fun t => max_eq_left (hmn.trans (le_max_right _ _))
  unfold clampUX
  simp only [e]

/-- **The law of the paths is measurable in the coefficient.** -/
theorem meas_rayUX (hq : 0 < q) (hρ : -2 < ρ) : Measurable (rayUX q ρ) := by
  obtain ⟨F⟩ := exists_fam hq ρ
  have := prob_rayUX hq hρ
  let C : Set (Set ((ℝ → ℝ) × (ℝ → ℝ))) := {A | ∃ (n : ℕ) (B : Set ((ℝ → ℝ) × (ℝ → ℝ))), MeasurableSet B ∧ A = clampUX n ⁻¹' B}
  have hgen : (inferInstance : MeasurableSpace ((ℝ → ℝ) × (ℝ → ℝ))) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · have hT : ∀ t : ℝ, ∃ n : ℕ, -(n:ℝ) ≤ t := fun t => by
        obtain ⟨n,hn⟩ := exists_nat_ge (-t); exact ⟨n,by linarith⟩
      have key : ∀ t : ℝ, Measurable[MeasurableSpace.generateFrom C] (fun x : (ℝ → ℝ) × (ℝ → ℝ) => x.1 t) ∧
          Measurable[MeasurableSpace.generateFrom C] (fun x : (ℝ → ℝ) × (ℝ → ℝ) => x.2 t) := fun t => by
        obtain ⟨n,hn⟩ := hT t
        refine ⟨fun B hB => MeasurableSpace.measurableSet_generateFrom ⟨n,(fun x => x.1 t) ⁻¹' B,
          ((measurable_pi_apply t).comp measurable_fst) hB,?_⟩,fun B hB => MeasurableSpace.measurableSet_generateFrom
          ⟨n,(fun x => x.2 t) ⁻¹' B,((measurable_pi_apply t).comp measurable_snd) hB,?_⟩⟩ <;>
        · ext x; simp [clampUX,max_eq_left hn]
      have hid : Measurable[MeasurableSpace.generateFrom C] (fun x : (ℝ → ℝ) × (ℝ → ℝ) => (x.1,x.2)) := by
        let _ : MeasurableSpace ((ℝ → ℝ) × (ℝ → ℝ)) := MeasurableSpace.generateFrom C
        exact @Measurable.prodMk _ _ _ _ _ _ _ _ (@Measurable.of_eval _ _ _ _ _ _ fun t => (key t).1)
          (@Measurable.of_eval _ _ _ _ _ _ fun t => (key t).2)
      exact fun s hs => hid hs
    · rintro _ ⟨n,B,hB,rfl⟩
      exact meas_clampUX n hB
  have hpi : IsPiSystem C := by
    rintro _ ⟨m,B,hB,rfl⟩ _ ⟨n,D,hD,rfl⟩ -
    refine ⟨max m n,clampUX m ⁻¹' B ∩ clampUX n ⁻¹' D,(meas_clampUX m hB).inter (meas_clampUX n hD),?_⟩
    ext x
    simp only [mem_inter_iff,mem_preimage,clamp_clamp (le_max_left m n),clamp_clamp (le_max_right m n)]
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen hpi ?_
  rintro _ ⟨n,B,hB,rfl⟩
  have h : (fun β => rayUX q ρ β (clampUX n ⁻¹' B)) =
      fun β => (wordKer q ρ (-(n:ℝ)) hq hρ ⊗ₖ F.K) β ((fun x => readUX n x.2.1) ⁻¹' B) := funext fun β => by
    rw [←Measure.map_apply (meas_clampUX n) hB,clamp_law hq hρ F β n,
      Measure.map_apply (f := fun x : CircleWord × DiskPair => readUX n x.2.1) ((meas_readUX n).comp measurable_snd.fst) hB]
  rw [h]
  exact Kernel.measurable_coe _ (((meas_readUX n).comp measurable_snd.fst) hB)

end IGBlueprint.Lib.N77_1Fin
