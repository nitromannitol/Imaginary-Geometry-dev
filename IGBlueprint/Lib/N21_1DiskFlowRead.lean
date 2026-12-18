import IGBlueprint.Lib.N21_1DiskFlowCode
import Mathlib.MeasureTheory.Constructions.Polish.Basic

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode)

abbrev DiskFlowInput := PCode × (ℝ≥0 × ℂ)

def diskFlowStart (c : DiskFlowCode) : DiskFlowInput := (c.1,c.2.1,decodeDiskCurve c.2.2 0)
def diskFlowEnd (c : DiskFlowCode) : DiskFlowInput := (c.1,c.2.1,decodeDiskCurve c.2.2 c.2.1)

theorem measurable_diskFlowStart : Measurable diskFlowStart :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    (measurable_decodeDiskCurve_eval.comp (measurable_snd.snd.prodMk measurable_const)))

theorem measurable_diskFlowEnd : Measurable diskFlowEnd :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    (measurable_decodeDiskCurve_eval.comp (measurable_snd.snd.prodMk measurable_snd.fst)))

/-- Good flow codes are canonical and a finite-interval path uniquely
determines the constant continuation. -/
theorem diskFlowGood_ext {c d : DiskFlowCode} (hc : diskFlowGood c) (hd : diskFlowGood d)
    (hW : c.1=d.1) (hT : c.2.1=d.2.1)
    (hY : EqOn (fun r : ℝ => decodeDiskCurve c.2.2 r.toNNReal) (fun r : ℝ => decodeDiskCurve d.2.2 r.toNNReal)
      (Icc 0 (c.2.1:ℝ))) : c=d := by
  have hc' := (diskFlowGood_spec hc).2
  have hd' := (diskFlowGood_spec hd).2
  have he : decodeDiskCurve c.2.2=decodeDiskCurve d.2.2 := by
    funext u
    rw [hc' u,hd' u,← hT]
    have h := hY (show (((min c.2.1 u:ℝ≥0):ℝ))∈Icc 0 (c.2.1:ℝ) from
      ⟨(min c.2.1 u).2,NNReal.coe_le_coe.2 (min_le_left _ _)⟩)
    simpa only [Real.toNNReal_coe] using h
  have hcode : c.2.2=d.2.2 := hc.1.symm.trans ((congrArg encodeDiskCurve he).trans hd.1)
  exact Prod.ext hW (Prod.ext hT hcode)

/-- Forward uniqueness makes the initial-point projection injective. -/
theorem diskFlowStart_injOn : InjOn diskFlowStart {c | diskFlowGood c} := by
  intro c hc d hd he
  have hW : c.1=d.1 := congrArg (fun p : DiskFlowInput => p.1) he
  have hT : c.2.1=d.2.1 := congrArg (fun p : DiskFlowInput => p.2.1) he
  have hZ : decodeDiskCurve c.2.2 0=decodeDiskCurve d.2.2 0 := congrArg (fun p : DiskFlowInput => p.2.2) he
  have hd' : DiskSol (decodeAngle c.1) c.2.1 (decodeDiskCurve c.2.2 0)
      (fun r : ℝ => decodeDiskCurve d.2.2 r.toNNReal) := by
    rw [hW,hT,hZ]
    exact (diskFlowGood_spec hd).1
  exact diskFlowGood_ext hc hd hW hT (diskSol_unique (diskFlowGood_spec hc).1 hd')

/-- Backward uniqueness also makes the terminal-point projection injective. -/
theorem diskFlowEnd_injOn : InjOn diskFlowEnd {c | diskFlowGood c} := by
  intro c hc d hd he
  have hW : c.1=d.1 := congrArg (fun p : DiskFlowInput => p.1) he
  have hT : c.2.1=d.2.1 := congrArg (fun p : DiskFlowInput => p.2.1) he
  have hZ : decodeDiskCurve c.2.2 c.2.1=decodeDiskCurve d.2.2 d.2.1 := congrArg (fun p : DiskFlowInput => p.2.2) he
  have hd' : DiskSol (decodeAngle c.1) c.2.1 (decodeDiskCurve d.2.2 0)
      (fun r : ℝ => decodeDiskCurve d.2.2 r.toNNReal) := by
    rw [hW,hT]
    exact (diskFlowGood_spec hd).1
  have hZ' : decodeDiskCurve c.2.2 ((c.2.1:ℝ).toNNReal)=decodeDiskCurve d.2.2 ((c.2.1:ℝ).toNNReal) := by
    simpa only [Real.toNNReal_coe,← hT] using hZ
  exact diskFlowGood_ext hc hd hW hT (diskSol_inj (diskFlowGood_spec hc).1 hd' hZ')

/-- The forward graph projects exactly to the surviving point domain. -/
theorem diskFlowStart_image : diskFlowStart '' {c | diskFlowGood c}=
    {p : DiskFlowInput | p.2.2∈radialDomain (decodeAngle p.1) p.2.1} := by
  ext p
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨_,(diskFlowGood_spec hc).1⟩
  · intro hp
    obtain ⟨y,hy⟩ := hp
    let f (u : ℝ≥0) := y (min p.2.1 u:ℝ≥0)
    let c : DiskFlowCode := (p.1,p.2.1,encodeDiskCurve f)
    have hc := diskFlowGood_of_diskSol hy
    have hf : Continuous f := (diskSol_continuousOn hy).comp_continuous
      (NNReal.continuous_coe.comp (continuous_const.min continuous_id))
      (fun u => ⟨(min p.2.1 u).2,NNReal.coe_le_coe.2 (min_le_left _ _)⟩)
    refine ⟨c,hc,?_⟩
    change (p.1,p.2.1,decodeDiskCurve (encodeDiskCurve f) 0)=p
    rw [decodeDiskCurve_encode hf]
    have h0 : f 0=p.2.2 := by simpa [f] using hy.1
    exact Prod.ext rfl (Prod.ext rfl h0)

/-- Backward existence makes the terminal projection's range exactly
the unit disk for each continuous driver and horizon. -/
theorem diskFlowEnd_image : diskFlowEnd '' {c | diskFlowGood c}={p : DiskFlowInput | p.2.2∈D} := by
  ext p
  constructor
  · rintro ⟨c,hc,rfl⟩
    have h := (diskFlowGood_spec hc).1.2.1 (right_mem_Icc.2 c.2.1.2)
    change decodeDiskCurve c.2.2 c.2.1∈D
    simpa only [Real.toNNReal_coe] using h
  · intro hp
    have hW := (continuous_decodeAngle p.1).comp continuous_real_toNNReal
    obtain ⟨y,hyT,hy⟩ := backward_exists hW.continuousOn (show p.2.2∈D from hp)
    have hsol := diskSol_of_solOn hy
    let f (u : ℝ≥0) := y (min p.2.1 u:ℝ≥0)
    let c : DiskFlowCode := (p.1,p.2.1,encodeDiskCurve f)
    have hc := diskFlowGood_of_diskSol hsol
    have hf : Continuous f := (diskSol_continuousOn hsol).comp_continuous
      (NNReal.continuous_coe.comp (continuous_const.min continuous_id))
      (fun u => ⟨(min p.2.1 u).2,NNReal.coe_le_coe.2 (min_le_left _ _)⟩)
    refine ⟨c,hc,?_⟩
    change (p.1,p.2.1,decodeDiskCurve (encodeDiskCurve f) p.2.1)=p
    rw [decodeDiskCurve_encode hf]
    have h0 : f p.2.1=p.2.2 := by simpa [f] using hyT
    exact Prod.ext rfl (Prod.ext rfl h0)

/-- A measurable injective projection of the good Borel flow graph
provides a Borel reading of its other coordinate, with zero elsewhere. -/
theorem measurable_diskFlow_read {R : DiskFlowCode → DiskFlowInput} (hR : Measurable R)
    (hi : InjOn R {c | diskFlowGood c}) {F : DiskFlowInput → ℂ} {G : DiskFlowCode → ℂ} (hG : Measurable G)
    (hGood : ∀ c,diskFlowGood c → F (R c)=G c)
    (hBad : ∀ p,p∉R '' {c | diskFlowGood c} → F p=0) : Measurable F := by
  letI : StandardBorelSpace DiskCurveCode := StandardBorelSpace.prod
  letI : StandardBorelSpace (ℝ≥0 × DiskCurveCode) := StandardBorelSpace.prod
  letI : StandardBorelSpace DiskFlowCode := StandardBorelSpace.prod
  have hm : MeasurableSet {c | diskFlowGood c} := measurableSet_setOfPred.2 measurable_diskFlowGood
  have hI := hm.image_of_measurable_injOn hR hi
  intro S hS
  have hJ := (hm.inter (hG hS)).image_of_measurable_injOn hR (hi.mono inter_subset_left)
  have he : F ⁻¹' S=R '' ({c | diskFlowGood c} ∩ G ⁻¹' S)∪(if (0:ℂ)∈S then (R '' {c | diskFlowGood c})ᶜ else ∅) := by
    ext p
    by_cases hp : p∈R '' {c | diskFlowGood c}
    · obtain ⟨c,hc,rfl⟩ := hp
      have he' : R c∈R '' {d | diskFlowGood d} := ⟨c,hc,rfl⟩
      constructor
      · intro hF
        refine Or.inl ⟨c,⟨hc,?_⟩,rfl⟩
        change G c∈S
        rwa [← hGood c hc]
      · rintro (⟨d,⟨hd,hdS⟩,heq⟩|hbad)
        · have hdc := hi hd hc heq
          subst d
          change F (R c)∈S
          rwa [hGood c hc]
        · by_cases h0 : (0:ℂ)∈S <;> simp [h0,he'] at hbad
    · rw [mem_preimage,hBad p hp]
      have hnot : p∉R '' ({c | diskFlowGood c} ∩ G ⁻¹' S) := fun h => hp (image_mono inter_subset_left h)
      by_cases h0 : (0:ℂ)∈S <;> simp [h0,hnot,hp]
  rw [he]
  exact hJ.union (by split_ifs <;> [exact hI.compl;exact MeasurableSet.empty])

/-- The survival relation is Borel on the continuous decoded driver,
finite time and original disk point. -/
theorem measurableSet_diskSurvives : MeasurableSet {p : DiskFlowInput | p.2.2∈radialDomain (decodeAngle p.1) p.2.1} := by
  letI : StandardBorelSpace DiskCurveCode := StandardBorelSpace.prod
  letI : StandardBorelSpace (ℝ≥0 × DiskCurveCode) := StandardBorelSpace.prod
  letI : StandardBorelSpace DiskFlowCode := StandardBorelSpace.prod
  rw [← diskFlowStart_image]
  exact (measurableSet_setOfPred.2 measurable_diskFlowGood).image_of_measurable_injOn measurable_diskFlowStart diskFlowStart_injOn

/-- A Borel forward-map version agrees at every surviving point. -/
def diskMapRead (p : DiskFlowInput) : ℂ :=
  if p.2.2∈radialDomain (decodeAngle p.1) p.2.1 then radialMap (decodeAngle p.1) p.2.1 p.2.2 else 0

theorem measurable_diskMapRead : Measurable diskMapRead := by
  apply measurable_diskFlow_read measurable_diskFlowStart diskFlowStart_injOn
    (G := fun c => decodeDiskCurve c.2.2 c.2.1)
    (measurable_decodeDiskCurve_eval.comp (measurable_snd.snd.prodMk measurable_snd.fst))
  · intro c hc
    have hy := (diskFlowGood_spec hc).1
    unfold diskMapRead diskFlowStart
    rw [if_pos (show decodeDiskCurve c.2.2 0∈radialDomain (decodeAngle c.1) c.2.1 from ⟨_,hy⟩),radialMap_eq hy]
    simp only [Real.toNNReal_coe]
  · intro p hp
    rw [diskFlowStart_image] at hp
    exact if_neg hp

/-- A Borel inverse-map version agrees throughout the target disk. -/
def diskInvRead (p : DiskFlowInput) : ℂ :=
  if p.2.2∈D then radialInv (decodeAngle p.1) p.2.1 p.2.2 else 0

theorem measurable_diskInvRead : Measurable diskInvRead := by
  apply measurable_diskFlow_read measurable_diskFlowEnd diskFlowEnd_injOn
    (G := fun c => decodeDiskCurve c.2.2 0)
    (measurable_decodeDiskCurve_eval.comp (measurable_snd.snd.prodMk measurable_const))
  · intro c hc
    have hy := (diskFlowGood_spec hc).1
    have hD := hy.2.1 (right_mem_Icc.2 c.2.1.2)
    change decodeDiskCurve c.2.2 ((c.2.1:ℝ).toNNReal)∈D at hD
    rw [Real.toNNReal_coe] at hD
    have he : radialMap (decodeAngle c.1) c.2.1 (decodeDiskCurve c.2.2 0)=decodeDiskCurve c.2.2 c.2.1 := by
      rw [radialMap_eq hy,Real.toNNReal_coe]
    unfold diskInvRead diskFlowEnd
    rw [if_pos hD,← he,radialInv_radialMap ⟨_,hy⟩]
  · intro p hp
    rw [diskFlowEnd_image] at hp
    exact if_neg hp

end IGBlueprint.Lib.N21_1Pair
