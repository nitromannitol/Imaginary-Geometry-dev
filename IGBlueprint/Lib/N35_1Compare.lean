import IGBlueprint.Lib.N27_5PlaneTransfer

/-! Node 35.1: from the rays of the whole plane to the exit law of a disk.

A measurable property of a stopped ray and of the field on a smaller window, which holds at the
exit of every whole turn of almost every entrance ray and for every representative of the field,
holds almost surely under the exit law of the disk. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N35_1
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N25_2 N27_5 LQGMetric InteractingSLE.GFF

/-- **The disk and the plane.** The window `A` contains the closure of the exit window, and it
depends only on the two windows. -/
theorem disk_of_plane (p : Seed) (hp : p.good) (U V : Window) (m : ℂ → ℝ) (hU : properData U m)
    (hV : exitWindow V U) :
    ∃ A : Window, A ≤ U ∧ closure (points V) ⊆ points A ∧
      ∀ M : Set (PlaneCode × Fld A), MeasurableSet M →
        (∀ᵐ q ∂entrance p, ∀ (i : ℤ) (g : PlaneField), reduceField p.r g = q.2 →
          (encodePlane ((liftRay q.1 i).exitRay V), restrictDist A g) ∈ M) →
        ∀ J : Measure (ExitPair U), ExitPrescription p m V J →
          ∀ᵐ x ∂J, (encodePlane x.1, restrictDist A x.2) ∈ M := by
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 ⟨0, subset_closure hV.1⟩ hV.2.2.2 (le_rfl : U ≤ U)
  refine ⟨G.A, G.A_U, G.KA, fun M hM hPlane J hJ => ?_⟩
  letI : IsProbabilityMeasure J := hJ.1.1
  obtain ⟨Ω0, mΩ0, W, hW, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ0
  letI := hW
  obtain ⟨Q, hQ, F, hF, hRay, hCuts, hRed, hAnchor, hBanks, hData, L, hL, hRaw⟩ :=
    N22_1.exists_absolute_entrance_raw_data p hp
  letI := hQ
  set T := Q.prod (Measure.count : Measure ℤ) with hT
  set I := N22_1.absoluteSampler p F with hIdef
  set K := ENNReal.ofReal p.r • T.map I with hKdef
  obtain ⟨hJoin, hMarg, hFin, hCan, hGiven⟩ :=
    N22_1.absolute_law_from_entrance_data p hp hh.1 Q F hF hRay hCuts hRed hAnchor hBanks hData
  letI : SigmaFinite K := hFin
  have hI : Measurable I := N22_1.measurable_absoluteSampler p hF
  have hKmap : (ENNReal.ofReal p.r • T).map I = K := Measure.map_smul _ hI.aemeasurable
  have hCont : ∀ᵐ x ∂K, x.1 ∈ N20_0.planeCont := by
    rw [← hKmap]
    exact (ae_map_iff hI.aemeasurable (N20_0.measurableSet_planeCont.preimage measurable_fst)).2
      (ae_of_all _ fun x => N22_1.liftRay_cont (N21_2.decodePlane_cont (x.1.1 0).1) _)
  obtain ⟨S, hS, hMargS, hRet⟩ := N25_6.proper_retained_equiv hh hU hV G hJ
  let clip (x : PlaneRay × PlaneField) := (x.1.exitRay V, x.2)
  have hClip : AEMeasurable clip K :=
    (aemeasurable_exitRay measurable_fst hCont V).prodMk measurable_snd.aemeasurable
  have hClipEq : K.map clip = (ENNReal.ofReal p.r • T).map (clip ∘ I) := by
    rw [← hKmap, AEMeasurable.map_map_of_aemeasurable (hKmap.symm ▸ hClip) hI.aemeasurable]
  obtain ⟨hClipLaw, hClipMarg⟩ := N22_1.absolute_exit_from_law p hp hV hh.1 Q F hF hMarg hCan hGiven
  have hSclip : S = K.map clip := N22_1.absolute_exit_unique hh.1 hp hV hS
    (hClipEq.symm ▸ hClipLaw) hMargS (hClipEq.symm ▸ hClipMarg)
  let ret (x : PlaneRay × PlaneField) := (x.1, restrictDist G.A x.2)
  have hRetm : Measurable ret :=
    measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  let enc (y : PlaneRay × Fld G.A) := (encodePlane y.1, y.2)
  have henc : Measurable enc := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hrm' : Measurable (fun g : PlaneField => restrictDist G.A g) := measurable_restrictDist G.A
  let both (x : PlaneRay × PlaneField) :=
    (encodePlane (x.1.exitRay V), restrictDist G.A x.2)
  have hboth : AEMeasurable both K :=
    (measurable_encodePlane.comp_aemeasurable (aemeasurable_exitRay measurable_fst hCont V)).prodMk
      (hrm'.comp measurable_snd).aemeasurable
  -- the property holds under the intensity of the plane
  have hK : ∀ᵐ x ∂K, both x ∈ M := by
    have hQ' : ∀ᵐ y ∂Q, ∀ (i : ℤ) (g : PlaneField),
        reduceField p.r g = (entranceJoin p y).2 →
          (encodePlane ((liftRay (entranceJoin p y).1 i).exitRay V), restrictDist G.A g) ∈ M := by
      rw [← hJoin] at hPlane
      exact ae_of_ae_map (N21_2.measurable_entranceJoin p).aemeasurable hPlane
    have hQM : ∀ᵐ y ∂Q, ∀ n : ℤ, both (I (y, n)) ∈ M := by
      filter_upwards [hQ', hRed] with y hy hry n
      refine hy n (shift (F y) ((n : ℝ) * p.r)) ?_
      have hsh : reduceField p.r (shift (F y) ((n : ℝ) * p.r)) = reduceField p.r (F y) :=
        Quot.sound ⟨-n, by
          rw [N21_2.shift_shift]
          rw [show (n : ℝ) * p.r + ((-n : ℤ) : ℝ) * p.r = 0 by push_cast; ring, N21_2.shift_zero]⟩
      rw [hsh, hry]
      rfl
    have hTM : ∀ᵐ z ∂T, both (I z) ∈ M := by
      set N := toMeasurable Q {y | ¬ ∀ n : ℤ, both (I (y, n)) ∈ M} with hN
      have hN0 : Q N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hQM
      rw [ae_iff]
      refine measure_mono_null (t := N ×ˢ (univ : Set ℤ)) (fun z hz => ?_) ?_
      · exact ⟨subset_toMeasurable _ _ fun hall => hz (hall z.2), trivial⟩
      · rw [hT, Measure.prod_prod, hN0, zero_mul]
    have hbi : AEMeasurable both ((ENNReal.ofReal p.r • T).map I) := hKmap.symm ▸ hboth
    have hcomp : AEMeasurable (both ∘ I) (ENNReal.ofReal p.r • T) :=
      hbi.comp_aemeasurable hI.aemeasurable
    have h1 : ∀ᵐ c ∂(ENNReal.ofReal p.r • T).map (both ∘ I), c ∈ M :=
      (ae_map_iff hcomp hM).2 (Measure.ae_smul_measure hTM _)
    rw [← AEMeasurable.map_map_of_aemeasurable hbi hI.aemeasurable, hKmap] at h1
    exact (ae_map_iff hboth hM).1 h1
  have hac : J.map (fun x => (x.1, restrictDist G.A x.2)) ≪
      K.map (fun x => (x.1.exitRay V, restrictDist G.A x.2)) := by
    have h1 := hRet.2
    rw [hSclip, AEMeasurable.map_map_of_aemeasurable hRetm.aemeasurable hClip] at h1
    exact h1
  have hrJ : AEMeasurable (fun x : PlaneRay × PlaneField =>
      (x.1.exitRay V, restrictDist G.A x.2)) K :=
    (aemeasurable_exitRay measurable_fst hCont V).prodMk (hrm'.comp measurable_snd).aemeasurable
  have hrP : Measurable (fun x : ExitPair U => (x.1, restrictDist G.A x.2)) :=
    measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hac2 := hac.map henc
  rw [Measure.map_map henc hrP,
    AEMeasurable.map_map_of_aemeasurable henc.aemeasurable hrJ] at hac2
  have h2 : ∀ᵐ c ∂K.map both, c ∈ M := (ae_map_iff hboth hM).2 hK
  have h3 : ∀ᵐ c ∂J.map (fun x => (encodePlane x.1, restrictDist G.A x.2)), c ∈ M :=
    hac2.ae_le h2
  have h4 : Measurable (fun x : ExitPair U => (encodePlane x.1, restrictDist G.A x.2)) :=
    henc.comp hrP
  exact (ae_map_iff h4.aemeasurable hM).1 h3

end IGBlueprint.Lib.N35_1
