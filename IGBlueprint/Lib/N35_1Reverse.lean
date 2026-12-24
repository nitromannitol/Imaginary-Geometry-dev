import IGBlueprint.Lib.N35_1Compare
import IGBlueprint.Lib.N24_5
import IGBlueprint.Lib.N21_2AnchorRestrict

/-! Node 35.1: the reverse of the comparison of `N35_1Compare`. A property of the stopped ray and of
the field on a window which holds a.s. under the exit law of the disk holds at the exit of every
whole turn of a.e. entrance ray of the plane. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N35_1

open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N25_2 N27_5 LQGMetric InteractingSLE.GFF

theorem entrance_planeCont (p : Seed) (hp : p.good) :
    ∀ᵐ q ∂entrance p, q.1 ∈ N20_0.planeCont := by
  have hgen : ∀ᵐ q ∂entrance p, q.1.generated :=
    (N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1
  have hXc : ∀ᵐ q ∂entrance p, Continuous q.1.X :=
    ae_of_ae_map measurable_fst.aemeasurable
      (((N24_5.isEntrance hp).1.1.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1).mono
        fun _ h => h.2.1)
  filter_upwards [hgen, hXc] with q hg hx
  exact ⟨⟨N24_5.continuous_U_of_generated hg, N24_5.continuous_η_of_generated hg⟩, hx⟩

/-- The restriction of a plane field mod `r` to a window. -/
def restrictQuot (r : ℝ) (A : Window) : WPField r → ModField A r :=
  Quot.lift (fun g => reduceField r (restrictDist A g)) (by
    rintro a b ⟨n, hn⟩
    refine Quot.sound ⟨n, ?_⟩
    rw [hn]
    have h0 := restrict_shift (V := A) (U := ⊤) le_top a ((n : ℝ) * r)
    rwa [restrictField_eq le_top, restrictField_eq le_top] at h0)

theorem restrictQuot_reduce (r : ℝ) (A : Window) (g : PlaneField) :
    restrictQuot r A (reduceField r g) = reduceField r (restrictDist A g) := rfl

theorem plane_of_disk (p : Seed) (hp : p.good) (U V : Window) (m : ℂ → ℝ) (hU : properData U m)
    (hV : exitWindow V U) {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    ∃ A : Window, A ≤ U ∧ closure (points V) ⊆ points A ∧
      ∀ M : Set (PlaneCode × ModField A p.r), MeasurableSet M →
        (∀ᵐ x ∂J, (encodePlane x.1, reduceField p.r (restrictDist A x.2)) ∈ M) →
        ∀ᵐ q ∂entrance p, ∀ (i : ℤ) (g : PlaneField), reduceField p.r g = q.2 →
          (encodePlane ((liftRay q.1 i).exitRay V), reduceField p.r (restrictDist A g)) ∈ M := by
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  obtain ⟨G⟩ := exists_exit_seam_setup hV.2.2.1 ⟨0, subset_closure hV.1⟩ hV.2.2.2 (le_rfl : U ≤ U)
  refine ⟨G.A, G.A_U, G.KA, fun M hM hDisk => ?_⟩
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
  have hred : Measurable (fun g : Fld G.A => reduceField p.r g) := fun _ h => h
  let enc (y : PlaneRay × Fld G.A) := (encodePlane y.1, reduceField p.r y.2)
  have henc : Measurable enc :=
    (measurable_encodePlane.comp measurable_fst).prodMk (hred.comp measurable_snd)
  have hrm' : Measurable (fun g : PlaneField => restrictDist G.A g) := measurable_restrictDist G.A
  let both (x : PlaneRay × PlaneField) :=
    (encodePlane (x.1.exitRay V), reduceField p.r (restrictDist G.A x.2))
  have hboth : AEMeasurable both K :=
    (measurable_encodePlane.comp_aemeasurable (aemeasurable_exitRay measurable_fst hCont V)).prodMk
      (hred.comp (hrm'.comp measurable_snd)).aemeasurable
  -- the property holds under the intensity of the plane
  have hac : K.map (fun x => (x.1.exitRay V, restrictDist G.A x.2)) ≪
      J.map (fun x => (x.1, restrictDist G.A x.2)) := by
    have h1 := hRet.1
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
  have h4 : Measurable (fun x : ExitPair U => (encodePlane x.1, reduceField p.r (restrictDist G.A x.2))) :=
    henc.comp hrP
  have h2 : ∀ᵐ c ∂J.map (fun x => (encodePlane x.1, reduceField p.r (restrictDist G.A x.2))), c ∈ M :=
    (ae_map_iff h4.aemeasurable hM).2 hDisk
  have h3 : ∀ᵐ c ∂K.map both, c ∈ M := hac2.ae_le h2
  have hK : ∀ᵐ x ∂K, both x ∈ M := (ae_map_iff hboth hM).1 h3
  -- from the intensity to the entrance law
  have hTM : ∀ᵐ z ∂T, both (I z) ∈ M := by
    have h1 : ∀ᵐ z ∂ENNReal.ofReal p.r • T, both (I z) ∈ M :=
      ae_of_ae_map hI.aemeasurable (hKmap.symm ▸ hK)
    exact (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.2 hr).ne').ae_le h1
  have hQM : ∀ᵐ y ∂Q, ∀ n : ℤ, both (I (y, n)) ∈ M := by
    rw [ae_all_iff]
    intro n
    set N := toMeasurable T {z | ¬ both (I z) ∈ M} with hN
    have hN0 : T N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hTM
    have hsec : Q ((fun y => (y, n)) ⁻¹' N) = 0 := by
      have h0 : (Q.prod (Measure.count : Measure ℤ))
          (((fun y => (y, n)) ⁻¹' N) ×ˢ ({n} : Set ℤ)) = 0 := by
        refine measure_mono_null (fun z hz => ?_) (hT ▸ hN0)
        obtain ⟨h1, h2⟩ := hz
        have h2' : z.2 = n := h2
        have hz' : z = (z.1, n) := Prod.ext rfl h2'
        rw [hz']
        exact h1
      rw [Measure.prod_prod, Measure.count_singleton, mul_one] at h0
      exact h0
    rw [ae_iff]
    exact measure_mono_null (fun y hy => subset_toMeasurable T _ hy) hsec
  have hres : Measurable (restrictQuot p.r G.A) := fun s hs =>
    show MeasurableSet ((fun g : PlaneField => restrictQuot p.r G.A (reduceField p.r g)) ⁻¹' s) from
      (hred.comp hrm') hs
  have hQ' : ∀ᵐ y ∂Q, ∀ i : ℤ,
      (encodePlane ((liftRay (entranceJoin p y).1 i).exitRay V),
        restrictQuot p.r G.A (entranceJoin p y).2) ∈ M := by
    filter_upwards [hQM, hRed] with y hy hry i
    have hsh : reduceField p.r (shift (F y) ((i : ℝ) * p.r)) = reduceField p.r (F y) :=
      Quot.sound ⟨-i, by
        rw [N21_2.shift_shift]
        rw [show (i : ℝ) * p.r + ((-i : ℤ) : ℝ) * p.r = 0 by push_cast; ring, N21_2.shift_zero]⟩
    have h1 : (encodePlane ((liftRay (entranceJoin p y).1 i).exitRay V),
        restrictQuot p.r G.A (reduceField p.r (shift (F y) ((i : ℝ) * p.r)))) ∈ M := hy i
    rwa [hsh, hry] at h1
  have hE : ∀ᵐ q ∂entrance p, ∀ i : ℤ,
      (encodePlane ((liftRay q.1 i).exitRay V), restrictQuot p.r G.A q.2) ∈ M := by
    rw [ae_all_iff]
    intro i
    have hc := entrance_planeCont p hp
    let R : PlanePair p → PlaneRay := fun q => liftRay (N20_0.planeContinuous q.1) i
    have hR : Measurable R :=
      N22_1.measurable_liftRay (N20_0.measurable_planeContinuous.comp measurable_fst)
        (fun q => N20_0.planeContinuous_cont q.1) measurable_const
    have hRc : ∀ᵐ q ∂entrance p, R q ∈ N20_0.planeCont :=
      ae_of_all _ fun q => N22_1.liftRay_cont (N20_0.planeContinuous_cont q.1) i
    let f : PlanePair p → PlaneCode × ModField G.A p.r := fun q =>
      (encodePlane ((liftRay q.1 i).exitRay V), restrictQuot p.r G.A q.2)
    have hmeas : AEMeasurable f (entrance p) := by
      have h1 : AEMeasurable (fun q => (encodePlane ((R q).exitRay V),
          restrictQuot p.r G.A q.2)) (entrance p) :=
        (measurable_encodePlane.comp_aemeasurable (aemeasurable_exitRay hR hRc V)).prodMk
          (hres.comp measurable_snd).aemeasurable
      refine h1.congr ?_
      filter_upwards [hc] with q hq
      simp [f, R, N20_0.planeContinuous, hq]
    have hj : Measurable (entranceJoin p) := N21_2.measurable_entranceJoin p
    have hfj : ∀ᵐ y ∂Q, hmeas.mk f (entranceJoin p y) ∈ M := by
      have h1 : f =ᵐ[Q.map (entranceJoin p)] hmeas.mk f := hJoin.symm ▸ hmeas.ae_eq_mk
      filter_upwards [ae_of_ae_map hj.aemeasurable h1, hQ'] with y hy hym
      rw [← hy]
      exact hym i
    have h2 : ∀ᵐ q ∂Q.map (entranceJoin p), hmeas.mk f q ∈ M :=
      (ae_map_iff hj.aemeasurable (hmeas.measurable_mk hM)).2 hfj
    rw [hJoin] at h2
    filter_upwards [h2, hmeas.ae_eq_mk] with q hq hq'
    change f q ∈ M
    rw [hq']
    exact hq
  filter_upwards [hE] with q hq i g hg
  rw [← restrictQuot_reduce, hg]
  exact hq i

end IGBlueprint.Lib.N35_1
