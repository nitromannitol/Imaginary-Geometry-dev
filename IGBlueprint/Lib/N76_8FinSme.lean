import IGBlueprint.Lib.N76_8FinSam

/-!
# Node 76.8: the reversed law with the same parameters

`path_law`: the law of the projected path given the projected walls. `sameStep`: this law is not reversible above eight.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N76_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N40_4Fin (walls)
open IGBlueprint.Lib.N48_4Fin (crd)
open IGBlueprint.Lib.N74_3Fin (crl one prs prj cp std_of)

variable {K : ℝ} {p : Seed}

theorem prs_aem (hp : p.sector K) : AEMeasurable (prs p) (wpField p.r) := by
  obtain ⟨hg,hk,-⟩ := N74_3Fin.nums hp
  exact (N74_0Fin.curve_law hg hk _).1.prodMk (N74_0Fin.curve_law hg hk _).1

/-- A function is measurable for the law of `f` when its composition with `f` is measurable, on a space which is standard almost everywhere. -/
theorem aem_std {Ω X Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {P : Measure Ω}
    [IsFiniteMeasure P] (hP : StdAe P) {f : Ω → X} (hf : AEMeasurable f P) (hs : StdAe (P.map f)) {g : X → Z}
    (h : AEMeasurable (fun x => g (f x)) P) : AEMeasurable g (P.map f) := by
  obtain ⟨T,_,_,c,d,hc,hd,hdc⟩ := hs
  have h1 : AEMeasurable (fun x => c (f x)) P := hc.comp_aemeasurable hf
  have h2 : AEMeasurable (fun x => (g ∘ d) (c (f x))) P := h.congr ((ae_of_ae_map hf hdc).mono fun x hx => by
    show g (f x) = g (d (c (f x)))
    rw [hx])
  have h3 : AEMeasurable (g ∘ d) (P.map fun x => c (f x)) := N77_1Fin.aem_of_comp hP h1 h2
  have h4 : (P.map f).map c = P.map fun x => c (f x) := AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hf
  rw [←h4] at h3
  exact (h3.comp_measurable hc).congr (hdc.mono fun x hx => congrArg g hx)

/-- **The projected path is represented** by the walls and the chord of the strip. -/
theorem rep_ae (hK : 8 ≤ K) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, Rep (prj K p x) (prs p x) := by
  filter_upwards [gap_ae hK hp,N53_5Fin.two_ae hp,N74_3Fin.wall_lifts hp,N74_3Fin.cp_same hp] with x G ⟨_,H⟩ ⟨l1,l2⟩ hc
  obtain ⟨o1,o2⟩ := N74_3Fin.strip_spec hK H
  have h1 := H.chd _ o1 o2
  refine ⟨_,_,_,crd K p (sectorField p x) (occupiedStrip p (walls p x)),G,
    ⟨h1.sub,h1.st,h1.fn,fun v hv => ⟨h1.st' v ⟨hv.1,hv.2.le⟩,h1.fn' v ⟨hv.1.le,hv.2⟩⟩,h1.real⟩,l1,l2,?_⟩
  rw [←hc]
  unfold cp conicalPath
  rw [ite_eq_right (not_lt.2 hK)]
  rfl

/-- **The law of the projected path given the projected walls.** -/
theorem path_law (hK : 8 ≤ K) (hp : p.sector K) (hm : AEMeasurable (prj K p) (wpField p.r)) :
    ∃ ν, Given (wpField p.r) (prs p) (prj K p) ν ∧ ∀ᵐ x ∂wpField p.r, Hg K (prs p x) (ν (prs p x)) := by
  have hK4 : 4 < K := hp.1
  have := N40_4Fin.prob_wp hp
  have hstd : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hP : StdAe (wpField p.r) := N40_4Fin.stdAe_wp (N21_2.seed_r_pos hp.2.2.1)
  obtain ⟨J,h1,h2⟩ := N53_5Fin.kerStep K p hK hp
  obtain ⟨f,mf,h3,h4⟩ := N74_3Fin.ker_push hp h1 hm
  let s : Walls → DirectedPair := fun d => ((wallLines p d).1.packedLine.map expPacked,(wallLines p d).2.packedLine.map expPacked)
  have es : ∀ᵐ x ∂wpField p.r, prs p x = s (walls p x) := (N74_3Fin.wall_lifts hp).mono fun x h => Prod.ext h.1.2.symm h.2.2.symm
  have hs : AEMeasurable s ((wpField p.r).map (walls p)) := aem_std hP h1.1 (N40_4Fin.std_walls hp h1.1) ((prs_aem hp).congr es)
  have hG := N42_4Fin.ae_walls hp (q := fun d => Gap (wallLines p d).1 (wallLines p d).2 (occupiedStrip p d)) (gap_ae hK hp)
  have h4' := N42_4Fin.ae_walls hp (q := fun d => ∀ᵐ g ∂J d, f g = cp K p g) h4
  have hR : ∀ᵐ d ∂(wpField p.r).map (walls p), Hg K (s d) ((J d).map f) := by
    filter_upwards [h2,h4',h1.2.2.2.1,hG] with d ⟨_,_,_,j3,j4⟩ hf hpr G
    have hpr' := hpr
    set l := occupiedStrip p d
    have m1 : AEMeasurable (fun h => crd K p h l) (J d) := measurable_fst.comp_aemeasurable j3.1
    have m2 : (J d).map (fun h => crd K p h l) = crl K := by
      have h1 := AEMeasurable.map_map_of_aemeasurable (measurable_fst (α := Curve) (β := HField)).aemeasurable j3.1
      exact h1.symm.trans ((congrArg (Measure.map Prod.fst) j3.2).trans (N15_6.paired_fst (by linarith) (N3_2.ordered_adj _ _)))
    have h5 : ∀ᵐ h ∂J d, one l (crd K p h l) = f h := by
      filter_upwards [j4,hf] with h ⟨a1,_⟩ a2
      rw [a2,←N74_3Fin.gapChord_one,←a1]
      unfold cp conicalPath
      rw [ite_eq_right (not_lt.2 hK)]
    have h7 : AEMeasurable (one l) (crl K) := by
      rw [←m2]
      exact N77_1Fin.aem_of_comp (std_of (J d)) m1 (mf.aemeasurable.congr (h5.mono fun _ h => h.symm))
    refine ⟨_,_,l,G,⟨G.la,rfl⟩,⟨G.lc,rfl⟩,h7,?_⟩
    conv_rhs => rw [←m2]
    rw [AEMeasurable.map_map_of_aemeasurable (by rw [m2]; exact h7) m1]
    exact (Measure.map_congr h5).symm
  obtain ⟨ν,n1,n2⟩ := cond_coarse hP h3 hs (S := fun x => s (walls p x)) (fun _ => rfl) hR fun z ν ν' => hg_uniq hK4
  refine ⟨ν,RMk.given_congr n1 (es.mono fun _ h => h.symm) (ae_eq_refl _),?_⟩
  filter_upwards [n2,es] with x a1 a2
  rw [a2]; exact a1

/-- **The projected path is not reversible above eight.** -/
theorem prj_not_rev (hK : 8 < K) (hp : p.sector K) (hm : AEMeasurable (prj K p) (wpField p.r)) :
    ((wpField p.r).map (prj K p)).map invertedReverse ≠ (wpField p.r).map (prj K p) := by
  intro hJ
  have := N40_4Fin.prob_wp hp
  have hP : StdAe (wpField p.r) := N40_4Fin.stdAe_wp (N21_2.seed_r_pos hp.2.2.1)
  obtain ⟨ν,h1,h2⟩ := path_law hK.le hp hm
  obtain ⟨h3,h4⟩ := ker_sym hP h1 hJ (rep_ae hK.le hp)
  have h5 : ∀ᵐ z ∂(wpField p.r).map (prs p), Hg K z (ν z) := N26_1Fin.ae_push hP h1.1 (q := fun z => Hg K z (ν z)) h2
  have h6 : ∀ᵐ z ∂(wpField p.r).map (prs p), Hg K (swapReversed z) (ν (swapReversed z)) := by
    rw [←h3] at h5
    exact ae_of_ae_map N74_0Fin.meas_swapReversed.aemeasurable h5
  obtain ⟨x,a1,a2,a3⟩ := (h2.and ((ae_of_ae_map h1.1 h6).and h4)).exists
  exact no_sym hK a1 a2 a3

/-- **Step 6.** -/
theorem sameStep : SameStep := by
  intro ht K ρ μ hK hρ h
  obtain ⟨hp,e1,e2⟩ := sd_sector μ (by linarith : 4 < K) hρ
  set p := sd K ρ μ
  have mi : Measurable fun c : Curve => c.map invert := N61_1.measurable_cmap SphereTopology.continuous_invert
  have mr := N77_2Fin.meas_inv
  have ht' : conicalTraceLaw K p (conicalPath K p) := by
    have e : conicalPath K p = highStrip K p := funext fun h => by unfold conicalPath; rw [ite_eq_right (not_lt.2 hK.le)]
    rw [e]; exact ht K p hK.le hp
  obtain ⟨t1,t2⟩ := ht'
  have h1 := N74_3Fin.path_in hp
  have hm : AEMeasurable (prj K p) (wpField p.r) := (mi.comp_aemeasurable t1).congr (h1.mono fun x hx => by
    show ((conicalPath K p x.rep).map (invert ∘ expPacked)).map invert = prj K p x
    rw [hx,N53_5Fin.map_inv_inv])
  have h3 : wpTrace K ρ μ = ((wpField p.r).map (prj K p)).map fun c => c.map invert := by
    rw [AEMeasurable.map_map_of_aemeasurable mi.aemeasurable hm,←e1,←e2,←t2]
    exact Measure.map_congr h1
  have h4 : (wpField p.r).map (prj K p) = (wpTrace K ρ μ).map fun c => c.map invert := by
    rw [h3,Measure.map_map mi mi,show ((fun c : Curve => c.map invert) ∘ fun c : Curve => c.map invert) = id from funext N53_5Fin.map_inv_inv,Measure.map_id]
  refine prj_not_rev hK hp hm ?_
  rw [h4,Measure.map_map mr mi,show invertedReverse ∘ (fun c : Curve => c.map invert) = (fun c => c.map invert) ∘ invertedReverse from
    funext N74_3Fin.rev_inv,←Measure.map_map mi mr,h]

end IGBlueprint.Lib.N76_8Fin
