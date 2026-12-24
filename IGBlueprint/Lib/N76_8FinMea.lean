import IGBlueprint.Lib.N76_8FinOcc
import IGBlueprint.Lib.N46_3FinCur
import IGBlueprint.Lib.N8_1FinGiv
import IGBlueprint.Lib.N40_4FinQPth
import IGBlueprint.Lib.N73_1FinTwo

/-!
# Node 76.8: measurability, and conditioning on less

`cond_coarse`: a conditional law which is determined by an observation of the condition is the conditional law given this observation.
`line_aem`: the packed lines are measurable functions of the walls. `strip_aem`: the chord in the section of the lower wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N76_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N36_2Fin (dl dk)
open IGBlueprint.Lib.N40_4Fin (walls secIdx measurable_secIdx secIdx_shift sector_shift)
open IGBlueprint.Lib.N48_4Fin (crd)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N14_1.sph_borelM

variable {K : ℝ} {p : Seed}

/-- **Conditioning on less.** -/
theorem cond_coarse {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]
    [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] (hP : StdAe P) {F : Ω → X} {S : Ω → Z} {G : Ω → Y} {κ : X → Measure Y}
    (h : Given P F G κ) {s : X → Z} (hs : AEMeasurable s (P.map F)) (hS : ∀ ω, S ω = s (F ω)) {R : Z → Measure Y → Prop}
    (hR : ∀ᵐ x ∂P.map F, R (s x) (κ x)) (uniq : ∀ z ν ν', R z ν → R z ν' → ν = ν') : ∃ ν, Given P S G ν ∧ ∀ᵐ ω ∂P, R (S ω) (ν (S ω)) := by
  classical
  let ν : Z → Measure Y := fun z => Classical.epsilon (R z)
  have hν : ∀ᵐ x ∂P.map F, κ x = ν (hs.mk s x) := by
    filter_upwards [hR,hs.ae_eq_mk] with x h1 h2
    rw [←h2]
    exact uniq _ _ _ h1 (Classical.epsilon_spec (p := R (s x)) ⟨_,h1⟩)
  obtain ⟨T,_,_,c,d,hc,hd,hdc⟩ := hP
  have hid : (P.map c).map d = P := by
    rw [Measure.map_map hd hc]
    exact (Measure.map_congr hdc).trans Measure.map_id
  have h1 : Given P F G (fun x => ν (hs.mk s x)) := N9_4Fin.given_congr h hν
  have h2 : Given (P.map c) (F ∘ d) (G ∘ d) (fun x => ν (hs.mk s x)) := N73_1Fin.given_pull hd.aemeasurable (by rw [hid]; exact h1)
  have h3 := N8_1Fin.given_coarsen h2 hs.measurable_mk (K' := ν) fun x => rfl
  have h4 := N73_1Fin.given_pull hc.aemeasurable h3
  have e := ae_of_ae_map h.1 hs.ae_eq_mk
  refine ⟨ν,RMk.given_congr h4 ?_ ?_,?_⟩
  · filter_upwards [hdc,e] with ω a1 a2
    show hs.mk s (F (d (c ω))) = S ω
    rw [a1,hS,a2]
  · filter_upwards [hdc] with ω a1
    show G (d (c ω)) = G ω
    rw [a1]
  · filter_upwards [ae_of_ae_map h.1 hR] with ω a1
    rw [hS]
    exact Classical.epsilon_spec (p := R (s (F ω))) ⟨_,a1⟩

/-- **The packed lines** are measurable in the walls. -/
theorem line_aem (hp : p.sector K) : AEMeasurable (fun d : Walls => (wallLines p d).1.packedLine) ((wpField p.r).map (walls p)) ∧
    AEMeasurable (fun d : Walls => (wallLines p d).2.packedLine) ((wpField p.r).map (walls p)) := by
  obtain ⟨ℓ,hℓ,hv⟩ := N42_4Fin.exists_vals hp
  have hg := N42_4Fin.ae_gd hp
  constructor
  · refine N40_4Fin.aem_packed (hg.mono fun d h => h.two.lo) fun s => ?_
    obtain ⟨u,-,-,hu⟩ := Real.exists_seq_rat_strictMono_tendsto s
    refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun n d => (wallLines p d).1.pos (u n)) (fun n => ?_) ?_
    · have h2 : AEMeasurable (fun d => (ℓ d).1 (u n)) ((wpField p.r).map (walls p)) :=
        ((measurable_pi_apply (u n)).comp (measurable_fst.comp hℓ)).aemeasurable
      exact h2.congr (hv.mono fun x hx => (hx.1 (u n)).symm)
    · filter_upwards [hg] with x hx
      exact (hx.two.lo.cont.tendsto s).comp hu
  · refine N40_4Fin.aem_packed (hg.mono fun d h => h.two.up) fun s => ?_
    obtain ⟨u,-,-,hu⟩ := Real.exists_seq_rat_strictMono_tendsto s
    refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun n d => (wallLines p d).2.pos (u n)) (fun n => ?_) ?_
    · have h2 : AEMeasurable (fun d => (ℓ d).2 (u n)) ((wpField p.r).map (walls p)) :=
        ((measurable_pi_apply (u n)).comp (measurable_snd.comp hℓ)).aemeasurable
      exact h2.congr (hv.mono fun x hx => (hx.2 (u n)).symm)
    · filter_upwards [hg] with x hx
      exact (hx.two.up.cont.tendsto s).comp hu

theorem meas_log : Measurable logReverse := by
  have h : logReverse = (fun c : Curve => c.map N77_2Fin.nS) ∘ Curve.rev := funext fun c => by rw [logReverse,neg_eq]; rfl
  rw [h]
  exact (N61_1.measurable_cmap N77_2Fin.nS.continuous).comp N15_8Fin.measurable_rev

theorem log_log (c : Curve) : logReverse (logReverse c) = c := by
  have hn := N77_2Fin.nS.continuous
  unfold logReverse
  rw [neg_eq,N3_2.rev_map isCompact_univ (subset_univ _) hn.continuousOn,N6_5Fin.rev_rev,N73_1Fin.map_map_univ _ hn hn,
    show (N77_2Fin.nS : Sph → Sph) ∘ N77_2Fin.nS = id from funext N77_2Fin.nS_nS,N61_1.map_id_curve]

/-- The chord in the section of the lower wall is the stored chord on another sheet. -/
theorem strip_shift (hK : 8 ≤ K) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r,
    highStrip K p (sectorField p x) = (highStrip K p x.rep).map (dk (secIdx p (sectorField p x))) := by
  filter_upwards [N46_3Fin.sec_chord hK hp,N53_5Fin.two_ae hp] with x ⟨l,L,hq,e⟩ ⟨_,H⟩
  obtain ⟨o1,o2⟩ := N74_3Fin.strip_spec hK H
  have hd : points l.dom = points (occupiedStrip p (sectorWalls p (sectorField p x))).dom :=
    (N46_3Fin.dom_full L.conn L.occ.1).trans (N46_3Fin.dom_full L.conn o1.1).symm
  obtain ⟨-,e0,e1⟩ := H.str.twin o1.1 L.occ.1 hd
  obtain ⟨g1,g2⟩ := N48_4Fin.gapChord_same (N40_4Fin.gap_injOn H.str.la H.str.h1 H.str.h2) H.str.la H.str.lc H.shape.1.1 L.occ.1 L.occ.2 L.scl
    o1.1 o1.2 o2 hd e0 e1 p (sectorField p x)
  have hc := N46_3Fin.pat_cont L.occ.1.1 hq
  rw [e]
  refine Eq.trans ?_ (N62_7Fin.map_ofFun (F := fun t => dk (-secIdx p (sectorField p x)) (N46_3Fin.pat K p (sectorField p x) l t))
    ((dk _).continuous.comp_continuousOn hc) ((dk _).continuous.comp_continuousOn ((dk _).continuous.comp_continuousOn hc))).symm
  refine N1_2.ofFun_congr fun t ht => ?_
  have h1 : crd K p (sectorField p x) (occupiedStrip p (sectorWalls p (sectorField p x))) = crd K p (sectorField p x) l := by
    unfold crd; rw [g1]
  show (occupiedStrip p (sectorWalls p (sectorField p x))).chart (exchange ((crd K p (sectorField p x) _).run t)) = dk _ (dk (-_) _)
  rw [h1,←g2 (N46_3Fin.run_cl hq ht)]
  have := N48_4Fin.dk_neg (-(secIdx p (sectorField p x))) (N46_3Fin.pat K p (sectorField p x) l t)
  rw [neg_neg] at this
  exact this.symm

theorem measurable_sheet : Measurable fun z : Curve × ℤ => z.1.map (dk z.2) :=
  measurable_from_prod_countable_left fun m => N61_1.measurable_cmap (dk m).continuous

theorem aem_sheet {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Curve} {n : Ω → ℤ} (hF : AEMeasurable F P) (hn : AEMeasurable n P) :
    AEMeasurable (fun x => (F x).map (dk (n x))) P := by
  refine ⟨fun x => (hF.mk F x).map (dk (hn.mk n x)),?_,?_⟩
  · have h1 : Measurable fun x => (hF.mk F x,hn.mk n x) := hF.measurable_mk.prodMk hn.measurable_mk
    have h2 := measurable_sheet.comp h1
    exact h2
  · filter_upwards [hF.ae_eq_mk,hn.ae_eq_mk] with x a1 a2
    rw [←a1,←a2]

/-- **The chord in the section of the lower wall is measurable.** -/
theorem strip_aem (hK : 8 ≤ K) (hp : p.sector K) : AEMeasurable (fun x : WPField p.r => highStrip K p (sectorField p x)) (wpField p.r) := by
  let F : WPField p.r → Curve := fun x => highStrip K p x.rep
  let n : WPField p.r → ℤ := fun x => secIdx p (sectorField p x)
  have h1 : AEMeasurable F (wpField p.r) := N46_3Fin.curve_aem hK hp
  have h2 : AEMeasurable n (wpField p.r) := (measurable_secIdx p).comp_aemeasurable (N42_4Fin.aem_sector hp)
  have h3 : AEMeasurable (fun x => (F x).map (dk (n x))) (wpField p.r) := aem_sheet h1 h2
  exact h3.congr ((strip_shift hK hp).mono fun _ h => h.symm)

end IGBlueprint.Lib.N76_8Fin
