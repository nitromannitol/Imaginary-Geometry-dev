import IGBlueprint.Lib.N29_8PropTwin
import IGBlueprint.Lib.N29_2ClosedA
import IGBlueprint.Lib.N29_11FinTrans
import IGBlueprint.Lib.N29_12FinLoc

/-!
# Node 29.8, proper domains: one map reads the stopped trace in the plane and in the domain

`Reads p V O G`: the map `G` reads the trace stopped at the exit from `V` from the field in `O` up to its period.
`exists_reads`: there is such a map. `reads_plane`, `reads_proper`: it reads the rays of the samples.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_8Prop
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin

/-- The graph of the plane, from 27.5 and 28.2. -/
theorem planeGraph_of (h27 : Frozen27_5) (h28 : Frozen28_2) {p : Seed} (hp : p.good) (hk : p.q < 4) :
    PlaneGraph p := by
  obtain ⟨α, hα, hpe⟩ := N29_1.seed_eq_flow hp
  have h := (n28_3_of h27 h28 p.q α p.b ⟨hp.1, hk⟩ hα).2.2.1
  rwa [← hpe] at h

/-- The map `G` reads the stopped trace. -/
structure Reads (p : Seed) (V O : Window) (G : ModField O p.r → Curve) : Prop where
  meas : Measurable G
  ae : ∀ᵐ x ∂entrance p, G (x.2.part O) = x.1.exitPath V

variable {p : Seed} {V O : Window} {G : ModField O p.r → Curve}

theorem exists_reads (hp : p.good) (hG : PlaneGraph p) (h : Pr V O) : ∃ G, Reads p V O G := by
  obtain ⟨-, G, hGm, hGe⟩ := N22_1Local.planeLocal_of_inside hp h.1 h.2.2.2.1 hG
  exact ⟨G, hGm, hGe⟩

/-- The same map reads the stopped trace in a proper window. -/
theorem Reads.exit (H : Reads p V O G) (hp : p.good) (hk : p.q < 4) {U : Window} {m : ℂ → ℝ}
    (hU : properData U m) (h : Pr V O) (hO : insideCompactly O U) :
    ∀ᵐ x ∂exitJoint p m V U, G (reduceField p.r (restrictField O x.2)) = x.1.exitPath V := by
  have hV' : exitWindow V U := ⟨h.1, h.2.1, h.2.2.2.1.1, h.2.2.2.1.2.trans
    (subset_closure.trans hO.2)⟩
  have hO' : exitWindow O U := ⟨h.2.2.2.1.2 (subset_closure h.1), h.2.2.1, hO⟩
  have hac := N22_1Fin.exit_transfer p U m hp hk hU V O hV' hO' h.2.2.2.1
  have hent := N24_5.Closed.map_fst_entrance hp
  have hf := H.meas
  have hOU : O ≤ U := subset_closure.trans hO.2
  have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hU
  have hJ := E.pres V hV'
  have hmeas : MeasurableSet {z : ModField O p.r × Curve | G z.1 = z.2} :=
    measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd
  have hx : AEMeasurable (fun x : PlanePair p => x.1.exitPath V) (entrance p) :=
    ⟨fun x => N22_1Fin.exitCurve V x.1, (N22_1Fin.measurable_exitCurve V).comp measurable_fst,
      (N22_1Fin.ae_entrance_starts hp hent).mono fun x hx =>
        (N22_1Fin.exitCurve_eq V hx.1).symm⟩
  have hA : AEMeasurable (fun x : PlanePair p => x.2.part O) (entrance p) :=
    ((N22_1Fin.measurable_part (N21_2.seed_r_pos hp) O).comp measurable_snd).aemeasurable
  have h1 : ∀ᵐ z ∂(entrance p).map (fun x : PlanePair p => (x.2.part O, x.1.exitPath V)),
      G z.1 = z.2 := (ae_map_iff (hA.prodMk hx) hmeas).2 H.ae
  have h9 : Measurable fun x : ExitPair U => reduceField p.r (restrictField O x.2) :=
    (N22_1Fin.measurable_reduceField p.r).comp
      ((N2_3R.measurable_restrictField hOU).comp measurable_snd)
  have hJr : AEMeasurable (fun x : ExitPair U =>
      (reduceField p.r (restrictField O x.2), x.1.exitPath V)) (exitJoint p m V U) :=
    h9.aemeasurable.prodMk ⟨fun x => N22_1Fin.exitCurve V x.1,
        (N22_1Fin.measurable_exitCurve V).comp measurable_fst, (N22_1Fin.ae_adm hJ).mono fun x hx =>
          (N22_1Fin.exitCurve_eq V (N22_1Fin.starts_of hx.good hx.tendsto)).symm⟩
  exact ae_of_ae_map hJr (hac.ae_le h1)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The rays of a sample in a proper domain. -/
theorem Reads.proper (H : Reads p V O G) (hp : p.good) (hk : p.q < 4) {U : Window} {m : ℂ → ℝ}
    (hU : properData U m) (h : Pr V O) (hO : insideCompactly O U) {X : Ω → Fld U} {γ : Ω → Ray}
    (hs : HasLawOn P (fun x => (γ x, X x)) (maximal p U m)) :
    ∀ᵐ x ∂P, G (reduceField p.r (restrictField O (X x))) = (Ray.stop U V (γ x)).exitPath V := by
  have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hU
  have hW : exitWindow V U := ⟨h.1, h.2.1, h.2.2.2.1.1, h.2.2.2.1.2.trans (subset_closure.trans hO.2)⟩
  have h4 := N25_1Fin.law_stop E hs hW
  have h5 := H.exit hp hk hU h hO
  rw [← h4.2] at h5
  exact ae_of_ae_map h4.1 h5

/-- The rays of a sample in the plane. -/
theorem Reads.plane (H : Reads p V O G) (hp : p.good) {e : Ω → PlaneRay} {X : Ω → PlaneField}
    (hs : HasLawOn P (fun x => (e x, reduceField p.r (X x))) (entrance p)) :
    ∀ᵐ x ∂P, G (reduceField p.r (restrictField O (X x))) = (e x).exitPath V := by
  have h5 := H.ae
  rw [← hs.2] at h5
  filter_upwards [ae_of_ae_map hs.1 h5] with x hx
  rw [← hx, part_nf_zero hp]
where
  part_nf_zero {p : Seed} {O : Window} (hp : p.good) {X : PlaneField} :
      (reduceField p.r X).part O = reduceField p.r (restrictField O X) := by
    have h1 := part_nf (N21_2.seed_r_pos hp) (z := 0) (c := 0) (h := X) (W := O)
    have h2 : moveField ⊤ 0 0 X = X := by
      rw [N29_1.moveField_plane_zero, N25_2Pin.shift_zero]
    unfold nf at h1
    rwa [h2] at h1

end IGBlueprint.Lib.N29_8Prop
