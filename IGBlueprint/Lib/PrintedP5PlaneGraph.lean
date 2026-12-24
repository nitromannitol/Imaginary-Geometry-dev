import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N34_4CofinalPair
import IGBlueprint.Lib.PrintedP5LineDefs

/-!
# IG IV, Theorem 1.7, whole plane with the field known modulo `2πχ`: the lines exist

`offGraph_planeP`: for the whole-plane field modulo `P = 2πχ` the flow line of `h_{αβ}` from a point
other than `0` exists, is a Borel function of the field, and is unique up to its clock. The node
29.12 has this for the field modulo `2π(χ+α)`; the local readings only use the field modulo `P`, so
its proof applies as soon as the field on a disk away from `0` is absolutely continuous.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint LQGMetric IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N25_2

/-- The law of the whole-plane field modulo `2πχ`. -/
theorem planeP_law {k : ℝ} (hk : flowing k) :
    (Background.plane (period k)).law = (wpField (sd k).r).map ModField.rep := by
  have h := N28_3.plane_background_law (good hk)
  rwa [show (sd k).r = period k from N34_4.flow_r_period hk.1] at h ⊢

theorem isProb_planeP {k : ℝ} (hk : flowing k) :
    IsProbabilityMeasure (Background.plane (period k)).law := by
  have h : IsProbabilityMeasure (Background.plane (sd k).r).law := isProb_plaw (good hk)
  rwa [show (sd k).r = period k from N34_4.flow_r_period hk.1] at h

/-- The field with the insertion, seen in a disk with a logarithm, is absolutely continuous. -/
theorem planeP_ac {p : Seed} (hk : flowing p.q) {W V : Window} (hW : Greenian W)
    (hVne : (points V).Nonempty) (hVc : IsCompact (closure (points V)))
    (hVW : closure (points V) ⊆ points W) {l : Sheet} (hl : l.over W) :
    (Background.plane (period p.q)).law.map (fun h => l.field V p h) ≪
      (gffLaw W 0).map (restrictField V) := by
  have hVW' : V ≤ W := fun z hz => hVW (subset_closure hz)
  have hR : Measurable (restrictField (U := (⊤ : Window)) V) := measurable_restrictField le_top
  have ha : Measurable fun f : Fld V => f + regular V (l.insertion p) := measurable_add_fld _
  have h1 : (Background.plane (period p.q)).law.map (restrictField V) ≪
      (gffLaw W 0).map (restrictField V) := by
    rw [planeP_law hk]
    exact plane_ac (N21_2.seed_r_pos (good hk)) hW hVne hVc hVW
  have e : (Background.plane (period p.q)).law.map (fun h => l.field V p h) =
      ((Background.plane (period p.q)).law.map (restrictField V)).map
        fun f => f + regular V (l.insertion p) :=
    (Measure.map_map ha hR).symm
  rw [e]
  exact (h1.map ha).trans
    (ref_add_equiv hW.2 (hVne.mono fun z hz => hVW' hz) hVc hVW (harmonic_insertion hl p)).1

/-- Every disk away from `0` carries a good plane field. -/
theorem planeP_lift {p : Seed} (hk : flowing p.q) {Q : PlaneField → Prop}
    (hQ : ∀ᵐ g ∂plaw (sd p.q), Q g) :
    ∀ᵐ h ∂(Background.plane (period p.q)).law, ∀ L : Lab, L.ok ⊤ → ∃ g, Q g ∧ Fits p.q p h L g := by
  refine ae_all_iff.2 fun L => ?_
  by_cases hL : L.ok ⊤
  swap
  · exact ae_of_all _ fun _ h => absurd h hL
  obtain ⟨ρ', hρ, hsub⟩ := hL.wider
  have hρ0 : 0 < ρ' := hL.1.trans hρ
  set W := ballWin (ratC L.q) ρ' with hWd
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := ratC L.q) hρ0
  have hin : insideCompactly L.win W := inside_disc hρ
  have hLW : L.win ≤ W := subset_closure.trans hin.2
  have h0 : (0 : ℂ) ∉ Metric.ball (ratC L.q) ρ' := fun h0 =>
    (hsub (Metric.ball_subset_closedBall h0)).2 rfl
  let q : Fld L.win → Prop := fun H => ∃ g, Q g ∧ fieldCongr (sd p.q).r H (restrictField L.win g)
  have h1 : ∀ᵐ h ∂plaw (sd p.q), q (pf p.q L.win h) :=
    hQ.mono fun g hg => ⟨g, hg, fc_symm (pf_congr hk hL.ne g)⟩
  have h2 := ae_local hk g1 (m := 0) (fun _ _ => InnerProductSpace.harmonicAt_const 0) hin hL.ne h1
  have h3 : ∀ᵐ T ∂gffLaw W 0, q (restrictField L.win T) :=
    h2.mono fun T ⟨g, a, c⟩ => ⟨g, a, fc_trans (pf_congr hk hL.ne T) c⟩
  have hs1 : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W
  have hs2 : StandardBorelSpace (Fld L.win) := LQGMetric.standardBorelSpace_distOn L.win
  have hprob : IsProbabilityMeasure (gffLaw W 0) := isProbabilityMeasure_gffLaw g1.2
    (continuousOn_const.locallyIntegrableOn W.isOpen.measurableSet)
  have h4 := ae_map_of_ae (measurable_restrictField hLW) h3
  have h5 := (planeP_ac (p := p) hk g1 hL.ne hin.1 hin.2
    (l := L.sh) (discSheet_over hρ0 h0 L.N)).ae_le h4
  have hm : Measurable (fun h : Fld (⊤ : Window) => L.sh.field L.win p h) :=
    (measurable_add_fld _).comp (measurable_restrictField le_top)
  filter_upwards [ae_of_ae_map hm.aemeasurable h5] with h h6 _ using h6

/-- **The lines exist.** For the field in the plane modulo `2πχ`, the map `offGraph` is a Borel
version of the unique flow line of `h_{αβ}` from `exp u` with angle height `v`. -/
theorem offGraph_planeP (p : Seed) (u : ℂ) (v : ℝ) (hp : p.good) (hk : p.q < 4) :
    let b := Background.plane (period p.q)
    OffGraph b p u v (offGraph b p u v) := by
  intro b
  have hf := flowing_of hp hk
  have h28 : Frozen28_2 := n28_2
  have h27 : N28_4Fin.Frozen27_5 := frozen27_5
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hf
  have : IsProbabilityMeasure b.law := isProb_planeP hf
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  exact offGraph_of_good hf hG b (φ := v / (sd p.q).σ) (div_mul_cancel₀ v hσ) trivial
    (planeP_lift hf ((ae_gd frozen27_3 h27 h28 hf hG hF _ _).and (ae_gr hf hG hF _ _)))

end IGBlueprint.PrintedP5
