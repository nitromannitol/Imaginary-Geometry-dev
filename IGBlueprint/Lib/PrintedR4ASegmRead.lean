import IGBlueprint.Lib.PrintedR4ASegmHelp

/-!
# The graph of a travel disc
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N25_1Fin (Rg)

namespace IGBlueprint.PrintedIV.R4A

/-- The graph of the travel disc, at the plane field read in the collar, is the ray of the plane field up to its
exit. -/
lemma segm_reader (k θ : ℝ) (hk : flowing k) (hPG : PlaneGraph (sd k)) {F : WPField (sd k).r → PlaneRay}
    (hF : PlaneVersion (sd k) F) (d : TravelDisk) (zz : ℂ) (hr0 : 0 < d.r) (hzz : zz ∈ points d.inside) :
    ∀ᵐ gs ∂plaw (sd k), d.graph k zz (reduceField (sd k).r (moveField (around d.collar zz) zz (θ * (sd k).σ)
        (restrictField d.collar gs))) = (ray F θ zz gs).exitPath (around d.inside zz) := by
  have hr := N21_2.seed_r_pos (good hk)
  have hpts : ∀ (c : ℂ) (r : ℝ), points (ballWin c r) = ball c r := fun c r => Lib.N25_2.points_ballWin c r
  have hinB : ∀ (c : ℂ) {s t : ℝ}, s < t → 0 < s → insideCompactly (ballWin c s) (ballWin c t) := by
    intro c s t hst hs
    unfold insideCompactly
    rw [hpts, hpts, closure_ball c hs.ne']
    exact ⟨isCompact_closedBall _ _, closedBall_subset_ball hst⟩
  have hconn : ∀ (c : ℂ) {s : ℝ}, 0 < s → IsConnected (points (ballWin c s)) := fun c s hs =>
    (Lib.N79_1Clo.ball_facts c hs).2.1
  have h2r : 0 < 2 * d.r := by positivity
  have h3r : 0 < 3 * d.r := by positivity
  have hIC : insideCompactly d.inside d.collar := hinB d.z (by linarith) hr0
  have hCO : insideCompactly d.collar d.outer := hinB d.z (by linarith) h2r
  have hcconn : IsConnected (points d.collar) := hconn d.z h2r
  obtain ⟨hGo, hco, hto⟩ := Lib.N79_1Clo.ball_facts d.z h3r
  have hCOle : d.collar ≤ d.outer := subset_closure.trans hCO.2
  have hzc : zz ∈ points d.collar := hIC.2 (subset_closure hzz)
  -- the graph of the travel disc is the plane reader
  have hPr : Pr (around d.inside zz) (around d.collar zz) :=
    Win.windows_around hzz (hconn d.z hr0) hcconn hIC
      (by rw [show points d.collar = ball d.z (2 * d.r) from hpts _ _, closure_ball d.z h2r.ne']
          exact isCompact_closedBall _ _)
  have hzo : zz ∈ points d.outer := hCOle hzc
  have hm0 : Harmonic (points d.outer) (0 : ℂ → ℝ) := fun _ _ => InnerProductSpace.harmonicAt_const 0
  have hpd : properData (around d.outer zz) (0 : ℂ → ℝ) := by
    have := Lib.N30_2Around.properData_around (m := 0) (z := zz) 0 hGo hto hco hm0 hzo
    have em : (fun v : ℂ => (0 : ℂ → ℝ) (v + zz) + 0) = 0 := by funext v; simp
    rwa [em] at this
  have hCOa : insideCompactly (around d.collar zz) (around d.outer zz) := Win.inside_around_of hCO
  have hex := ae_exit_local hk hPG (m := 0) hpd hPr hCOa
  set Gd := d.graph k zz with hGd
  have hGspec : Measurable Gd ∧ ∀ᵐ x ∂exitJoint (sd k) 0 (around d.inside zz) (around d.outer zz),
      Gd (reduceField (sd k).r (restrictField (around d.collar zz) x.2)) =
        x.1.exitPath (around d.inside zz) := by
    have hne : ∃ R : ModField (around d.collar zz) (sd k).r → Curve, Measurable R ∧
        ∀ᵐ x ∂exitJoint (sd k) 0 (around d.inside zz) (around d.outer zz),
          R (reduceField (sd k).r (restrictField (around d.collar zz) x.2)) =
            x.1.exitPath (around d.inside zz) :=
      ⟨_, measurable_lg hk hPG _ _, hex⟩
    exact Classical.epsilon_spec hne
  have hVex : exitWindow (around d.inside zz) (around d.outer zz) :=
    ⟨hPr.1, hPr.2.1, hPr.2.2.2.1.1, hPr.2.2.2.1.2.trans (subset_closure.trans hCOa.2)⟩
  have hsnd : (exitJoint (sd k) 0 (around d.inside zz) (around d.outer zz)).map Prod.snd =
      gffLaw (around d.outer zz) 0 := by
    have E := Lib.N25_1Fin.exitLaws_of Lib.N22_1Fin.n22_1_of (good hk) hpd
    exact Lib.N22_1Fin.gff_map_eq hpd (E.pres _ hVex).1
  have hmeasR : Measurable fun x : ExitPair (around d.outer zz) =>
      reduceField (sd k).r (restrictField (around d.collar zz) x.2) :=
    (Lib.N22_1Fin.measurable_reduceField (sd k).r).comp
      ((Lib.N2_3R.measurable_restrictField (subset_closure.trans hCOa.2)).comp measurable_snd)
  set A : Set (ModField (around d.collar zz) (sd k).r) := {y | Gd y = lg hk hPG (around d.inside zz)
    (around d.collar zz) y} with hA
  have hAm : MeasurableSet A := measurableSet_eq_fun hGspec.1 (measurable_lg hk hPG _ _)
  have hAexit : ∀ᵐ x ∂exitJoint (sd k) 0 (around d.inside zz) (around d.outer zz),
      reduceField (sd k).r (restrictField (around d.collar zz) x.2) ∈ A := by
    filter_upwards [hGspec.2, hex] with x a1 a2
    exact a1.trans a2.symm
  have hmr : Measurable fun y : Fld (around d.outer zz) =>
      reduceField (sd k).r (restrictField (around d.collar zz) y) :=
    (Lib.N22_1Fin.measurable_reduceField (sd k).r).comp
      (Lib.N2_3R.measurable_restrictField (subset_closure.trans hCOa.2))
  have hAgff : ∀ᵐ y ∂gffLaw (around d.outer zz) 0,
      reduceField (sd k).r (restrictField (around d.collar zz) y) ∈ A := by
    rw [← hsnd]
    exact (ae_map_iff measurable_snd.aemeasurable (hmr hAm)).2 hAexit
  have hAplane : ∀ᵐ gs ∂plaw (sd k), reduceField (sd k).r (moveField (around d.collar zz) zz (θ * (sd k).σ)
      (restrictField d.collar gs)) ∈ A := by
    let Gz : Gauge := .turns (sd k).r
    have hGp : Gz.plane := hr
    have hCne' : (points (around d.collar zz)).Nonempty := hPr.2.2.1.nonempty
    have hpin : Measurable (Gz.pin : Fld (around d.collar zz) → Fld (around d.collar zz)) :=
      Lib.N25_2Pin.measurable_pin hCne' hGp
    have hred : ∀ T : Fld (around d.collar zz),
        reduceField (sd k).r (Gz.pin T) = reduceField (sd k).r T := by
      intro T
      obtain ⟨n, hn⟩ := Lib.N25_1Fin.pin_congr hCne' hr T
      rw [show Gz.pin T = shift T (n * (sd k).r) from hn, reduce_shift_int]
    have hmA : MeasurableSet {T : Fld (around d.collar zz) | reduceField (sd k).r T ∈ A} :=
      (Lib.N22_1Fin.measurable_reduceField (sd k).r) hAm
    have h5 : ∀ᵐ T ∂Gz.properLaw (around d.outer zz) 0 (around d.collar zz),
        reduceField (sd k).r T ∈ A := by
      refine (ae_map_iff (hpin.comp (Lib.N2_3R.measurable_restrictField
        (subset_closure.trans hCOa.2))).aemeasurable hmA).2 (hAgff.mono fun y hy => ?_)
      change reduceField (sd k).r (Gz.pin (restrictField (around d.collar zz) y)) ∈ A
      rw [hred]; exact hy
    have h6 := (Lib.N25_2.clause_one (g := Gz) hGp hpd.1 (fun _ _ => InnerProductSpace.harmonicAt_const 0) hCOa).2.ae_le h5
    have h7 : ∀ᵐ y ∂wpField (sd k).r, reduceField (sd k).r
        (restrictField (around d.collar zz) y.rep) ∈ A := by
      have h8 := ae_of_ae_map (hpin.comp ((Lib.N2_3R.measurable_restrictField le_top).comp
        (N21_2.measurable_rep hr))).aemeasurable h6
      exact h8.mono fun y hy => by
        change reduceField (sd k).r (Gz.pin (restrictField (around d.collar zz) y.rep)) ∈ A at hy
        rwa [hred] at hy
    rw [← law_nf (good hk) zz (θ * (sd k).σ)] at h7
    refine (ae_of_ae_map (measurable_nf _ _ _).aemeasurable h7).mono fun gs hgs => ?_
    change (nf (sd k).r zz (θ * (sd k).σ) gs).part (around d.collar zz) ∈ A at hgs
    rw [part_nf hr] at hgs
    rw [Lib.N29_11Fin.move_restrict (U := ⊤) (V := ⊤) le_top le_top (maps_top zz) around_maps]; exact hgs
  filter_upwards [hAplane, Win.ae_plane_window hk hPG hF θ hPr] with gs a4 a5
  exact a4.trans a5

end IGBlueprint.PrintedIV.R4A
