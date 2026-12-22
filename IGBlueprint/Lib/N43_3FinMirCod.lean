import IGBlueprint.Lib.N21_3Markless
import IGBlueprint.Lib.N43_3FinMirPre
import IGBlueprint.Lib.N43_3FinExcLim
import IGBlueprint.Lib.N43_3FinSym

/-!
# Node 43.3: the codes of the mirrored field

`cod_ent`: under the entrance law the code of the mirrored quotient field is the mirrored code (21.3 for the mirrored pair).
`cod_half`: hence, by local absolute continuity, the same for the fields of the half-plane at all levels.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N43_3Fin.Mir

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N22_1Fin (Starts starts_of exitFun exitCurve exitCurve_eq measurable_exitCurve measurableSet_starts)
open IGBlueprint.Lib.N43_1Fin (gr gr_ent codeO restrict_move measurable_gr inside_around zero_around)
open IGBlueprint.Lib.N28_4Fin (sd good plaw nf ae_read isProb_plaw)

variable {k θ : ℝ} {b : Steps} {z : ℂ} {V O W V' O' W' : Window} {e : PlaneRay}

/-! ### The mirrored stopped path -/

theorem exit_rv (h : Mw V V') (e : PlaneRay) : (rv e).exitTime V' = e.exitTime V := by
  unfold PlaneRay.exitTime
  congr 1
  ext s
  exact not_congr (h (e.η s))

theorem path_rv (h : Mw V V') (he : e ∈ Starts) : (rv e).exitPath V' = (e.exitPath V).map mirror := by
  have h1 : e.exitPath V = Curve.ofRaw ⟨fun u => exitFun V e u, (N22_1Fin.continuous_exitFun V he).comp continuous_subtype_val⟩ :=
    N17_2Chart.ofFun_eq (F := exitFun V e) fun _ => rfl
  rw [h1, N1_1.map_eq_cmap N1_1.iso_mirror, N1_1.cmap_ofRaw]
  refine N17_2Chart.ofFun_eq (F := exitFun V' (rv e)) fun u => ?_
  show mirror (exitFun V e u) = exitFun V' (rv e) u
  unfold exitFun
  rw [exit_rv h]
  split
  · rw [mirror_sig, sig_zero]
  · rfl

theorem starts_forget (he : e ∈ Starts) : e.forget ∈ Starts :=
  starts_of ⟨he.1.1, he.1.2.1, continuous_const⟩ (show Tendsto e.η atBot (𝓝 0) from N22_1Fin.Starts.tendsto he)

theorem meas_part {r : ℝ} (hr : 0 < r) (O : Window) : Measurable fun x : WPField r => x.part O :=
  (N22_1Fin.measurable_reduceField r).comp ((N2_3R.measurable_restrictField (show O ≤ ⊤ from le_top)).comp (N21_2.measurable_rep hr))

/-! ### Under the entrance -/

section Ent

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- **The codes of the mirrored entrance field.** -/
theorem cod_ent (hk : flowing k) (hV : Mw V V') (hO : Mw O O') (h0 : (0 : ℂ) ∈ points V) (hVO : insideCompactly V O)
    (hVO' : insideCompactly V' O') :
    ∀ᵐ x ∂entrance (sd k), gr (sd k) V' O' (flq hO (sd k).r (x.2.part O)) = (gr (sd k) V O (x.2.part O)).map mirror := by
  have hp := good hk
  have hr := N21_2.seed_r_pos hp
  have hF := N43_1Fin.version_of frozen28_3 hk
  have h0' : (0 : ℂ) ∈ points V' := by rw [← sig_zero]; exact (hV 0).2 h0
  have hE : IsEntrance (sd k) (entrance (sd k)) := Classical.epsilon_spec (IGBlueprint.n21_2 _ hp).2
  have hrs : (sd k).r = 2 * π * (sd k).σ := N25_6Fin.flow_r hk.1
  have hm := (IGBlueprint.n21_3 _ hp _ (pre_tw hp rfl hrs hE.2.1)).1
  let S : Set (PlanePair (sd k)) := {x | x.1 ∈ Starts ∧ gr (sd k) V' O' (x.2.part O') = exitCurve V' x.1}
  have hS : MeasurableSet S := (measurable_fst measurableSet_starts).inter
    (measurableSet_eq_fun ((measurable_gr hp h0' hVO' hF).comp ((meas_part hr O').comp measurable_snd))
      ((measurable_exitCurve V').comp measurable_fst))
  have hmk := (N21_3Fin.measurable_markless (sd k)).aemeasurable (μ := entrance (sd k))
  have h1 : ∀ᵐ x ∂(entrance (sd k)).map (markless (sd k)), x ∈ S := by
    refine (ae_map_iff hmk hS).2 ?_
    filter_upwards [gr_ent hp hF h0' hVO'] with x hx
    refine ⟨starts_forget hx.2.st, ?_⟩
    exact Eq.trans hx.1 (exitCurve_eq V' (starts_forget hx.2.st)).symm
  rw [← hm] at h1
  have h2 := ae_of_ae_map measurable_tw.aemeasurable (ae_of_ae_map (N21_3Fin.measurable_markless _).aemeasurable h1)
  filter_upwards [h2, gr_ent hp hF h0 hVO] with x hx hy
  obtain ⟨a1, a2⟩ := hx
  rw [exitCurve_eq V' a1] at a2
  have a3 : gr (sd k) V' O' ((flq mw_top (sd k).r x.2).part O') = (rv x.1).exitPath V' := a2
  rw [flq_part hr hO, path_rv hV hy.2.st, ← hy.1] at a3
  exact a3

end Ent

/-! ### At a seed -/

theorem code_red (z : ℂ) (c : ℝ) (T : Fld O) : codeO (sd k) z c W O T =
    (gr (sd k) (around W z) (around O z) (reduceField (sd k).r (moveField (around O z) z c T))).map (translate z) := rfl

theorem trans_cont (z : ℂ) : Continuous (translate z) := (Homeomorph.addRight z).onePointCongr.continuous

theorem trans_mir (c : Curve) (z : ℂ) : (c.map mirror).map (translate (sigma z)) = (c.map (translate z)).map mirror := by
  have hc := N3_2.continuous_mirror
  rw [N61_1.map_comp_curve hc (trans_cont _), N61_1.map_comp_curve (trans_cont _) hc]
  congr 1
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe w => exact congrArg pt (map_add sigma w z).symm

theorem cod_plane (hk : flowing k) (hW : Mw W W') (hO : Mw O O') (hz : z ∈ points W) (hWO : insideCompactly W O)
    (hWO' : insideCompactly W' O') (c : ℝ) :
    ∀ᵐ g ∂plaw (sd k), codeO (sd k) (sigma z) (-c) W' O' (fl hO (restrictField O g)) =
      (codeO (sd k) z c W O (restrictField O g)).map mirror := by
  obtain ⟨F, hF⟩ := N43_1Fin.version_of frozen28_3 hk
  have hr := N21_2.seed_r_pos (good hk)
  have h1 := ae_read (good hk) hF z c (cod_ent hk (mw_around hW z) (mw_around hO z) (zero_around hz) (inside_around hWO)
    (inside_around hWO'))
  filter_upwards [h1] with g hg
  have h6 := restrict_move (U := ⊤) (O := O) le_top z c g
  rw [N25_1Fin.around_top rfl] at h6
  rw [N28_4Fin.part_nf hr, h6, flq_red] at hg
  rw [code_red, code_red, fl_move hO, hg, trans_mir]

theorem fl_congr (hO : Mw O O') (z : ℂ) (c : ℝ) {T T' : Fld O}
    (h : reduceField (sd k).r (moveField (around O z) z c T) = reduceField (sd k).r (moveField (around O z) z c T')) :
    codeO (sd k) (sigma z) (-c) W' O' (fl hO T) = codeO (sd k) (sigma z) (-c) W' O' (fl hO T') := by
  rw [code_red, code_red, fl_move, fl_move, ← flq_red, ← flq_red, h]

theorem mw_lev (n : ℕ) : Mw (lev n) (lev n) := fun z => by
  rw [mem_lev, mem_lev, sigma_apply, norm_neg, norm_star]; simp

/-- **The codes of the mirrored field at all levels.** -/
theorem cod_half (hk : flowing k) (hb : b.valid) (z : ℂ) (c : ℝ) :
    ∀ᵐ h ∂b.law, ∀ n, z ∈ points (lev n) →
      codeO (sd k) (sigma z) (-c) (lev n) (lev (n + 1)) (restrictField (lev (n + 1)) (flip h)) =
        (codeO (sd k) z c (lev n) (lev (n + 1)) (restrictField (lev (n + 1)) h)).map mirror := by
  refine ae_all_iff.2 fun n => ?_
  by_cases hz : z ∈ points (lev n)
  swap
  · exact ae_of_all _ fun _ h => absurd h hz
  have hr := N21_2.seed_r_pos (good hk)
  obtain ⟨hHG, -, -, -⟩ := N43_1Fin.half_greenian
  let G : Gauge := .turns (sd k).r
  have hGp : G.plane := hr
  set O := lev (n + 1) with hOd
  have hOn : (points O).Nonempty := (lev_conn (n + 1)).1
  have hS := cod_plane hk (mw_lev n) (mw_lev (n + 1)) hz (lev_step n) (lev_step n) c
  have := isProb_plaw (good hk)
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have i2 : StandardBorelSpace (Fld O) := LQGMetric.standardBorelSpace_distOn O
  have hpin : Measurable (G.pin : Fld O → Fld O) := N25_2Pin.measurable_pin hOn hGp
  have hLp : Measurable (G.localize O : PlaneField → Fld O) := hpin.comp (N2_3R.measurable_restrictField le_top)
  have hsub : O ≤ hWin := subset_closure.trans (lev_in (n + 1)).2
  have hLu : Measurable (G.localize O : HField → Fld O) := hpin.comp (N2_3R.measurable_restrictField hsub)
  have h5 : b.law.map (G.localize O) ≪ (plaw (sd k)).map (G.localize O) := by
    have h6 := (N25_2.clause_one hGp hHG (N25_6Fin.mean_spec hb).1 (lev_in (n + 1))).1
    have h7 : (plaw (sd k)).map (G.localize O) = G.planeLaw O := by
      unfold plaw
      rw [N28_3.plane_background_law (good hk), Measure.map_map hLp (N21_2.measurable_rep hr)]
      rfl
    rw [h7]; exact h6
  filter_upwards [ae_of_ae_map hLu.aemeasurable (h5.ae_le (N31_1Fin.exists_loc_lift hLp (Q := {g | _}) hS))] with h ⟨g, hg, hgh⟩ _
  change G.pin (restrictField O g) = G.pin (restrictField O h) at hgh
  have hv : ∀ w ∈ points (around O z), w + z ∈ points O := fun w hw => N25_1Fin.mem_around.1 hw
  have e1 : reduceField (sd k).r (moveField (around O z) z c (restrictField O g)) =
      reduceField (sd k).r (moveField (around O z) z c (restrictField O h)) := by
    rw [← N31_1Fin.reduce_pin hOn hr hv, ← N31_1Fin.reduce_pin hOn hr hv (T := restrictField O h)]
    exact congrArg (fun T => reduceField (sd k).r (moveField (around O z) z c T)) hgh
  have hg' : codeO (sd k) (sigma z) (-c) (lev n) O (fl (mw_lev (n + 1)) (restrictField O g)) =
      (codeO (sd k) z c (lev n) O (restrictField O g)).map mirror := hg
  rw [← fl_flip h, fl_restrict mw_H (mw_lev (n + 1)) hsub hsub, ← fl_congr _ z c e1, hg', code_red, code_red, e1]

end IGBlueprint.Lib.N43_3Fin.Mir
