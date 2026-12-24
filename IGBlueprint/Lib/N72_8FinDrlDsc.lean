import IGBlueprint.Lib.N72_8FinDrlFol
import IGBlueprint.Lib.N72_8FinDrlCht
import IGBlueprint.Lib.N72_8FinWryCor
import IGBlueprint.Lib.N72_8FinDryAsm
import IGBlueprint.Lib.N72_8FinWlrPln

/-!
# Node 72.8, `LineRay`: one disc

`mark_of`: at each time a conic line is marked by the given sheet, on some level `m`. `disc_ray`: for one disc in the given disc of the sheet and one level, almost surely for ALL half-plane fields
`G` which agree with the field of the sheet: where the line is in the small disc it runs along a listed ray of `G`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Drl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N29_1 (sheetWin sheetAt sheetLog sheetAt_over onSheet_conic fromRay_plane exp_deck exp_sheetLog exp_logLine LogProps around_top_zero IsLine)
open IGBlueprint.Lib.N43_1Fin (Conf ChartOk ratW ratW_basis pullW codeO Reads pos)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N43_4Fin (Phys)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N25_1Fin (Rg)
open Dry

variable {p : Seed}

/-- Each sheet marks the line, on some level. -/
theorem mark_of {γ : Ray} {e : PlaneRay} (he : LogProps e) {i : ℤ} (hγ : γ = (e.addIndex i).sequence) (α s : ℝ) (b : Fin 2) (N : ℤ) :
    ∃ m : ℤ, (sheetAt b N).marked (Background.plane p.r).U γ s m := by
  set w := (Passage.logLine ⊤ γ p α 0).pos s with hw
  have h0 : Complex.exp w = Ray.atPoint ⊤ 0 γ s := by simp only [w, hγ]; exact exp_logLine he i 0 p α s
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (exp_sheetLog (b := b) N (Complex.exp_ne_zero w))
  refine ⟨n, ?_⟩
  show sheetLog b N (Ray.atPoint ⊤ 0 γ s) = deck n (Ray.logPath (around ⊤ 0) γ s)
  rw [← h0, hn, around_top_zero]
  show deck 0 (Ray.logPath ⊤ γ s) + _ = _
  unfold deck fullTurn
  push_cast; ring

theorem back_diff (j : Dsc) : Differentiable ℂ j.back := by unfold Dsc.back; fun_prop

theorem to_back {j : Dsc} (hj : j.ok) (y : ℂ) : j.to (j.back y) = y := by
  have : (j.2.2 : ℂ) ≠ 0 := by exact_mod_cast hj.1.ne'
  unfold Dsc.to Dsc.back; field_simp; ring

theorem back_lift {j : Dsc} (hj : j.ok) (S : Set ℂ) : Lift S j.back fun _ => 0 := by
  have hr : (j.2.2 : ℂ) ≠ 0 := by exact_mod_cast hj.1.ne'
  refine ⟨continuousOn_const, fun z _ => ?_⟩
  have h1 : HasDerivAt j.back (1 / (j.2.2 : ℂ)) z := (((hasDerivAt_id z).sub_const j.2.1).div_const (j.2.2 : ℂ)).add_const (2 * Complex.I)
  rw [h1.deriv]
  refine ⟨one_div_ne_zero hr, ?_⟩
  have h2 : (1 / (j.2.2 : ℂ)) = ((1 / j.2.2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h2, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.2 hj.1.le)]
  simp [cis]

/-- The field `G` in the chart `back` is the field of the sheet. -/
theorem back_field {k : ℝ} {j : Dsc} (hj : j.ok) {O U : Window} (hO : points O ⊆ ball j.2.1 j.2.2) (T : Fld U) (hU : ball j.2.1 j.2.2 ⊆ points U) {G : HField}
    (hG : restrictField (win uB) G = coordField (win uB) j.to (fun _ => 0) (chi k) T) : restrictField O T = pullAdd O j.back (fun v => -chi k * (fun _ => (0 : ℝ)) v) G := by
  have u0 : points (win uB) = uB := Rid.ball_pts _ _
  have dto : Differentiable ℂ j.to := by unfold Dsc.to; fun_prop
  have ito : Function.Injective j.to := fun v w h => by rw [← back_to hj v, ← back_to hj w, h]
  have ib : Function.Injective j.back := fun v w h => by rw [← to_back hj v, ← to_back hj w, h]
  have mb : MapsTo j.back (points O) (points (win uB)) := fun y hy => by rw [u0]; exact back_mem hj (hO hy)
  have hle : win uB ≤ hWin := by show points _ ⊆ points _; rw [u0]; exact uB_H
  have h1 := N27_3Fin.pull_back (U := U) (V := win uB) (W := O) (hO.trans hU) (f := j.to) (fi := j.back) (g := fun _ => -chi k * 0) dto.differentiableOn ito.injOn
    (fun w hw => hU (to_mem hj (by rwa [u0] at hw))) continuousOn_const (back_diff j).differentiableOn mb (fun z _ => to_back hj z) T
  rw [← h1, ← N25_6Fin.pullAdd_restr (back_diff j).differentiableOn ib.injOn mb hle continuousOn_const G, hG]
  exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp) _

/-- **One disc, one level.** -/
theorem disc_ray (hp : p.good) (hq : p.q < 4) {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray} (F : N54_2Fin.Frame p Φ S) (α : ℝ) {j : Dsc} (hj : j.ok)
    {z : ℕ → ℂ} (hz : denseList hWin z) {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hB : ball q ρ ⊆ ball j.2.1 j.2.2) (m : ℤ) {φ : ℝ} (hφ : -α * p.σ - m * p.r = -φ * chi p.q) :
    ∀ᵐ g ∂N28_4Fin.plaw p, ∀ (b : Steps) (G : HField), restrictField (win uB) G = coordField (win uB) j.to (fun _ => 0) (chi p.q) ((sheetAt j.1.1 j.1.2).field (sheetWin j.1.1) p g) →
      (∀ i, Phys p.q φ b (z i) G) → ∀ s, (sheetAt j.1.1 j.1.2).marked (Background.plane p.r).U (S α g) s m → Complex.exp ((sheets p α (S α g) 0).pos s) ∈ ball q (ρ / 4) →
        ∃ i, ∃ σ ∈ Lv p.q φ b (z i) G, Germ (fun v => j.back (Complex.exp ((sheets p α (S α g) 0).pos v))) (Xr p.q φ b (z i) G) s σ := by
  have hk : flowing p.q := ⟨hp.1, hq⟩
  have hg := N54_2Fin.frame_pair hp F α α
  have hP := N28_4Fin.isProb_plaw hp
  have hgood := N26_1Fin.flow_good p.q hk
  have hFv := N43_1Fin.version_of N43_2Fin.frozen28_3 hk
  have hjw : ball j.2.1 j.2.2 ⊆ points (sheetWin j.1.1) := ball_subset_closedBall.trans hj.2
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := q) hρ
  have hVs : ballWin q ρ ≤ sheetWin j.1.1 := by show points _ ⊆ points _; rw [points_ball]; exact hB.trans hjw
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := onSheet_conic hp hg 0 j.1.1 j.1.2
  have hS : OnSheet (N28_4Fin.plaw p) p.q (Background.plane p.r) p α id (fun h => S α h) (ballWin q ρ) (sheetAt j.1.1 j.1.2) := ⟨a1, a2, a3, a4, a5, le_top, over_mono hVs a7⟩
  -- the chart
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have ib : Function.Injective j.back := fun v w h => by rw [← to_back hj v, ← to_back hj w, h]
  have h2ρ : ball q (ρ / 2) ⊆ ball q ρ := ball_subset_ball (by linarith)
  have h4ρ : ball q (ρ / 4) ⊆ ball q (ρ / 2) := ball_subset_ball (by linarith)
  have C := Wry.conf_ball hρ2 (back_diff j).differentiableOn ib.injOn (back_lift hj (ball q (ρ / 2)))
  set D := win (ball q (ρ / 2)) with hD
  set V := win (j.back '' ball q (ρ / 2)) with hV
  set I := Function.invFunOn j.back (ball q (ρ / 2)) with hI
  have hDp : points D = ball q (ρ / 2) := points_ball _ _
  have hDV : D ≤ ballWin q ρ := by show points _ ⊆ points _; rw [hDp, points_ball]; exact h2ρ
  have hVH : V ≤ hWin := fun v hv => by
    obtain ⟨y, hy, rfl⟩ := C.bij.surjOn hv
    exact uB_H (back_mem hj (hB (h2ρ (hDp ▸ hy))))
  have hVne : (points V).Nonempty := ⟨_, C.bij.mapsTo (show q ∈ points D by rw [hDp]; exact mem_ball_self hρ2)⟩
  obtain ⟨en, hen⟩ := N43_1Fin.exists_enum_dense hz hVH hVne
  obtain ⟨d, hd, hdI⟩ := exists_list' C hDV hVH hz hen g1.1
  have hw := ratW_basis (points hWin)
  let Q : Std (ballWin q ρ) → Prop := fun y => (∀ i, Fine (around (ballWin q ρ) (d i)) (raysOf y i)) ∧ (∀ i, Rg (.flow p.q 0 0) (around (ballWin q ρ) (d i)) (raysOf y i)) ∧
    (∀ i l, d i ∈ points (pullW I (ratW (points hWin)) (points V) l).1 → Reads (ballWin q ρ) (d i) (raysOf y i) (pullW I (ratW (points hWin)) (points V) l).1
      (codeO (.flow p.q 0 0) (d i) (φ * (Seed.flow p.q 0 0).σ) (pullW I (ratW (points hWin)) (points V) l).1 (pullW I (ratW (points hWin)) (points V) l).2
        (restrictField (pullW I (ratW (points hWin)) (points V) l).2 y.1))) ∧
    ∀ h : HField, (∀ O : Window, IsCompact (closure (points O)) → closure (points O) ⊆ points D → restrictField O y.1 = pullAdd O j.back (fun v => -chi p.q * (fun _ => (0 : ℝ)) v) h) →
      ChartOk p.q (φ * (Seed.flow p.q 0 0).σ) D V j.back I z en (ratW (points hWin)) y.1 h
  have hQ : ∀ Λ : Measure (Std (ballWin q ρ)), OrdinaryFamily (.proper (ballWin q ρ) 0) p.q Λ d (fun _ => φ) Prod.fst raysOf → ∀ᵐ y ∂Λ, Q y := fun Λ hΛ => by
    have b1 := N27_5Fin.ae_fine_all hΛ
    have b2 := ae_all_iff.2 fun i => N43_1Fin.ae_rg_one hgood hΛ.2.1 (hΛ.2.2.2.2.1 i)
    have b3 : ∀ᵐ y ∂Λ, ∀ i l, d i ∈ points (pullW I (ratW (points hWin)) (points V) l).1 → Reads (ballWin q ρ) (d i) (raysOf y i) (pullW I (ratW (points hWin)) (points V) l).1
        (codeO (.flow p.q 0 0) (d i) (φ * (Seed.flow p.q 0 0).σ) (pullW I (ratW (points hWin)) (points V) l).1 (pullW I (ratW (points hWin)) (points V) l).2
          (restrictField (pullW I (ratW (points hWin)) (points V) l).2 y.1)) := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun l => ?_
      by_cases hi : d i ∈ points (pullW I (ratW (points hWin)) (points V) l).1
      · have hp' := (C.pull_basis hw hVH).pair l
        filter_upwards [N43_1Fin.code_sample hgood hFv hΛ.2.1 (hΛ.2.2.2.2.1 i) hi hp'.c1 hp'.c2 hp'.ins (hp'.inside hDV)] with y h1 _ using h1
      · exact ae_of_all _ fun _ h => absurd h hi
    have b4 := N43_1Fin.ae_chart hk hFv C g1 g2 g3 hDV (m := 0) (fun _ _ => InnerProductSpace.harmonicAt_const _) φ hw hVH (q := z) (e := en)
    rw [← N43_1Fin.fst_law g2 hΛ] at b4
    filter_upwards [b1, b2, b3, ae_of_ae_map measurable_fst.aemeasurable b4] with y c1 c2 c3 c4 using ⟨c1, c2, c3, fun h hh => c4 hWin h hVH hh⟩
  have hfr : ¬ p.ρ < avoid p.q → ∀ᵐ g ∂N28_4Fin.plaw p, ∀ s, (Passage.fromRay (Background.plane p.r).U (sheetAt j.1.1 j.1.2).z (S α g) p α m).fresh s := fun hc => by
    have hinj : ∀ᵐ e ∂p.rayLaw, Function.Injective e.η := (N23_1.ae_simple_lift_of_avoid hp hq (not_lt.1 hc)).mono fun e he => he.2.1
    filter_upwards [N28_4Fin.Rk.ae_projected_fresh_of_injective_tips hp hq hg hinj] with g h1 s
    rw [show (sheetAt j.1.1 j.1.2).z = 0 from rfl, fromRay_plane]
    exact h1 0 m s
  filter_upwards [followed hk (l := sheetAt j.1.1 j.1.2) rfl hρ hS m hφ hd hfr hQ, N28_4Fin.Rk.ae_isLine' hp hq hg] with g ⟨y, ⟨f1, f2, f3, f4⟩, hy, hfol⟩ hlin b G hG hPh s hm hs
  have hL : IsLine (sheets p α (S α g) 0) := hlin 0 α 0
  have hA : (Passage.fromRay (Background.plane p.r).U (sheetAt j.1.1 j.1.2).z (S α g) p α m).pos = fun r => Complex.exp ((sheets p α (S α g) 0).pos r) := by
    rw [show (sheetAt j.1.1 j.1.2).z = 0 from rfl, fromRay_plane]
    funext r
    show Complex.exp (deck m _) + 0 = Complex.exp (deck 0 _)
    rw [add_zero, exp_deck, exp_deck]
  have hsA : s ∈ Alive (around (Background.plane p.r).U (sheetAt j.1.1 j.1.2).z) (S α g) := by
    show s ∈ (Passage.logLine (around ⊤ 0) (S α g) p α 0).I
    rw [around_top_zero]
    exact hL.1 ▸ mem_univ s
  obtain ⟨i, r, t, τ, h1, h2, hF, hI', hpast⟩ := hfol s hsA hm (by rw [hA]; exact hs)
  rw [hA] at hF
  have hτs : τ s ≤ τ t := hF.mono.monotoneOn ⟨h1.le, h2.le⟩ ⟨(h1.trans h2).le, le_rfl⟩ h2.le
  have hal : ∀ u ≤ τ t, u ∈ Alive (around (ballWin q ρ) (d i)) (raysOf y i) := fun u hu => low_alive hI' hu
  have hdD : d i ∈ points D := by
    have h3 := (f1 i).seed_mem (p := .flow p.q 0 0) (θ := φ) (j := 0) hI'
    rw [hDp]
    refine (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))) (closure_mono (s := _ '' (_ ∩ Iic (τ t))) (t := ball q (ρ / 4)) ?_ h3)
    rintro _ ⟨u, hu, rfl⟩; exact hpast u hu.1 hu.2
  have hpD : ∀ u ≤ τ s, pos (ballWin q ρ) (d i) (raysOf y i) u ∈ points D := fun u hu => by
    rw [hDp, ← N43_1Fin.ray_pos_eq (k := p.q) (θ := φ) (f1 i) (hal u (hu.trans hτs))]
    exact h4ρ (hpast u (hal u (hu.trans hτs)) (hu.trans hτs))
  have g5 : Germ (fun v => Complex.exp ((sheets p α (S α g) 0).pos v)) (pos (ballWin q ρ) (d i) (raysOf y i)) s (τ s) := by
    refine ⟨min (s - r) (t - s), lt_min (by linarith) (by linarith), τ, rfl, ?_⟩
    have h3 := hF.mono' (s' := s - min (s - r) (t - s)) (u' := s + min (s - r) (t - s)) (by linarith [min_le_left (s - r) (t - s)]) (by linarith [min_le_right (s - r) (t - s)])
    refine ⟨h3.cont, h3.mono, fun u hu => ?_⟩
    have hu' : u ∈ Icc r t := ⟨by linarith [hu.1, min_le_left (s - r) (t - s)], by linarith [hu.2, min_le_right (s - r) (t - s)]⟩
    rw [← N43_1Fin.ray_pos_eq (k := p.q) (θ := φ) (f1 i) (hal _ (hF.mono.monotoneOn hu' ⟨(h1.trans h2).le, le_rfl⟩ hu'.2))]
    exact h3.pos u hu
  have hch := f4 G fun O _ hO => by
    have hOD : points O ⊆ ball q (ρ / 2) := by rw [← hDp]; exact subset_closure.trans hO
    have hOD' : O ≤ ballWin q (ρ / 2) := by show points O ⊆ points _; rw [points_ball]; exact hOD
    rw [← back_field hj (hOD.trans (h2ρ.trans hB)) _ hjw hG, restrict_field (fun w hw => hjw (hB (h2ρ (hOD hw)))) le_top (sheetAt_over j.1.1 j.1.2),
      ← restrict_restrict hOD' hDV, hy]
    exact restrict_field hOD' le_top (over_mono (hDV.trans hVs) (sheetAt_over j.1.1 j.1.2)) p g
  obtain ⟨n, hn⟩ := hdI i hdD
  have f1' := f1 i
  have f2' := f2 i
  have f3' := f3 i
  have hal' := hal (τ s) hτs
  rw [hn] at f1' f2' f3' hal' hpD g5
  obtain ⟨σ, hσ, hE⟩ := code_germ (θ := φ) (b₀ := b) C hVH hch (hen.mem n) f1' f2' f3' (hPh (en n)) hal' hpD
  exact ⟨en n, σ, hσ, (N65_4Fin.germ_map g5 j.back).trans hE⟩

end IGBlueprint.Lib.N72_8Fin.Drl
