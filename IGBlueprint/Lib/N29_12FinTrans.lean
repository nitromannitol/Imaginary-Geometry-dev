import IGBlueprint.Lib.N29_12FinPlane
import IGBlueprint.Lib.N28_2FinFine

/-!
# Node 29.12: from the plane to a general background

`ae_carry`: almost surely, in every pair of rational windows the field and the stopped conic ray
are those of a good plane field. `ae_carry_fld`: the same for the field alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin

variable {p : Seed} {Φ : WPField p.r → PlaneRay}

theorem move_zero {U W : Window} (hW : W ≤ U) (c : ℝ) (f : Fld U) :
    moveField W 0 c f = shift (restrictField W f) c := by
  have h1 : ∀ w ∈ points W, w + 0 ∈ points U := fun w hw => by rw [add_zero]; exact hW hw
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply h1, N25_2Pin.shift_apply, N25_2.restrictField_eq hW,
    InteractingSLE.GFF.restrictDist_apply]
  congr 2
  ext v
  rw [bk_apply, sub_zero]
  exact (congrFun (InteractingSLE.GFF.coe_testIncl hW φ) v).symm

theorem fc_cancel {W : Window} {r c : ℝ} {f g : Fld W} (h : fieldCongr r (shift f c) (shift g c)) :
    fieldCongr r f g := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  have h1 := congrArg (fun x => shift x (-c)) hj
  simp only [N25_2Pin.shift_shift] at h1
  rw [add_neg_cancel, N25_2Pin.shift_zero] at h1
  rw [h1]; congr 1; ring

theorem pin_congr {O : Window} (hne : (points O).Nonempty) {r : ℝ} (hr : 0 < r) (f : Fld O) :
    fieldCongr r f (reduceField r f).rep := by
  have : Fact (points O).Nonempty := ⟨hne⟩
  rw [N21_2Fin.rep_reduce hr]; exact N21_2Fin.canon_rel _ _

theorem ae_con_starts (hp : p.good) (hk : p.q < 4) (hΦ : PlaneVersion p Φ) (θ : ℝ) (V : Window) :
    ∀ᵐ H ∂plaw p, exitCurve V (con Φ θ H) = (con Φ θ H).exitPath V :=
  (ae_con hp hk hΦ θ).mono fun _ h => exitCurve_eq V h.full.st

theorem measurable_con (hΦ : PlaneVersion p Φ) (θ : ℝ) : Measurable (con Φ θ) :=
  hΦ.1.comp (measurable_nf _ _ _)

theorem law_pair (hp : p.good) (hΦ : PlaneVersion p Φ) (θ : ℝ) :
    (plaw p).map (fun H => (con Φ θ H, nf p.r 0 (θ * p.σ) H)) = entrance p := by
  have hg : Measurable fun y : WPField p.r => (Φ y, y) := hΦ.1.prodMk measurable_id
  rw [← graph_entrance hp hΦ, ← law_nf hp 0 (θ * p.σ), Measure.map_map hg (measurable_nf _ _ _)]
  rfl

/-- **The stopped ray and the field near it are those of a good plane field.** -/
theorem exit_carry (hp : p.good) (hk : p.q < 4) (hΦ : PlaneVersion p Φ) {U V O : Window} {m : ℂ → ℝ}
    (hU : properData U m) (hV : Pr V O) (hO : insideCompactly O U) (θ : ℝ)
    {Q : PlaneField → Prop} (hQ : ∀ᵐ H ∂plaw p, Q H) :
    ∀ᵐ x ∂exitJoint p m V U, ∃ H, Q H ∧ fieldCongr p.r (restrictField O x.2)
      (restrictField O (moveField ⊤ 0 (θ * p.σ) H)) ∧ x.1.exitPath V = (con Φ θ H).exitPath V := by
  have hr := N21_2.seed_r_pos hp
  have hOU : O ≤ U := subset_closure.trans hO.2
  have hne : (points O).Nonempty := ⟨0, hV.2.2.2.1.2 (subset_closure hV.1)⟩
  have : Fact (points O).Nonempty := ⟨hne⟩
  have hs1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hs2 : StandardBorelSpace (Fld O) := LQGMetric.standardBorelSpace_distOn O
  have hprob := isProb_plaw hp
  have hV' : exitWindow V U := ⟨hV.1, hV.2.1, hV.2.2.2.1.1, hV.2.2.2.1.2.trans hOU⟩
  have hO' : exitWindow O U := ⟨hV.2.2.2.1.2 (subset_closure hV.1), hV.2.2.1, hO⟩
  have hac := N22_1Fin.exit_transfer p U m hp hk hU V O hV' hO' hV.2.2.2.1
  have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hU
  set G : ModField O p.r × Curve → Fld O × Curve := fun z => (z.1.rep, z.2) with hG
  have hGm : Measurable G := ((N21_2Fin.measurable_rep hr).comp measurable_fst).prodMk measurable_snd
  let q : Fld O × Curve → Prop := fun y => ∃ H, Q H ∧ fieldCongr p.r y.1
    (restrictField O (moveField ⊤ 0 (θ * p.σ) H)) ∧ y.2 = (con Φ θ H).exitPath V
  -- the good plane fields
  let Ψ : PlaneField → Fld O × Curve := fun H =>
    ((reduceField p.r (restrictField O (moveField ⊤ 0 (θ * p.σ) H))).rep, exitCurve V (con Φ θ H))
  have hΨ : Measurable Ψ :=
    ((N21_2Fin.measurable_rep hr).comp ((measurable_reduceField p.r).comp
      ((N2_3R.measurable_restrictField le_top).comp (measurable_moveField (maps_top 0))))).prodMk
      ((measurable_exitCurve V).comp (measurable_con hΦ θ))
  have h1 : ∀ᵐ y ∂(plaw p).map Ψ, q y := by
    refine ae_map_of_ae hΨ ?_
    filter_upwards [hQ, ae_con_starts hp hk hΦ θ V] with H a b
    exact ⟨H, a, fc_symm (pin_congr hne hr _), b⟩
  have hpart : Measurable fun x : PlanePair p => (x.2.part O, exitCurve V x.1) :=
    ((measurable_part hr O).comp measurable_snd).prodMk ((measurable_exitCurve V).comp measurable_fst)
  have h2 : (plaw p).map Ψ =
      ((entrance p).map fun x : PlanePair p => (x.2.part O, x.1.exitPath V)).map G := by
    have e1 : (entrance p).map (fun x : PlanePair p => (x.2.part O, x.1.exitPath V)) =
        (entrance p).map fun x : PlanePair p => (x.2.part O, exitCurve V x.1) := by
      refine Measure.map_congr ?_
      filter_upwards [ae_entrance_starts hp (N24_5.Closed.map_fst_entrance hp)] with x hx
      show _ = (_, _)
      rw [exitCurve_eq V hx.1]
    have hc : Measurable fun H : PlaneField => (con Φ θ H, nf p.r 0 (θ * p.σ) H) :=
      (measurable_con hΦ θ).prodMk (measurable_nf _ _ _)
    rw [e1, Measure.map_map hGm hpart, ← law_pair hp hΦ θ, Measure.map_map (hGm.comp hpart) hc]
    congr 1
    funext H
    show _ = (((nf p.r 0 (θ * p.σ) H).part O).rep, exitCurve V (con Φ θ H))
    rw [part_nf hr]
  rw [h2] at h1
  have h3 := (hac.map hGm).ae_le h1
  have hJ := E.pres V hV'
  have hJr : AEMeasurable (fun x : ExitPair U =>
      (reduceField p.r (restrictField O x.2), x.1.exitPath V)) (exitJoint p m V U) :=
    ((measurable_reduceField p.r).comp
      ((N2_3R.measurable_restrictField hOU).comp measurable_snd)).aemeasurable.prodMk
      ⟨fun x => exitCurve V x.1, (measurable_exitCurve V).comp measurable_fst, (ae_adm hJ).mono
        fun x hx => (exitCurve_eq V (starts_of hx.good hx.tendsto)).symm⟩
  have h4 := ae_of_ae_map hJr (ae_of_ae_map hGm.aemeasurable h3)
  filter_upwards [h4] with x ⟨H, a, b, c⟩
  exact ⟨H, a, fc_trans (pin_congr hne hr _) b, c⟩

/-- The field near the origin and the stopped ray are those of a good plane field. -/
def Near (p : Seed) (Φ : WPField p.r → PlaneRay) (θ : ℝ) (Q : PlaneField → Prop) {U : Window}
    (h : Fld U) (γ : Ray) : Prop :=
  ∀ a c, Pr (cw a) (cw c) → insideCompactly (cw c) U → ∃ H, Q H ∧
    fieldCongr p.r (restrictField (cw c) h) (restrictField (cw c) H) ∧
    (Ray.stop (around U 0) (cw a) γ).exitPath (cw a) = (con Φ θ H).exitPath (cw a)

theorem move_cancel {U W : Window} {r c : ℝ} (hW : W ≤ U) (hW' : W ≤ around U 0) {f : Fld U}
    {H : PlaneField} (h : fieldCongr r (restrictField W (moveField (around U 0) 0 c f))
      (restrictField W (moveField ⊤ 0 c H))) :
    fieldCongr r (restrictField W f) (restrictField W H) := by
  have hself : ∀ w ∈ points W, w + 0 ∈ points W := fun w hw => by rwa [add_zero]
  rw [← move_restrict hW hW' around_maps hself, ← move_restrict le_top le_top (maps_top 0) hself,
    move_zero le_rfl, move_zero le_rfl, restrict_self, restrict_self] at h
  exact fc_cancel h

theorem ae_carry (hp : p.good) (hk : p.q < 4) (hΦ : PlaneVersion p Φ) {b : Background}
    (hb : b.fits p) {θ : ℝ} {Q : PlaneField → Prop} (hQ : ∀ᵐ H ∂plaw p, Q H) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hh : HasLawOn P h b.law) (hs : RaySample b p P 0 θ h γ) :
    ∀ᵐ x ∂P, Near p Φ θ Q (h x) (γ x) := by
  have hr := N21_2.seed_r_pos hp
  obtain ⟨hz, -, hs⟩ := hs
  rcases bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨-, rfl⟩
  · have hs' : HasLawOn P (fun x => (γ x, moveField (around U 0) 0 (θ * p.σ) (h x)))
        (maximal p (around U 0) fun w => m (w + 0) + θ * p.σ) := by
      have hs' := (ite_eq_right hU ▸ hs : HasLawOn P _ _)
      exact hs'
    have hV := N30_2Around.properData_around (θ * p.σ) h1 hU h3 h2 hz
    have hE := exitLaws_of N22_1Fin.n22_1_of hp hV
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun c => ?_
    by_cases hac : Pr (cw a) (cw c) ∧ insideCompactly (cw c) U
    swap
    · exact ae_of_all _ fun _ x1 x2 => absurd ⟨x1, x2⟩ hac
    have hcU : cw c ≤ U := subset_closure.trans hac.2.2
    have hc' : insideCompactly (cw c) (around U 0) :=
      ⟨hac.2.1, fun w hw => mem_around.2 (by rw [add_zero]; exact hac.2.2 hw)⟩
    have hW : exitWindow (cw a) (around U 0) := ⟨hac.1.1, hac.1.2.1, hac.1.2.2.2.1.1,
        hac.1.2.2.2.1.2.trans (subset_closure.trans hc'.2)⟩
    have h4 := law_stop hE hs' hW
    have h5 := exit_carry hp hk hΦ hV hac.1 hc' θ hQ
    rw [← h4.2] at h5
    filter_upwards [ae_of_ae_map h4.1 h5] with x ⟨H, x1, x2, x3⟩ _ _
    refine ⟨H, x1, ?_, x3⟩
    exact move_cancel (U := U) hcU (subset_closure.trans hc'.2) x2
  · simp only [show (Background.plane p.r).U = ⊤ from rfl, ite_true] at hs
    obtain ⟨e, he, hal⟩ := hs
    have h1 : ∀ᵐ x ∂P, con Φ θ (h x) = e x := by
      refine ae_of_ae_map (p := fun y : PlanePair p => Φ y.2 = y.1) he.1 ?_
      rw [he.2]; exact hΦ.2
    have h2 : ∀ᵐ x ∂P, Q (h x) ∧ Nice (con Φ θ (h x)) := by
      refine ae_of_ae_map (p := fun H => Q H ∧ Nice (con Φ θ H)) hh.1 ?_
      rw [hh.2]; exact hQ.and (ae_con hp hk hΦ θ)
    filter_upwards [h1, h2, hal] with x x1 ⟨x2, x3⟩ ⟨i, _, x4⟩ a c hac _
    refine ⟨h x, x2, fc_refl _ _, ?_⟩
    have hc : IsCompact (closure (points (cw a))) := hac.2.2.2.1.1
    have h5 := stop_plane x3.full i 0 hac.1 hc
    rw [addIndex_zero', add_zero] at h5
    rw [x4, ← x1]
    show (Ray.stop (around ⊤ 0) _ _).exitPath _ = _
    rw [around_top rfl, h5]
    exact N26_3Fin.exitPath_sequence (x3.full.lv _ hac.1 hc) i

/-- The same for the field alone. -/
theorem ae_carry_fld (hp : p.good) {b : Background} (hb : b.fits p) {Q : PlaneField → Prop}
    (hQ : ∀ᵐ H ∂plaw p, Q H) : ∀ᵐ h ∂b.law, ∀ c, (points (cw c)).Nonempty →
      insideCompactly (cw c) b.U → ∃ H, Q H ∧
        fieldCongr p.r (restrictField (cw c) h) (restrictField (cw c) H) := by
  have hr := N21_2.seed_r_pos hp
  rcases bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨-, rfl⟩
  · have e : (Background.proper U m).law = gffLaw U m := ite_eq_right hU
    rw [e]
    refine ae_all_iff.2 fun c => ?_
    by_cases hc : (points (cw c)).Nonempty ∧ insideCompactly (cw c) U
    swap
    · exact ae_of_all _ fun _ x1 x2 => absurd ⟨x1, x2⟩ hc
    obtain ⟨hne, hO⟩ := hc
    have hs1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
    have hs2 : StandardBorelSpace (Fld (cw c)) := LQGMetric.standardBorelSpace_distOn _
    have := isProb_plaw hp
    have hmeas : ∀ {W : Window}, cw c ≤ W → Measurable fun f : Fld W =>
        (Gauge.turns p.r).localize (cw c) f := fun h =>
      (N25_2Pin.measurable_pin hne (g := .turns p.r) hr).comp (N2_3R.measurable_restrictField h)
    have hpin : ∀ {W : Window} (f : Fld W), fieldCongr p.r (restrictField (cw c) f)
        ((Gauge.turns p.r).localize (cw c) f) := fun f => pin_congr hne hr _
    have h4 := ae_map_of_ae (hmeas le_top) (p := fun f => ∃ H, Q H ∧
      fieldCongr p.r f (restrictField (cw c) H)) (hQ.mono fun H hH => ⟨H, hH, fc_symm (hpin H)⟩)
    have h5 : (plaw p).map (fun f => (Gauge.turns p.r).localize (cw c) f) =
        (Gauge.turns p.r).planeLaw (cw c) := by
      rw [plaw, N28_3.plane_background_law hp,
        Measure.map_map (hmeas le_top) (N21_2.measurable_rep hr)]
      rfl
    rw [h5] at h4
    have h6 := (N25_2.clause_one (g := .turns p.r) hr h1 h2 hO).1.ae_le h4
    filter_upwards [ae_of_ae_map (hmeas (subset_closure.trans hO.2)).aemeasurable h6]
      with f ⟨H, x1, x2⟩ _ _
    exact ⟨H, x1, fc_trans (hpin f) x2⟩
  · filter_upwards [hQ] with h x1 c _ _
    exact ⟨h, x1, fc_refl _ _⟩

end IGBlueprint.Lib.N29_12Fin
