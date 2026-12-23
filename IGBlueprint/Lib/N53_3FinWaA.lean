import IGBlueprint.Lib.N66_1FinRRay
import IGBlueprint.Lib.N29_12FinRuleC

/-!
# Node 53.3: the heights of a wall at each of its visits

`seatTest`: the helper has the flow line heights in all side charts at all its times; `typical_seat`: this test is typical.
`ae_seat`: for almost every conic field each origin line has the flow line heights at every time, on the sheet of every label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Wa

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N66_1Fin (Seat ray_seat Seat.twin Seat.up)
open IGBlueprint.Lib.N62_8Fin (Banked)

variable {k : ℝ}

/-- The helper has its heights at all times. -/
def seatTest (k : ℝ) : HelperTest := fun V w θ => {y | V ≠ ⊤ →
  Fine (around V w) y.1 ∧ ∀ s ∈ (Passage.ray V w y.1 k θ).I, Seat k (bkf (θ * chi k) y.2 : Fld V) (Passage.ray V w y.1 k θ) s}

theorem typical_seat (hk : flowing k) : typicalHelper k (seatTest k) := by
  intro V w θ hw hV hVc
  by_cases hVt : V = ⊤
  · exact ae_of_all _ fun _ h => absurd hVt h
  have hm : Harmonic (points V) (0 : ℂ → ℝ) := fun _ _ => InnerProductSpace.harmonicAt_const 0
  have hU := N30_2Around.properData_around (m := 0) (z := w) (θ * chi k) hV hVt hVc hm hw
  have em : (fun u : ℂ => (0 : ℂ → ℝ) (u + w) + θ * chi k) = fun _ => θ * chi k := by
    funext u; exact zero_add _
  have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hk) hU
  rw [em] at E
  set μ := maximal (.flow k 0 0) (around V w) (fun _ => θ * chi k) with hμ
  have hprob0 : IsProbabilityMeasure (gffLaw V 0) := N25_2.isProbabilityMeasure_gffLaw hV.2
    (continuousOn_const.locallyIntegrableOn V.isOpen.measurableSet)
  have hsnd : μ.map Prod.snd = gffLaw (around V w) fun _ => θ * chi k := maximal_snd E
  have hmv : (gffLaw V 0).map (moveField (around V w) w (θ * chi k)) = gffLaw (around V w) fun _ => θ * chi k := by
    rw [moveField_law (m := 0) hV continuousOn_const, em]
  have hμp : IsProbabilityMeasure μ := by
    have h1 : IsProbabilityMeasure (μ.map Prod.snd) := by
      rw [hsnd, ← hmv]; exact (Measure.isProbabilityMeasure_map_iff (measurable_moveField around_maps).aemeasurable).2 hprob0
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).1 h1
  have hbm : Measurable (bkf (θ * chi k) : Fld (around V w) → Fld V) := measurable_moveField maps_around
  have hlaw' : μ.map (fun y : MaxPair (around V w) => (bkf (θ * chi k) y.2 : Fld V)) = gffLaw V 0 := by
    rw [show (fun y : MaxPair (around V w) => (bkf (θ * chi k) y.2 : Fld V)) = bkf (θ * chi k) ∘ Prod.snd from rfl,
      ← Measure.map_map hbm measurable_snd, hsnd, ← hmv, Measure.map_map hbm (measurable_moveField around_maps)]
    have : (bkf (θ * chi k) : Fld (around V w) → Fld V) ∘ moveField (around V w) w (θ * chi k) = id :=
      funext fun f => move_back_self _
    rw [this, Measure.map_id]
  have e1 : (Background.proper V 0).law = gffLaw V 0 := ite_eq_right hVt
  have hlaw : HasLawOn μ (fun y => (bkf (θ * chi k) y.2 : Fld V)) (Background.proper V 0).law :=
    ⟨(hbm.comp measurable_snd).aemeasurable, hlaw'.trans e1.symm⟩
  have hs : SameField (.proper V 0) k μ (fun _ : Unit => w) (fun _ => θ) (fun y => (bkf (θ * chi k) y.2 : Fld V)) fun y _ => y.1 := by
    refine ⟨hk, ⟨Or.inl ⟨hV, hVt, InnerProductSpace.harmonicOnNhd_const _, rfl⟩, hVc, fun e => absurd e hVt⟩, hμp, hlaw, fun _ =>
      ⟨hw, measurable_fst.aemeasurable, ?_⟩⟩
    have e2 : (fun y : MaxPair (around V w) => (y.1, moveField (around V w) w (θ * chi k) (bkf (θ * chi k) y.2 : Fld V))) = id :=
      funext fun y => Prod.ext rfl (move_forth _)
    dsimp only
    split_ifs with hU'
    · exact absurd hU' hVt
    refine ⟨?_, ?_⟩
    · show AEMeasurable (fun y : MaxPair (around V w) => (y.1, moveField (around V w) w (θ * chi k) (bkf (θ * chi k) y.2 : Fld V))) μ
      rw [e2]; exact aemeasurable_id
    · show μ.map (fun y : MaxPair (around V w) => (y.1, moveField (around V w) w (θ * chi k) (bkf (θ * chi k) y.2 : Fld V))) = _
      rw [e2, Measure.map_id, hμ]
      congr 1
      funext u; exact (zero_add _).symm
  filter_upwards [ray_seat hs] with y hy _
  exact hy ()

/-- Twins in two windows with the same field near the visit have the same heights and side charts. -/
theorem seat_move {O W B : Window} {h : Fld O} {h' : Fld W} {a A : Passage} {s u : ℝ} (hBO : B ≤ O) (hBW : B ≤ W)
    (he : restrictField B h' = restrictField B h) (t : Twin a A s u) (hs : a.pos s ∈ points B) (H : Seat k h' A u) : Seat k h a s := by
  have hN : ∀ᶠ r in 𝓝 s, a.pos r ∈ points B := (N27_5Fin.Path.contAt t.pa t.ha).eventually (B.isOpen.mem_nhds hs)
  obtain ⟨ε, hε, σ, e1, e2, e3, e4, e5, e6, e7⟩ := push_small t.fwd hN H
  filter_upwards [Ioo_mem_nhds (show s - ε < s by linarith) (show s < s + ε by linarith)] with r hr
  have hr' := Ioo_subset_Icc_self hr
  have hI : Icc (s - ε) (s + ε) ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  have hT : PairLift (points B) id fun _ _ => (0 : ℝ) := ⟨continuousOn_const, fun z _ w _ hzw => ⟨by
    show ArgOf 0 ((w - z) / (w - z))
    rw [div_self (sub_ne_zero.2 (Ne.symm hzw))]
    exact ⟨one_ne_zero, by simp [cis]⟩, rfl⟩⟩
  have C : N62_8Fin.Carries k 0 (points B) id (fun _ _ => 0) a A (Icc (s - ε) (s + ε)) σ :=
    ⟨fun y hy => (e2 hy).1, fun y hy => (e3 hy).1, e5, e4, fun y hy => ⟨by rw [e6 y hy]; exact (e2 hy).2, e6 y hy⟩,
      fun y hy w hw hyw => by rw [e7 y hy w hw hyw, t.fwd.1, add_zero, add_zero]⟩
  refine ⟨N62_8Fin.banked_carry (V := B) (W := W) (f := id) (β := fun _ => 0) (T := fun _ _ => 0) (c := 0) hBW differentiableOn_id
    (injOn_id _) (fun z hz => hBO hz) continuousOn_const hT (fun _ _ => tendsto_const_nhds) ?_ C hI rfl (e3 hr').2.1,
    (N66_1Fin.sided_carry (k := k) (V := points B) (f := id) (β := fun _ => 0) (T := fun _ _ => 0) (c := 0) B.isOpen differentiableOn_id
    (injOn_id _) (fun z hz => hBO hz) hT (fun _ _ => tendsto_const_nhds) C hI rfl (e3 hr').2.2)⟩
  rw [N25_2Pin.shift_zero, N62_8Fin.coord_id hBO, he]

/-- **A recruited helper gives the heights.** -/
theorem seat_of_helper {p : Seed} (hk : flowing p.q) {H : PlaneField} {α : ℝ} {j : ℤ} {γ : Ray} {z : ℕ → ℂ} {s : ℝ}
    (hf : Fine (around ⊤ 0) γ) (Hh : helperAt (U := ⊤) H γ p α s j z (seatTest p.q)) {L : Lab} (hL : L.ok ⊤)
    (hm : L.sh.marked ⊤ γ s j) (hx : (Passage.fromRay ⊤ 0 γ p α j).pos s ∈ points L.win) :
    Seat p.q (L.sh.field L.win p H) (Passage.fromRay ⊤ 0 γ p α j) s := by
  obtain ⟨V, O, l, i, hV, hVc, hVU, hOV, hOc, hlz, hl, hml, hzi, y, hy, hfield, r, t, u, v, hrs, hst,
    hI, hfr, hear, hag⟩ := Hh
  have hVt : V ≠ ⊤ := by
    rintro rfl
    have h1 := hVU.1
    rw [show points (⊤ : Window) = univ from rfl, closure_univ] at h1
    exact noncompact_univ ℂ h1
  obtain ⟨hfi, hseat⟩ := hy hVt
  set β := α + j * p.r / p.σ with hβ
  set f : Fld V := bkf (β * chi p.q) y.2 with hfd
  have hOVle : O ≤ V := subset_closure.trans hOV.2
  have hfO : restrictField O f = l.field O p H := by
    rw [← hfield, hfd, bkf, neg_mul]
    exact restrict_moveField hOVle maps_around _
  set a := Passage.fromRay ⊤ 0 γ p α j with ha
  set c := Passage.ray V (z i) y.1 p.q β with hc
  have pa : IsPath a := hf.isPath
  have pc : IsPath c := hfi.isPath
  have hrt := hrs.trans hst
  have hpiece : arc a.pos r t = arc c.pos u v := by
    have := hag.1
    rwa [piece_arc, piece_arc] at this
  obtain ⟨σ, h1, h2, hσ⟩ := fol_of_piece hrt hfr.1 (fun q hq => locArc_of (pa.arc q (hI hq)))
    (fun q hq => locArc_of (pc.arc q (hfr.2.1 hq))) hpiece
  have T : Track a c p.q r t σ := track_of_follow hrt ⟨hσ.cont, hσ.mono, h1, h2, hσ.pos⟩ hag
  have hχ := (N27_5Fin.chi_pos hk).ne'
  have ho : a.offset = c.offset := by
    show -α * p.σ - j * p.r = -β * chi p.q - ((0 : ℤ) : ℝ) * _
    have hσ' : p.σ = chi p.q := rfl
    rw [hβ, hσ']
    field_simp
    simp
    ring
  have hmap : MapsTo σ (Icc r t) c.I := fun q hq => hfr.2.1 (by rw [← h1, ← h2]; exact T.maps hq)
  have hsm : s ∈ Icc r t := ⟨hrs.le, hst.le⟩
  have W := Twin.ofInterior hχ T ho ⟨hrs, hst⟩ pa pc hI hmap
  have hS := hseat (σ s) (hmap hsm)
  have hxO : a.pos s ∈ points O := by
    rw [← hσ.pos s hsm]
    exact hear (subset_closure ⟨σ s, ⟨hmap hsm, by rw [mem_Iic, ← h2]; exact (T.maps hsm).2.trans (le_of_eq rfl)⟩, rfl⟩)
  have hsA : s ∈ N25_6Fin.Alive (around ⊤ 0) γ := hI hsm
  have hx0 : a.pos s ≠ 0 := fun h0 => hf.ne_zero hsA (by
    have := hf.pos_eq (z := 0) hsA (p := p) (θ := α) (j := j)
    rw [add_zero] at this; rw [← this]; exact h0)
  obtain ⟨q, ρ, r1, r2, r3, r4⟩ := exists_ratball (L.win.isOpen.inter O.isOpen) (⟨hx, hxO⟩ : a.pos s ∈ points L.win ∩ points O) hx0
  set B := ballWin (ratC q) ρ with hB
  have hBL : B ≤ L.win := fun w hw => (r2 (by rw [← points_ball]; exact hw)).1
  have hBO : B ≤ O := fun w hw => (r2 (by rw [← points_ball]; exact hw)).2
  have hxB : a.pos s ∈ points B := by rw [hB, points_ball]; exact r4
  have hlog : EqOn l.log L.sh.log (points B) := by
    have hBc : IsPreconnected (points B) := by rw [hB, points_ball]; exact (convex_ball _ _).isPreconnected
    have hap : a.pos s = Ray.atPoint ⊤ 0 γ s := (hf.atPoint_eq (p := p) (θ := α) (j := j) hsA).symm
    refine sheet_eqOn (l := l) (l' := L.sh) hlz (over_mono (hBO.trans hOVle) hl) (over_mono hBL hL.over) hBc hxB ?_
    rw [hap]
    unfold Sheet.marked at hm hml
    rw [hlz] at hml
    exact hml.trans hm.symm
  refine seat_move hBL (hBO.trans hOVle) ?_ W hxB hS
  rw [← restrict_restrict hBO hOVle, hfO, restrict_field hBO le_top (over_mono hOVle hl), restrict_field hBL le_top hL.over]
  exact N29_12Fin.field_eq hlog p H

end IGBlueprint.Lib.N53_3Fin.Wa
