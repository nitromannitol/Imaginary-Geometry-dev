import IGBlueprint.Lib.N72_8FinLjnDefs
import IGBlueprint.Lib.N72_8FinLjrRun
import IGBlueprint.Lib.N72_8FinLjrCap

/-!
# Node 72.8: `CutRun`

A bank lands before the seam at a point over the circle, at `y` in the cover. The probe of a rational point `q > y` close to `y` has joined the wall before the landing
(`Lst.probe_at`), and the wall has contacts just before it (`Ljr.acc_of`: the landing is not the end of an excursion, since such ends lie over the open disc). So a stage from
`ζ ∈ (y, q)` meets the probe before one of these contacts, and follows the wall through the landing (`Ljr.walk_cut`). The chart is `embed` on a half disc around `ζ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T banks)
open IGBlueprint.Lib.N72_4Fin (gap fut rad)
open IGBlueprint.Lib.N69_3Fin (heldS)
open Lst (wgt wrd)

theorem cutRun : CutRun := by
  intro p hp S x d hg hs hd U hU hR c' hc' 𝒯 hT hP hexc s t ht hL
  obtain ⟨c, hc, e, htc, y, z, hy, hz, hcop⟩ := hL
  obtain ⟨φ, φc, φm, φmap, φrun⟩ := Lst.bank_clock hg hp hs hd hc e
  have tI : t ∈ Icc (0 : ℝ) c := Ioo_subset_Icc_self htc
  have hτ := φmap htc
  have eτ : (d.walls s).run (φ t) = realPt y := N72_6Fin.emb_inj hg hd.rcd ((hd.root.walls s).2.2.1.trans hd.root.sub ⟨φ t, Ioo_subset_Icc_self hτ, rfl⟩) (N72_3Fin.real_cl y)
    ((φrun t tI).trans hy)
  obtain ⟨j, hj, hgap, hvis, hrd, hyj⟩ := Lst.cell_of hp hd.rcd hτ eτ hcop.2
  have hF := N72_4Fin.fut_of_record hd.rcd hd.root (u := fut p x) rfl rfl rfl
  obtain ⟨-, ρ, hρ, hq⟩ := Lst.probe_at hc' hT hF hj hgap (hP s j · hj hgap) hvis
  rw [hrd] at hq
  have hacc := Ljr.acc_of hF hj hgap hvis fun he => by
    have h1 := hexc s j _ hj he
    rw [hrd, ← hy, hz] at h1
    exact N7_3Fin.realPt_not_half z h1
  have hf := hd.root.foot
  have hc0 : 0 < c' := one_pos.trans hc'
  have hκ : 0 < 1 - 1 / c' := sub_pos.2 ((div_lt_one hc0).2 hc')
  set δ := min (ρ * (1 - 1 / c') / 4) (min (y - (j - 1)) ((j - y) / 2)) with hδd
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith [hyj.1]) (by linarith [hyj.2, hf.2]))
  obtain ⟨q, hqm, hqr, C, G, Z, v, b, c₁, c₂, θ, hJ, hrdy, hmem⟩ := hq δ hδ
  have d1 : δ ≤ ρ * (1 - 1 / c') / 4 := min_le_left _ _
  have d3 : δ ≤ y - (j - 1) := (min_le_right _ _).trans (min_le_left _ _)
  have d4 : δ ≤ (j - y) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hRq : 0 < rad q := hρ.trans_le hqr
  have d5 : 4 * δ ≤ rad q - rad q / c' := by
    have h1 := mul_le_mul_of_nonneg_right hqr hκ.le
    have h2 : rad q * (1 - 1 / c') = rad q - rad q / c' := by ring
    linarith
  have hRc : 0 < rad q / c' := div_pos hRq hc0
  refine ⟨j, y, q - y, hj, hgap, hrdy, sub_pos.2 hqm.1, hyj.1, by linarith [hqm.2], fun ζ hζ hroot hcut => ?_⟩
  have hζq : ζ < q := by linarith [hζ.2]
  have hζy : y < ζ := hζ.1
  have hqy : (q : ℝ) < y + δ := hqm.2
  obtain ⟨R, hR1, hR2⟩ := exists_rat_btwn (show rad q / c' + 2 * δ < rad q - δ by linarith)
  have cel : ∀ {u : ℝ}, y ≤ u → u < y + δ → u ∈ Ioo (((j : ℤ) - 1 : ℤ) : ℝ) (((j : ℤ) - 1 : ℤ) + 1) := fun {u} h1 h2 => by
    push_cast; exact ⟨by linarith [hyj.1], by linarith⟩
  have habs : |(q : ℝ) - ζ| < δ := by rw [abs_of_pos (sub_pos.2 hζq)]; linarith
  have hRζ : (R : ℝ) < rad ζ := by
    have h1 := Ljr.rad_near (cel hζy.le (by linarith)) (cel hqm.1.le hqy)
    rw [abs_sub_comm] at h1
    linarith
  have hR0 : (0 : ℝ) < R := by linarith
  refine ⟨R, hR0, hRζ, fun g hN => ?_⟩
  -- the clock along the wall
  obtain ⟨c₃, hc₃, hnear⟩ := N72_4Fin.Prb.read_near hvis (sub_pos.2 hζy)
  obtain ⟨t', ht', hvis'⟩ := hacc (max v c₃) (max_lt hJ.vt hc₃)
  have hn1 := hnear t' ⟨(le_max_right _ _).trans_lt ht'.1, ht'.2.le⟩
  obtain ⟨y', -, ey'⟩ := hvis'.2
  have hr' : d.reading s t' = y' := by
    show (value ((d.walls s).run t')).re = y'
    rw [← ey']; exact Complex.ofReal_re y'
  rw [hr', hrd] at hn1
  have hy'ζ : y' < ζ := by linarith [(abs_lt.1 hn1).2]
  have hv' : t' ∈ Ioo v (φ t) := ⟨(le_max_left _ _).trans_lt ht'.1, ht'.2⟩
  obtain ⟨ω, hω⟩ := Ljr.walk_cut (N72_4Fin.flow hp).1 hU hR hc' hRq hJ (hT s j _ hrdy hmem).2.1 (r := R - δ) hζq hN.mem (hN.pts q hζq.ne') (by linarith)
    (Ljr.fld_move p _ _ s hR0 hRζ.le (by linarith) (by linarith) (by linarith) hN.fld hJ.field) hv' ey'.symm hy'ζ
  -- the receiver
  set Y := heldS (dual p.K) (wrd p s j, 0) g with hY
  set r₀ := δ with hr₀
  set R' := Lst.recv x (T p x.1) d ζ 0 r₀ with hR'
  obtain ⟨W, w1, w2, f1, f2, f3, f4, f5, f6⟩ := Ljr.recv_cut hg hp hd.rcd s (z := ζ) (r := r₀) hR0 (by linarith) hRζ.le hN.fld
  have hvb : φ t ∈ Ioo t' b := ⟨hv'.2, hJ.tb⟩
  have φct : ContinuousAt φ t := (φc t tI).continuousAt (Icc_mem_nhds htc.1 htc.2)
  have ωct : ContinuousAt (fun u => ω (φ u)) t :=
    ContinuousAt.comp (f := φ) (g := ω) ((hω.cont _ (Ioo_subset_Icc_self hvb)).continuousAt (Icc_mem_nhds hvb.1 hvb.2)) φct
  have Xat : Y.X.path.run (ω (φ t)) = realPt (y - ζ) := N5_2L.translate_injective (ζ : ℂ) (by
    refine (hω.run _ (Ioo_subset_Icc_self hvb)).trans ?_
    rw [eτ, N5_2Fin.translate_realPt, sub_add_cancel])
  have Xct : ContinuousAt (fun u => Y.X.path.run (ω (φ u))) t := ((N17_2Window.continuous_run _).continuousAt).comp ωct
  have ab : y - ζ ∈ R'.base := ⟨by show 0 - r₀ < y - ζ; linarith, by show y - ζ < 0 + r₀; linarith⟩
  have a0 : (0 : ℝ) ∈ R'.base := ⟨by show 0 - r₀ < 0; linarith, by show 0 < 0 + r₀; linarith⟩
  have ev : ∀ᶠ u in 𝓝 t, (u ∈ Ioo 0 c ∧ φ u ∈ Ioo t' b) ∧ (Y.X.path.run (ω (φ u)) ∈ closure half → Y.X.path.run (ω (φ u)) ∈ R'.rim) ∧ Y.X.path.run (ω (φ u)) ≠ pole := by
    have g1 : ∀ᶠ q' in 𝓝 (Y.X.path.run (ω (φ t))), (q' ∈ closure half → q' ∈ R'.rim) ∧ q' ≠ pole := by
      rw [Xat]; exact (N62_8Fin.rim_nhds (d := R') hδ ab).and (isOpen_ne.mem_nhds (OnePoint.coe_ne_infty _))
    exact ((eventually_mem_set.2 (Ioo_mem_nhds htc.1 htc.2)).and (φct.eventually (Ioo_mem_nhds hvb.1 hvb.2))).and (Xct.eventually g1)
  obtain ⟨η, hη, hev⟩ := Metric.eventually_nhds_iff_ball.1 ev
  set l := t - η / 2 with hl
  set r := t + η / 2 with hr
  have hlt : l < t := by rw [hl]; linarith
  have htr : t < r := by rw [hr]; linarith
  have hI : ∀ u ∈ Icc l r, u ∈ ball t η := fun u hu => by
    rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have k1 : ∀ u ∈ Icc l r, u ∈ Ioo 0 c := fun u hu => (hev u (hI u hu)).1.1
  have k1' : ∀ u ∈ Icc l r, u ∈ Icc 0 c := fun u hu => Ioo_subset_Icc_self (k1 u hu)
  have k2 : ∀ u ∈ Icc l r, φ u ∈ Icc t' b := fun u hu => Ioo_subset_Icc_self (hev u (hI u hu)).1.2
  have k3 : ∀ u ∈ Icc l r, translate (ζ : ℂ) (Y.X.path.run (ω (φ u))) = (d.walls s).run (φ u) := fun u hu => hω.run _ (k2 u hu)
  have k4 : ∀ u ∈ Icc l r, Y.X.path.run (ω (φ u)) ∈ closure half := fun u hu =>
    (hU.good _ hN.mem).1.upper ⟨_, Ioo_subset_Icc_self (hω.maps (k2 u hu)), rfl⟩
  obtain ⟨ν, ν1, ν2, ν3, ν4⟩ := Lst.old_clock hg hd.rcd
  have bm : ∀ w ∈ R'.base, w + ζ - j ∈ Ioo (-1 : ℝ) 0 := fun w hw => by
    have h1 : 0 - r₀ < w := hw.1
    have h2 : w < 0 + r₀ := hw.2
    constructor <;> linarith
  have hop : ∀ (s' : Side), OpenReading Y.w s' (R'.base ∩ s'.ray) (s'.select (wgt p s j) (-2 - wgt p s j)) := fun s' => by
    refine ⟨?_, ?_, inter_subset_right, fun w hw => N3_2.cum_adjacent_side _ _ _ (abs_nonneg _)⟩
    all_goals
      cases s'
      · have e1 : R'.base ∩ Side.left.ray = Ioo (0 - r₀) 0 := by
          ext w
          constructor
          · rintro ⟨h1, h2⟩
            have h2 : 0 < (-1 : ℝ) * w := h2
            exact ⟨h1.1, by linarith⟩
          · intro h
            exact ⟨⟨h.1, by show w < 0 + r₀; linarith [h.2]⟩, by show 0 < (-1 : ℝ) * w; linarith [h.2]⟩
        rw [e1]
        first | exact isOpen_Ioo | exact isConnected_Ioo (by linarith)
      · have e1 : R'.base ∩ Side.right.ray = Ioo 0 (0 + r₀) := by
          ext w
          constructor
          · rintro ⟨h1, h2⟩
            have h2 : 0 < (1 : ℝ) * w := h2
            exact ⟨by linarith, h1.2⟩
          · intro h
            exact ⟨⟨by show 0 - r₀ < w; linarith [h.1], h.2⟩, by show 0 < (1 : ℝ) * w; linarith [h.1]⟩
        rw [e1]
        first | exact isOpen_Ioo | exact isConnected_Ioo (by linarith)
  have hold : ∀ w ∈ R'.base, (d.old .right).run (ν (w + ζ - j)) = d.embed (realPt (w + ζ - j)) := fun w hw => (ν4 _ (bm w hw)).symm
  refine ⟨R', wgt p s j, W, l, r, fun u => ω (φ u), fun w => ν (w + ζ - j), ?_⟩
  refine
    { ctr := rfl
      rad := hδ
      low := ?_
      fwd := hop .left
      back := hop .right
      cont := f1
      inj := f2
      diff := f3
      lift := f4
      up := w1
      proj := w2
      into := f5
      fld := f6
      time := ⟨(k1 l ⟨le_rfl, (hlt.trans htr).le⟩).1, hlt, htr, (k1 r ⟨(hlt.trans htr).le, le_rfl⟩).2.trans hc.2⟩
      clk := hω.cont.comp (φc.mono k1') k2
      mono := fun u hu u' hu' h => hω.mono (k2 u hu) (k2 u' hu') (φm (k1' u hu) (k1' u' hu') h)
      maps := fun u hu => hω.maps (k2 u hu)
      at_ := ⟨y - ζ, ⟨ab, by show 0 < (-1 : ℝ) * (y - ζ); linarith⟩, Xat⟩
      run := fun u hu => ⟨(hev u (hI u hu)).2.1 (k4 u hu), ?_⟩
      oldc := ν1.comp (by fun_prop) bm
      oldm := fun w hw w' hw' h => ν2 (bm w' hw') (bm w hw) ?_
      oldi := fun w hw => ν3 (bm w hw)
      old := fun w hw => ?_
      root := ?_
      cut := ?_ }
  · show -2 < gap p s j / lam (dual p.K) - 2
    have := div_pos hgap (N17_1Fin.lam_pos (N72_4Fin.flow hp).1)
    linarith
  · show d.embed (translate _ _) = _
    rw [k3 u hu, φrun u (k1' u hu)]
  · have h1 : (-1 : ℝ) * w < -1 * w' := h
    linarith
  · have h1 : d.embed (translate (ζ : ℂ) (realPt w)) = d.embed (realPt ((w + ζ - j) + (j : ℕ))) := by
      rw [N5_2Fin.translate_realPt, sub_add_cancel]
    show coneProjection (d.embed (translate _ (realPt w))) = _
    rw [h1, Lst.cone_int hd.rcd, ν4 _ (bm w hw)]
  · show d.embed (translate (ζ : ℂ) (realPt 0)) ∈ half
    rw [N5_2Fin.translate_realPt, zero_add]; exact hroot
  · refine hcut _ (ν3 (bm 0 a0)) ?_
    rw [hold 0 a0, zero_add]

end IGBlueprint.Lib.N72_8Fin.Ljn
