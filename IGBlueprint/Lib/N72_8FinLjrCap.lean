import IGBlueprint.Lib.N72_8FinLstGeo
import IGBlueprint.Lib.N72_8FinLjrFld
import IGBlueprint.Lib.N72_4FinPrb
import IGBlueprint.Lib.N4_5ZF

/-!
# Node 72.8, `CutRun`: the half disc at a cut, and the contacts before a landing

`recv_cut`: the receiver of the chart `embed`, moved by `z`, on a half disc around `0` which need not lie over the open disc on its real side: on the open cap all is as in
`recv_facts`. `acc_of`: a contact which is not the end of an excursion is a limit of earlier contacts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Good shape banks T)
open IGBlueprint.Lib.N72_7Fin IGBlueprint.Lib.N72_7Fin.Fnr
open IGBlueprint.Lib.N72_4Fin (rad fut gap Fut crc crc_diff crc_inj_ball crc_H excursionRecord)
open Goi (plane)
open QuantumZipper (H Hbar)
open Lst (recv tw tw_lift fm_diff fm_H emb_cont rim_sub cap_pts win_pts pfl rad_lt fld_eq crc_om em_ne)

variable {p : ConeProfile} {x : DiskPair} {d : IGBlueprint.ConeCollision}

/-- The projection in the chart of a probe. -/
theorem proj_fm {W : Angle} {T : ℝ≥0} (g : N23_1Fin.AllGen W) {y : ℂ} (h : y ∈ H) : localCoord coneProjection (Fm W T y) = radialInv W T (crc (W T) y) := by
  rw [Goi.proj_plane (fm_H g h), turn_em g h, crc_om, Complex.exp_add]
  have h2 : Complex.exp (Complex.I * (W T + 2 * π * y)) = om W T y := by
    unfold om cis; rw [← Complex.exp_add]; congr 1; ring
  have hw := om_mem (W := W) (T := T) h
  have hw0 : om W T y ≠ 0 := om_ne _
  have h7 := (lr_spec (T := T) g).2.2 _ hw
  rw [ite_eq_right hw0] at h7
  rw [h2, h7, mul_div_cancel₀ _ hw0]

theorem recv_cut (hg : Good p x.1) (hp : Fit p) (hd : d.record p x) (s : Side) {z r R : ℝ} (hR0 : 0 < R) (hr : r ≤ R) (hR : R ≤ rad z) {G : HField}
    (hG : restrictField (hCap R) G = coordField (hCap R) (fun y => y + (z : ℂ)) (fun _ => 0) (chi (dual p.K)) (pfl p (x.1.W (T p x.1)) (fut p x).2 s z)) :
    let R := recv x (T p x.1) d z 0 r
    ∃ V : Window, points V ⊆ H ∧ InjOn (localCoord coneProjection) (points V) ∧
    ContinuousOn R.F R.rim ∧ InjOn R.F R.rim ∧ DifferentiableOn ℂ (localCoord R.F) (points R.cap) ∧ Lift (points R.cap) (localCoord R.F) R.arg ∧
      MapsTo R.F (onSphere R.cap) (onSphere V) ∧ restrictField R.cap G = coordField R.cap (localCoord R.F) R.arg (chi (dual p.K)) (shift (plane p x V) (s.θ * chi (dual p.K))) := by
  intro R'
  have gW := hg.sound.gen
  have r2 : R'.rim ⊆ closure half := fun q hq => by obtain ⟨w, h1, rfl⟩ := rim_sub R' hq; exact N4_5.pt_mem_closure_half h1.1
  have m1 : MapsTo (translate (z : ℂ)) R'.rim (closure half) := fun q hq => N5_2L.translate_closure (Complex.ofReal_im z) (r2 hq)
  have hcap : ∀ w ∈ points R'.cap, w ∈ H ∧ ‖w‖ < r := fun w hw => by
    rw [cap_pts] at hw
    refine ⟨hw.1, ?_⟩
    have h1 : ‖w - ((0:ℝ) : ℂ)‖ < r := by have := hw.2; rw [mem_ball, dist_eq_norm] at this; exact this
    simpa using h1
  have hcz : ∀ w ∈ points R'.cap, w + (z : ℂ) ∈ H := fun w hw => by
    have : 0 < w.im := (hcap w hw).1
    show 0 < (w + (z : ℂ)).im
    simpa using this
  have e1 : EqOn (localCoord R'.F) (fun w => Fm x.1.W (T p x.1) (w + z)) (points R'.cap) := fun w hw => emb_val hg hd (le_of_lt (hcz w hw))
  have hop : IsOpen (points R'.cap) := R'.cap.isOpen
  have l1 := tw_lift (T := T p x.1) gW hcz
  have ld : DifferentiableOn ℂ (localCoord R'.F) (points R'.cap) := ((fm_diff gW).comp (by fun_prop) hcz).congr e1
  have g0 := gW.gen0 (T p x.1)
  have li : InjOn (fun w : ℂ => localCoord coneProjection (Fm x.1.W (T p x.1) (w + z))) (points R'.cap) := fun w hw w' hw' e => by
    have e : localCoord coneProjection (Fm x.1.W (T p x.1) (w + z)) = localCoord coneProjection (Fm x.1.W (T p x.1) (w' + z)) := e
    rw [proj_fm gW (hcz w hw), proj_fm gW (hcz w' hw')] at e
    have h1 := g0.2.2.1.injOn (crc_H (hcz w hw)) (crc_H (hcz w' hw')) e
    have mb : ∀ w ∈ points R'.cap, w + (z : ℂ) ∈ ball (z : ℂ) (1/2) := fun w hw => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
      exact (hcap w hw).2.trans_le (hr.trans (hR.trans (rad_lt z).le))
    exact add_right_cancel (crc_inj_ball _ z (mb w hw) (mb w' hw') h1)
  have ei : InjOn (localCoord R'.F) (points R'.cap) := fun w hw w' hw' e => li hw hw' (by
    show localCoord coneProjection (Fm x.1.W (T p x.1) (w + z)) = localCoord coneProjection (Fm x.1.W (T p x.1) (w' + z))
    have h1 := e1 hw
    have h2 := e1 hw'
    dsimp only at h1 h2
    rw [← h1, ← h2, e])
  have ho : IsOpen (localCoord R'.F '' points R'.cap) := QuantumZipper.CA.isOpen_image_of_injOn' hop ld ei
  have hV : points (win (localCoord R'.F '' points R'.cap)) ⊆ H := by
    rw [win_pts ho]
    rintro _ ⟨w, hw, rfl⟩
    have h1 := e1 hw
    dsimp only at h1
    rw [h1]; exact fm_H gW (hcz w hw)
  have hVi : InjOn (localCoord coneProjection) (points (win (localCoord R'.F '' points R'.cap))) := by
    rw [win_pts ho]
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ e
    have h1 := e1 hw
    have h2 := e1 hw'
    dsimp only at h1 h2
    rw [h1, h2] at e
    rw [li hw hw' e]
  refine ⟨win (localCoord R'.F '' points R'.cap), hV, hVi, (emb_cont hd).comp (N5_2.continuous_translate _).continuousOn m1, ?_, ld, ⟨l1.1, fun w hw => ?_⟩, ?_, ?_⟩
  · exact (N72_6Fin.emb_inj hg hd).comp (N5_2L.translate_injective _).injOn m1
  · rw [(e1.eventuallyEq_of_mem (hop.mem_nhds hw)).deriv_eq]; exact l1.2 w hw
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨localCoord R'.F w, by rw [win_pts ho]; exact ⟨w, hw, rfl⟩, ?_⟩
    have h1 : R'.F (pt w) ≠ pole := fun e => by
      have h2 : R'.F (pt w) = N72_3Fin.Lap.dn (N72_3Fin.Lap.em x.1.W (T p x.1) (w + z)) := emb_pt hg hd (le_of_lt (hcz w hw))
      rw [h2] at e
      unfold N72_3Fin.Lap.dn at e
      rw [N33_1Fin.exchange_pt (em_ne gW (hcz w hw))] at e
      exact OnePoint.coe_ne_infty _ e
    obtain ⟨β, e⟩ := OnePoint.ne_infty_iff_exists.1 h1
    show pt (value (R'.F (pt w))) = R'.F (pt w)
    rw [← e]; rfl
  · have hB : points R'.cap ⊆ points (hCap R) := fun w hw => by
      rw [N27_1Q3.points_hCap]
      exact ⟨(hcap w hw).1, mem_ball_zero_iff.2 ((hcap w hw).2.trans_le hr)⟩
    have hm : MapsTo (fun w : ℂ => Fm x.1.W (T p x.1) (w + z)) (points R'.cap) (points (win (localCoord R'.F '' points R'.cap))) := fun w hw => by
      rw [win_pts ho]; exact ⟨w, hw, e1 hw⟩
    have hG' := hG.trans ((fld_one p (x.1.W (T p x.1)) (fut p x).2 s (hR0.trans_le hR) hR).trans
      (N72_4Fin.Pex.fld_eq (p := p) (w := x.1.W (T p x.1)) (z := z) (s := s) hR0 (hR.trans (rad_4 z)) (fut p x).2 (period (dual p.K))).symm)
    rw [fld_eq hp gW s (hR.trans_lt (rad_lt z)) hB hV hVi hm hG']
    exact N14_1.pullAdd_congrOn e1.symm (fun _ _ => rfl) _

/-- **A contact is the end of an excursion or a limit of earlier contacts.** -/
theorem acc_of {u : DiskPair} (h : Fut p u d) {s : Side} {j : ℕ} (hj : 1 ≤ j) (hg : 0 < gap p s j) {t : ℝ} (ht : t ∈ d.trueVisits s j) (hn : ¬excursionRecord d s j t) :
    ∀ c < t, ∃ r ∈ Ioo c t, r ∈ d.trueVisits s j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc, hcv⟩ := hcon
  obtain ⟨c₀, hc₀, hc₀0, hw⟩ := N72_4Fin.Prb.window h hj hg ht
  set m := max c c₀ with hm
  have hmt : m < t := max_lt hc hc₀
  have hm0 : 0 < m := hc₀0.trans_le (le_max_right _ _)
  have ht1 := ht.1.2
  have hup : ∀ r ∈ Ioo m t, (d.walls s).run r ∈ half := fun r hr =>
    (hw r ⟨(le_max_right _ _).trans hr.1.le, hr.2.le⟩).resolve_left (hcv r ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩)
  obtain ⟨hst, hsi, hcl, -⟩ := h.root.walls s
  have hcl := hcl.trans h.root.sub
  have e0 : (d.walls s).run 0 = pole := hst
  have hK : IsCompact (Icc 0 m ∩ (d.walls s).run ⁻¹' halfᶜ) := isCompact_Icc.inter_right (N1_1.isOpen_half.isClosed_compl.preimage (N17_2Window.continuous_run _))
  obtain ⟨a, ha, hmax⟩ := hK.exists_isGreatest ⟨0, ⟨le_rfl, hm0.le⟩, by show (d.walls s).run 0 ∉ half; rw [e0]; exact N17_2Comp.pole_not_mem_half⟩
  have hat : a < t := ha.1.2.trans_lt hmt
  refine hn ⟨ht, a, hat, ⟨ha.1.1, hat.trans ht1⟩, ?_, ?_⟩
  · have h1 : ∀ r ∈ Ioo a t, (d.walls s).run r ∈ half := fun r hr => by
      rcases lt_or_ge m r with h2 | h2
      · exact hup r ⟨h2, hr.2⟩
      · by_contra h3
        exact absurd (hmax ⟨⟨ha.1.1.trans hr.1.le, h2⟩, h3⟩) (not_le.2 hr.1)
    rw [N4_5ZF.openTrace_part' (hsi.mono (Icc_subset_Icc ha.1.1 ht1.le)) hat]
    rintro _ ⟨v, hv, rfl⟩
    exact h1 _ ⟨by nlinarith [mul_pos (sub_pos.2 hat) hv.1], by nlinarith [mul_pos (sub_pos.2 hat) (sub_pos.2 hv.2)]⟩
  · rcases ha.1.1.eq_or_lt with h1 | h1
    · exact Or.inl h1.symm
    · right
      have i : a ∈ Icc (0:ℝ) 1 := ⟨h1.le, (hat.trans ht1).le⟩
      have h2 : (d.walls s).run a ≠ pole := fun e => h1.ne' (hsi i ⟨le_rfl, zero_le_one⟩ (e.trans e0.symm))
      obtain ⟨w, e⟩ := OnePoint.ne_infty_iff_exists.1 h2
      have h3 : (d.walls s).run a ∈ closure half := hcl ⟨a, i, rfl⟩
      rw [← e] at h3
      have h4 : 0 ≤ w.im := N1_1.mem_closure_half h3
      have h5 : w.im = 0 := by
        refine le_antisymm (not_lt.1 fun h6 => ha.2 ?_) h4
        rw [← e]; exact ⟨w, h6, rfl⟩
      exact ⟨w.re, by rw [← e]; exact congrArg pt (Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h5]))⟩

end IGBlueprint.Lib.N72_8Fin.Ljr
