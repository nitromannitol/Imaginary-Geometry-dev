import IGBlueprint.Lib.N57_2FinPha
import IGBlueprint.Lib.N34_5FinDskId
import IGBlueprint.Lib.N17_1FinWord

/-!
# Node 57.2: the field in a cell under the lifted chart

`coverField_eq`: the field of a cell over the cover is the signed field in the chart `gi v ∘ F` of the half-plane. `field_tr`: **the field of the
image cell is, up to a dilation, the field of the cell for the field after the cut.**
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (dh hd dh_mem hd_dh)
open IGBlueprint.Lib.N49_1Fin (Cu FF ff tot ld)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N42_1Fin (Conf)
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

variable {K : ℝ} {v : ℂ}

theorem chi_dual (hK : 0 < K) : chi (dual K) = -chi K := by
  have h1 := N17_1Fin.chi_crit hK
  have h2 := N17_1Fin.chi_eq (N17_1Fin.dual_pos' hK)
  have h3 : dual (dual K) = K := by unfold dual; field_simp
  rw [h3] at h2
  have h4 : π * (chi (dual K) + chi K) = 0 := by
    show π * (QuantumZipper.chiC (dual K) + QuantumZipper.chiC K) = 0
    rw [mul_add, h1, h2]; unfold crit; ring
  rcases mul_eq_zero.1 h4 with h | h
  · exact absurd h Real.pi_ne_zero
  · linarith

theorem H_ne {z : ℂ} (h : z ∈ H) : z ≠ 0 := N59_2Fin.ne_zero_of_H h

/-- The two covers of a point. -/
theorem coverIn_pt {z : ℂ} (hz : z ∈ H) : coverIn v (pt z) = pt (gi v z) := by
  have h0 := H_ne hz
  have e : pt z = wp (-z⁻¹) := by
    unfold wp; rw [N59_2Fin.exchange_of_ne (neg_ne_zero.2 (inv_ne_zero h0)), neg_inv_inv]
  show diskToHalf v (coverDisk v (pt z)) = _
  rw [e, cover_wp]
  exact N33_1Fin.diskToHalf_pt fun h => N33_1Fin.one_sub_ne (cq_mem (v := v) (neg_inv_mem hz)) (by unfold cq; rw [h, sub_self])

theorem coverOut_pt (hv : v ∈ H) {z : ℂ} (hz : z ∈ H) : coverOut v (pt z) = pt (-(gi v z)⁻¹) := by
  show exchange (coverIn v (pt z)) = _
  rw [coverIn_pt hz, N59_2Fin.exchange_of_ne (H_ne (gi_mem hv hz))]

theorem gi_diff (hv : v ∈ H) : DifferentiableOn ℂ (gi v) H := by
  have h1 : DifferentiableOn ℂ (dh v) D := fun z hz => (N33_1Fin.hasDerivAt_dh (N33_1Fin.one_sub_ne hz)).differentiableAt.differentiableWithinAt
  have h2 : DifferentiableOn ℂ (cq v) H := by unfold cq; fun_prop
  exact h1.comp (h2.comp N47_2FinLaw.conf_neginv.hol fun z hz => neg_inv_mem hz) fun z hz => cq_mem (neg_inv_mem hz)

/-- A chart of a cell in the half-plane which stays injective under the cover. -/
structure Cht (v : ℂ) (d : RoundCell) (F : ℂ → ℂ) : Prop where
  eq : ∀ z ∈ H, d.f (pt z) = pt (F z)
  maps : MapsTo F H H
  diff : DifferentiableOn ℂ F H
  inj : InjOn (fun z => gi v (F z)) H

theorem Cht.conf {d : RoundCell} {F : ℂ → ℂ} (h : Cht v d F) (hv : v ∈ H) : Conf fun z => gi v (F z) :=
  ⟨(gi_diff hv).comp h.diff h.maps, h.inj, fun _ hz => gi_mem hv (h.maps hz)⟩

theorem arg_contH : ContinuousOn Complex.arg H := fun z hz =>
  (Complex.continuousAt_arg (Or.inr (ne_of_gt (show 0 < z.im from hz)))).continuousWithinAt

/-- **The field of a cell over the cover.** -/
theorem coverField_eq {d : RoundCell} {F : ℂ → ℂ} (h : Cht v d F) (hv : v ∈ H) (hA : ContinuousOn (d.projected v).arg H) (g : HField) :
    d.coverField K v g = signedIn (dual K) (coordField hWin (fun z => gi v (F z)) (fun z => (d.projected v).arg z - π + 2 * (gi v (F z)).arg)
      (chi (dual K)) (-g)) := by
  have hG := h.conf hv
  have hn := N47_2FinLaw.conf_neginv
  have hG' : ContinuousOn (fun z => gi v (F z)) H := hG.hol.continuousOn
  show signedIn (dual K) (pullAdd hWin (localCoord ((d.projected v).chart v)) (fun z => -chi (dual K) * (d.projected v).arg z) (centeredOut (dual K) g)) = _
  congr 1
  have e1 : EqOn (localCoord ((d.projected v).chart v)) (fun z => -(gi v (F z))⁻¹) H := fun z hz => by
    show value (coverOut v (d.f (pt z))) = _
    rw [h.eq z hz, coverOut_pt hv (h.maps hz)]; rfl
  have e2 : pullAdd hWin (localCoord ((d.projected v).chart v)) (fun z => -chi (dual K) * (d.projected v).arg z) (centeredOut (dual K) g) =
      pullAdd hWin (fun z => -(gi v (F z))⁻¹) (fun z => -chi (dual K) * (d.projected v).arg z) (centeredOut (dual K) g) :=
    N14_1.pullAdd_congrOn e1 (fun _ _ => rfl) _
  rw [e2]
  have hc : Conf fun z => -(gi v (F z))⁻¹ := ⟨hn.hol.comp hG.hol hG.maps, fun z hz w hw e => hG.inj hz hw (inv_injective (neg_injective e)),
    fun z hz => neg_inv_mem (hG.maps hz)⟩
  have k := hn.pullAdd_comp hc (a := fun z => chi (dual K) * (2 * z.arg - π)) (b := fun z => -chi (dual K) * (d.projected v).arg z)
    (continuousOn_const.mul ((continuousOn_const.mul arg_contH).sub continuousOn_const)) (continuousOn_const.mul hA) (-g)
  refine k.trans (N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) _)
  · show -(-(gi v (F z))⁻¹)⁻¹ = _; exact neg_inv_inv _
  · show chi (dual K) * (2 * (-(gi v (F z))⁻¹).arg - π) + -chi (dual K) * (d.projected v).arg z = -chi (dual K) * _
    rw [arg_neg_inv (hG.maps hz)]; ring

/-! ### The image cell -/

/-- The lifted chart in the half-plane. -/
def pz (W : Angle) (T : ℝ≥0) (z : ℂ) : ℂ := -(ph W T (-z⁻¹))⁻¹

/-- The angle of the derivative of the lifted chart in the half-plane. -/
def sg (W : Angle) (T : ℝ≥0) (z : ℂ) : ℝ := dp W T (-z⁻¹) + 2 * ((-z⁻¹).arg - (ph W T (-z⁻¹)).arg)

theorem Ph_pt {W : Angle} (hA : AllGen W) {T : ℝ≥0} {z : ℂ} (hz : z ∈ H) : Ph W T (pt z) = pt (pz W T z) := by
  have h0 := H_ne hz
  unfold Ph
  rw [ite_eq_right (half_ne ⟨z, hz, rfl⟩), N59_2Fin.wc_pt h0]
  have h1 : ph W T (-z⁻¹) ∈ H := ph_pos hA (neg_inv_mem hz)
  unfold wp
  rw [N59_2Fin.exchange_of_ne (H_ne h1)]; rfl

theorem pz_mem {W : Angle} (hA : AllGen W) {T : ℝ≥0} {z : ℂ} (hz : z ∈ H) : pz W T z ∈ H := neg_inv_mem (ph_pos hA (neg_inv_mem hz))

theorem pz_diff {W : Angle} (hA : AllGen W) {T : ℝ≥0} : DifferentiableOn ℂ (pz W T) H :=
  N47_2FinLaw.conf_neginv.hol.comp ((ph_diff hA).comp N47_2FinLaw.conf_neginv.hol fun _ hz => neg_inv_mem hz) fun _ hz => ph_pos hA (neg_inv_mem hz)

/-- **The phase**, in the half-plane. -/
theorem phase' {c : OneCut} (hc : Cu c) (hA : AllGen c.r.W) (h0 : c.r.W 0 = 2 * c.u.arg) {z : ℂ} (hz : z ∈ H) :
    sg c.r.W c.t z + Bv c.u (pz c.r.W c.t z) = Bv c.v z + tot c (gi c.v z) := by
  have := phase hc hA h0 (neg_inv_mem hz)
  rw [neg_inv_inv] at this
  exact this

/-- **The field of the image cell.** -/
theorem field_tr (hK : 0 < K) {c : OneCut} (hc : Cu c) (hA : AllGen c.r.W) (h0 : c.r.W 0 = 2 * c.u.arg) {d d' : RoundCell} {F' : ℂ → ℂ} (h' : Cht c.v d' F')
    {a : ℝ} (ha : 0 < a) (hf : ∀ z ∈ H, d.f (pt z) = Ph c.r.W c.t (d'.f (pt (a * z)))) {θ : ℂ → ℝ}
    (hθ' : ∀ z ∈ H, (d'.projected c.v).arg z = θ z + coverArgument (F' z)) (hA' : ContinuousOn (d'.projected c.v).arg H)
    (hθ : ∀ z ∈ H, (d.projected c.u).arg z = θ (a * z) + sg c.r.W c.t (F' (a * z)) + coverArgument (pz c.r.W c.t (F' (a * z)))) :
    Cht c.u d (fun z => pz c.r.W c.t (F' (a * z))) ∧ ContinuousOn (d.projected c.u).arg H ∧
      ∀ g, d.coverField K c.u g = dilField (inv_pos.2 (inv_pos.2 ha)) (d'.coverField K c.v (c.field K g)) := by
  have hv' := hc.v_mem
  have hD := N47_2FinLaw.conf_dil ha
  have hGe : ∀ z ∈ H, gi c.u (pz c.r.W c.t (F' z)) = ff c (gi c.v (F' z)) := fun z hz => (ff_gi hc hA h0 (h'.maps hz)).symm
  have hG' := h'.conf hv'
  have hff : Conf (ff c) := ⟨hc.ff_diff, hc.ff_inj, fun z hz => hc.ff_mem hz⟩
  have hC0 : Conf fun z => ff c (gi c.v (F' z)) :=
    ⟨hff.hol.comp hG'.hol hG'.maps, fun z hz w hw e => hG'.inj hz hw (hff.inj (hG'.maps hz) (hG'.maps hw) e), fun z hz => hff.maps (hG'.maps hz)⟩
  have hch : Cht c.u d (fun z => pz c.r.W c.t (F' (a * z))) := by
    refine ⟨fun z hz => ?_, fun z hz => pz_mem hA (h'.maps (hD.maps hz)), (pz_diff hA).comp (h'.diff.comp hD.hol hD.maps) fun z hz => h'.maps (hD.maps hz),
      fun z hz w hw e => ?_⟩
    · rw [hf z hz, h'.eq _ (hD.maps hz), Ph_pt hA (h'.maps (hD.maps hz))]
    · simp only at e
      rw [hGe _ (hD.maps hz), hGe _ (hD.maps hw)] at e
      exact hD.inj hz hw (hC0.inj (hD.maps hz) (hD.maps hw) e)
  -- the total angle before the dilation
  set A₀ : ℂ → ℝ := fun z => tot c (gi c.v (F' z)) + ((d'.projected c.v).arg z - π + 2 * (gi c.v (F' z)).arg) with hA₀
  have hA₀c : ContinuousOn A₀ H := (hc.tot_cont.comp hG'.hol.continuousOn hG'.maps).add
    ((hA'.sub continuousOn_const).add (continuousOn_const.mul (arg_contH.comp hG'.hol.continuousOn hG'.maps)))
  have hk : ∀ z ∈ H, (d.projected c.u).arg z - π + 2 * (gi c.u (pz c.r.W c.t (F' (a * z)))).arg = A₀ (a * z) := fun z hz => by
    have h1 := phase' hc hA h0 (h'.maps (hD.maps hz))
    have h2 := hθ' _ (hD.maps hz)
    unfold Bv at h1
    rw [hθ z hz, hA₀]
    simp only
    rw [h2]
    linarith
  have hcont : ContinuousOn (d.projected c.u).arg H := by
    have h1 : ContinuousOn (fun z => A₀ (a * z) + π - 2 * (gi c.u (pz c.r.W c.t (F' (a * z)))).arg) H :=
      ((hA₀c.comp hD.hol.continuousOn hD.maps).add continuousOn_const).sub (continuousOn_const.mul (arg_contH.comp (hch.conf hc.u).hol.continuousOn (hch.conf hc.u).maps))
    exact h1.congr fun z hz => by have := hk z hz; simp only; linarith
  refine ⟨hch, hcont, fun g => ?_⟩
  rw [coverField_eq hch hc.u hcont, coverField_eq h' hv' hA']
  -- the field after the cut
  have e1 : coordField hWin (fun z => gi c.v (F' z)) (fun z => (d'.projected c.v).arg z - π + 2 * (gi c.v (F' z)).arg) (chi (dual K)) (-(c.field K g)) =
      coordField hWin (fun z => ff c (gi c.v (F' z))) A₀ (chi (dual K)) (-g) := by
    have e2 : -(c.field K g) = pullAdd hWin (ff c) (fun z => -chi (dual K) * tot c z) (-g) := by
      have hb : ContinuousOn (fun z => -chi (dual K) * tot c z) H := continuousOn_const.mul hc.tot_cont
      rw [hc.field_eq K g, N34_5FinDsk.pull_neg hff.hol hff.inj hff.maps hb]
      congr 2
      funext z
      rw [chi_dual hK]; ring
    unfold coordField
    rw [e2]
    refine (hff.pullAdd_comp hG' (continuousOn_const.mul hc.tot_cont) (continuousOn_const.mul ((hA'.sub continuousOn_const).add
      (continuousOn_const.mul (arg_contH.comp hG'.hol.continuousOn hG'.maps)))) (-g)).trans (N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => ?_) _)
    exact (mul_add _ _ _).symm
  rw [e1]
  have ha' : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hF1 : Conf fun z => gi c.u (pz c.r.W c.t (F' (a * z))) := hch.conf hc.u
  have hA1 : ContinuousOn (fun z => (d.projected c.u).arg z - π + 2 * (gi c.u (pz c.r.W c.t (F' (a * z)))).arg) H :=
    (hA₀c.comp hD.hol.continuousOn hD.maps).congr hk
  rw [N47_2FinLaw.act_dil (k := dual K) hF1 hA1 (inv_pos.2 ha)]
  congr 2
  have hD' := N47_2FinLaw.conf_dil (inv_pos.2 ha)
  refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) _
  · show gi c.u (pz c.r.W c.t (F' (a * (((a⁻¹ : ℝ) : ℂ) * z)))) = _
    have h2 : (a:ℂ) * (((a⁻¹ : ℝ) : ℂ) * z) = z := by push_cast; field_simp
    rw [h2, hGe z hz]
  · have h1 := hD'.maps hz
    have h2 : (a:ℂ) * (((a⁻¹ : ℝ) : ℂ) * z) = z := by push_cast; field_simp
    have h3 := hk _ h1
    rw [h2] at h3
    show -chi (dual K) * ((d.projected c.u).arg _ - π + 2 * (gi c.u (pz c.r.W c.t (F' (a * (((a⁻¹ : ℝ) : ℂ) * z))))).arg) = -chi (dual K) * _
    rw [h2, h3]

end IGBlueprint.Lib.N57_2Fin
