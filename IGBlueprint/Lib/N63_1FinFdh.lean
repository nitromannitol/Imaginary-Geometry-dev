import IGBlueprint.Lib.N63_1FinCvh
import IGBlueprint.Lib.N63_1FinStg
import IGBlueprint.Lib.N63_1FinPos
import IGBlueprint.Lib.N63_1FinSit
import IGBlueprint.Lib.N6_4FinCouple
import IGBlueprint.Lib.N57_2FinFld

/-!
# Node 63.1: the launch field of an arc in the plane

`fld_host`: in the coordinates of its launch the arc of the side `s` lives in the field of the plane, read through the map `Fo d s`, at the angle of
the arm of the side `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Inp Rays Cln Every hst lst swE)
open IGBlueprint.Host (toV)
open IGBlueprint.Lib.N43_1Fin (Conf)
open IGBlueprint.Lib.N28_4Fin (plaw sd)
open IGBlueprint.Lib.N36_2Fin (prj arl)

/-- The outward map in the coordinates of the launch of the side `s`. -/
def Fo (d : Host) (s : Side) : SphereMap := outD d ∘ translate (pos (depth d) s)

theorem sh_sh {W : Window} (h : Fld W) (a b : ℝ) : shift (shift h a) b = shift h (a + b) :=
  N25_2.fld_ext fun φ => by simp only [N25_2Pin.shift_apply]; ring

theorem H_real {z : ℂ} (hz : z ∈ H) (y : ℝ) : z + (y : ℂ) ∈ H := by
  show 0 < (z + (y : ℂ)).im
  rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz

/-- **The field read through a cut and a lens.** -/
theorem fld_lift {k : ℝ} (hk : 0 < k) {l : Lens} (hv : l.valid) (hi : InjOn l.project H) (u : ℂ) {V : Window} (hV : V ≤ hWin) {P G : ℂ → ℂ} {A : ℂ → ℝ}
    (C : Conf hWin V P G A) (y : ℝ) {θ θ' : ℝ} {m n : ℤ} (hθ : π + θ - θ' = (n : ℝ) * (2 * π)) (h : PlaneField) {g : HField}
    (hg : g = pullAdd hWin P (fun v => -chi k * A v) (shift (l.unsigned k u (shift h (m * period k))) (π * chi k))) :
    ∃ arg, Lift H (fun z => prj l u (P (z + (y : ℂ)))) arg ∧
      moveField hWin y 0 (shift g (θ * chi k)) = coordField hWin (fun z => prj l u (P (z + (y : ℂ)))) arg (chi k) (shift h (θ' * chi k)) := by
  obtain ⟨W, -, D⟩ := N36_2Fin.lens_conf hv hi u
  have hPm : MapsTo P H H := fun z hz => hV (C.bij.mapsTo hz)
  have hTm : MapsTo (fun z : ℂ => z + (y : ℂ)) H H := fun z hz => H_real hz y
  have hTd : DifferentiableOn ℂ (fun z : ℂ => z + (y : ℂ)) H := differentiableOn_id.add_const _
  have hTi : InjOn (fun z : ℂ => z + (y : ℂ)) H := fun a _ b _ e => add_right_cancel e
  have hTl : Lift H (fun z : ℂ => z + (y : ℂ)) fun _ => 0 := ⟨continuousOn_const, fun z _ => by
    have : deriv (fun z : ℂ => z + (y : ℂ)) z = 1 := by simp
    rw [this]; exact ⟨one_ne_zero, by simp [cis]⟩⟩
  have hPl : Lift H P A := ⟨C.acont, C.arg⟩
  have hDl : Lift H (prj l u) (arl l) := ⟨D.acont, D.arg⟩
  have h1 := N6_4Fin.lift_comp N29_7Fin.H_open (D.fd) (C.fd) hPm hDl hPl
  have h2 := N6_4Fin.lift_comp N29_7Fin.H_open (D.fd.comp C.fd hPm) hTd hTm h1 hTl
  refine ⟨fun z => arl l (P (z + (y : ℂ))) + A (z + (y : ℂ)) + 0 + ((-n - m : ℤ) : ℝ) * (2 * π), ⟨h2.1.add continuousOn_const, fun z hz => ?_⟩, ?_⟩
  · have := h2.2 z hz
    refine ⟨this.1, ?_⟩
    rw [N34_5FinDsk.cis_turn]; exact this.2
  have c1 : ContinuousOn (fun ζ => -chi k * arl l ζ) (points hWin) := continuousOn_const.mul D.acont
  have c2 : ContinuousOn (fun ζ => -chi k * A ζ) (points hWin) := continuousOn_const.mul C.acont
  have c3 : ContinuousOn (fun z => -chi k * arl l (P z) + -chi k * A z) (points hWin) := (c1.comp C.fd.continuousOn hPm).add c2
  have hDi : InjOn (prj l u) (points hWin) := D.bij.injOn
  have hmt : ∀ {f : ℂ → ℂ}, MapsTo f (points hWin) (points (⊤ : Window)) := fun {f} z _ => mem_univ (f z)
  rw [hg, N36_2Fin.uns_eq hk hv hi, N21_2.pullAdd_shift_window (U := hWin) (V := hWin) C.fd C.bij.injOn hPm c2,
    N21_2.pullAdd_shift_window D.fd hDi hmt c1, N21_2.pullAdd_shift_window (U := hWin) (V := hWin) C.fd C.bij.injOn hPm c2, sh_sh, sh_sh]
  unfold moveField
  rw [N21_2.pullAdd_shift_window (U := hWin) (V := hWin) hTd hTi hTm continuousOn_const,
    N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := hWin) D.fd hDi hmt c1 C.fd C.bij.injOn hPm c2,
    N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := hWin) (D.fd.comp C.fd hPm) (hDi.comp C.bij.injOn hPm) hmt
      c3 hTd hTi hTm continuousOn_const]
  have e := PlaneTurn.pullAdd_shift (V := hWin) (U := ⊤) (f := fun z => prj l u (P (z + (y : ℂ)))) ((D.fd.comp C.fd hPm).comp hTd hTm)
    ((hDi.comp C.bij.injOn hPm).comp hTi hTm) hmt (g := fun z => -chi k * arl l (P (z + (y : ℂ))) + -chi k * A (z + (y : ℂ)) + 0)
    (g' := fun z => -chi k * (arl l (P (z + (y : ℂ))) + A (z + (y : ℂ)) + 0 + ((-n - m : ℤ) : ℝ) * (2 * π)))
    ((c3.comp hTd.continuousOn hTm).add continuousOn_const) (θ' * chi k) (-((n + m) * (2 * π)) * chi k) (fun z _ => by push_cast; ring) h
  refine Eq.trans ?_ e.symm
  refine congrArg _ ?_
  unfold period
  linear_combination (chi k) * hθ

/-- The outward map at a point of the open half-plane. -/
theorem outD_pt {d : Host} (hv : d.V.valid) {T₀ : ℝ≥0} (hT : 0 < T₀) {a : Stage} (ha : a ∈ StrongMarkov.GoodSt)
    (hch : EqOn (toV d) (a.zipChart T₀) (closure half)) {z : ℂ} (hz : z ∈ H) :
    outD d (pt z) = pt (prj d.V d.u ((Ji ∘ a.unzip T₀ ∘ Ji) z)) := by
  have hc : Continuous a.toDrive.realDriver := ha.2.2.1.1.comp continuous_real_toNNReal
  have h1 : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using ha.2.2.2
  have h2 := (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hc h1 T₀.coe_nonneg (Ji_map hz)).1
  show d.V.chartAt d.u (exchange (toV d (exchange (pt z)))) = _
  rw [show exchange (pt z) = pt (Ji z) from N6_3.exchange_pt (N43_5Fin.ne_zero_of_H hz), hch (subset_closure ⟨_, Ji_map hz, rfl⟩),
    (LiftedFuture.zipChart_spec ha hT).2 _ (Ji_map hz)]
  rw [show exchange (pt (a.unzip T₀ (Ji z))) = pt (Ji (a.unzip T₀ (Ji z))) from N6_3.exchange_pt (N43_5Fin.ne_zero_of_H h2)]
  exact N34_5FinPrj.chartAt_pt hv _ (Ji_map h2)

/-- **The launch field of an arc in the plane.** -/
theorem fld_host (I : Inp) : Every fun d => ∀ s, ∃ arg, Lift H (localCoord (Fo d s)) arg ∧
    Fs d.K (depth d) s (field d) = coordField hWin (localCoord (Fo d s)) arg (chi (dual d.K)) (shift d.b.h (s.opp.θ * chi (dual d.K))) := by
  intro K z L R hK hR
  have hk := dual_flow hK
  have hv := (I.h483 K hK).1
  filter_upwards [N50_2Fin.mk_ae I K z L R hK hR, N50_2Fin.siteStep I K z L R hK hR, N50_2Fin.blo_ae I K z L R hK hR, sitStep I K z L R hK hR,
    ae_all_iff.2 fun j => N50_2Fin.low_ae I hK (hR.two j) (N50_2Fin.rv_ae I hK),
    ae_all_iff.2 fun j => N50_2Fin.low_ae I hK (hR.two j) (N50_2Fin.stg_ae hK.1),
    ae_all_iff.2 fun j => N50_2Fin.low_ae I hK (hR.two j) hv] with h hM hS hB hX hV hG hf i j hc s
  obtain ⟨q, L', R', a, b, M⟩ := hM i j hc
  have S := hS i j hc
  obtain ⟨Q, θ, B⟩ := hB i j hc
  have X := hX i j hc
  have G := hG j _ S.walls S.scaled
  obtain ⟨hqV, T₀, e1, e2, e3, e4⟩ := cut_sw M hc S B G (hV j _ S.walls S.scaled) (hf j _ S.walls S.scaled).2.2.2 (N48_1Fin.dual_wide hK)
  obtain ⟨T₁, hT, e1', hch⟩ := cut_ch M hc S B G (hV j _ S.walls S.scaled) (hf j _ S.walls S.scaled).2.2.2
  obtain rfl : T₁ = T₀ := by have := e1'.symm.trans e1; exact_mod_cast this
  set d := hst K z L R h i j with hd
  have hvv : d.V.valid := S.walls.1.1
  have hpi : InjOn d.V.project H := fun p hp q hq e => by
    have h1 : d.V.chartAt d.u (pt p) = d.V.chartAt d.u (pt q) := by
      rw [N34_5FinPrj.chartAt_pt hvv _ hp, N34_5FinPrj.chartAt_pt hvv _ hq, e]
    exact OnePoint.coe_injective (X.extV.1.2.2.1.injOn ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ h1)
  have ga := G.good
  obtain ⟨V, Gi, A, hVl, C, hA⟩ := out_active (K := K) (by rw [N57_2Fin.chi_dual (by linarith [hK.1])]; ring) ga.2.2.1.1 ga.2.2.2 T₁
  have hfld : centeredOut (dual K) (field d) = pullAdd hWin (Ji ∘ (criticalStage K d.v).unzip T₁ ∘ Ji) (fun v => -chi (dual K) * A v)
      (shift (d.V.unsigned (dual K) d.u (shift h (((L j h).groundIndex : ℤ) * period (dual K)))) (π * chi (dual K))) := by
    rw [e4]
    refine (hA d.v).trans (congrArg _ ?_)
    have e5 : d.v = signedIn (dual K) (shift (d.V.unsigned (dual K) d.u (shift h (((L j h).groundIndex : ℤ) * period (dual K)))) (π * chi (dual K))) := by
      rw [← N25_6Fin.flow_r hk.1]; rfl
    rw [e5]; exact out_in K _
  obtain ⟨arg, g1, g2⟩ := fld_lift hk.1 hvv hpi d.u hVl C (pos (depth d) s) (θ := s.θ) (θ' := s.opp.θ) (m := (L j h).groundIndex)
    (n := s.select 1 0) (by cases s <;> simp [Side.θ, Side.select, Side.sign, Side.opp] <;> ring) h hfld
  have hE : EqOn (localCoord (Fo d s)) (fun z => prj d.V d.u ((Ji ∘ (criticalStage K d.v).unzip T₁ ∘ Ji) (z + (pos (depth d) s : ℂ)))) H := fun z hz => by
    show value (outD d (translate _ (pt z))) = _
    rw [show translate (pos (depth d) s : ℂ) (pt z) = pt (z + (pos (depth d) s : ℂ)) from rfl, outD_pt hvv hT ga hch (H_real hz _)]; rfl
  refine ⟨arg, N6_4Fin.lift_congr g1 hE, ?_⟩
  exact g2.trans (N14_1.pullAdd_congrOn (fun v hv => (hE hv).symm) (fun v _ => rfl) _)

end IGBlueprint.Lib.N63_1Fin
