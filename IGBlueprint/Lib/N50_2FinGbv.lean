import IGBlueprint.Lib.N50_2FinGbu

/-!
# Node 50.2, `LaterStep`: the field of a cell over a late lens

`late_low`: the lower field of the late lens is the field of the target in the coordinate of the cell. `late_field`: so the field of the dilated cell is the
dilated lower field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (clH_half gi coverIn_pt coverOut_pt gi_mem gi_diff neg_inv_mem neg_inv_inv arg_neg_inv arg_contH H_ne)
open IGBlueprint.Lib.N47_2FinLaw (cl_iff isOpen_H convex_H conf_neginv conf_dil act_dil)
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N47_4Fin (dg)
open InteractingSLE.Sec7.Lemma725RefFull (dilField dilField_inv_dilField)

variable {d : Host} {Z : BankPair} {Φ : SphereMap} {ζ : ℂ → ℂ} {j : ℤ} {T : Chamber} {l : Lens} {τ : ℂ → ℂ → ℝ}

/-- The projection of the chart of the late lens. -/
theorem late_proj (hc : d.clean) (S : Site d) (h : Late d T Φ ζ j l) (hG : Gst Z (pth d) T (Φ ∘ l.chart)) {z : ℂ} (hz : z ∈ H) :
    d.C.project (gi d.q (localCoord (Φ ∘ l.chart) z)) + d.z = l.project z + d.u := by
  have hv := hG.mapsH hz
  refine OnePoint.coe_injective ?_
  show pt (d.C.project (gi d.q (localCoord (Φ ∘ l.chart) z)) + d.z) = pt (l.project z + d.u)
  rw [← N34_5FinPrj.chartAt_pt hc.2.1.1.1 d.z (gi_mem S.q_mem hv), ← N34_5FinPrj.chartAt_pt h.wal.1.1.1 d.u hz,
    ← h.lies (clH_half (subset_closure hz))]
  show _ = d.inC (coverIn d.q ((Φ ∘ l.chart) (pt z)))
  rw [← hG.val (subset_closure hz), coverIn_pt hv]; rfl

theorem sig_out (k : ℝ) (g : HField) : signedIn k (centeredOut k g) = g := by
  rw [N42_3Fin.signedIn_eq]; exact N47_2Fin.ret_out k g

/-- **The lower field of the late lens.** -/
theorem late_low (hK : narrow d.K) (hc : d.clean) (S : Site d) (h : Late d T Φ ζ j l) (hG : Gst Z (pth d) T (Φ ∘ l.chart))
    (hτ : PairLift (closure H) (localCoord (Φ ∘ l.chart)) τ) (hU : InjOn (ovr d) T.U)
    (hE : ∀ z ∈ H, phs l z = Etg d (localCoord (Φ ∘ l.chart) z) + dg τ z - (ni d - nj d) * (2 * π)) :
    Conf (fun z => -(gi d.q (localCoord (Φ ∘ l.chart) z))⁻¹) ∧ ContinuousOn (fun z => dg τ z + coverArgument (localCoord (Φ ∘ l.chart) z)) H ∧
      low d l = signedIn (dual d.K) (coordField hWin (fun z => -(gi d.q (localCoord (Φ ∘ l.chart) z))⁻¹)
        (fun z => dg τ z + coverArgument (localCoord (Φ ∘ l.chart) z)) (chi (dual d.K)) (centeredOut (dual d.K) d.g)) := by
  have hk : flowing d.k := N36_2Fin.flw hK.1
  have hχ0 : chi d.k ≠ 0 := (N28_4Fin.chi_pos' hk).ne'
  have vC : d.C.valid := hc.2.1.1.1
  have iC : InjOn d.C.project H := fun x hx y hy e => by
    refine OnePoint.coe_injective (hc.2.2.2.1 (subset_closure ⟨x, hx, rfl⟩) (subset_closure ⟨y, hy, rfl⟩) ?_)
    show d.C.chartAt d.z (pt x) = d.C.chartAt d.z (pt y)
    rw [N34_5FinPrj.chartAt_pt vC _ hx, N34_5FinPrj.chartAt_pt vC _ hy, e]
  set f := localCoord (Φ ∘ l.chart) with hf
  have hJ := conf_neginv
  have hfi : InjOn f H := hG.inj.mono subset_closure
  have hfm : MapsTo f H H := fun z hz => hG.mapsH hz
  have hgd : DifferentiableOn ℂ (fun z => gi d.q (f z)) H := (gi_diff S.q_mem).comp hG.diff hfm
  have il : InjOn l.project H := fun x hx y hy e => by
    have h1 : ovr d ((Φ ∘ l.chart) (pt x)) = ovr d ((Φ ∘ l.chart) (pt y)) := by
      show (ovr d ∘ (Φ ∘ l.chart)) (pt x) = (ovr d ∘ (Φ ∘ l.chart)) (pt y)
      rw [h.lies (clH_half (subset_closure hx)), h.lies (clH_half (subset_closure hy)), N34_5FinPrj.chartAt_pt h.wal.1.1.1 _ hx,
        N34_5FinPrj.chartAt_pt h.wal.1.1.1 _ hy, e]
    have h2 := hU (hG.memU hx) (hG.memU hy) h1
    rw [← hG.val (subset_closure hx), ← hG.val (subset_closure hy)] at h2
    exact hfi hx hy (OnePoint.coe_injective h2)
  have hgi : InjOn (fun z => gi d.q (f z)) H := fun x hx y hy e => by
    refine il hx hy (add_right_cancel (b := d.u) ?_)
    have e' : gi d.q (f x) = gi d.q (f y) := e
    rw [← late_proj hc S h hG hx, ← late_proj hc S h hG hy, e']
  have F₁ := frm_lens_ex hk vC iC d.z d.b.h (ni d)
  have F₂ := frm_lower_ex hk h.wal.1.1.1 il d.u d.b.h (nj d)
  set ψ : ℂ → ℂ := fun w => gi d.q (f (-w⁻¹)) with hψ
  have mψ : MapsTo ψ H H := fun w hw => gi_mem S.q_mem (hfm (neg_inv_mem hw))
  have dψ : DifferentiableOn ℂ ψ H := hgd.comp hJ.hol hJ.maps
  have iψ : InjOn ψ H := fun x hx y hy e => hJ.inj hx hy (hgi (neg_inv_mem hx) (neg_inv_mem hy) e)
  obtain ⟨-, q2⟩ := frm_quot hχ0 F₁ F₂ dψ iψ mψ fun w hw => late_proj hc S h hG (neg_inv_mem hw)
  set a : ℂ → ℝ := fun w => coverArgument (f (-w⁻¹)) + 2 * (ψ w).arg + dg τ (-w⁻¹) - 2 * w.arg with ha
  have hb : EqOn (fun w => chi d.k * (phs l (-w⁻¹) - nj d * (2 * π) - 2 * w.arg) - chi d.k * (phs d.C (ψ w) - ni d * (2 * π))) (fun w => chi d.k * a w) H :=
    fun w hw => by
      show chi d.k * (phs l (-w⁻¹) - nj d * (2 * π) - 2 * w.arg) - chi d.k * (phs d.C (ψ w) - ni d * (2 * π)) = chi d.k * a w
      rw [hE _ (neg_inv_mem hw), ha]
      show chi d.k * (coverArgument (f (-w⁻¹)) + 2 * (ψ w).arg + phs d.C (ψ w) + dg τ (-w⁻¹) - (ni d - nj d) * (2 * π) - nj d * (2 * π) - 2 * w.arg) - _ = _
      ring
  have hAd : ContinuousOn (dg τ) H := (dg_lift hG.diff hfi (N27_3Fin.pairLift_mono hτ subset_closure)).1
  have hAc : ContinuousOn (fun z => coverArgument (f z)) H := (N59_2Fin.lift_cover S.q_mem).1.comp hG.diff.continuousOn hfm
  have ca : ContinuousOn a H := (((hAc.comp hJ.hol.continuousOn hJ.maps).add (continuousOn_const.mul (arg_contH.comp dψ.continuousOn mψ))).add
    (hAd.comp hJ.hol.continuousOn hJ.maps)).sub (continuousOn_const.mul arg_contH)
  have q3 : low d l = pullAdd hWin ψ (fun w => chi d.k * a w) d.g := q2.trans (N14_1.pullAdd_congrOn (V := hWin) (fun _ _ => rfl) hb _)
  refine ⟨⟨hJ.hol.comp hgd fun z hz => gi_mem S.q_mem (hfm hz), fun x hx y hy e => ?_, fun z hz => neg_inv_mem (gi_mem S.q_mem (hfm hz))⟩, hAd.add hAc, ?_⟩
  · exact hgi hx hy (inv_injective (neg_injective e))
  · rw [← sig_out d.k (low d l), q3, conj_out dψ iψ mψ ca d.g]
    show signedIn d.k _ = signedIn d.k _
    refine congrArg _ (N14_1.pullAdd_congrOn (V := hWin) (fun z _ => ?_) (fun z hz => ?_) _)
    · show -(gi d.q (f (-(-z⁻¹)⁻¹)))⁻¹ = _
      rw [neg_inv_inv]
    · show -chi d.k * (coverArgument (f (-(-z⁻¹)⁻¹)) + 2 * (gi d.q (f (-(-z⁻¹)⁻¹))).arg + dg τ (-(-z⁻¹)⁻¹) - 2 * (-z⁻¹).arg - 2 * z.arg +
        2 * (-(gi d.q (f (-(-z⁻¹)⁻¹)))⁻¹).arg) = -chi d.k * (dg τ z + coverArgument (f z))
      rw [neg_inv_inv, arg_neg_inv (gi_mem S.q_mem (hfm hz)), arg_neg_inv hz]; ring

/-- **The field of a dilated cell over a late lens.** -/
theorem late_field (S : Site d) (hG : Gst Z (pth d) T (Φ ∘ l.chart)) (hτ : PairLift (closure H) (localCoord (Φ ∘ l.chart)) τ)
    (hL : Conf (fun z => -(gi d.q (localCoord (Φ ∘ l.chart) z))⁻¹) ∧ ContinuousOn (fun z => dg τ z + coverArgument (localCoord (Φ ∘ l.chart) z)) H ∧
      low d l = signedIn (dual d.K) (coordField hWin (fun z => -(gi d.q (localCoord (Φ ∘ l.chart) z))⁻¹)
        (fun z => dg τ z + coverArgument (localCoord (Φ ∘ l.chart) z)) (chi (dual d.K)) (centeredOut (dual d.K) d.g)))
    {c : RoundCell} {a : ℝ} (ha : 0 < a) (hc : c.f = (Φ ∘ l.chart) ∘ dilation a) (ht : ∀ z w, c.turn z w = τ (a * z) (a * w)) :
    c.coverField d.K d.q d.g = dilField (inv_pos.2 (inv_pos.2 ha)) (low d l) := by
  obtain ⟨hM, hA, e⟩ := hL
  have hD := conf_dil ha
  set f := localCoord (Φ ∘ l.chart) with hf
  have hfi : InjOn f H := hG.inj.mono subset_closure
  have hfc : ∀ z ∈ H, c.f (pt z) = pt (f (a * z)) := fun z hz => by
    rw [hc]
    show (Φ ∘ l.chart) (pt ((a : ℂ) * z)) = _
    exact (hG.val (subset_closure (hD.maps hz))).symm
  have harg : ∀ z ∈ H, (c.projected d.q).arg z = dg τ (a * z) + coverArgument (f (a * z)) := fun z hz => by
    have hdil : Tendsto (fun w : ℂ => (a : ℂ) * w) (𝓝[≠] z) (𝓝[≠] ((a : ℂ) * z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw e1
      exact hw (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') e1)
    have l1 := (dg_tendsto hG.diff hfi (N27_3Fin.pairLift_mono hτ subset_closure) (hD.maps hz)).comp hdil
    show limUnder (𝓝[≠] z) (fun w => c.turn z w + coverArgument (localCoord c.f z)) = _
    have e1 : localCoord c.f z = f (a * z) := by show value (c.f (pt z)) = _; rw [hfc z hz]; rfl
    rw [e1]
    refine ((l1.add_const _).congr fun w => ?_).limUnder_eq
    show τ (a * z) (a * w) + _ = c.turn z w + _
    rw [ht]
  have e3 : c.coverField d.K d.q d.g = signedIn (dual d.K) (coordField hWin (fun z => -(gi d.q (f (a * z)))⁻¹)
      (fun z => dg τ (a * z) + coverArgument (f (a * z))) (chi (dual d.K)) (centeredOut (dual d.K) d.g)) := by
    show signedIn (dual d.K) (coordField hWin (localCoord ((c.projected d.q).chart d.q)) (c.projected d.q).arg (chi (dual d.K)) (centeredOut (dual d.K) d.g)) = _
    congr 1
    refine N14_1.pullAdd_congrOn (V := hWin) (fun z hz => ?_) (fun z hz => ?_) _
    · show value (coverOut d.q (c.f (pt z))) = -(gi d.q (f (a * z)))⁻¹
      rw [hfc z hz, coverOut_pt S.q_mem (hG.mapsH (hD.maps hz))]; rfl
    · show -chi (dual d.K) * _ = -chi (dual d.K) * _
      rw [harg z hz]
  have e4 : low d l = dilField (inv_pos.2 ha) (c.coverField d.K d.q d.g) := by
    rw [e3, e]
    exact act_dil hM hA ha _
  rw [e4]
  exact (dilField_inv_dilField (inv_pos.2 ha) _).symm

end IGBlueprint.Lib.N50_2Fin
