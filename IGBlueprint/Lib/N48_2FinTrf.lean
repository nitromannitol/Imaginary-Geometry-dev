import IGBlueprint.Lib.N48_2FinSwp
import IGBlueprint.Lib.N43_4FinPrC
import IGBlueprint.Lib.N36_2FinReaCht

/-!
# Node 48.2: the rays of the disk in the field of the half-plane

`iv_conf`: the chart of the half-plane as a conformal map with an argument. `read_iv`: the field of the half-plane is the plane field in this
chart. `ae_cvr`: almost surely every ray of the plane field from a mark in the window is, up to the exit from a large part of the window, the image
of the ray of the half-plane from the label of the mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N36_2Fin (prj arl stp)
open IGBlueprint.Lib.N43_1Fin (codeO ratW RatIx ratW_basis Conf ChartOk ae_chart half_greenian pullW Reads)

variable {k : ℝ} {l : Lens} {z : ℂ}

theorem j_arg {w : ℂ} (hw : w ∈ H) : HasDerivAt (fun w : ℂ => -w⁻¹) (w ^ 2)⁻¹ w ∧ ArgOf (-2 * w.arg) (w ^ 2)⁻¹ := by
  have h0 := N43_5Fin.ne_zero_of_H hw
  refine ⟨by have h1 := (hasDerivAt_inv h0).neg; rw [neg_neg] at h1; exact h1, ?_⟩
  have h1 : ArgOf (-w.arg) w⁻¹ := N27_1Fin.argOf_inv' (N27_1Fin.argOf_arg h0)
  have h2 := N27_2.arg_mul h1 h1
  rwa [show -w.arg + -w.arg = -2 * w.arg by ring, ← mul_inv, ← pow_two] at h2

/-- **The chart of the half-plane is conformal.** -/
theorem iv_conf (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) :
    ∃ V : Window, points V = points (l.window z) ∧ Conf hWin V (Iv l z) (invFunOn (Iv l z) (points hWin)) fun w => arl l (-w⁻¹) + -2 * w.arg := by
  obtain ⟨V₀, e₀, C⟩ := N36_2Fin.lens_conf hv hi z
  have hJ : BijOn (fun w : ℂ => -w⁻¹) H H := (N43_5Fin.conf_ivt conf_id).2
  have hb : BijOn (Iv l z) (points hWin) (points V₀) := C.bij.comp hJ
  have hd : DifferentiableOn ℂ (Iv l z) (points hWin) := C.fd.comp inv_diff fun w hw => inv_H hw
  obtain ⟨h1, h2⟩ := N43_1Fin.conf_of (a := fun w => arl l (-w⁻¹) + -2 * w.arg) N43_1Fin.half_sc hd hb.injOn
    ((C.acont.comp inv_diff.continuousOn fun w hw => inv_H hw).add (continuousOn_const.mul arg_cont)) fun w hw => by
      have e1 : HasDerivAt (prj l z) (deriv (prj l z) (-w⁻¹)) (-w⁻¹) :=
        ((C.fd _ (inv_H hw)).differentiableAt (hWin.isOpen.mem_nhds (inv_H hw))).hasDerivAt
      obtain ⟨e2, e3⟩ := j_arg hw
      have e4 : HasDerivAt (Iv l z) (deriv (prj l z) (-w⁻¹) * (w ^ 2)⁻¹) w := e1.comp w e2
      rw [e4.deriv]
      exact N27_2.arg_mul (C.arg _ (inv_H hw)) e3
  exact ⟨_, by rw [h1, hb.image_eq, e₀], h2⟩

/-- **The field of the half-plane in the chart.** -/
theorem read_iv (hk : 0 < k) (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) (s : PlaneField) {V : Window} {G : ℂ → ℂ}
    (C : Conf hWin V (Iv l z) G fun w => arl l (-w⁻¹) + -2 * w.arg) :
    -signedIn k (l.unsigned k z s) = pullAdd hWin (Iv l z) (fun w => -chi k * (arl l (-w⁻¹) + -2 * w.arg)) (shift s (-(chi k * π))) := by
  have hpi : InjOn (prj l z) H := fun ζ hζ ζ' hζ' he => hi hζ hζ' (add_right_cancel he)
  have hal : ContinuousOn (fun ζ => -chi k * arl l ζ) H := continuousOn_const.mul (prj_lift (z := z) hv).1
  have harg : ContinuousOn (fun w : ℂ => chi k * (π - 2 * w.arg)) H := continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul arg_cont))
  have hsh : ContinuousOn (fun w => -chi k * (arl l (-w⁻¹) + -2 * w.arg)) H := continuousOn_const.mul C.acont
  have h1 : signedIn k (l.unsigned k z s) = pullAdd hWin (Iv l z) (fun w => -(-chi k * arl l (-w⁻¹)) + chi k * (π - 2 * w.arg)) (-s) := by
    show pullAdd hWin (fun z => -z⁻¹) (fun z => chi k * (π - 2 * z.arg)) (-(l.unsigned k z s)) = _
    rw [N36_2Fin.uns_eq hk hv hi, pull_neg (prj_diff hv) hpi (fun _ _ => mem_univ _) hal]
    exact N4_6FieldCompose.pullAdd_comp (U := (⊤ : Window)) (prj_diff hv) hpi (fun _ _ => mem_univ _) hal.neg inv_diff inv_inj (fun w hw => inv_H hw) harg _
  have h2 : signedIn k (l.unsigned k z s) = pullAdd hWin (Iv l z) (fun w => -(-chi k * (arl l (-w⁻¹) + -2 * w.arg) + -(chi k * π))) (-s) := by
    rw [h1]; congr 1; funext w; ring
  have h3 := pull_neg (U := (⊤ : Window)) (β := fun w => -chi k * (arl l (-w⁻¹) + -2 * w.arg) + -(chi k * π)) C.fd C.bij.injOn (fun _ _ => mem_univ _)
    (hsh.add continuousOn_const) s
  have h4 := PlaneTurn.pullAdd_shift (U := (⊤ : Window)) (V := hWin) C.fd C.bij.injOn (fun _ _ => mem_univ _)
    (g := fun w => -chi k * (arl l (-w⁻¹) + -2 * w.arg) + -(chi k * π)) (g' := fun w => -chi k * (arl l (-w⁻¹) + -2 * w.arg))
    (hsh.add continuousOn_const) (-(chi k * π)) (-(chi k * π)) (fun w _ => (add_sub_cancel_right _ _).symm) s
  rw [h2, ← h3, neg_neg, h4, sub_self]
  exact N25_2.fld_ext fun φ => by rw [N25_2Pin.shift_apply]; ring

/-- The image of a ray of the half-plane is a ray of the plane, up to the exit from a large part of the window. -/
def Cvr (k θ : ℝ) (b : Steps) (l : Lens) (z : ℂ) (g : HField) (e : PlaneRay) (v : ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → IsConnected K → v ∈ K → K ⊆ points (l.window z) → ∀ ℓ ∈ H, Iv l z ℓ = v →
    ∃ (W : Window) (c : Curve) (n : ℕ) (C : Set ℂ), K ⊆ points W ∧ IsCompact (closure (points W)) ∧ IsCompact C ∧ C ⊆ H ∧ c.trace ⊆ pt '' C ∧
      c.map (atInfinity (Iv l z)) = stp e W v ∧ c.Prefix (Ray.geometry hWin ℓ (halfRay k θ b ℓ g) n)

/-- **The rays of the disk are rays of the half-plane.** -/
theorem ae_cvr (hk : flowing k) {b : Steps} (hb : b.valid) (hv : l.valid) (hi : InjOn l.project H) (z : ℂ) (θ : ℝ) (q : ℕ → ℂ) :
    ∀ᵐ g ∂b.law, ∀ s : PlaneField, g = -signedIn k (l.unsigned k z s) → ∀ E : ℕ → PlaneRay,
      (∀ a (j : RatIx univ), q a ∈ points (ratW univ j).1 → codeO (sd k) (q a) (θ * (sd k).σ) (ratW univ j).1 (ratW univ j).2
        (restrictField (ratW univ j).2 (shift s (-(chi k * π)))) = stp (E a) (ratW univ j).1 (q a)) →
      ∀ a, Cvr k θ b l z g (E a) (q a) := by
  obtain ⟨V, hVe, C⟩ := iv_conf hv hi z
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  set G := invFunOn (Iv l z) (points hWin) with hG
  have hw := ratW_basis (univ : Set ℂ)
  have hHm : Harmonic (points hWin) b.mean := (N25_6Fin.mean_spec hb).1
  have f1 := ae_chart hk (N36_2Fin.exists_version hk) C hHG hHt hHc le_rfl hHm θ hw (subset_univ _) (q := q) (e := id)
  have hB := C.pull_basis hw (subset_univ (points V))
  have f2 : ∀ᵐ g ∂b.law, ∀ a, q a ∈ points V → N28_2Fin.Fine (around hWin (G (q a))) (halfRay k θ b (G (q a)) g) ∧
      N25_1Fin.Rg (sd k) (around hWin (G (q a))) (halfRay k θ b (G (q a)) g) ∧
      ∀ i : {l // closure (points (ratW (univ : Set ℂ) l).2) ⊆ points V}, G (q a) ∈ points (pullW G (ratW univ) (points V) i).1 →
        Reads hWin (G (q a)) (halfRay k θ b (G (q a)) g) (pullW G (ratW univ) (points V) i).1
          (codeO (sd k) (G (q a)) (θ * (sd k).σ) (pullW G (ratW univ) (points V) i).1 (pullW G (ratW univ) (points V) i).2
            (restrictField (pullW G (ratW univ) (points V) i).2 g)) := by
    refine ae_all_iff.2 fun a => ?_
    by_cases ha : q a ∈ points V
    · have hu : G (q a) ∈ H := C.gmaps ha
      filter_upwards [N43_2Fin.ae_fine_half (θ := θ) hk hb hu, N43_2Fin.ae_rg_half (θ := θ) hk hb hu, N43_4Fin.ae_reads (θ := θ) hk hb hu hB.pair]
        with g g1 g2 g3 _
      exact ⟨g1, g2, g3⟩
    · exact ae_of_all _ fun _ h => absurd h ha
  have f1' : ∀ᵐ g ∂b.law, _ := f1
  filter_upwards [f1', f2] with g g1 g2 s hs E hE a K hK hKc haK hKV ℓ hℓ hℓe
  rw [← hVe] at hKV
  have hav : q a ∈ points V := hKV haK
  have hGa : G (q a) = ℓ := by rw [← hℓe]; exact C.inv.1 hℓ
  obtain ⟨g3, g4, g5⟩ := g2 a hav
  have hch := g1 ⊤ (shift s (-(chi k * π))) le_top fun O _ hO => by
    rw [hs, read_iv hk.1 hv hi z s C]
    exact N36_2Fin.restrict_pull C (subset_closure.trans hO) (-chi k) _
  obtain ⟨j, j1, j2⟩ := hw.ex K (points V) hK hKc V.isOpen hKV (subset_univ _)
  let j' : {l // closure (points (ratW (univ : Set ℂ) l).2) ⊆ points V} := ⟨j, j2⟩
  have haj : q a ∈ points (ratW univ j).1 := j1 haK
  have hP := hw.pair j
  have hPi := hB.pair j'
  have s1 : points (ratW univ j).1 ⊆ points V := (subset_closure.trans hP.ins.2).trans (subset_closure.trans j2)
  have hz : G (q a) ∈ points (pullW G (ratW univ) (points V) j').1 := by
    show _ ∈ points (N43_1Fin.imW G (ratW univ j).1)
    rw [C.homeo.symm.points_imW s1]; exact ⟨_, haj, rfl⟩
  obtain ⟨n, hn⟩ := (g5 j' hz).geometry g4
  rw [hGa] at hn
  refine ⟨(ratW univ j).1, _, n, closure (points (pullW G (ratW univ) (points V) j').2), j1, ?_, hPi.cpt, hPi.sub, ?_, ?_, hn⟩
  · exact hP.cpt.of_isClosed_subset isClosed_closure (closure_mono (subset_closure.trans hP.ins.2))
  · rw [← hGa]; exact hch.tr a j' haj
  · rw [← hGa]; exact (hch.eq a j' haj).trans (hE a j haj)

end IGBlueprint.Lib.N48_2Fin
