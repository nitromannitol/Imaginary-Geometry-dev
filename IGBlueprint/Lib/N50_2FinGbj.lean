import IGBlueprint.Lib.N50_2FinGbi

/-!
# Node 50.2, `LaterStep` and `InnerStep`: the field of the common disk

`disk_raw`: the field of the closing chord, read outwards, is the outward field of the target in the coordinate `Mo d F`, with an explicit argument `Aex`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (clH_half gi coverIn_pt coverOut_pt gi_mem gi_diff neg_inv_mem neg_inv_inv arg_neg_inv arg_contH H_ne)
open IGBlueprint.Lib.N47_2FinLaw (cl_iff isOpen_H convex_H conf_neginv)
open IGBlueprint.Lib.N42_1Fin (Conf)

/-- The argument of the coordinate `Mo d F`, explicitly. -/
def Aex (d : Host) (F : SphereMap) (z : ℂ) : ℝ :=
  phs d.V (Pv d z) + Apv d z + (ni d - nj d) * (2 * π) - phs d.C (gi d.q (Rch F z)) - 2 * (gi d.q (Rch F z)).arg

variable {d : Host} {F : SphereMap} {C : Chamber}

theorem Mo_conf (S : Site d) (iC : InjOn d.C.project H) (iV : InjOn (fun z => d.V.project (Pv d z) + d.u) H)
    (e : ∀ z ∈ H, d.C.project (gi d.q (Rch F z)) + d.z = d.V.project (Pv d z) + d.u) (h : Fra d F C) : Conf (Mo d F) := by
  have _ := iC
  refine ⟨conf_neginv.hol.comp ((gi_diff S.q_mem).comp h.rdiff h.rmaps) fun z hz => gi_mem S.q_mem (h.rmaps hz), fun z hz w hw e' => ?_,
    fun z hz => Mo_mem S h hz⟩
  have h1 : gi d.q (Rch F z) = gi d.q (Rch F w) := inv_injective (neg_injective e')
  refine iV hz hw ?_
  show d.V.project (Pv d z) + d.u = d.V.project (Pv d w) + d.u
  rw [← e z hz, ← e w hw, h1]

/-- **The field of the common disk, with an explicit argument.** -/
theorem disk_raw (hK : narrow d.K) (hc : d.clean) (S : Site d) (R : resolved d) (h : Fra d F C) : Conf (Mo d F) ∧ Lift H (Mo d F) (Aex d F) ∧
    ofl d = coordField hWin (Mo d F) (Aex d F) (chi (dual d.K)) (centeredOut (dual d.K) d.g) := by
  have hK0 : 0 < d.K := by linarith [hK.1]
  have hk : flowing d.k := N36_2Fin.flw hK.1
  have hχ : chi d.k = -chi d.K := N72_10Fin.chi_neg_dual hK0
  have hχ0 : chi d.k ≠ 0 := (N28_4Fin.chi_pos' hk).ne'
  have vC : d.C.valid := hc.2.1.1.1
  have vV : d.V.valid := S.walls.1.1
  have iC : InjOn d.C.project H := fun x hx y hy e => by
    refine OnePoint.coe_injective (hc.2.2.2.1 (subset_closure ⟨x, hx, rfl⟩) (subset_closure ⟨y, hy, rfl⟩) ?_)
    show d.C.chartAt d.z (pt x) = d.C.chartAt d.z (pt y)
    rw [N34_5FinPrj.chartAt_pt vC _ hx, N34_5FinPrj.chartAt_pt vC _ hy, e]
  have F₁ := frm_lens_ex hk vC iC d.z d.b.h (ni d)
  have F₂ := frm_lower_ex hk vV S.inj d.u d.b.h (nj d)
  have cL := S.bdd.lift
  have F₃ := F₂.comp (S.bdd.conf.1) S.bdd.conf.2.injOn (fun w hw => N48_2Fin.Fc_mem S.bdd hw) (b := fun z => -chi d.K * N48_2Fin.Ac (cut d) z)
    ⟨continuousOn_const.mul cL.1, fun z hz => ⟨_, cL.2 z hz, by rw [hχ]⟩⟩
  have hW : ∀ w : ℂ, HasDerivAt (fun w : ℂ => w + (driver d : ℂ)) 1 w := fun w => (hasDerivAt_id w).add_const _
  have mW : MapsTo (fun w : ℂ => w + (driver d : ℂ)) H H := fun w hw => by
    show 0 < (w + (driver d : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw
  have F₄ := F₃.comp (ψ := fun w : ℂ => w + (driver d : ℂ)) (b := fun _ => 0)
    (fun w _ => (hW w).differentiableAt.differentiableWithinAt) (add_left_injective _).injOn mW
    ⟨continuousOn_const, fun z _ => ⟨0, by rw [(hW z).deriv]; exact ⟨one_ne_zero, by simp [cis]⟩, by simp⟩⟩
  -- the field of the closing chord and the field of the upper disk
  have G₂ : Frm (chi d.k) ((((fun w => d.V.project w + d.u) ∘ fun w => -w⁻¹) ∘ N48_2Fin.Fc (cut d)) ∘ fun w => w + (driver d : ℂ)) _ (-d.b.h) (field d) := F₄
  have G₁ : Frm (chi d.k) (fun w => d.C.project w + d.z) _ (-d.b.h) d.g := F₁
  have hJ := conf_neginv
  -- the map in the inner coordinate
  set ψ : ℂ → ℂ := fun w => gi d.q (Rch F (-w⁻¹)) with hψd
  have key : ∀ w ∈ H, d.C.project (ψ w) + d.z = d.V.project (-(N48_2Fin.Fc (cut d) (w + (driver d : ℂ)))⁻¹) + d.u := fun w hw => by
    have := proj_eq hc S R h (neg_inv_mem hw)
    unfold Pv at this
    rw [neg_inv_inv] at this
    exact this
  have mψ : MapsTo ψ H H := fun w hw => gi_mem S.q_mem (h.rmaps (neg_inv_mem hw))
  have dψ : DifferentiableOn ℂ ψ H := (gi_diff S.q_mem).comp (h.rdiff.comp hJ.hol hJ.maps) fun w hw => h.rmaps (neg_inv_mem hw)
  have iψ : InjOn ψ H := fun x hx y hy e => G₂.2.1 hx hy (by
    show d.V.project (-(N48_2Fin.Fc (cut d) (x + (driver d : ℂ)))⁻¹) + d.u = d.V.project (-(N48_2Fin.Fc (cut d) (y + (driver d : ℂ)))⁻¹) + d.u
    rw [← key x hx, ← key y hy, e])
  obtain ⟨-, q2⟩ := frm_quot hχ0 G₁ G₂ dψ iψ mψ key
  have hMc : Conf (Mo d F) := by
    refine Mo_conf S iC (fun x hx y hy e => ?_) (fun z hz => proj_eq hc S R h hz) h
    have h1 := G₂.2.1 (neg_inv_mem hx) (neg_inv_mem hy) e
    exact inv_injective (neg_injective h1)
  -- the arguments of the two inversions
  have hAe : ∀ z ∈ H, Aex d F z = (phs d.V (-(N48_2Fin.Fc (cut d) (-z⁻¹ + (driver d : ℂ)))⁻¹) - nj d * (2 * π) -
      2 * (N48_2Fin.Fc (cut d) (-z⁻¹ + (driver d : ℂ))).arg + N48_2Fin.Ac (cut d) (-z⁻¹ + (driver d : ℂ)) - 2 * z.arg) -
      (phs d.C (gi d.q (Rch F z)) - ni d * (2 * π) - 2 * (Mo d F z).arg) := fun z hz => by
    have h1 : (Mo d F z).arg = π - (gi d.q (Rch F z)).arg := arg_neg_inv (gi_mem S.q_mem (h.rmaps hz))
    have h2 : (Pv d z).arg = π - (N48_2Fin.Fc (cut d) (-z⁻¹ + (driver d : ℂ))).arg := arg_neg_inv (N48_2Fin.Fc_mem S.bdd (mW (neg_inv_mem hz)))
    unfold Aex Apv
    rw [h1, h2]; unfold Pv; ring
  refine ⟨hMc, ?_, ?_⟩
  · have c1 := (G₁.comp N7_1F.differentiableOn_J N7_1F.injOn_J N7_1F.mapsTo_J (cor_J (chi d.k) 0))
    have c2 := (G₂.comp N7_1F.differentiableOn_J N7_1F.injOn_J N7_1F.mapsTo_J (cor_J (chi d.k) 0))
    have h1 := cor_quot hχ0 c1.1 hMc.hol hMc.maps (fun z hz => by
      show d.C.project (-(Mo d F z)⁻¹) + d.z = d.V.project (-(N48_2Fin.Fc (cut d) (-z⁻¹ + (driver d : ℂ)))⁻¹) + d.u
      unfold Mo
      rw [neg_inv_inv]; exact proj_eq hc S R h hz) c1.2.2.2.1 c2.2.2.2.1
    refine ⟨h1.1.congr fun z hz => ?_, fun z hz => ?_⟩
    · rw [hAe z hz]
      show _ = (chi d.k * (phs d.V (-(N48_2Fin.Fc (cut d) (-z⁻¹ + (driver d : ℂ)))⁻¹) - nj d * (2 * π) - 2 * (N48_2Fin.Fc (cut d) (-z⁻¹ + (driver d : ℂ))).arg) +
        -chi d.K * N48_2Fin.Ac (cut d) (-z⁻¹ + (driver d : ℂ)) + 0 + chi d.k * (-2 * z.arg + ((0:ℤ):ℝ) * (2 * π)) -
        (chi d.k * (phs d.C (-(Mo d F z)⁻¹) - ni d * (2 * π)) + chi d.k * (-2 * (Mo d F z).arg + ((0:ℤ):ℝ) * (2 * π)))) / chi d.k
      rw [← hχ]
      unfold Mo
      rw [neg_inv_inv]; field_simp; push_cast; ring
    · have h2 := h1.2 z hz
      have h3 : (chi d.k * (phs d.V (-(N48_2Fin.Fc (cut d) (-z⁻¹ + (driver d : ℂ)))⁻¹) - nj d * (2 * π) - 2 * (N48_2Fin.Fc (cut d) (-z⁻¹ + (driver d : ℂ))).arg) +
        -chi d.K * N48_2Fin.Ac (cut d) (-z⁻¹ + (driver d : ℂ)) + 0 + chi d.k * (-2 * z.arg + ((0:ℤ):ℝ) * (2 * π)) -
        (chi d.k * (phs d.C (-(Mo d F z)⁻¹) - ni d * (2 * π)) + chi d.k * (-2 * (Mo d F z).arg + ((0:ℤ):ℝ) * (2 * π)))) / chi d.k = Aex d F z := by
        rw [hAe z hz, ← hχ]
        unfold Mo
        rw [neg_inv_inv]; field_simp; push_cast; ring
      rw [← h3]; exact h2
  · -- the field
    set a : ℂ → ℝ := fun w => (phs d.V (-(N48_2Fin.Fc (cut d) (w + (driver d : ℂ)))⁻¹) - nj d * (2 * π) - 2 * (N48_2Fin.Fc (cut d) (w + (driver d : ℂ))).arg) +
        N48_2Fin.Ac (cut d) (w + (driver d : ℂ)) - (phs d.C (ψ w) - ni d * (2 * π)) with had
    have hb : ∀ w, (chi d.k * (phs d.V (-(N48_2Fin.Fc (cut d) (w + (driver d : ℂ)))⁻¹) - nj d * (2 * π) - 2 * (N48_2Fin.Fc (cut d) (w + (driver d : ℂ))).arg) +
        -chi d.K * N48_2Fin.Ac (cut d) (w + (driver d : ℂ)) + 0) - chi d.k * (phs d.C (ψ w) - ni d * (2 * π)) = chi d.k * a w := fun w => by
      rw [← hχ, had]; ring
    have q3 : field d = pullAdd hWin ψ (fun w => chi d.k * a w) d.g := q2.trans (congrArg (fun b => pullAdd hWin ψ b d.g) (funext hb))
    have ca : ContinuousOn a H := by
      have h1 := (G₂.2.2.2.1.1.sub (G₁.2.2.2.1.1.comp dψ.continuousOn mψ)).div_const (chi d.k)
      refine h1.congr fun w _ => ?_
      have := hb w
      rw [eq_div_iff hχ0, mul_comm]; exact this.symm
    show centeredOut (dual d.K) (field d) = _
    rw [q3, show dual d.K = d.k from rfl, conj_out dψ iψ mψ ca d.g]
    refine N14_1.pullAdd_congrOn (V := hWin) (fun z _ => ?_) (fun z hz => ?_) _
    · show -(gi d.q (Rch F (-(-z⁻¹)⁻¹)))⁻¹ = Mo d F z
      rw [neg_inv_inv]; rfl
    · show -chi d.k * (a (-z⁻¹) - 2 * z.arg + 2 * (-(gi d.q (Rch F (-(-z⁻¹)⁻¹)))⁻¹).arg) = -chi d.k * Aex d F z
      rw [hAe z hz, had]
      show -chi d.k * ((phs d.V (-(N48_2Fin.Fc (cut d) (-z⁻¹ + (driver d : ℂ)))⁻¹) - nj d * (2 * π) - 2 * (N48_2Fin.Fc (cut d) (-z⁻¹ + (driver d : ℂ))).arg) +
        N48_2Fin.Ac (cut d) (-z⁻¹ + (driver d : ℂ)) - (phs d.C (gi d.q (Rch F (-(-z⁻¹)⁻¹))) - ni d * (2 * π)) - 2 * z.arg + 2 * (-(gi d.q (Rch F (-(-z⁻¹)⁻¹)))⁻¹).arg) = _
      rw [neg_inv_inv]; unfold Mo; ring

end IGBlueprint.Lib.N50_2Fin
