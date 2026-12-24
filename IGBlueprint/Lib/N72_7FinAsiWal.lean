import IGBlueprint.Lib.N72_7FinAsiExc
import IGBlueprint.Lib.N72_7FinCwaOrd

/-!
# Node 72.7, `AbkSid`: the wall as a function, and the disks beside it

`wa_of`: a simple curve from `pole` to `0` in the closed half-plane with positive contacts is a wall `Wa` (the contacts decrease by `contact_order`). `bank_run`: the side of a disk
runs with the wall (`N72_3Fin.Lap.bank_par` without `ordered`). `Ec.disk`: **no disk of a pair with this left wall is in the pocket of an excursion**, since the disk has the wall on
its left.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Asi

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N72_7Fin.Ccb (Lw lwl)
open IGBlueprint.Lib.N47_2Fin (mem_arc arc_split prec_iff run_mem trace_ends)
open IGBlueprint.Lib.N72_3Fin.Lap (sgn_ne sgn_sq time_cont)
open IGBlueprint.Lib.N62_7Fin (exists_clocked)

/-- The wall in the finite plane. -/
def fn (A : Curve) (t : ℝ) : ℂ := value (A.run t)

/-- The clock of the reversed curve. -/
theorem rev_run {c : Curve} (hc : c.Simple) : ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, c.rev.run (φ s) = c.run (1 - s) := by
  have hF : ContinuousOn (fun s => c.run (1 + (0 - 1) * s)) (Icc 0 1) := ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  refine ⟨φ, hφ.strict fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun e => ?_⟩, hφ.zero, hφ.one, fun s hs => ?_⟩
  · have := hc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ e
    linarith
  · refine (hφ.run s hs).trans ?_
    show c.run _ = _
    congr 1; ring

/-- **The wall.** -/
theorem wa_of {A : Curve} (hs : A.Simple) (h0 : A.start = pole) (h1 : A.finish = realPt 0) (hsub : A.trace ⊆ closure half)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ξ : ℝ, A.run t = realPt ξ → 0 < ξ) : Wa (fn A) ∧ ∀ t ∈ Ioc (0 : ℝ) 1, A.run t = pt (fn A t) := by
  have hc := N17_2Window.continuous_run A
  have hne : ∀ t ∈ Ioc (0 : ℝ) 1, A.run t ≠ pole := fun t ht e => ht.1.ne' (hs ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h0.symm))
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, A.run t = pt (fn A t) := fun t ht => (N17_2Chart.pt_value (hne t ht)).symm
  have hre : ∀ t ∈ Ioc (0 : ℝ) 1, (fn A t).im = 0 → A.run t = realPt (fn A t).re := fun t ht h => by
    rw [hpt t ht]; show pt _ = pt _; congr 1; exact Complex.ext rfl (by simp [h])
  have hsubI : Ioo (0 : ℝ) 1 ⊆ Ioc 0 1 := Ioo_subset_Ioc_self
  refine ⟨⟨fun t ht => ((N59_2Fin.continuousAt_value' (hne t ht)).comp hc.continuousAt).continuousWithinAt, fun t ht t' ht' e => ?_, fun t ht => ?_, ?_, fun M => ?_,
    fun t ht h => hpos t ht _ (hre t (hsubI ht) h), fun s hs' t ht hst e1 e2 => ?_⟩, hpt⟩
  · refine hs ⟨ht.1.le, ht.2⟩ ⟨ht'.1.le, ht'.2⟩ ?_
    rw [hpt t ht, hpt t' ht']; exact congrArg pt e
  · refine N59_2Fin.closure_half_im ?_
    rw [← hpt t ht]; exact hsub (run_mem _ ⟨ht.1.le, ht.2⟩)
  · show value (A.run 1) = 0
    rw [show A.run 1 = realPt 0 from h1]; show ((0 : ℝ) : ℂ) = 0; simp
  · have hK : IsClosed (pt '' closedBall (0 : ℂ) M) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    have hp : A.run 0 ∈ (pt '' closedBall (0 : ℂ) M)ᶜ := by
      rw [show A.run 0 = pole from h0]; rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e
    obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage hc) 0 hp
    refine ⟨min δ 1, lt_min hδ one_pos, fun t ht => ?_⟩
    have h3 : A.run t ∈ (pt '' closedBall (0 : ℂ) M)ᶜ := h2 (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_le (min_le_left _ _))
    by_contra! hn
    exact h3 ⟨fn A t, by rwa [mem_closedBall, dist_zero_right], (hpt t ⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩).symm⟩
  · obtain ⟨φ, p1, p2, p3, p4⟩ := rev_run hs
    obtain ⟨r1, r2, r3, r4⟩ := N64_5Fin.rev_facts hs
    have ms : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    have mt : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h2 : 0 < φ (1 - t) := by have := p1 ⟨le_rfl, zero_le_one⟩ mt (show (0 : ℝ) < 1 - t by linarith [ht.2]); rwa [p2] at this
    have h3 : φ (1 - s) < 1 := by have := p1 ms ⟨zero_le_one, le_rfl⟩ (show 1 - s < 1 by linarith [hs'.1]); rwa [p3] at this
    refine (contact_order r1 ⟨r3.trans (h1.trans N7_3Fin.realPt_zero), r4.trans h0, by rw [r2]; exact hsub⟩ h2 (p1 mt ms (by linarith)) h3 ?_ ?_).1 ?_ ?_
    · rw [p4 _ mt, sub_sub_cancel]; exact hre t (hsubI ht) e2
    · rw [p4 _ ms, sub_sub_cancel]; exact hre s (hsubI hs') e1
    · exact hpos t ht _ (hre t (hsubI ht) e2)
    · exact hpos s hs' _ (hre s (hsubI hs') e1)

variable {W : BankPair} {C : Chamber} {f : SphereMap}

/-- **The side of a disk runs with the wall.** -/
theorem bank_run (s : Side) (hs : (W s).Simple) (hC : C ∈ W.disks) (hf : W.fits C f) : ∃ β : ℝ → ℝ, StrictMonoOn β (Ioi 0) ∧ (∀ x > 0, β x ∈ Icc (0 : ℝ) 1) ∧
    ∀ x > 0, f (realPt (s.sign * x)) = (W s).run (β x) := by
  have hpr := hC.2.2.1 s
  have hne : C.leave ≠ C.enter := N47_2Fin.disk_ne hC
  have hray : ∀ x > 0, s.sign * x ∈ s.ray := fun x hx => by
    show 0 < s.sign * (s.sign * x); rw [← mul_assoc, sgn_sq, one_mul]; exact hx
  have h1 : ∀ x > 0, f (realPt (s.sign * x)) ∈ (W.across C s).openTrace := fun x hx => by
    rw [← hf.2 s]; exact ⟨_, ⟨_, hray x hx, rfl⟩, rfl⟩
  have h0 : f (realPt (s.sign * 0)) = C.leave := by rw [mul_zero]; exact hf.1.1.2.1
  have h2 : ∀ x ≥ 0, f (realPt (s.sign * x)) ∈ (W s).trace := fun x hx => by
    rcases (show (0 : ℝ) ≤ x from hx).eq_or_lt with e | e
    · rw [← e, h0]; exact hpr.1
    · have h3 : f (realPt (s.sign * x)) ∈ (W.across C s).trace := by rw [trace_ends]; exact Or.inr (Or.inr (h1 x e))
      exact ((mem_arc hs hpr).1 h3).1.2.1
  choose! β hβ hβ' using h2
  have hlt : ∀ x > 0, β 0 < β x := fun x hx => by
    obtain ⟨h3, h4, -⟩ := (arc_split hs hpr hne).1 (h1 x hx)
    have h5 := ((mem_arc hs hpr).1 h3).1
    rw [← h0, ← hβ' 0 le_rfl, ← hβ' x hx.le, prec_iff hs (hβ 0 le_rfl) (hβ x hx.le)] at h5
    refine lt_of_le_of_ne h5 fun e => h4 ?_
    rw [← hβ' x hx.le, ← e, hβ' 0 le_rfl, h0]
  have hr : Continuous fun x : ℝ => (realPt (s.sign * x) : Sph) := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have hG : Continuous fun x : ℝ => f (realPt (s.sign * x)) := hf.1.1.1.2.comp_continuous hr fun x => N9_8.realPt_mem_closure_half _
  have hbc : ContinuousOn β (Ici 0) := time_cont hs hG.continuousOn (fun y hy => hβ y hy) fun y hy => hβ' y hy
  have hbi : InjOn β (Ici 0) := fun x hx y hy e => by
    have h3 : f (realPt (s.sign * x)) = f (realPt (s.sign * y)) := by rw [← hβ' x hx, ← hβ' y hy, e]
    have h4 := hf.1.2 (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) h3
    have h5 : s.sign * x = s.sign * y := Complex.ofReal_injective (OnePoint.coe_injective h4)
    exact mul_left_cancel₀ (sgn_ne s) h5
  refine ⟨β, fun x hx y hy hxy => ?_, fun x hx => hβ x (le_of_lt hx), fun x hx => (hβ' x (le_of_lt hx)).symm⟩
  have hy0 : (0 : ℝ) < y := hy
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hy0.le (hbc.mono Icc_subset_Ici_self) (hbi.mono Icc_subset_Ici_self) with h3 | h3
  · exact h3 ⟨le_of_lt hx, hxy.le⟩ ⟨hy0.le, le_rfl⟩ hxy
  · exact absurd (h3 ⟨le_rfl, hy0.le⟩ ⟨hy0.le, le_rfl⟩ hy0) (not_lt.2 (hlt y hy0).le)

/-- **No disk is in the pocket.** -/
theorem Ec.disk {u₁ u₂ ρ : ℝ} (E : Ec (fn (W .left)) u₁ u₂) (hs : (W .left).Simple) (hpt : ∀ t ∈ Ioc (0 : ℝ) 1, (W .left).run t = pt (fn (W .left) t))
    (hρ : ∀ t ∈ Icc u₁ u₂, ‖fn (W .left) t‖ < ρ) (hC : C ∈ W.disks) (hU : C.U ⊆ half) (hcl : Disjoint C.U (W .left).trace) {z : ℂ}
    (hz : z ∈ Ec.Dn (fn (W .left)) u₁ u₂) : pt z ∉ C.U := fun hzU => by
  set α := fn (W .left) with hα
  obtain ⟨f, hf⟩ := hC.2.2.2
  obtain ⟨β, b1, b2, b3⟩ := bank_run .left hs hC hf
  have e0 : C.U = pt '' (pt ⁻¹' C.U) := (image_preimage_eq_of_subset fun x hx => by obtain ⟨z, -, rfl⟩ := hU hx; exact ⟨z, rfl⟩).symm
  have h1 : Extended f half (pt '' (pt ⁻¹' C.U)) := by rw [← e0]; exact hf.1.1.1
  have h2 := N43_5Fin.conf_of_ext h1
  have hH : ∀ {w : ℂ}, pt w ∈ C.U → 0 < w.im := fun {w} hw => by
    obtain ⟨w', hw', e⟩ := hU hw
    exact OnePoint.coe_injective e ▸ hw'
  have hoff : ∀ w : ℂ, pt w ∈ C.U → ∀ t ∈ Ioc (0 : ℝ) 1, α t ≠ w := fun w hw t ht e => by
    refine disjoint_left.1 hcl hw ?_
    rw [← e, ← hpt t ht]; exact run_mem _ ⟨ht.1.le, ht.2⟩
  have hcon : IsPreconnected (localCoord f '' QuantumZipper.H) := N72_3Fin.Lap.Wl.H_pre.image _ h2.1.continuousOn
  have hS : ∀ w ∈ localCoord f '' QuantumZipper.H, pt w ∈ C.U := by rintro _ ⟨w, hw, rfl⟩; exact h2.2.mapsTo hw
  -- the disk is in the pocket
  have hdn : localCoord f '' QuantumZipper.H ⊆ Ec.Dn α u₁ u₂ := by
    refine (E.above hcon fun w hw => ⟨(hH (hS w hw)).le, fun t ht => hoff w (hS w hw) t (E.sub ht)⟩).resolve_left fun h => ?_
    obtain ⟨w, hw, e⟩ := h2.2.surjOn hzU
    exact h z ⟨w, hw, e⟩ (subset_closure hz)
  have hpos : ∀ x > 0, β x ∈ Ioc (0 : ℝ) 1 := fun x hx =>
    ⟨(b2 (x / 2) (half_pos hx)).1.trans_lt (b1 (half_pos hx) hx (half_lt_self hx)), (b2 x hx).2⟩
  have hlim : ∀ x > 0, Tendsto (localCoord f) (𝓝[QuantumZipper.H] ((-x : ℝ) : ℂ)) (𝓝 (α (β x))) := fun x hx => by
    have h3 : Tendsto (fun w : ℂ => (pt w : Sph)) (𝓝[QuantumZipper.H] ((-x : ℝ) : ℂ)) (𝓝[closure half] (realPt (-x))) := by
      refine tendsto_inf.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, tendsto_principal.2 ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw using subset_closure ⟨w, hw, rfl⟩
    have h4 : f (realPt (-x)) = (W .left).run (β x) := by rw [← b3 x hx]; congr 2; show -x = (-1) * x; ring
    have h5 : f (realPt (-x)) ≠ pole := by rw [h4, hpt _ (hpos x hx)]; exact OnePoint.coe_ne_infty _
    have h6 := (N59_2Fin.continuousAt_value' h5).tendsto.comp ((hf.1.1.1.2 _ (N9_8.realPt_mem_closure_half (-x))).tendsto.comp h3)
    rw [h4] at h6; exact h6
  have hin : ∀ x > 0, β x ∈ Icc u₁ u₂ := fun x hx => by
    by_contra hn
    have : (𝓝[QuantumZipper.H] ((-x : ℝ) : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (closure_mono inter_subset_right (half_cl isOpen_univ (mem_univ ((-x : ℝ) : ℂ))))
    refine E.rest (hpos x hx) hn (closure_mono hdn (mem_closure_of_tendsto (hlim x hx) ?_))
    filter_upwards [self_mem_nhdsWithin] with w hw using ⟨w, hw, rfl⟩
  have h : 0 < u₂ - u₁ := sub_pos.2 E.lt
  have h3 := E.ew.toLw.left_up (Φ := fun w => localCoord f w - (α u₂).re) (β := fun x => (β x - u₁) / (u₂ - u₁)) (M := ρ + |(α u₂).re|) (h2.1.sub_const _)
    (fun w hw w' hw' e => h2.2.injOn hw hw' (sub_left_injective e)) (fun w hw => by
      have h4 := E.small hρ (z := localCoord f w) ⟨hdn ⟨w, hw, rfl⟩, hH (hS _ ⟨w, hw, rfl⟩)⟩
      refine (norm_sub_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith) (fun w hw => E.ew.off_dn (hdn ⟨w, hw, rfl⟩))
    (fun x hx y hy hxy => (div_lt_div_iff_of_pos_right h).2 (by linarith [b1 hx hy hxy])) (fun x hx => (E.inv (hin x hx)).1) fun x hx => by
      rw [(E.inv (hin x hx)).2]; exact (hlim x hx).sub_const _
  exact disjoint_left.1 E.ew.line.sides.2.2.1 (h3 (show Complex.I ∈ QuantumZipper.H from by show 0 < Complex.I.im; simp))
    (hdn ⟨Complex.I, by show 0 < Complex.I.im; simp, rfl⟩)

end IGBlueprint.Lib.N72_7Fin.Asi
