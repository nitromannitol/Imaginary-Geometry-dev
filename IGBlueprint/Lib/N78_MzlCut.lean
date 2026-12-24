import IGBlueprint.Lib.N78_MzlSht
import IGBlueprint.Lib.N78_MzcLen
import IGBlueprint.Lib.N27_5SitesRuns

/-!
# Node 78.1, `cx_mass`, `MovingPart`: a run in the lens is a run along `L` or `Cn`

`sub_clock`: the strict clock of a part. `run_sub`: a run at the times of a part is a run along the part. `cut_run`: a carried run of the moving line has the sheet of the whole curve, and off the joint of the
two curves it is a run along one of them, in the same direction.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mzl
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mzd IGBlueprint.Lib.N78_Mzc
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N29_7Fin (LiftOK)

attribute [-instance] IGBlueprint.curveTopology

/-- The strict clock of a part. -/
theorem sub_clock {Y : Curve} (hY : Y.start ≠ Y.finish) {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1) : ∃ ρ : ℝ → ℝ, StrictMonoOn ρ (Icc a b) ∧ ContinuousOn ρ (Icc a b) ∧
    ∀ v ∈ Icc a b, ρ v ∈ Icc (0 : ℝ) 1 ∧ (Y.part a b).run (ρ v) = Y.run v := by
  obtain ⟨g, g1, g2, g3, g4⟩ := part_time hY h0 hab h1
  have hn : (Y.part a b).Nontrivial := by
    obtain ⟨r, hr, hr'⟩ := N49_5Fin.run_moves hY h0 hab h1
    show ((Y.part a b).trace).Nontrivial
    rw [N47_3Fin.trace_part Y h0 hab.le h1]
    exact ⟨_, ⟨r, hr, rfl⟩, _, ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, hr'⟩
  have gs : StrictMonoOn g (Icc 0 1) := fun u hu w hw huw => by
    refine lt_of_le_of_ne (g1 hu hw huw.le) fun he => ?_
    obtain ⟨x, hx, hne⟩ := N27_5.rep_no_constant hn ⟨u, hu⟩ ⟨w, hw⟩ huw
    have hxI := x.2
    refine hne ?_
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe, g4 x hxI, g4 u hu]
    exact congrArg Y.run (le_antisymm ((g1 hxI hw hx.2).trans he.ge) (g1 hu hxI hx.1))
  choose! ρ hρ hρ' using g3
  have hm : StrictMonoOn ρ (Icc a b) := fun v hv w hw hvw => by
    by_contra hn
    have := g1 (hρ w hw) (hρ v hv) (not_lt.1 hn)
    rw [hρ' v hv, hρ' w hw] at this
    exact absurd hvw (not_lt.2 this)
  refine ⟨ρ, hm, mono_cont hm (c := 0) (d := 1) (fun v hv => hρ v hv) fun u hu => ⟨g u, g2 hu, gs.injOn (hρ _ (g2 hu)) hu (hρ' _ (g2 hu))⟩, fun v hv => ⟨hρ v hv, ?_⟩⟩
  rw [g4 _ (hρ v hv), hρ' v hv]

/-- A run at the times of a part is a run along the part. -/
theorem run_sub {Y : Curve} (hY : Y.start ≠ Y.finish) {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1) {φ : ℂ → ℂ} {σ : ℝ → ℝ} {s s' t : ℝ} (ht : t ∈ Ioo s s') {up : Bool}
    (hc : ContinuousOn σ (Ioo s s')) (hσ : ∀ x ∈ Ioo s s', σ x ∈ Icc a b ∧ pt (φ x) = Y.run (σ x)) (hd : if up then StrictMonoOn σ (Ioo s s') else StrictAntiOn σ (Ioo s s')) :
    if up then FwdT φ (Y.part a b) t else BwdT φ (Y.part a b) t := by
  obtain ⟨ρ, r1, r2, r3⟩ := sub_clock hY h0 hab h1
  have hal : Along φ (Y.part a b) (fun x => ρ (σ x)) s s' :=
    ⟨r2.comp hc fun x hx => (hσ x hx).1, fun x hx => ⟨(r3 _ (hσ x hx).1).1, by rw [(hσ x hx).2]; exact (r3 _ (hσ x hx).1).2.symm⟩⟩
  cases up
  · exact ⟨s, s', ht, _, hal, fun x hx y hy hxy => r1 (hσ y hy).1 (hσ x hx).1 ((show StrictAntiOn σ (Ioo s s') from hd) hx hy hxy)⟩
  · exact ⟨s, s', ht, _, hal, fun x hx y hy hxy => r1 (hσ x hx).1 (hσ y hy).1 ((show StrictMonoOn σ (Ioo s s') from hd) hx hy hxy)⟩

/-- **A carried run of the moving line.** -/
theorem cut_run {e : Exp} {m : Curve × Curve} {i : Bool} {l : Lens} {L C T : Curve} {P Hd : Set Sph} (hl : LiftOK l) (h : Lns (look l) (L.join C) T (Datum.lineOf m i) P Hd)
    (hΛ : Datum.IsLineLift e m i (Datum.lineLift e m i)) (hj : L.finish = C.start) (hf : (L.join C).finish = pole)
    (ho : ∀ v ∈ Ico (0 : ℝ) 1, (L.join C).run v ≠ pole ∧ (L.join C).run v ≠ pt 0) {F : SphereMap} (hF : ContinuousOn F (closure half)) :
    ∃ n₀ : ℤ, ∀ (n : ℤ) (up : Bool) (t : ℝ), Carried e m l F i n up t → F (realPt t) ≠ L.finish →
      n = n₀ ∧ if up then FwdT (localCoord F) L t ∨ FwdT (localCoord F) C t else BwdT (localCoord F) L t ∨ BwdT (localCoord F) C t := by
  obtain ⟨g, g1, g2, g3, g4, hrun⟩ := h.exists_run
  obtain ⟨n₀, hn₀⟩ := sheet hl hΛ h.shut ho g1 g2 g3 g4
  obtain ⟨θ, hθ, e1, e2⟩ := N60_4Fin.join_split hj
  refine ⟨n₀, fun n up t ⟨s, s', ht, τ, hτ, hd, hx⟩ hne => ?_⟩
  have hsub : ∀ x : ℝ, realPt x ∈ closure half := fun x => N9_8.realPt_mem_closure_half x
  have hG : ContinuousOn (fun x : ℝ => F (realPt x)) (Ioo s s') :=
    (hF.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) hsub).continuousOn
  have hτi : InjOn τ (Ioo s s') := by
    cases up
    · exact StrictAntiOn.injOn hd
    · exact StrictMonoOn.injOn hd
  obtain ⟨σ, hσ, hσ'⟩ := hrun s s' (fun x => F (realPt x)) τ hG (fun x hx' => by
      rw [(hx x hx').2.1]
      exact N79_1RulHld.closure_pt.2 (N29_7Fin.mem_clH.2 (hx x hx').2.2.1)) hτ hτi
    fun x hx' => ⟨Ico_subset_Icc_self (hx x hx').1, (hx x hx').2.2.2.2.1⟩
  have hσd : if up then StrictMonoOn σ (Ioo s s') else StrictAntiOn σ (Ioo s s') := by
    cases up
    · refine fun x hx' y hy hxy => ?_
      have h1 : τ y < τ x := (show StrictAntiOn τ (Ioo s s') from hd) hx' hy hxy
      rw [← (hσ' x hx').2.1, ← (hσ' y hy).2.1] at h1
      exact (g1.lt_iff_lt (hσ' y hy).1 (hσ' x hx').1).1 h1
    · refine fun x hx' y hy hxy => ?_
      have h1 : τ x < τ y := (show StrictMonoOn τ (Ioo s s') from hd) hx' hy hxy
      rw [← (hσ' x hx').2.1, ← (hσ' y hy).2.1] at h1
      exact (g1.lt_iff_lt (hσ' x hx').1 (hσ' y hy).1).1 h1
  have hval : ∀ x ∈ Ioo s s', (L.join C).run (σ x) = pt (localCoord F x) := fun x hx' => (hσ' x hx').2.2.trans (hx x hx').2.1
  constructor
  · -- the sheet
    have h1 : σ t < 1 := by
      refine lt_of_le_of_ne (hσ' t ht).1.2 fun he => ?_
      have h2 := hval t ht
      rw [he, show (L.join C).run 1 = pole from hf] at h2
      exact OnePoint.coe_ne_infty _ h2.symm
    have h2 := hn₀ (σ t) ⟨(hσ' t ht).1.1, h1⟩
    rw [hval t ht, (hσ' t ht).2.1, show value (pt (localCoord F t)) = localCoord F t from rfl, (hx t ht).2.2.2.2.2] at h2
    have h3 := add_left_cancel h2
    rw [mul_assoc, mul_assoc] at h3
    exact_mod_cast mul_right_cancel₀ N78_Bds.fullTurn_ne h3
  · -- one of the two curves
    have hc : ContinuousAt σ t := hσ.continuousAt (Ioo_mem_nhds ht.1 ht.2)
    have hjt : (L.join C).run θ = L.finish := by rw [← N47_3Fin.run_part_one _ 0 θ, e1]
    have hθt : σ t ≠ θ := fun he => hne (by rw [← (hσ' t ht).2.2, he, hjt])
    have near : ∀ p : ℝ → Prop, (∀ᶠ y in 𝓝 t, p y) → ∃ r r' : ℝ, t ∈ Ioo r r' ∧ Ioo r r' ⊆ Ioo s s' ∧ ∀ y ∈ Ioo r r', p y := fun p hp => by
      obtain ⟨r, r', h1, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem hp (Ioo_mem_nhds ht.1 ht.2))
      exact ⟨r, r', h1, fun y hy => (h2 hy).2, fun y hy => (h2 hy).1⟩
    have hdm : ∀ {S : Set ℝ}, S ⊆ Ioo s s' → if up then StrictMonoOn σ S else StrictAntiOn σ S := fun hS => by
      cases up
      · exact StrictAntiOn.mono hσd hS
      · exact StrictMonoOn.mono hσd hS
    rcases lt_or_gt_of_ne hθt with h1 | h1
    · obtain ⟨r, r', q1, q2, q3⟩ := near _ (hc.eventually_lt_const h1)
      have h0 : 0 < θ := (hσ' t ht).1.1.trans_lt h1
      have := run_sub (φ := localCoord F) h.move le_rfl h0 hθ.2 q1 (up := up) (hσ.mono q2)
        (fun x hx' => ⟨⟨(hσ' x (q2 hx')).1.1, (q3 x hx').le⟩, (hval x (q2 hx')).symm⟩) (hdm q2)
      rw [e1] at this
      cases up
      · exact Or.inl this
      · exact Or.inl this
    · obtain ⟨r, r', q1, q2, q3⟩ := near _ (hc.eventually_const_lt h1)
      have h0 : θ < 1 := h1.trans_le (hσ' t ht).1.2
      have := run_sub (φ := localCoord F) h.move hθ.1 h0 le_rfl q1 (up := up) (hσ.mono q2)
        (fun x hx' => ⟨⟨(q3 x hx').le, (hσ' x (q2 hx')).1.2⟩, (hval x (q2 hx')).symm⟩) (hdm q2)
      rw [e2] at this
      cases up
      · exact Or.inr this
      · exact Or.inr this

end IGBlueprint.Lib.N78_Mzl
