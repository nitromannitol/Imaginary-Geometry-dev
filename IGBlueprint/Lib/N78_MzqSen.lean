import IGBlueprint.Lib.N78_MzqPth
import IGBlueprint.Lib.N78_MwcDat
import IGBlueprint.Lib.N78_MzlCrv

/-!
# Node 78.1, `SeenStep`: a crossing and its two pieces

`role_lft`: a piece of the lift of a crossing is a coded path. `cut_lift`: the crossing up to one of its points, and the rest. `part_clock`: a piece of a path with its clock.
`first_two`: the first time at a point, for two paths which are the same up to a time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mzq
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N78_CrossPath (mark liftCurve)
open IGBlueprint.Lib.N78_Mwc (Role plc)
open IGBlueprint.Lib.N78_CcdFin (Pth)

attribute [-instance] IGBlueprint.curveTopology

variable {I : AnnularCut} {s : Bool} {X B : Curve} {β : ℝ → ℂ} {θ : ℝ → ℝ} {t₁ t₂ : ℝ}

theorem plc_aff (a b t : ℝ) : plc t₁ t₂ (a + (b - a) * t) = plc t₁ t₂ a + (plc t₁ t₂ b - plc t₁ t₂ a) * t := by unfold plc; ring

theorem aff_mem {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc (0:ℝ) 1) : a + (b - a) * t ∈ Icc a b := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

/-- The lift is in the open strip at a dense set of times. -/
theorem role_dense (hsm : I.stubMark) (R : Role I s X B β θ t₁ t₂) {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1) :
    ∃ u ∈ Ioo a b, (β u).re ∈ Ioo 0 I.modulus := N78_OlfFin.free_of hsm R.lift R.lt R.free h0 hab h1

/-- **A piece of a lift is a coded path.** -/
theorem role_lft (hsm : I.stubMark) (R : Role I s X B β θ t₁ t₂) {a b : ℝ} (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1) :
    ∃ η : Pth, Lft I (span X (plc t₁ t₂ a) (plc t₁ t₂ b)) η ∧ η 0 = β a ∧ η 1 = β b ∧ crv η = Curve.ofFun fun u => pt (β (a + (b - a) * u)) := by
  have hin : ∀ t ∈ Icc (0:ℝ) 1, a + (b - a) * t ∈ Icc (0:ℝ) 1 := fun t ht => ⟨h0.trans (aff_mem hab.le ht).1, (aff_mem hab.le ht).2.trans h1⟩
  have hp : 0 < b - a := sub_pos.2 hab
  obtain ⟨η, k1, k2, k3, k4⟩ := lft_of (I := I) (f := span X (plc t₁ t₂ a) (plc t₁ t₂ b)) (ζ := fun u => β (a + (b - a) * u)) (ψ := id)
    (R.lift.cont.comp (by fun_prop) hin) strictMonoOn_id continuousOn_id (mapsTo_id _) rfl rfl
    (fun t ht => by
      show I.logPoint (β (a + (b - a) * t)) = X.run _
      rw [R.lift.reads _ (hin t ht), ← plc_aff]; rfl)
    (fun u hu => R.lift.closed _ (hin u hu))
    (fun c d hc hcd hd => by
      obtain ⟨u, hu, h⟩ := role_dense hsm R (a := a + (b - a) * c) (b := a + (b - a) * d) (by nlinarith) (by nlinarith) (by nlinarith)
      refine ⟨(u - a) / (b - a), ⟨(lt_div_iff₀ hp).2 (by linarith [hu.1]), (div_lt_iff₀ hp).2 (by linarith [hu.2])⟩, ?_⟩
      show (β (a + (b - a) * ((u - a) / (b - a)))).re ∈ _
      rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel]; exact h)
  exact ⟨η, k1, k2.trans (by simp), k3.trans (by simp), k4⟩

theorem ride_cont (R : Role I s X B β θ t₁ t₂) : ContinuousOn θ (Icc 0 1) :=
  N78_Mzl.mono_cont R.ride.mono R.ride.maps fun _ hv => R.ride.onto hv

/-- **The crossing up to one of its points, and the rest.** -/
theorem cut_lift (R : Role I s X B β θ t₁ t₂) {u₀ : ℝ} (h0 : 0 ≤ u₀) (h1 : u₀ < 1) :
    B.through {pt (β u₀)} = Curve.ofFun (fun u => pt (β (u₀ * u))) ∧
      B.after (B.through {pt (β u₀)}) = Curve.ofFun fun u => pt (β (u₀ + (1 - u₀) * u)) := by
  have hu : u₀ ∈ Icc (0:ℝ) 1 := ⟨h0, h1.le⟩
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hT : B.firstTime {pt (β u₀)} = θ u₀ := by
    obtain ⟨a1, a2⟩ := N17_2Step.firstTime_spec (c := B) (z := pt (β u₀)) ⟨θ u₀, R.ride.maps hu, R.ride.run u₀ hu⟩
    obtain ⟨v, hv, e⟩ := R.ride.onto a1
    rw [← e, R.ride.run v hv] at a2
    rw [← e, R.lift.inj hv hu (OnePoint.coe_injective a2)]
  have hc := ride_cont R
  have e1 : B.through {pt (β u₀)} = B.part 0 (θ u₀) := by rw [← hT]; rfl
  have hL : 0 < N1_1.Lc B := by
    refine N1_1.Lc_pos_of_ne fun e => ?_
    have a1 := R.ride.run 0 m0
    have a2 := R.ride.run 1 m1
    rw [R.ride.zero] at a1; rw [R.ride.one] at a2
    exact zero_ne_one (R.lift.inj m0 m1 (OnePoint.coe_injective (a1.symm.trans (e.trans a2))))
  rw [e1, N1_1.after_part B (R.ride.maps hu) hL]
  constructor
  · have := N47_2Fin.part_of (d := B) (G := fun u => pt (β u)) (σ := θ) h0 (hc.mono (Icc_subset_Icc_right h1.le))
      (R.ride.mono.monotoneOn.mono (Icc_subset_Icc_right h1.le)) fun t ht => R.ride.run t ⟨ht.1, ht.2.trans h1.le⟩
    rw [R.ride.zero] at this
    simpa using this
  · have := N47_2Fin.part_of (d := B) (G := fun u => pt (β u)) (σ := θ) h1.le (hc.mono (Icc_subset_Icc_left h0))
      (R.ride.mono.monotoneOn.mono (Icc_subset_Icc_left h0)) fun t ht => R.ride.run t ⟨h0.trans ht.1, ht.2⟩
    rwa [R.ride.one] at this

/-- **A piece of a path with its clock.** -/
theorem part_clock {Y : Curve} (hi : InjOn Y.run (Ico 0 1)) {a T : ℝ} (h0 : 0 ≤ a) (haT : a < T) (h1 : T ≤ 1) :
    ∃ κ : ℝ → ℝ, StrictMonoOn κ (Icc 0 1) ∧ ContinuousOn κ (Icc 0 1) ∧ MapsTo κ (Icc 0 1) (Icc 0 1) ∧ κ 0 = 0 ∧ κ 1 = 1 ∧
      ∀ t ∈ Icc (0:ℝ) 1, (Y.part a T).run t = Y.run (a + (T - a) * κ t) := by
  have hp : 0 < T - a := sub_pos.2 haT
  obtain ⟨φ, c⟩ := N62_7Fin.exists_clocked (F := fun v => Y.run (a + (T - a) * v))
    ((N17_2Window.continuous_run Y).comp (by fun_prop)).continuousOn
  have hst : StrictMonoOn φ (Icc 0 1) := by
    refine c.strict fun x y hx hxy hy => ?_
    refine ⟨(x + y) / 2, ⟨by linarith, by linarith⟩, fun e => ?_⟩
    have l1 : a + (T - a) * x < T := by nlinarith
    have l2 : a + (T - a) * ((x + y) / 2) < T := by nlinarith
    have := hi ⟨by nlinarith, l2.trans_le h1⟩ ⟨by nlinarith, l1.trans_le h1⟩ e
    nlinarith
  obtain ⟨κ, k1, k2, k3, -, k5, k6, k7⟩ := N78_Mwc.back_clock hst c.cont c.maps c.zero c.one
  exact ⟨κ, k1, k2, k3, k5, k6, fun t ht => by
    have := c.run (κ t) (k3 ht)
    rw [k7 t ht] at this; exact this⟩

/-- **The first time at a point**, for two paths which are the same up to a time. -/
theorem first_two {M M' : Curve} {ρ ρ' : ℝ} (e : ∀ u ∈ unitInterval, M.run (ρ * u) = M'.run (ρ' * u)) (hρ : 0 < ρ ∧ ρ ≤ 1) (hρ' : 0 < ρ' ∧ ρ' ≤ 1) {q : Sph}
    (hq : M'.run (M'.firstTime {q}) = q) :
    (M'.firstTime {q} < ρ' → M.firstTime {q} = ρ * (M'.firstTime {q} / ρ')) ∧ (ρ' ≤ M'.firstTime {q} → ρ ≤ M.firstTime {q}) := by
  have m := N4_1.firstTime_mem M' {q}
  have back : M.firstTime {q} < ρ → M'.firstTime {q} ≤ ρ' * (M.firstTime {q} / ρ) := fun h => by
    have m2 := N4_1.firstTime_mem M {q}
    have hu : M.firstTime {q} / ρ ∈ unitInterval := ⟨div_nonneg m2.1 hρ.1.le, (div_le_one hρ.1).2 h.le⟩
    have hd : ¬ Disjoint M.trace {q} := fun hd => by
      have h3 : M.firstTime {q} = 1 := by
        refine le_antisymm m2.2 (le_csInf (insert_nonempty _ _) ?_)
        rintro t (rfl | ⟨ht, ht'⟩)
        · exact le_rfl
        · exact (disjoint_left.1 hd ⟨t, ht, rfl⟩ ht').elim
      linarith [hρ.2]
    have h4 : M.run (M.firstTime {q}) = q := N4_6ClosedHit.first_hits isClosed_singleton hd
    refine N4_1.firstTime_le ⟨mul_nonneg hρ'.1.le hu.1, (unitInterval.mul_mem ⟨hρ'.1.le, hρ'.2⟩ hu).2⟩ ?_
    rw [← e _ hu, mul_div_cancel₀ _ hρ.1.ne']; exact h4
  constructor
  · intro h
    have hu : M'.firstTime {q} / ρ' ∈ unitInterval := ⟨div_nonneg m.1 hρ'.1.le, (div_le_one hρ'.1).2 h.le⟩
    have le : M.firstTime {q} ≤ ρ * (M'.firstTime {q} / ρ') := by
      refine N4_1.firstTime_le ⟨mul_nonneg hρ.1.le hu.1, (unitInterval.mul_mem ⟨hρ.1.le, hρ.2⟩ hu).2⟩ ?_
      rw [e _ hu, mul_div_cancel₀ _ hρ'.1.ne']; exact hq
    have lt : M.firstTime {q} < ρ := le.trans_lt (mul_lt_of_lt_one_right hρ.1 ((div_lt_one hρ'.1).2 h))
    refine le_antisymm le ?_
    have h5 := back lt
    have h6 : M'.firstTime {q} / ρ' ≤ M.firstTime {q} / ρ := (div_le_iff₀' hρ'.1).2 h5
    calc ρ * (M'.firstTime {q} / ρ') ≤ ρ * (M.firstTime {q} / ρ) := mul_le_mul_of_nonneg_left h6 hρ.1.le
      _ = _ := mul_div_cancel₀ _ hρ.1.ne'
  · intro h
    by_contra hc
    have h1 := not_le.1 hc
    have h5 := back h1
    have : ρ' * (M.firstTime {q} / ρ) < ρ' := mul_lt_of_lt_one_right hρ'.1 ((div_lt_one hρ.1).2 h1)
    linarith

end IGBlueprint.Lib.N78_Mzq
