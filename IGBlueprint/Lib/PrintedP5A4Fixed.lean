import IGBlueprint.Lib.PrintedP5Record
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N21_3Char

/-!
# IG IV, Theorem 1.7: the fixed set of the comparison with a small disc

Here the ray is compared with the ray of a small disc `D'` of the domain. The set `U ∖ D'` does not depend on
the field. It is a local set with a mean in the sense of `LocalRecord`, so that `joint_mean` applies to it together with
the set of the ray, and it has the containment property.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib LQGMetric

variable {b : Background}

/-- **A disc inside the domain is an allowed window**, also in the whole plane. -/
theorem allowed_disc (V : Window) (c : ℂ) {r : ℝ} (hr : 0 < r) (hVU : V ≤ b.U) (hV : points V = ball c r) :
    b.allowed V := by
  refine ⟨hVU, fun hU => ?_⟩
  set S : Set ℂ := (fun t : ℝ => c + (t : ℂ)) '' Icc (r + 1) (r + 2) with hS
  have hcont : Continuous fun t : ℝ => c + (t : ℂ) := continuous_const.add Complex.continuous_ofReal
  have hSc : IsCompact S := isCompact_Icc.image hcont
  have hSn : IsConnected S := (isConnected_Icc (by linarith)).image _ hcont.continuousOn
  have h2 : ∃ w ∈ S, ∃ z ∈ S, z ≠ w := by
    refine ⟨_, ⟨r + 1, ⟨le_refl _, by linarith⟩, rfl⟩, _, ⟨r + 2, ⟨by linarith, le_refl _⟩, rfl⟩, fun h => ?_⟩
    have h1 : ((r + 2 : ℝ) : ℂ) = ((r + 1 : ℝ) : ℂ) := add_left_cancel h
    have := Complex.ofReal_injective h1
    linarith
  refine N26_1Fin.adm_mono ((allowed_win (b := b) hSc hSn h2).2 hU) ?_
  show points V ⊆ interior (points b.U \ S)
  refine interior_maximal (fun z hz => ⟨hVU hz, ?_⟩) V.isOpen
  rintro ⟨t, ht, rfl⟩
  rw [hV, mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at hz
  have h1 := le_abs_self t
  have h2 := ht.1
  linarith

/-- The window left by the set which a window leaves. -/
theorem win_compl_wall {V : Window} (hVU : V ≤ b.U) : win (points b.U \ b.wall V) = V := by
  have e : points b.U \ b.wall V = points V := Set.sdiff_sdiff_cancel_left (show points V ⊆ points b.U from hVU)
  rw [e]
  exact TopologicalSpace.Opens.ext V.isOpen.interior_eq

/-- **A fixed window.** The set which it leaves is a local set with a mean. -/
theorem fixed_local [IsProbabilityMeasure b.law] (hb : b.valid) (hpl : b.U = ⊤ → ∃ r > 0, b.gauge = .turns r)
    {V : Window} (hV : b.allowed V) (hne : (b.wall V).Nonempty) :
    ∃ M : Fld b.U → Fld b.U, LocalRecord b (fun _ => ()) (fun _ => V) M := by
  have e : win (points b.U \ b.wall V) = V := win_compl_wall hV.1
  have R : SeenRecord b (fun _ => ()) (fun _ : Unit => b.wall V) univ := by
    refine
      { meas := aemeasurable_const
        window := measurable_const
        away := fun W => (Set.to_countable _).measurableSet
        ae := ae_of_all _ fun _ => mem_univ _
        wall := fun _ _ => by rw [e]
        nonempty := fun _ _ => hne
        allowed := fun _ _ => by rw [e]; exact hV
        read := fun _ _ _ _ _ _ _ _ => rfl }
  obtain ⟨M, hM⟩ := R.exists_mean hb hpl
  refine ⟨M, ?_⟩
  have e' : (fun _ : Fld b.U => win (points b.U \ b.wall V)) = fun _ => V := funext fun _ => e
  rwa [e'] at hM

/-- **A fixed window has the containment property.** -/
theorem fixed_containment [IsProbabilityMeasure b.law] (V : Window) :
    Containment b b.law id (fun _ : Fld b.U => V) := by
  classical
  intro O _ B _ E Y
  have hY : Y = fun _ => if b.wall V ⊆ points O ∧ V ∈ B then (1 : ℝ) else 0 := by
    funext x
    show E.indicator (fun _ => (1 : ℝ)) x = _
    rw [indicator_apply]
    exact if_congr Iff.rfl rfl rfl
  rw [hY, condExp_const (N21_3.readSigma_le _ _), condExp_const (N21_3.readSigma_le _ _)]

end IGBlueprint.PrintedP5
