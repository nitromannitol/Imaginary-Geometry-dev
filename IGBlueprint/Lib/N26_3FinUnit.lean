import IGBlueprint.Lib.N26_3FinPlaneRec

/-!
# Node 26.3: the phase, and recovery of the normalized plane field

* `rd_unit`: near one seed the pairing with a profile of mass one is read modulo `r`; subtracting
  a test of mass zero gives the phase of the pairing with the unit test, and the normalization of
  the lift in `[0, r)` gives the pairing itself.
* `recovers_plane`: the geometric traces determine the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N26_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {z : ℕ → ℂ} {θ : ℕ → ℝ}
  {h : Ω → PlaneField} {γ : Ω → ℕ → Ray}

/-- the angle of a unit complex number, in `[0, 2π)` -/
def turnOf (w : ℂ) : ℝ := if 0 ≤ w.arg then w.arg else w.arg + 2 * π

theorem measurable_turnOf : Measurable turnOf :=
  Measurable.ite (measurableSet_le measurable_const Complex.measurable_arg) Complex.measurable_arg
    (Complex.measurable_arg.add_const _)

theorem arg_cis {x : ℝ} (h1 : -π < x) (h2 : x ≤ π) : (cis x).arg = x := by
  rw [← Complex.log_im]
  unfold cis
  rw [Complex.log_exp (by simpa using h1) (by simpa using h2)]
  simp

theorem turnOf_cis {x : ℝ} (h : x ∈ Ico 0 (2 * π)) : turnOf (cis x) = x := by
  have hπ := Real.pi_pos
  unfold turnOf
  rcases le_or_gt x π with hx | hx
  · rw [arg_cis (by linarith [h.1]) hx, ite_eq_left h.1]
  · have e : cis x = cis (x - 2 * π) := by
      have := N29_1.cis_sub_int_mul x 1
      rw [← this]; unfold fullTurn; norm_num
    rw [e, arg_cis (by linarith) (by linarith [h.2]), ite_eq_right (by linarith [h.2])]
    ring

/-- **The unit test.** -/
theorem rd_unit (h21 : H21) (hp : (Seed.flow k 0 0).good) (hP : IsProbabilityMeasure P)
    (hs : SameField (Background.plane (Seed.flow k 0 0).r) k P z θ h γ) (hd : denseList ⊤ z) :
    Rd P (fun x => geometries ⊤ z (γ x)) fun x => h x (unitTest ⊤) := by
  have hlaw := hs.2.2.2.1
  have hZ := aem_plane h21 hp hs
  have hJ : IsEntrance (Seed.flow k 0 0) (entrance (Seed.flow k 0 0)) :=
    Classical.epsilon_spec (h21 _ hp).2
  have hr := N21_2.seed_r_pos hp
  have hunit := unit_mem hp hlaw
  set r : ℝ := (Seed.flow k 0 0).r with hrdef
  set a : ℝ := 2 * π / r with haa
  have ha0 : 0 < a := by positivity
  have har : a * r = 2 * π := by rw [haa]; field_simp
  have hphase : Rd P (fun x => geometries ⊤ z (γ x)) fun x => cis (a * h x (unitTest ⊤)) := by
    refine Rd.of_L2 hZ ((continuous_cis'.measurable.comp (measurable_const_mul a)).comp_aemeasurable
      (apply_aemeasurable hlaw.1 (unitTest ⊤))) fun ε hε => ?_
    have hη0 : 0 < (ε / a) ^ 2 / (2 * π) ^ 3 := by positivity
    obtain ⟨b, hb, hb1, p, hp1, hp2, hp3, hp4⟩ := exists_profile hη0 one_pos
    obtain ⟨t, ht⟩ := translated ⊤ p (r := 1) (fun w hw =>
      (show ‖w‖ ∈ Ioo b 1 from hp1 (subset_tsupport _ hw)).2.le) (z 0) (subset_univ _)
    obtain ⟨l, hl⟩ := N29_1.exists_exhauster_of_isCompact
      (isCompact_closedBall (0 : ℂ) (1 + ‖(0 : ℂ)‖))
    have g1 := plane_annulus hJ (leaves_ray hp (N29_1.exhauster_top.1 l).1) p (c₀ := 0) hb
      (by rw [norm_zero]; exact hb.le) (by simpa only [sub_zero] using hp1) hl
    obtain ⟨Y, n, hY1, hY2⟩ := near_plane h21 hp hs 0 l p g1 t fun w => by
      rw [ht, add_sub_cancel_right]
    have hmt : mass t = 1 := (mass_translate ht).trans hp3
    have hM := rd_zero h21 hp hP hs hd (unitTest ⊤ - t) (by
      rw [mass_sub', N21_2.mass_unitTest, hmt, sub_self])
    refine ⟨fun x => cis (a * (Y x + h x (unitTest ⊤ - t))),
      (hY1.prod hM).comp (f := fun y : ℝ × ℝ => cis (a * (y.1 + y.2)))
        (continuous_cis'.measurable.comp ((measurable_fst.add measurable_snd).const_mul a)), ?_⟩
    have hbd : ∀ x, ‖cis (a * h x (unitTest ⊤)) - cis (a * (Y x + h x (unitTest ⊤ - t)))‖ ≤
        a * ‖h x t - Y x - r * n x * mass p‖ := fun x => by
      have e : cis (a * h x (unitTest ⊤)) = cis (a * h x (unitTest ⊤) - n x * fullTurn) :=
        (N29_1.cis_sub_int_mul _ _).symm
      rw [e]
      refine (N25_1Fin.norm_cis_sub_le _ _).trans (le_of_eq ?_)
      rw [map_sub, show mass p = 1 from hp3, Real.norm_eq_abs]
      refine Eq.trans ?_ ((abs_mul a _).trans (congrArg₂ (· * ·) (abs_of_pos ha0) rfl))
      congr 1
      unfold fullTurn
      rw [← har]; ring
    have h5 : eLpNorm (fun x => h x t - Y x - r * n x * mass p) 2 P ≤ ENNReal.ofReal (ε / a) := by
      refine eLp_le_of_sq (by positivity) (le_of_eq_of_le rfl ?_) hY2
      calc (2 * π) ^ 3 * wsq p 0 ≤ (2 * π) ^ 3 * ((ε / a) ^ 2 / (2 * π) ^ 3) := by gcongr
        _ = (ε / a) ^ 2 := by field_simp
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ hbd) 2).trans ?_
    refine (mul_le_mul_right h5 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul ha0.le]
    congr 1; field_simp
  refine (hphase.comp (f := fun w => turnOf w / a) (measurable_turnOf.div_const a)).congr ?_
  filter_upwards [hunit] with x hx
  show turnOf (cis (a * h x (unitTest ⊤))) / a = _
  rw [turnOf_cis ⟨mul_nonneg ha0.le hx.1, by rw [← har]; exact mul_lt_mul_of_pos_left hx.2 ha0⟩]
  field_simp

/-- **The plane background.** -/
theorem recovers_plane (h21 : H21) {b : Background} {h : Ω → Fld b.U} (hd : denseList b.U z)
    (hs : SameField b k P z θ h γ) (hU : b.U = ⊤) :
    Recovers P (fun x => geometries b.U z (γ x)) h := by
  obtain ⟨U, m, g⟩ := b
  change U = ⊤ at hU
  subst hU
  obtain ⟨hval, -, hg⟩ := hs.2.1
  obtain ⟨-, hm, -⟩ := hval.resolve_left fun h => h.2.1 rfl
  change m = 0 at hm
  subst hm
  have hg' : g = .turns (Seed.flow k 0 0).r := hg rfl
  subst hg'
  have hp := N26_1Fin.flow_good k hs.1
  have hP := hs.2.2.1
  change SameField (Background.plane (Seed.flow k 0 0).r) k P z θ h γ at hs
  refine ⟨aem_plane h21 hp hs, Rd.field fun φ => ?_⟩
  have h1 := rd_zero h21 hp hP hs hd (φ - mass φ • unitTest ⊤) (by
    rw [mass_sub', mass_smul', N21_2.mass_unitTest, mul_one, sub_self])
  refine ((h1.prod (rd_unit h21 hp hP hs hd)).comp (f := fun y : ℝ × ℝ => y.1 + mass φ * y.2)
    (measurable_fst.add (measurable_snd.const_mul _))).congr (ae_of_all _ fun x => ?_)
  show h x (φ - mass φ • unitTest ⊤) + mass φ * h x (unitTest ⊤) = h x φ
  rw [map_sub, map_smul, smul_eq_mul, sub_add_cancel]

end IGBlueprint.Lib.N26_3Fin
