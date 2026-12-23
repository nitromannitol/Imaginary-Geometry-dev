import IGBlueprint.Lib.N40_2RepExit

/-!
# Node 40.2, repaired form: the local reading of the ray of a run

`ray_loc`: the ray of a run at the exits from the windows of an exhaustion of `O`, with the integer which belongs to the
representative of the field in `O`, is known from the field in `O`. This is the input of `N40_2RepGrm.germPart'`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N22_1Fin (slide SamePast Leaves rayCode rayDecode rayDecode_rayCode measurable_rayCode measurable_rayDecode)
open IGBlueprint.Lib.N25_1Fin (Wins RayLoc Com sees locS_bot fdPlane)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {K r : ℝ} {O W : Window} {e e' : PlaneRay}

/-! ### The integer of the representative -/

theorem turn_eq (hr : 0 < r) (hO : (points O).Nonempty) {N : WPField r → ℤ}
    (hN : ∀ x, (Background.plane r).gauge.localize O x.rep = shift (restrictField O x.rep) (N x * r)) (x : WPField r) :
    N x = -⌊restrictField O x.rep (unitTest O) / r⌋ := by
  have h1 : (Gauge.turns r).pin (restrictField O x.rep) = shift (restrictField O x.rep) (N x * r) := hN x
  rw [N25_2Pin.pin_turns hO hr] at h1
  have h2 := congrArg (fun k : Fld O => k (unitTest O)) h1
  unfold N25_2Pin.canon at h2
  simp only [N25_2Pin.shift_apply, N25_2Pin.mass_unitTest hO, mul_one] at h2
  have h3 : ((-⌊restrictField O x.rep (unitTest O) / r⌋ : ℤ) : ℝ) * r = N x * r := by linarith
  exact_mod_cast (mul_right_cancel₀ hr.ne' h3).symm

theorem measurable_turn (hr : 0 < r) (hO : (points O).Nonempty) {N : WPField r → ℤ}
    (hN : ∀ x, (Background.plane r).gauge.localize O x.rep = shift (restrictField O x.rep) (N x * r)) : Measurable N := by
  rw [funext (turn_eq hr hO hN)]
  exact (Int.measurable_floor.comp ((((N25_2.measurable_eval _).comp ((N25_2.measurable_restrictField le_top).comp
    (N21_2.measurable_rep hr))).div_const _))).neg

/-- The integer after a slide off the support of the unit test. -/
theorem turn_slide' (hr : 0 < r) (hO : (points O).Nonempty) {f : ℂ → ℝ} (hf : Continuous f)
    (h : ∀ z ∈ tsupport (unitTest O : ℂ → ℝ), f z = 0) {N : WPField r → ℤ}
    (hN : ∀ x, (Background.plane r).gauge.localize O x.rep = shift (restrictField O x.rep) (N x * r))
    {x : WPField r} {m : ℤ} (hm : (slide (regular ⊤ f) x).rep = shift (x.rep + regular ⊤ f) (-(m * r))) :
    N (slide (regular ⊤ f) x) = N x + m := by
  have h0 : restrictField O (regular ⊤ f) (unitTest O) = 0 := by
    rw [N4_1.restrictField_regular le_top (hf.locallyIntegrable.locallyIntegrableOn _),
      N25_2.regular_apply (hf.locallyIntegrable.locallyIntegrableOn _)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    show f z * unitTest O z = 0
    by_cases hz : z ∈ tsupport (unitTest O : ℂ → ℝ)
    · rw [h z hz, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have h1 : restrictField O (slide (regular ⊤ f) x).rep (unitTest O) = restrictField O x.rep (unitTest O) - m * r := by
    rw [hm, N29_12Fin.restrict_shift le_top, N4_1.restrictField_add le_top, N25_2Pin.shift_apply,
      N25_2Pin.mass_unitTest hO]
    show restrictField O x.rep (unitTest O) + restrictField O (regular ⊤ f) (unitTest O) + _ = _
    rw [h0]; ring
  rw [turn_eq hr hO hN, turn_eq hr hO hN, h1, sub_div, mul_div_cancel_right₀ _ hr.ne', Int.floor_sub_intCast]
  ring

/-! ### The stopped ray -/

theorem stop_fl (h : N40_2RepGrm.Fl e) (h0 : (0:ℂ) ∈ points W) (hW : IsCompact (closure (points W))) :
    Ray.stop ⊤ W e.sequence = e.exitRay W := by
  have hr := h.rg (p := default)
  have hWt : insideCompactly W ⊤ := ⟨hW, subset_univ _⟩
  obtain ⟨n, hn⟩ := N25_1Fin.exists_level hr.ex hWt
  rw [hr.stop_eq h0 hWt (subset_closure.trans hn)]
  exact h.exit_exit h0 (subset_closure.trans hn) (hr.ex.1 n).1.2.2.1

theorem abs_congr {T : ℝ} (h : SamePast e e' T) : e.absolute T = e'.absolute T :=
  ray_eq (Prod.ext (funext fun _ => h.U (mem_Iic.2 (min_le_left _ _))) (Prod.ext (funext fun _ =>
    h.X (mem_Iic.2 (min_le_left _ _))) (funext fun _ => h.η (mem_Iic.2 (min_le_left _ _)))))

/-- The stopped ray with its integer does not change under the turn. -/
theorem stopped_eq {m n n' : ℤ} (hl : Leaves W e) (h : SamePast e' (e.addIndex (-m)) (e.exitTime W)) (hn : n' = n + m) :
    (e'.exitRay W).addIndex n' = (e.exitRay W).addIndex n := by
  have h1 : e'.exitTime W = e.exitTime W :=
    N22_1Fin.exitTime_congr (a := e.addIndex (-m)) h.symm (V := W) (show Leaves W (e.addIndex (-m)) from hl) le_rfl
  unfold PlaneRay.exitRay
  rw [h1, abs_congr h, hn]
  refine ray_eq (Prod.ext (funext fun t => ?_) rfl)
  show e.U (min _ t) + ((-m : ℤ) : ℝ) * fullTurn + ((n + m : ℤ) : ℝ) * fullTurn = e.U (min _ t) + n * fullTurn
  push_cast; ring

theorem measurable_stopped {Ω : Type} [MeasurableSpace Ω] {f : Ω → PlaneRay} (hf : Measurable f)
    (hg : ∀ x, f x ∈ N22_1Fin.Good) (W : Window) {N : Ω → ℤ} (hN : Measurable N) :
    Measurable fun x => ((f x).exitRay W).addIndex (N x) := by
  have h : Measurable fun x => (f x).exitRay W := by
    rw [show (fun x => (f x).exitRay W) = N25_1Fin.cutRay W ∘ f from funext fun x => (N25_1Fin.cutRay_eq (hg x)).symm]
    exact (N25_1Fin.measurable_cutRay W).comp hf
  exact N22_1Fin.measurable_addIndexP.comp (hN.prodMk h)

/-- **The local reading of the ray of a run.** -/
theorem ray_loc (hp : p.sector K) (hF : Choice p F) {u : StrictPlan} (hu : u.valid)
    (hfl : ∀ᵐ x ∂wpField p.r, N40_2RepGrm.Fl (runF F u p x.rep).e) {W : ℕ → Window} {N : WPField p.r → ℤ}
    (h0 : (0:ℂ) ∈ points O) (hW : Wins O 0 W)
    (hN : ∀ x : WPField p.r, (Background.plane p.r).gauge.localize O x.rep = shift (restrictField O x.rep) (N x * p.r)) :
    RayLoc (Background.plane p.r) (wpField p.r) ModField.rep ⊤ (fun x => (runF F u p x.rep).e.sequence) N O W := by
  have hr : 0 < p.r := N21_3Fin.r_pos hp.2.2.1
  have hprob := (N22_1Fin.isWPField_wpField hr).1
  have hOn : (points O).Nonempty := ⟨0, h0⟩
  have hH : observed (ModField.rep : WPField p.r → PlaneField) ≤ ModField.instMeasurableSpace :=
    (N21_2.measurable_rep hr).comap_le
  have hO : sees (Background.plane p.r) ModField.rep O ≤ observed (ModField.rep : WPField p.r → PlaneField) :=
    (fdPlane hr (N21_2.measurable_rep hr) (N30_3FinSh.plane_law hr).symm).le O le_top
  refine ⟨fun _ => ⊥, monotone_const, fun _ => locS_bot (hO.trans hH) hH, fun _ => bot_le, fun k => ?_⟩
  -- the stopped ray with its integer
  let T : WPField p.r → PlaneRay := fun x => ((runF F u p x.rep).e.exitRay (W k)).addIndex (N x)
  have hT : ∀ᵐ x ∂wpField p.r, (Ray.stop ⊤ (W k) (runF F u p x.rep).e.sequence).addIndex (N x) = T x := by
    filter_upwards [hfl] with x hx
    rw [stop_fl hx (hW.zero k) (hW.cpt k)]
  obtain ⟨E, _, _, hE, -, -, hrd⟩ := run_read hp hF hu
  obtain ⟨f, hf, hg, hfe⟩ := exists_goodray (P := wpField p.r) (r := fun x => (runF F u p x.rep).e) hE (by
    filter_upwards [hrd, run_good hp hF hu] with x h1 ⟨_, S, j, θ, y, hs, hy⟩
    exact ⟨h1.1, hy.good hs⟩)
  have hTm : AEMeasurable T (wpField p.r) := ⟨_, measurable_stopped hf hg (W k) (measurable_turn hr hOn hN), by
    filter_upwards [hfe] with x hx
    show ((runF F u p x.rep).e.exitRay (W k)).addIndex (N x) = _
    rw [show (runF F u p x.rep).e = f x from hx]⟩
  have hTg : ∀ᵐ x ∂wpField p.r, T x ∈ N22_1Fin.Good := by
    filter_upwards [hfe] with x hx
    show ((runF F u p x.rep).e.exitRay (W k)).addIndex (N x) ∈ _
    rw [show (runF F u p x.rep).e = f x from hx]
    exact good_addIndex (good_abs (hg x) _) _
  -- the slides
  let C : Set ℂ := closure (points (W k)) ∪ tsupport (unitTest O : ℂ → ℝ)
  have hCc : IsCompact C := (hW.cpt k).union (unitTest O).hasCompactSupport
  have hCi : (interior C).Nonempty := ⟨0, mem_interior_iff_mem_nhds.2 (mem_of_superset
    ((W k).isOpen.mem_nhds (hW.zero k)) (subset_closure.trans subset_union_left))⟩
  have hCO : C ⊆ points O := union_subset (fun w hw => by have := hW.sub k w hw; rwa [add_zero] at this)
    (unitTest O).tsupport_subset
  have hWk : exitWindow (W k) ⊤ := ⟨hW.zero k, hW.conn k, hW.cpt k, subset_univ _⟩
  obtain ⟨-, G, hG, h3⟩ := slidePart p.r N22_1Fin.RayPath C O (fun x => rayCode (T x)) hr hCc hCi hCO
    (measurable_rayCode.comp_aemeasurable hTm) fun f => by
      let f' : zsSub ((closure (points (W k)))ᶜ : Set ℂ) :=
        ⟨f.1, f.2.1, f.2.2.1, fun z hz h => f.2.2.2 hz (Or.inl h)⟩
      filter_upwards [run_slide hp hF hu hWk f'] with x hx
      obtain ⟨m, hm⟩ := slide_rep f.1 hr x
      obtain ⟨h1, h2, -⟩ := hx m hm
      refine congrArg rayCode (stopped_eq h2 h1.ray (turn_slide' hr hOn f.2.1.continuous (fun z hz => ?_) hN hm))
      by_contra h
      exact f.2.2.2 (subset_tsupport _ h) (Or.inr hz)
  intro B hB
  refine ⟨(fun x : WPField p.r => (Background.plane p.r).gauge.localize O x.rep) ⁻¹'
    {k | rayDecode (G (reduceField p.r k)) ∈ B}, ?_, ?_⟩
  · refine (le_sup_right : sees (Background.plane p.r) ModField.rep O ≤ _) _ ⟨_, ?_, rfl⟩
    exact (measurable_rayDecode.comp (hG.comp (N21_2Fin.measurable_reduce p.r))) hB
  · filter_upwards [h3, hT, hTg] with x h4 h5 h6
    show (Ray.stop ⊤ (W k) (runF F u p x.rep).e.sequence).addIndex (N x) ∈ B ↔
      rayDecode (G (reduceField p.r (reduceField p.r (restrictField O x.rep)).rep)) ∈ B
    rw [(N25_2Pin.rep_spec hOn hr _).1, h5]
    rw [show G (reduceField p.r (restrictField O x.rep)) = rayCode (T x) from h4, rayDecode_rayCode h6]

end IGBlueprint.Lib.N40_2Rep
