import IGBlueprint.Lib.N40_3FinDefs
import IGBlueprint.Lib.N40_3FinTop
import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.Lib.N29_1X
import IGBlueprint.Lib.N40_2RepTwin

/-!
# Node 40.3: one more change, without probability

`delay_valid`: a delayed stop is a stop. `run_snoc`: one more change is one more step. `Ln e x`: the logarithm of the tip of
`e` is the proper line `x` which `HeldRay.proper` speaks of (`ln_of_proper`). `tipLog_step`: before the change the logarithm
does not see the change. `change_stages`, `change_angle`: the record after the change.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N40_2Rep (run step change)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-! ### Delayed stops -/

theorem byTime_delay {T : PlaneStop} {q : ℝ} {r : Instructions} {e : PlaneRay} {t : ℝ} :
    (delay T q).byTime r e t ↔ T.byTime r e (t - q) := by
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨s', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨s', by linarith, h1⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s + q, by linarith, Option.map_eq_some_iff.2 ⟨s, h, rfl⟩⟩

theorem past_mono {e f : PlaneRay} {s t : ℝ} (hst : s ≤ t) (h : e.past t = f.past t) : e.past s = f.past s := by
  funext u
  have h1 := congrFun h (min u s)
  have h2 : min (min u s) t = min u s := min_eq_left ((min_le_right _ _).trans hst)
  simp only [PlaneRay.past] at h1 ⊢
  rwa [h2] at h1

theorem delay_valid {T : PlaneStop} (hT : T.valid) {q : ℝ} (hq : 0 ≤ q) : (delay T q).valid := by
  refine ⟨?_, fun r e s h i hi => ?_, fun r e f t h => ?_⟩
  · exact (N40_2Rep.measurable_optMap (measurable_id.add_const q)).comp hT.1
  · obtain ⟨s', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    have := hT.2.1 r e s' h1 i hi
    linarith
  · rw [byTime_delay, byTime_delay]
    exact hT.2.2 r e f _ (past_mono (by linarith) h)

/-! ### Plans -/

variable {θ₀ θ : ℝ} {v : List (PlaneStop × ℝ)} {T : PlaneStop} {p : Seed} {h : PlaneField}

theorem snoc_valid : (snoc θ₀ v T θ).valid ↔ (⟨θ₀, v⟩ : StrictPlan).valid ∧ T.valid ∧ θ ∈ strictAngles := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun j hj => h2 j (List.mem_append_left _ hj)⟩, h2 (T, θ) (by simp [snoc])⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun j hj => ?_⟩
    rcases List.mem_append.1 hj with hj | hj
    · exact h2 j hj
    · rw [List.mem_singleton.1 hj]; exact h3

theorem run_snoc : run (snoc θ₀ v T θ) p h = step p h (run ⟨θ₀, v⟩ p h) (T, θ) := by
  simp only [run, snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem step_done {c : HeldRay} (hc : c.done = true) : step p h c (T, θ) = c := ite_eq_left hc

theorem step_none {c : HeldRay} (hc : c.done = false) (hT : T c.stages c.e = none) :
    step p h c (T, θ) = {c with done := true} := by
  unfold step; rw [ite_eq_right (by rw [hc]; exact Bool.false_ne_true)]; simp only [hT]

theorem step_some {c : HeldRay} (hc : c.done = false) {s : ℝ} (hT : T c.stages c.e = some s) :
    step p h c (T, θ) = change c p h s θ := by
  unfold step; rw [ite_eq_right (by rw [hc]; exact Bool.false_ne_true)]; simp only [hT]

theorem change_stages (c : HeldRay) (s : ℝ) : (change c p h s θ).stages = c.stages ++ [(c.angle, s)] := rfl
theorem change_angle (c : HeldRay) (s : ℝ) : (change c p h s θ).angle = θ := rfl

/-- Before the change the logarithm does not see the change. -/
theorem tipLog_change (c : HeldRay) {s t : ℝ} (ht : t < s) : (change c p h s θ).e.tipLog t = c.e.tipLog t := by
  refine N29_1.tipLog_congr (ite_eq_left ht) ?_
  unfold PlaneRay.trace
  congr 1
  exact image_congr fun r hr => ite_eq_left (lt_of_le_of_lt hr ht)

/-- The angle of a held ray is one of the angles of the plan. -/
theorem angle_mem (u : StrictPlan) : (run u p h).angle = u.first ∨ ∃ j ∈ u.changes, (run u p h).angle = j.2 := by
  obtain ⟨θ₀, v⟩ := u
  induction v using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton v j ih =>
    obtain ⟨T, θ⟩ := j
    have key : (run ⟨θ₀, v ++ [(T, θ)]⟩ p h).angle = (run ⟨θ₀, v⟩ p h).angle ∨
        (run ⟨θ₀, v ++ [(T, θ)]⟩ p h).angle = θ := by
      have h1 : run ⟨θ₀, v ++ [(T, θ)]⟩ p h = _ := run_snoc (θ₀ := θ₀) (v := v) (T := T) (θ := θ)
      rw [h1]
      rcases hd : (run ⟨θ₀, v⟩ p h).done with _ | _
      · rcases hT : T (run ⟨θ₀, v⟩ p h).stages (run ⟨θ₀, v⟩ p h).e with _ | s
        · exact Or.inl (by rw [step_none hd hT])
        · exact Or.inr (by rw [step_some hd hT]; rfl)
      · exact Or.inl (by rw [step_done hd])
    rcases key with h1 | h1
    · rcases ih with h2 | ⟨j, hj, h2⟩
      · exact Or.inl (h1.trans h2)
      · exact Or.inr ⟨j, List.mem_append_left _ hj, h1.trans h2⟩
    · exact Or.inr ⟨(T, θ), by simp, h1⟩

theorem angle_strict {u : StrictPlan} (hu : u.valid) : (run u p h).angle ∈ strictAngles := by
  rcases angle_mem (p := p) (h := h) u with h1 | ⟨j, hj, h1⟩
  · rw [h1]; exact hu.1
  · rw [h1]; exact (hu.2 j hj).2

/-! ### The line of a held ray -/

/-- The logarithm of the tip is a proper line and gives the lift. -/
structure Ln (c : HeldRay) (p : Seed) (θ : ℝ) : Prop where
  line : ProperLine c.e.tipLog
  pos : (c.lifted p θ).pos = c.e.tipLog

theorem tipProps_of_proper {c : HeldRay} (hc : c.proper p θ) : N29_1.TipProps c.e := by
  obtain ⟨hg, hl, h1⟩ := hc
  refine ⟨N24_5.continuous_η_of_generated hg, (hg 0).1, ?_⟩
  have h2 : Tendsto (fun t => Real.exp ((c.lifted p θ).pos t).re) atTop atTop :=
    Real.tendsto_exp_atTop.comp hl.2.2.2.2
  refine tendsto_norm_atTop_iff_cobounded.1 (h2.congr fun t => ?_)
  rw [← (h1 t).2.1, Complex.norm_exp]

theorem ln_of_proper {c : HeldRay} (hc : c.proper p θ) : Ln c p θ := by
  have h0 : c.e.addIndex 0 = c.e := by
    show (⟨fun s => c.e.U s + (0 : ℤ) * fullTurn, c.e.X, c.e.η⟩ : PlaneRay) = c.e
    simp
  have h1 : (c.lifted p θ).pos = c.e.tipLog := by
    have h2 := N29_1.logLine_pos (tipProps_of_proper hc) 0 0 ⊤ rfl p θ
    rw [h0] at h2
    refine h2.trans (funext fun t => ?_)
    show deck (0 + 0) _ = _
    unfold deck; push_cast; ring
  exact ⟨h1 ▸ N29_1.properLine_of_isLine hc.2.1, h1⟩

end IGBlueprint.Lib.N40_3Fin
