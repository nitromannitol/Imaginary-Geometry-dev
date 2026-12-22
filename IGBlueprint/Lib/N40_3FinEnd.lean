import IGBlueprint.Lib.N40_3FinSpl
import IGBlueprint.Lib.N40_3FinOff
import IGBlueprint.Lib.N40_2RepFinal

/-!
# Node 40.3 from three steps

`n40_3_of_join`: the shared statement of node 40.3 from `RecruitPart`, `PersistPart` and `JoinPart` only.
`n40_3_of_near`: the same with `NearPart` and `TipPart` in the place of `JoinPart`.

The old ray is off both walls at rational times arbitrarily soon after the switch (`Dense`); the ray with this delay is
confined (`delayed_one`); so the points of the ray soon after the switch are in the closed band; soon after the switch it is
off each wall at some time, and from there on the contact rule keeps it in the band (`after_band`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N40_2Rep (run step change sector_q_lt Repaired40_2 n40_2_rep)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {p : Seed} {K : ℝ}

/-! ### One change, without probability -/

/-- **A ray which is in the band soon after its last switch stays in the band.** -/
theorem after_band (hp : p.sector K) {c : HeldRay} {h : PlaneField} {s θ θ₁ θ₂ b : ℝ} (hθ : θ ∈ strictAngles)
    (hL : ProperLine (wl p (π/2) h)) (hR : ProperLine (wl p (3*π/2) h)) (h1 : Ln c p θ₁)
    (h2 : Ln (change c p h s θ) p θ₂) (hs : ∀ i ∈ c.stages, i.2 ≤ s) (hA : After p h (change c p h s θ))
    (hb : ∀ t, Band p h (c.e.tipLog t)) (hsb : s < b)
    (hn : ∀ t ∈ Ioo s b, Band p h ((change c p h s θ).e.tipLog t)) (t : ℝ) :
    Band p h ((change c p h s θ).e.tipLog t) := by
  rcases le_or_gt t s with ht | ht
  · rw [tipLog_change_le h1 h2 ht]; exact hb t
  have hr : ∀ r, s < r → Rules p h θ (change c p h s θ).e.tipLog r := fun r hr => by
    refine hA (by rw [change_stages]; simp) r fun i hi => ?_
    rw [change_stages] at hi
    rcases List.mem_append.1 hi with hi | hi
    · exact (hs i hi).trans_lt hr
    · rw [List.mem_singleton.1 hi]; exact hr
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := diff_facts hp hθ
  set m := min b t with hm
  have hsm : s < m := lt_min hsb ht
  have key : ∀ f : ℝ → ℂ, (¬ (change c p h s θ).e.tipLog '' Icc (s + (m-s)/3) (s + (m-s)/2) ⊆ range f) →
      ∃ r, s ≤ r ∧ r ≤ t ∧ r ∈ Ioo s b ∧ (change c p h s θ).e.tipLog r ∉ range f := fun f hf => by
    obtain ⟨_, ⟨r, hr, rfl⟩, h3⟩ := not_subset.1 hf
    have e1 : s < r := by linarith [hr.1]
    have e2 : r < m := by linarith [hr.2]
    exact ⟨r, e1.le, (e2.trans_le (min_le_right _ _)).le, ⟨e1, e2.trans_le (min_le_left _ _)⟩, h3⟩
  constructor
  · have hc := fun r q (hq : s < q) he => (hr q hq).1 r he
    obtain ⟨r, r1, r2, r3, r4⟩ := key _ (no_shared hL h2.line hc (by linarith) (by linarith))
    exact stays (e := .left) hL h2.line hc (not_dir_left d1 d2) r1 (mem_side hL (e := .left) (hn r r3).1 r4) r2
  · have hc := fun r q (hq : s < q) he => (hr q hq).2 r he
    obtain ⟨r, r1, r2, r3, r4⟩ := key _ (no_shared hR h2.line hc (by linarith) (by linarith))
    exact stays (e := .right) hR h2.line hc (not_dir_right d3 d4) r1 (mem_side hR (e := .right) (hn r r3).2 r4) r2

/-- A ray which has never switched is the origin ray of the plan. -/
theorem start_of_nil {θ₀ : ℝ} {v : List (PlaneStop × ℝ)} {h : PlaneField} (hs : (run ⟨θ₀, v⟩ p h).stages = []) :
    (run ⟨θ₀, v⟩ p h).e = (run ⟨θ₀, []⟩ p h).e := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v j ih =>
    obtain ⟨T, θ⟩ := j
    have e : run ⟨θ₀, v ++ [(T, θ)]⟩ p h = step p h (run ⟨θ₀, v⟩ p h) (T, θ) := run_snoc
    rw [e] at hs ⊢
    rcases hd : (run ⟨θ₀, v⟩ p h).done with _ | _
    · rcases hT : T (run ⟨θ₀, v⟩ p h).stages (run ⟨θ₀, v⟩ p h).e with _ | s
      · rw [step_none hd hT] at hs ⊢; exact ih hs
      · rw [step_some hd hT, change_stages] at hs
        simp at hs
    · rw [step_done hd] at hs ⊢; exact ih hs

/-! ### Delays for which the tip is off the walls -/

/-- **For every delay for which the tip is off the walls the delayed ray is confined.** -/
theorem delayed_one (h2 : Repaired40_2) (h1 : StrandPart) (hp : p.sector K) {θ₀ θ q : ℝ} {v : List (PlaneStop × ℝ)}
    {T : PlaneStop} (hu : (snoc θ₀ v T θ).valid) (hq : 0 < q) (hv : Conf p ⟨θ₀, v⟩) : ∀ᵐ h ∂wpField p.r,
    let c := run ⟨θ₀, v⟩ p h.rep
    c.done = false → ∀ s, T c.stages c.e = some s →
      c.e.tipLog (s + q) ∉ range (wl p (π/2) h.rep) → c.e.tipLog (s + q) ∉ range (wl p (3*π/2) h.rep) →
        ∀ t, Band p h.rep ((run (snoc θ₀ v (delay T q) θ) p h.rep).e.tipLog t) := by
  obtain ⟨hv0, hT, hθ⟩ := snoc_valid.1 hu
  have hu' : (snoc θ₀ v (delay T q) θ).valid := snoc_valid.2 ⟨hv0, delay_valid hT hq.le, hθ⟩
  filter_upwards [hv, ae_ln h2 hp hv0, ae_ln h2 hp hu', ae_after h1 hp hu', ae_lines hp] with h a1 a3 a4 a5 a6
  intro c hd s hs o1 o2 t
  rw [run_snoc] at a4 a5 ⊢
  have hs' : delay T q c.stages c.e = some (s + q) := by rw [delay, hs]; rfl
  rw [step_some hd hs'] at a4 a5 ⊢
  refine change_band hp hθ a6.1 a6.2 a3 a4 (fun i hi => ?_) a5 a1 ⟨o1, o2⟩ t
  have := hT.2.1 _ _ _ hs i hi
  linarith

/-- **The old ray is off both walls** at rational delays in every interval. -/
theorem off_dense (h2 : Repaired40_2) (h1 : StrandPart) (hp : p.sector K) {θ₀ : ℝ} {v : List (PlaneStop × ℝ)}
    (hv : (⟨θ₀, v⟩ : StrictPlan).valid) : ∀ᵐ h ∂wpField p.r,
    let c := run ⟨θ₀, v⟩ p h.rep
    ∀ s, (∀ i ∈ c.stages, i.2 ≤ s) → ∀ δ > 0, ∃ q : ℚ, 0 < q ∧ (q : ℝ) < δ ∧
      c.e.tipLog (s + q) ∉ range (wl p (π/2) h.rep) ∧ c.e.tipLog (s + q) ∉ range (wl p (3*π/2) h.rep) := by
  have hg := hp.2.2.1
  have hk := sector_q_lt hp
  obtain ⟨hσ, hr⟩ := sigma_facts hp
  have hrσ : π ≤ p.r / p.σ := (le_div_iff₀ hσ).2 hr
  obtain ⟨e1, e2⟩ : θ₀ ∈ Ioo (π/2) (3*π/2) := hv.1
  filter_upwards [ae_ln h2 hp hv, ae_after h1 hp hv, ae_lines hp,
    wall_off hg hk (α := π/2) (β := θ₀) ⟨by linarith, by linarith⟩,
    wall_off hg hk (α := θ₀) (β := 3*π/2) ⟨by linarith, by linarith⟩] with h a1 a2 a3 a4 a5
  intro c s hs δ hδ
  have hoff : (∀ u v, s < u → u < v → ¬ c.e.tipLog '' Icc u v ⊆ range (wl p (π/2) h.rep)) ∧
      ∀ u v, s < u → u < v → ¬ c.e.tipLog '' Icc u v ⊆ range (wl p (3*π/2) h.rep) := by
    by_cases hne : c.stages = []
    · have h5 : c.e.tipLog = wl p θ₀ h.rep := by
        rw [← a1.pos]
        show (sheets p θ₀ c.e.sequence 0).pos = _
        rw [start_of_nil hne]; rfl
      rw [h5]
      exact ⟨fun u v _ huv => a4.2 u v huv, fun u v _ huv => a5.1 u v huv⟩
    · have hr : ∀ r, s < r → Rules p h.rep c.angle c.e.tipLog r := fun r hr =>
        a2 hne r fun i hi => (hs i hi).trans_lt hr
      exact ⟨fun u v hu huv => no_shared a3.1 a1.line (fun r q hq he => (hr q hq).1 r he) hu huv,
        fun u v hu huv => no_shared a3.2 a1.line (fun r q hq he => (hr q hq).2 r he) hu huv⟩
  obtain ⟨q, hq, h6, h7⟩ := exists_off (x := fun r => c.e.tipLog (s + r)) (a := 0) (u := δ/3) (v := δ/2) a3.1 a3.2
    (a1.line.cont.comp (continuous_const.add continuous_id)).continuousOn
    (fun u v hu huv h => hoff.1 (s+u) (s+v) (by linarith) (by linarith) (by
      rintro _ ⟨r, hr, rfl⟩
      exact h ⟨r - s, ⟨by linarith [hr.1], by linarith [hr.2]⟩, by simp⟩))
    (fun u v hu huv h => hoff.2 (s+u) (s+v) (by linarith) (by linarith) (by
      rintro _ ⟨r, hr, rfl⟩
      exact h ⟨r - s, ⟨by linarith [hr.1], by linarith [hr.2]⟩, by simp⟩)) (by linarith) (by linarith)
  exact ⟨q, by have := hq.1; exact_mod_cast (by linarith : (0:ℝ) < q), by linarith [hq.2], h6, h7⟩

/-! ### One more change -/

/-- What the step at the switch gives: the points of the ray soon after the switch are in the band. -/
def Soon (p : Seed) (θ₀ : ℝ) (v : List (PlaneStop × ℝ)) (T : PlaneStop) (θ : ℝ) : Prop :=
  ∀ᵐ h ∂wpField p.r, let c := run ⟨θ₀, v⟩ p h.rep
    c.done = false → ∀ s, T c.stages c.e = some s → ∃ b > s, ∀ t ∈ Ioo s b,
      Band p h.rep ((run (snoc θ₀ v T θ) p h.rep).e.tipLog t)

theorem conf_of_soon (h2 : Repaired40_2) (h1 : StrandPart) (hp : p.sector K) {θ₀ θ : ℝ}
    {v : List (PlaneStop × ℝ)} {T : PlaneStop} (hu : (snoc θ₀ v T θ).valid) (hv : Conf p ⟨θ₀, v⟩)
    (hS : Soon p θ₀ v T θ) : Conf p (snoc θ₀ v T θ) := by
  obtain ⟨hv0, hT, hθ⟩ := snoc_valid.1 hu
  filter_upwards [hv, hS, ae_ln h2 hp hv0, ae_ln h2 hp hu, ae_after h1 hp hu, ae_lines hp] with h a1 a2 a3 a4 a5 a6 t
  rw [run_snoc] at a2 a4 a5 ⊢
  set c := run ⟨θ₀, v⟩ p h.rep with hc
  rcases hd : c.done with _ | _
  · rcases hs : T c.stages c.e with _ | s
    · rw [step_same (Or.inr hs)]; exact a1 t
    · obtain ⟨b, hb, h3⟩ := a2 hd s hs
      rw [step_some hd hs] at a4 a5 h3 ⊢
      exact after_band hp hθ a6.1 a6.2 a3 a4 (fun i hi => (hT.2.1 _ _ _ hs i hi).le) a5 a1 hb h3 t
  · rw [step_same (Or.inl hd)]; exact a1 t

theorem soon_of_join (h2 : Repaired40_2) (h1 : StrandPart) (h3 : JoinPart) (hp : p.sector K) {θ₀ θ : ℝ}
    {v : List (PlaneStop × ℝ)} {T : PlaneStop} (hu : (snoc θ₀ v T θ).valid) (hv : Conf p ⟨θ₀, v⟩) :
    Soon p θ₀ v T θ := by
  obtain ⟨hv0, hT, -⟩ := snoc_valid.1 hu
  have a1 : ∀ᵐ h ∂wpField p.r, ∀ q : ℚ, 0 < q → let c := run ⟨θ₀, v⟩ p h.rep
      c.done = false → ∀ s, T c.stages c.e = some s →
        c.e.tipLog (s + q) ∉ range (wl p (π/2) h.rep) → c.e.tipLog (s + q) ∉ range (wl p (3*π/2) h.rep) →
          ∀ t, Band p h.rep ((run (snoc θ₀ v (delay T q) θ) p h.rep).e.tipLog t) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < q
    · filter_upwards [delayed_one h2 h1 hp hu (q := q) (by exact_mod_cast hq) hv] with h h4 _ using h4
    · exact ae_of_all _ fun _ h => absurd h hq
  filter_upwards [a1, off_dense h2 h1 hp hv0, h3 K p θ₀ v T θ hp hu] with h b1 b2 b3
  intro c hd s hs
  obtain ⟨b, hb, h4⟩ := b3 hd s hs
  refine ⟨b, hb, fun t ht => ?_⟩
  have h5 : (run (snoc θ₀ v T θ) p h.rep).e.tipLog t ∈ closure {x | Band p h.rep x} := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, h6⟩ := h4 t ht ε hε
    obtain ⟨q, q1, q2, q3, q4⟩ := b2 s (fun i hi => (hT.2.1 _ _ _ hs i hi).le) δ hδ
    obtain ⟨r, hr⟩ := h6 q q1 q2
    exact ⟨_, b1 q q1 hd s hs q3 q4 r, by rwa [dist_comm]⟩
  rwa [(isClosed_band p h.rep).closure_eq] at h5

theorem soon_of_near (h2 : Repaired40_2) (h1 : StrandPart) (h3 : NearPart) (h4 : TipPart) (hp : p.sector K) {θ₀ θ : ℝ}
    {v : List (PlaneStop × ℝ)} {T : PlaneStop} (hu : (snoc θ₀ v T θ).valid) (hv : Conf p ⟨θ₀, v⟩) :
    Soon p θ₀ v T θ := by
  obtain ⟨q, hq, hq0, ht⟩ := h4 K p θ₀ v T θ hp hu
  filter_upwards [ae_all_iff.2 fun n => delayed_band h2 h1 hp hu (hq n) hv (ht n), h3 K p θ₀ v T θ hp hu q hq hq0]
    with h b1 b2
  intro c hd s hs
  obtain ⟨b, hb, h5⟩ := b2 hd s hs
  refine ⟨b, hb, fun t ht => ?_⟩
  refine closure_minimal (iUnion_subset fun n => ?_) (isClosed_band p h.rep) (h5 t ht)
  rintro _ ⟨r, rfl⟩
  exact b1 n r

/-! ### The node -/

theorem n40_3_of_soon (h1 : StrandPart)
    (hS : ∀ {K : ℝ} {p : Seed}, p.sector K → ∀ {θ₀ θ : ℝ} {v : List (PlaneStop × ℝ)} {T : PlaneStop},
      (snoc θ₀ v T θ).valid → Conf p ⟨θ₀, v⟩ → Soon p θ₀ v T θ) : Repaired40_3 := by
  have h2 := n40_2_rep
  intro K p C hp hC hv
  have key : ∀ (θ₀ : ℝ) (v : List (PlaneStop × ℝ)), (⟨θ₀, v⟩ : StrictPlan).valid → Conf p ⟨θ₀, v⟩ := by
    intro θ₀ v
    induction v using List.reverseRecOn with
    | nil =>
      intro hu
      filter_upwards [base_part hp hu.1, ae_ln h2 hp hu] with h a1 a2 t
      have h5 : (run ⟨θ₀, []⟩ p h.rep).e.tipLog = wl p θ₀ h.rep := a2.pos.symm
      rw [h5]; exact a1 t
    | append_singleton v j ih =>
      obtain ⟨T, θ⟩ := j
      intro hu
      have hu' : (snoc θ₀ v T θ).valid := hu
      have hc := ih (snoc_valid.1 hu').1
      exact conf_of_soon h2 h1 hp hu' hc (hS hp hu' hc)
  refine (ae_ball_iff hC).2 fun u hu => ?_
  filter_upwards [key u.first u.changes (hv u hu), ae_ln h2 hp (hv u hu)] with h a1 a2
  rintro _ ⟨t, rfl⟩
  rw [a2.pos]
  exact a1 t

/-- **Node 40.3** in the shared wording, from helpers after a switch, persistence, and the joining of small delays. -/
theorem n40_3_of_join (h1 : RecruitPart) (h2 : PersistPart) (h3 : JoinPart) : Repaired40_3 :=
  have h := strand_of n40_2_rep h1 h2
  n40_3_of_soon h fun hp _ _ _ _ hu hv => soon_of_join n40_2_rep h h3 hp hu hv

/-- **Node 40.3** in the shared wording, with one sequence of delays for which the tip is not on a wall. -/
theorem n40_3_of_near (h1 : RecruitPart) (h2 : PersistPart) (h3 : NearPart) (h4 : TipPart) : Repaired40_3 :=
  have h := strand_of n40_2_rep h1 h2
  n40_3_of_soon h fun hp _ _ _ _ hu hv => soon_of_near n40_2_rep h h3 h4 hp hu hv

end IGBlueprint.Lib.N40_3Fin
