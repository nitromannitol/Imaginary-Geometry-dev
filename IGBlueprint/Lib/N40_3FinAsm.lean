import IGBlueprint.Lib.N40_3FinRun
import IGBlueprint.Lib.N40_3FinWall

/-!
# Node 40.3: the assembly

`n40_3_of`: the shared statement of node 40.3 from the shared statement of node 40.2 and the three steps of
`Lib/N40_3FinDefs.lean`.

The induction is on the number of changes. The old ray is confined. Delay the last change by a short time: the tip is then
strictly between the walls (`TipPart`), so the contact rule at all later times (`StrandPart` with 29.12) keeps the delayed
ray in the band (`delayed_band`). The band is closed, and the delayed rays converge (`DelayPart`). A contact at the time of
the change itself, a repeated visit and a contact at the start need no separate argument.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N40_2Rep (run step change sector_q_lt Repaired40_2)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {p : Seed} {K : ℝ}

/-- The rays of 40.2 are lines. -/
theorem ae_ln (h2 : Repaired40_2) (hp : p.sector K) {u : StrictPlan} (hu : u.valid) :
    ∀ᵐ h ∂wpField p.r, Ln (run u p h.rep) p u.first := by
  have h3 := (h2 K p {u} hp (countable_singleton u) (by rintro _ rfl; exact hu)).2.2.1
  exact h3.mono fun h h4 => ln_of_proper (h4 u rfl).2

/-- The contact rule after the last switch. -/
def After (p : Seed) (h : PlaneField) (c : HeldRay) : Prop :=
  c.stages ≠ [] → ∀ t, (∀ i ∈ c.stages, i.2 < t) → Rules p h c.angle c.e.tipLog t

theorem ae_after (h1 : StrandPart) (hp : p.sector K) {u : StrictPlan} (hu : u.valid) :
    ∀ᵐ h ∂wpField p.r, After p h.rep (run u p h.rep) := by
  have hk : flowing p.q := flowing_of hp.2.2.1 (sector_q_lt hp)
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 @N28_2Proof.n28_2 hk
  let A : Set ℝ := insert u.first {x | x ∈ u.changes.map Prod.snd}
  have hA : A.Countable := (List.finite_toSet _).countable.insert _
  have hAs : ∀ φ ∈ A, φ ∈ strictAngles := by
    rintro φ (rfl | hφ)
    · exact hu.1
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hφ
      exact (hu.2 j hj).2
  have h3 := (ae_ball_iff hA).2 fun φ hφ => wall_rule hp hk hG hF 0 (hAs φ hφ)
  filter_upwards [h1 K p u hp hu hk hG F hF 0, h3] with h a1 a2 hne t ht
  refine a2 _ ?_ _ t (a1 hne t ht)
  rcases angle_mem (p := p) (h := h.rep) u with h4 | ⟨j, hj, h4⟩
  · rw [h4]; exact mem_insert _ _
  · rw [h4]; exact mem_insert_of_mem _ (List.mem_map_of_mem hj)

/-- The rays before and after a change are at the same place at the time of the change. -/
theorem tipLog_change_le {c : HeldRay} {h : PlaneField} {s θ θ₁ θ₂ t : ℝ} (h1 : Ln c p θ₁)
    (h2 : Ln (change c p h s θ) p θ₂) (ht : t ≤ s) : (change c p h s θ).e.tipLog t = c.e.tipLog t := by
  have h3 : EqOn (change c p h s θ).e.tipLog c.e.tipLog (closure (Iio s)) :=
    EqOn.closure (fun r hr => tipLog_change c hr) h2.line.cont h1.line.cont
  rw [closure_Iio] at h3
  exact h3 ht

/-- **A change at a time when the tip is strictly between the walls** keeps the ray in the band. Deterministic. -/
theorem change_band (hp : p.sector K) {c : HeldRay} {h : PlaneField} {s θ θ₁ θ₂ : ℝ} (hθ : θ ∈ strictAngles)
    (hL : ProperLine (wl p (π/2) h)) (hR : ProperLine (wl p (3*π/2) h)) (h1 : Ln c p θ₁)
    (h2 : Ln (change c p h s θ) p θ₂) (hs : ∀ i ∈ c.stages, i.2 ≤ s) (hA : After p h (change c p h s θ))
    (hb : ∀ t, Band p h (c.e.tipLog t)) (ho : c.e.tipLog s ∉ range (wl p (π/2) h) ∧ c.e.tipLog s ∉ range (wl p (3*π/2) h))
    (t : ℝ) : Band p h ((change c p h s θ).e.tipLog t) := by
  rcases le_total t s with ht | ht
  · rw [tipLog_change_le h1 h2 ht]; exact hb t
  have hr : ∀ r, s < r → Rules p h θ (change c p h s θ).e.tipLog r := fun r hr => by
    refine hA (by rw [change_stages]; simp) r fun i hi => ?_
    rw [change_stages] at hi
    rcases List.mem_append.1 hi with hi | hi
    · exact (hs i hi).trans_lt hr
    · rw [List.mem_singleton.1 hi]; exact hr
  have h0 := tipLog_change_le h1 h2 le_rfl
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := diff_facts hp hθ
  constructor
  · refine stays (e := .left) (a := s) hL h2.line (fun r q hq he => (hr q hq).1 r he) (not_dir_left d1 d2) le_rfl ?_ ht
    rw [h0]
    exact mem_side hL (e := .left) (hb s).1 ho.1
  · refine stays (e := .right) (a := s) hR h2.line (fun r q hq he => (hr q hq).2 r he) (not_dir_right d3 d4) le_rfl ?_ ht
    rw [h0]
    exact mem_side hR (e := .right) (hb s).2 ho.2

theorem ae_lines (hp : p.sector K) : ∀ᵐ h ∂wpField p.r,
    ProperLine (wl p (π/2) h.rep) ∧ ProperLine (wl p (3*π/2) h.rep) := by
  have hg := hp.2.2.1
  have hk := sector_q_lt hp
  choose S hS using fun α => exists_wall hg hk α
  filter_upwards [ae_wl hg hk hS (π/2), ae_wl hg hk hS (3*π/2)] with h a b using ⟨a.2, b.2⟩

/-- The ray of the plan is in the band. -/
def Conf (p : Seed) (u : StrictPlan) : Prop := ∀ᵐ h ∂wpField p.r, ∀ t, Band p h.rep ((run u p h.rep).e.tipLog t)

theorem step_same {c : HeldRay} {h : PlaneField} {T : PlaneStop} {θ : ℝ}
    (hc : c.done = true ∨ T c.stages c.e = none) : (step p h c (T, θ)).e = c.e := by
  rcases hd : c.done with _ | _
  · rw [step_none hd (hc.resolve_left (by rw [hd]; exact Bool.false_ne_true))]
  · rw [step_done hd]

/-- **The delayed ray is confined.** -/
theorem delayed_band (h2 : Repaired40_2) (h1 : StrandPart) (hp : p.sector K) {θ₀ θ q : ℝ} {v : List (PlaneStop × ℝ)}
    {T : PlaneStop} (hu : (snoc θ₀ v T θ).valid) (hq : 0 < q) (hv : Conf p ⟨θ₀, v⟩)
    (ht : ∀ᵐ h ∂wpField p.r, let c := run ⟨θ₀, v⟩ p h.rep
      c.done = false → ∀ s, T c.stages c.e = some s →
        c.e.tipLog (s + q) ∉ range (lowLine p h.rep).pos ∧ c.e.tipLog (s + q) ∉ range (highLine p h.rep).pos) :
    Conf p (snoc θ₀ v (delay T q) θ) := by
  obtain ⟨hv0, hT, hθ⟩ := snoc_valid.1 hu
  have hu' : (snoc θ₀ v (delay T q) θ).valid := snoc_valid.2 ⟨hv0, delay_valid hT hq.le, hθ⟩
  filter_upwards [hv, ht, ae_ln h2 hp hv0, ae_ln h2 hp hu', ae_after h1 hp hu', ae_lines hp] with h a1 a2 a3 a4 a5 a6 t
  rw [run_snoc] at a4 a5 ⊢
  set c := run ⟨θ₀, v⟩ p h.rep with hc
  rcases hd : c.done with _ | _
  · rcases hs : T c.stages c.e with _ | s
    · rw [step_same (Or.inr (by rw [delay, hs]; rfl))]; exact a1 t
    · have hs' : delay T q c.stages c.e = some (s + q) := by rw [delay, hs]; rfl
      rw [step_some hd hs'] at a4 a5 ⊢
      refine change_band hp hθ a6.1 a6.2 a3 a4 (fun i hi => ?_) a5 a1 (a2 hd s hs) t
      have := hT.2.1 _ _ _ hs i hi
      linarith
  · rw [step_same (Or.inl hd)]; exact a1 t

theorem isClosed_band (p : Seed) (h : PlaneField) : IsClosed {x | Band p h x} := isClosed_closure.inter isClosed_closure

/-- **One more change.** -/
theorem conf_snoc (h2 : Repaired40_2) (h1 : StrandPart) (h3 : DelayPart) (h4 : TipPart) (hp : p.sector K) {θ₀ θ : ℝ}
    {v : List (PlaneStop × ℝ)} {T : PlaneStop} (hu : (snoc θ₀ v T θ).valid) (hv : Conf p ⟨θ₀, v⟩) :
    Conf p (snoc θ₀ v T θ) := by
  obtain ⟨q, hq, hq0, ht⟩ := h4 K p θ₀ v T θ hp hu
  have a1 := ae_all_iff.2 fun n => delayed_band h2 h1 hp hu (hq n) hv (ht n)
  have a2 : ∀ᵐ h ∂wpField p.r, ∀ t : ℚ, Band p h.rep ((run (snoc θ₀ v T θ) p h.rep).e.tipLog t) := by
    refine ae_all_iff.2 fun t => ?_
    obtain ⟨ns, -, h5⟩ := (h3 K p θ₀ v T θ hp hu q hq hq0 t).exists_seq_tendsto_ae
    filter_upwards [a1, h5] with h b1 b2
    exact (isClosed_band p h.rep).mem_of_tendsto b2 (Eventually.of_forall fun n => b1 (ns n) t)
  filter_upwards [a2, ae_ln h2 hp hu] with h b1 b2 t
  have h6 := (isClosed_band p h.rep).preimage b2.line.cont
  have h7 : closure (range ((↑) : ℚ → ℝ)) ⊆ _ := closure_minimal (by rintro _ ⟨r, rfl⟩; exact b1 r) h6
  exact h7 (Rat.denseRange_cast t)

theorem conf_plan (h2 : Repaired40_2) (h1 : StrandPart) (h3 : DelayPart) (h4 : TipPart) (hp : p.sector K) {θ₀ : ℝ}
    (v : List (PlaneStop × ℝ)) (hu : (⟨θ₀, v⟩ : StrictPlan).valid) : Conf p ⟨θ₀, v⟩ := by
  induction v using List.reverseRecOn with
  | nil =>
    filter_upwards [base_part hp hu.1, ae_ln h2 hp hu] with h a1 a2 t
    have h5 : (run ⟨θ₀, []⟩ p h.rep).e.tipLog = wl p θ₀ h.rep := a2.pos.symm
    rw [h5]; exact a1 t
  | append_singleton v j ih =>
    obtain ⟨T, θ⟩ := j
    have hu' : (snoc θ₀ v T θ).valid := hu
    exact conf_snoc h2 h1 h3 h4 hp hu' (ih (snoc_valid.1 hu').1)

/-- **Node 40.3** from the shared statement of node 40.2 and the three steps. -/
theorem n40_3_of (h2 : Repaired40_2) (h1 : StrandPart) (h3 : DelayPart) (h4 : TipPart) : Repaired40_3 := by
  intro K p C hp hC hv
  refine (ae_ball_iff hC).2 fun u hu => ?_
  filter_upwards [conf_plan h2 h1 h3 h4 hp u.changes (hv u hu), ae_ln h2 hp (hv u hu)] with h a1 a2
  rintro _ ⟨t, rfl⟩
  rw [a2.pos]
  exact a1 t

end IGBlueprint.Lib.N40_3Fin
