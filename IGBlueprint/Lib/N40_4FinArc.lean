import IGBlueprint.Lib.N40_4FinFlw

/-!
# Node 40.4: a switched ray shares no arc with the walls

`wall_off` is copied from `Lib/N40_3FinOff.lean` (this module and `Lib/N40_3FinRecOff.lean` both declare `N40_3Fin.exists_off`
and cannot be imported together). `no_arc`: no arc of a switched ray is a part of a wall. Node 40.3 is not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N40_3Fin
open IGBlueprint.StrictPlan (run)
open IGBlueprint.HeldRay (step change)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt planeVersion_spec originRay_spec n40_2_rep)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {p : Seed} {K : ℝ}

/-- **Origin rays of close angles share no arc.** -/
theorem wall_off (hp : p.good) (hk : p.q < 4) {α β : ℝ} (hαβ : β - α ∈ Ioo 0 (p.r / p.σ)) :
    ∀ᵐ h ∂wpField p.r, (∀ u v, u < v → ¬ wl p α h.rep '' Icc u v ⊆ range (wl p β h.rep)) ∧
      ∀ u v, u < v → ¬ wl p β h.rep '' Icc u v ⊆ range (wl p α h.rep) := by
  have hΦ := planeVersion_spec hp hk
  have hσ := σ_pos hp hk
  choose S hS using fun α => exists_wall hp hk α
  have := isProb_plaw hp
  have hγ : Measurable fun h : PlaneField => (![S α h, S β h] : Fin 2 → Ray) :=
    measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact (hS α).1.meas
      · exact (hS β).1.meas
  have hg : RayFamily (.plane p.r) p (plaw p) (fun _ => 0) ![α, β] id fun h => ![S α h, S β h] :=
    ⟨fits_conic hp, inferInstance, ⟨aemeasurable_id, Measure.map_id⟩, fun i => by
      fin_cases i
      · exact (hS α).1.sample
      · exact (hS β).1.sample, indep_graph measurable_id hγ⟩
  have h1 := N29_2Closed.ae_no_sharedAny_of_all_contacts hp hk hg hΦ (N24_5.Closed.n24_4 p hp).1
    (mul_pos hαβ.1 hσ) ((lt_div_iff₀ hσ).1 hαβ.2)
    (N28_4Fin.Rk.ae_localRule_all_contacts frozen27_5 @N28_2Proof.n28_2 hp hk hg)
  filter_upwards [of_plaw hp h1, of_plaw hp (N28_4Fin.Rk.ae_isLine' hp hk hg), ae_wl hp hk hS α, ae_wl hp hk hS β]
    with h a1 a2 a3 a4
  have b1 := a2 0 α 0
  have b2 := a2 1 β 0
  rw [a3.1, a4.1]
  refine ⟨fun u v huv => ?_, fun u v huv => ?_⟩
  · exact N29_1.no_runAlong_of_no_sharedAny (N29_1.properLine_of_isLine b1) (N29_1.properLine_of_isLine b2) b1.1 b2.1 a1 huv
  · exact N29_1.no_runAlong_reverse_of_no_sharedAny (N29_1.properLine_of_isLine b1) (N29_1.properLine_of_isLine b2) b1.1 b2.1
      a1 huv

/-- The contact rule on an interval of times forbids an arc in the wall in this interval. -/
theorem no_shared_Icc {f b : ℝ → ℂ} {k D : ℝ} (hf : ProperLine f) (hb : ProperLine b) {u v : ℝ} (huv : u < v)
    (hR : ∀ s, ∀ t ∈ Icc u v, f s = b t → NR k D (ex f) (ex b) s t) : ¬ b '' Icc u v ⊆ range f := by
  intro h
  obtain ⟨t, ht, s, hs, h1⟩ := exists_run (z := 0) hf hb.cont (locArc_line hb 0) huv h
  have h2 := hR s t ht hs
  rw [prj_zero, prj_zero] at h1
  exact h1.elim h2.out h2.rev

/-- No arc of `x` is a part of a wall. -/
def Free (p : Seed) (h : PlaneField) (x : ℝ → ℂ) : Prop :=
  ∀ u v, u < v → ¬ x '' Icc u v ⊆ range (wl p (π/2) h) ∧ ¬ x '' Icc u v ⊆ range (wl p (3*π/2) h)

theorem Free.mono_eq {h : PlaneField} {x y : ℝ → ℂ} (H : Free p h x) {u v w : ℝ} (hw : u < w) (hwv : w ≤ v)
    (e : ∀ r ∈ Icc u w, y r = x r) :
    ¬ y '' Icc u v ⊆ range (wl p (π/2) h) ∧ ¬ y '' Icc u v ⊆ range (wl p (3*π/2) h) := by
  have h1 : x '' Icc u w ⊆ y '' Icc u v := by
    rw [← image_congr e]; exact image_mono (Icc_subset_Icc le_rfl hwv)
  exact ⟨fun h2 => (H u w hw).1 (h1.trans h2), fun h2 => (H u w hw).2 (h1.trans h2)⟩

/-- One change, without probability. -/
theorem free_change {c c' : HeldRay} {h : PlaneField} {s φ : ℝ} (hc : Free p h c.e.tipLog)
    (hL : ProperLine (wl p (π/2) h)) (hR : ProperLine (wl p (3*π/2) h)) (hl : ProperLine c'.e.tipLog)
    (he : ∀ t < s, c'.e.tipLog t = c.e.tipLog t)
    (H : ∀ a, s ≤ a → ∀ ε > 0, ∃ t ∈ Ioo a (a + ε), ∃ δ > 0, ∀ r ∈ Ioo (t - δ) (t + δ), Rules p h φ c'.e.tipLog r) :
    Free p h c'.e.tipLog := by
  intro x y hxy
  rcases lt_or_ge x s with hx | hx
  · exact hc.mono_eq (w := min y ((x+s)/2)) (lt_min hxy (by linarith)) (min_le_left _ _) fun r hr =>
      he r (by linarith [hr.2, min_le_right y ((x+s)/2)])
  · obtain ⟨t, ht, δ, hδ, h2⟩ := H x hx (y - x) (by linarith)
    have h3 : t < min (t + δ/2) y := lt_min (by linarith) (by linarith [ht.2])
    have h4 := image_mono (f := c'.e.tipLog)
      (Icc_subset_Icc ht.1.le (min_le_right (t + δ/2) y) : Icc t (min (t + δ/2) y) ⊆ Icc x y)
    have h6 : ∀ r ∈ Icc t (min (t + δ/2) y), Rules p h φ c'.e.tipLog r := fun r hr =>
      h2 r ⟨by linarith [hr.1], by linarith [hr.2, min_le_left (t + δ/2) y]⟩
    exact ⟨fun h5 => no_shared_Icc hL hl h3 (fun s r hr => (h6 r hr).1 s) (h4.trans h5),
      fun h5 => no_shared_Icc hR hl h3 (fun s r hr => (h6 r hr).2 s) (h4.trans h5)⟩

/-- **A switched ray shares no arc with the walls.** -/
theorem no_arc (hp : p.sector K) {u : StrictPlan} (hu : u.valid) :
    ∀ᵐ h ∂wpField p.r, Free p h.rep (run u p h.rep).e.tipLog := by
  have hg := hp.2.2.1
  have hq := sector_q_lt hp
  have hk : flowing p.q := flowing_of hg hq
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 @N28_2Proof.n28_2 hk
  obtain ⟨hσ, hr⟩ := sigma_facts hp
  have hrσ : π ≤ p.r / p.σ := (le_div_iff₀ hσ).2 hr
  obtain ⟨θ₀, v⟩ := u
  induction v using List.reverseRecOn with
  | nil =>
    obtain ⟨e1, e2⟩ : θ₀ ∈ Ioo (π/2) (3*π/2) := hu.1
    filter_upwards [ae_ln n40_2_rep hp hu, wall_off hg hq (α := π/2) (β := θ₀) ⟨by linarith, by linarith⟩,
      wall_off hg hq (α := θ₀) (β := 3*π/2) ⟨by linarith, by linarith⟩] with h a1 a2 a3 x y hxy
    have h5 : (run ⟨θ₀, []⟩ p h.rep).e.tipLog = wl p θ₀ h.rep := a1.pos.symm
    rw [h5]
    exact ⟨a2.2 x y hxy, a3.1 x y hxy⟩
  | append_singleton v j ih =>
    obtain ⟨T, θ⟩ := j
    have hu' : (snoc θ₀ v T θ).valid := hu
    obtain ⟨hv0, hT, hθ⟩ := snoc_valid.1 hu'
    filter_upwards [ih hv0, ae_ln n40_2_rep hp hu', ae_follow hp hu' hk hG hF 0, wall_rule hp hk hG hF 0 hθ,
      ae_lines hp] with h a1 a2 a3 a4 a5
    change Free p h.rep (run (snoc θ₀ v T θ) p h.rep).e.tipLog
    rw [run_snoc] at a2 a3 ⊢
    rcases hd : (run ⟨θ₀, v⟩ p h.rep).done with _ | _
    · rcases hs : T (run ⟨θ₀, v⟩ p h.rep).stages (run ⟨θ₀, v⟩ p h.rep).e with _ | s
      · rw [step_same (Or.inr hs)]; exact a1
      · rw [step_some hd hs] at a2 a3 ⊢
        refine free_change a1 a5.1 a5.2 a2.line (fun t ht => tipLog_change _ ht) (φ := θ) fun a ha ε hε => ?_
        obtain ⟨t, ht, h1⟩ := a3 (by rw [change_stages]; simp) a (fun i hi => by
          rw [change_stages] at hi
          rcases List.mem_append.1 hi with hi | hi
          · exact ((hT.2.1 _ _ _ hs i hi).le).trans ha
          · rw [List.mem_singleton.1 hi]; exact ha) ε hε
        obtain ⟨δ, hδ, h2⟩ := fl_near h1 a2.line.cont.continuousAt
        exact ⟨t, ht, δ, hδ, fun r hr => a4 _ r (h2 r hr)⟩
    · rw [step_same (Or.inl hd)]; exact a1

end IGBlueprint.Lib.N40_4Fin
