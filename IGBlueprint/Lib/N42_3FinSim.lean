import IGBlueprint.Lib.N42_3FinTipM

/-!
# Node 42.3: a state and its own half-plane

`Sim g c c'`: the states have the same word, field and last angle, and the chart of `c` is the chart of `c'` followed by `g`.
Programs of constant times have the same cuts, and the tips correspond under `g` (`Sim.run`). For the state after the first
piece this compares the walk with the walk from `root` (`tips_root`): the image of the closure of the tips from `root` lies in
the closure of the tips with this first piece (`image_closure`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_3Fin

open IGBlueprint IGBlueprint.Lib.N40_1Fin
open IGBlueprint.Lib.N42_1Fin (Reg)

variable {k : ℝ} {b : Steps} {c c' : SwitchState} {g : SphereMap}

structure Sim (g : SphereMap) (c c' : SwitchState) : Prop where
  w : c.w = c'.w
  last : c.last = c'.last
  h : c.h = c'.h
  dn : c.done = c'.done
  chart : c.chart = g ∘ c'.chart

theorem Sim.turn (h : Sim g c c') (θ : ℝ) : c.turn k θ = c'.turn k θ := by
  unfold SwitchState.turn
  rw [h.w, h.last]

theorem Sim.strand (h : Sim g c c') (θ : ℝ) : c.strand k θ = c'.strand k θ := by
  unfold SwitchState.strand
  rw [h.turn θ, h.h]

theorem Sim.avail (h : Sim g c c') (p : ℝ × ℝ≥0) :
    c.available k (p.1, fun _ _ => (p.2 : ℝ≥0∞)) ↔ c'.available k (p.1, fun _ _ => (p.2 : ℝ≥0∞)) := by
  unfold SwitchState.available SwitchState.runs
  simp only [h.turn, h.strand, h.dn]

theorem Sim.cut (h : Sim g c c') (p : ℝ × ℝ≥0) :
    Sim g (cut c k (p.1, fun _ _ => (p.2 : ℝ≥0∞))) (cut c' k (p.1, fun _ _ => (p.2 : ℝ≥0∞))) := by
  have h1 : tm c k (p.1, fun _ _ => (p.2 : ℝ≥0∞)) = tm c' k (p.1, fun _ _ => (p.2 : ℝ≥0∞)) := rfl
  refine ⟨?_, rfl, ?_, rfl, ?_⟩
  · show (c.strand k p.1).reword (c.turn k p.1) _ = (c'.strand k p.1).reword (c'.turn k p.1) _
    rw [h.strand, h.turn, h1]
  · show (c.strand k p.1).active k c.h _ = (c'.strand k p.1).active k c'.h _
    rw [h.strand, h.h, h1]
  · show c.chart ∘ (c.strand k p.1).zipChart _ = g ∘ (c'.chart ∘ (c'.strand k p.1).zipChart _)
    rw [h.strand, h.chart, h1]
    rfl

/-- **Programs of constant times.** -/
theorem Sim.run (l : List (ℝ × ℝ≥0)) : ∀ {c c' : SwitchState}, Sim g c c' → (Al k c (cs l) ↔ Al k c' (cs l)) ∧
    (Al k c' (cs l) → Sim g (c.run k (cs l)) (c'.run k (cs l))) := by
  induction l with
  | nil => exact fun h => ⟨Iff.rfl, fun _ => h⟩
  | cons p l ih =>
    intro c c' h
    obtain ⟨h1, h2⟩ := ih (h.cut (k := k) p)
    refine ⟨and_congr (h.avail p) h1, fun ha => ?_⟩
    show Sim g (c.run k (_ :: cs l)) (c'.run k (_ :: cs l))
    rw [run_cons, run_cons, step_cut ((h.avail p).2 ha.1), step_cut ha.1]
    exact h2 ha.2

theorem Sim.tip (h : Sim g c c') : tip c = g (tip c') := by
  show c.chart (pt 0) = _
  rw [h.chart]
  rfl

theorem sim_root (hd : c.done = false) : Sim c.chart c (root c.w c.last c.h) :=
  ⟨rfl, rfl, rfl, hd, rfl⟩

/-- **The tips which go on from the first piece.** -/
theorem tips_root {A : Set ℝ} {T : Set ℝ≥0} {φ : ℝ} {s : ℝ≥0} (hφ : φ ∈ A) (hs : s ∈ T)
    (ha : c.available k (φ, fun _ _ => (s : ℝ≥0∞))) :
    let d := cut c k (φ, fun _ _ => (s : ℝ≥0∞))
    d.chart '' insert (pt 0) (Tips k A T (root d.w φ d.h)) ⊆ Tips₁ k A T φ c := by
  intro d
  have h0 : Sim d.chart d (root d.w φ d.h) := sim_root (c := d) rfl
  have h1 : ∀ l : List (ℝ × ℝ≥0), (Al k d (cs l) → Al k c (cs ((φ, s) :: l))) ∧
      c.run k (cs ((φ, s) :: l)) = d.run k (cs l) := fun l => ⟨fun h => ⟨ha, h⟩, by
    show c.run k (_ :: cs l) = _
    rw [run_cons, step_cut ha]⟩
  rintro _ ⟨z, hz, rfl⟩
  rcases hz with rfl | ⟨l, -, h2, h3, rfl⟩
  · refine ⟨s, [], fun i hi => ?_, (h1 []).1 trivial, ?_⟩
    · obtain rfl := List.mem_singleton.1 hi
      exact ⟨hφ, hs⟩
    · rw [(h1 []).2]; rfl
  · obtain ⟨a1, a2⟩ := h0.run (k := k) l
    refine ⟨s, l, fun i hi => ?_, (h1 l).1 (a1.2 h3), ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact ⟨hφ, hs⟩
      · exact h2 i hi
    · rw [(h1 l).2]
      exact (a2 h3).tip.symm

/-- The chart of a cut is continuous on the closed half-plane and keeps it. -/
theorem zip_cont {w : Word} {a : Stage} (h : Reg w a) {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) :
    ContinuousOn (a.zipChart t) (closure half) := (h.geo ht0 ht).cont

/-- **Closures under the chart.** -/
theorem image_closure {S : Set Sph} {q : SphereMap} (hq : ContinuousOn q (closure half)) (hS : S ⊆ closure half) {z : Sph}
    (hz : z ∈ closure S) : q z ∈ closure (q '' S) := by
  have h1 : z ∈ closure half := closure_minimal hS isClosed_closure hz
  exact ((hq z h1).mono hS).mem_closure_image hz

theorem Sim.rg (h : Sim g c c') {l : List (ℝ × ℝ≥0)} (hr : Rg k c (cs l)) : Rg k c' (cs l) := by
  intro u i v he hu hi
  obtain ⟨l₁, l₂, rfl, rfl, h2⟩ := List.map_eq_append_iff.1 he
  obtain ⟨a1, a2⟩ := h.run (k := k) l₁
  have h3 := a2 hu
  have h4 := hr _ i v he (a1.2 hu)
  rw [show c.run k (List.map (fun p : ℝ × ℝ≥0 => (p.1, fun _ _ => (p.2 : ℝ≥0∞))) l₁) = c.run k (cs l₁) from rfl] at h4
  have h5 : (c.run k (cs l₁)).runs k i.1 := by
    unfold SwitchState.runs at hi ⊢
    rw [h3.turn, h3.dn]
    exact hi
  have h6 := h4 h5
  rw [h3.turn, h3.strand] at h6
  exact h6

/-- A tip after a regular program lies in the half-plane. -/
theorem tip_half {ω : HField} (l : List (ℝ × ℝ≥0)) : ∀ {c : SwitchState} {ρ : Side → List ℝ} {x : Mks} {G : ℂ → ℂ} {A : ℂ → ℝ},
    Rep k ρ ω c x G A → Rg k c (cs l) → Al k c (cs l) → l ≠ [] → tip (c.run k (cs l)) ∈ half := by
  induction l with
  | nil => exact fun _ _ _ h => absurd rfl h
  | cons p l ih =>
    intro c ρ x G A hr hg ha _
    have h1 : Reg (c.turn k p.1) (c.strand k p.1) := (Rg.head (i := (p.1, fun _ _ => (p.2 : ℝ≥0∞))) hg ha.1.1).1
    have h2 := hr.cut ha.1 h1
    show tip (c.run k (_ :: cs l)) ∈ half
    rw [run_cons, step_cut ha.1]
    by_cases hl : l = []
    · subst hl
      show tip (N40_1Fin.cut c k _) ∈ half
      rw [hr.tip_cut ha.1 h1]
      exact ⟨_, hr.conf.maps ha.1.2.2.2, rfl⟩
    · exact ih h2 (Rg.tail hg ha.1) ha.2 hl

/-- The representation of a root. -/
theorem rep_root (w : Word) (ℓ : ℝ) (f : HField) : Rep k (lb w) f (root w ℓ f) (ps w) (fun z => z + ((0 : ℝ) : ℂ)) fun _ => 0 := by
  refine ⟨rfl, ?_, fun z _ => ?_, (pull_zero f).symm, ⟨?_, ?_, ?_⟩, continuousOn_const⟩
  · exact (wo_eq w).symm
  · show pt z = pt (z + _); simp
  · exact (differentiable_id.add_const _).differentiableOn
  · intro z _ z' _ h; simpa using h
  · intro z hz; simpa using hz

/-- **From the own half-plane of the first tip to the physical half-plane.** -/
theorem chart_closure {A : Set ℝ} {φ : ℝ} {s : ℝ≥0} (hφ : φ ∈ A) (hs : s ∈ ratT) (hc : c.chart = id)
    (ha : c.available k (φ, fun _ _ => (s : ℝ≥0∞)))
    (hr : ∀ l : List (ℝ × ℝ≥0), (∀ i ∈ l, i.1 ∈ A ∧ i.2 ∈ ratT) → Rg k c (cs ((φ, s) :: l))) {z : Sph}
    (hz : z ∈ closure (insert (pt 0) (Tips k A ratT (root (cut c k (φ, fun _ _ => (s : ℝ≥0∞))).w φ
      (cut c k (φ, fun _ _ => (s : ℝ≥0∞))).h)))) :
    (cut c k (φ, fun _ _ => (s : ℝ≥0∞))).chart z ∈ closure (Tips₁ k A ratT φ c) := by
  set d := cut c k (φ, fun _ _ => (s : ℝ≥0∞)) with hd
  have h1 := (Rg.head (i := (φ, fun _ _ => (s : ℝ≥0∞))) (hr [] (by simp)) ha.1).1
  have h2 : ContinuousOn d.chart (closure half) := by
    show ContinuousOn (c.chart ∘ _) _
    rw [hc]
    exact zip_cont h1 (tm_pos ha) (tm_lt ha).le
  have h3 : insert (pt 0) (Tips k A ratT (root d.w φ d.h)) ⊆ closure half := by
    refine insert_subset (N14_1.mem_closure_half_of_im le_rfl) ?_
    rintro _ ⟨l, b1, b2, b3, rfl⟩
    have h4 : Rg k d (cs l) := Rg.tail (hr l b2) ha
    have h5 : Sim d.chart d (root d.w φ d.h) := sim_root (c := d) rfl
    exact subset_closure (tip_half l (rep_root d.w φ d.h) (h5.rg h4) b3 b1)
  exact closure_mono (tips_root hφ hs ha) (image_closure h2 h3 hz)

end IGBlueprint.Lib.N42_3Fin
