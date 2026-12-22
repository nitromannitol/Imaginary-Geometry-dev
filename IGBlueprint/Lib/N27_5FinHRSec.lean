import IGBlueprint.Lib.N27_5FinHRLaw
import IGBlueprint.Lib.N27_5FinHRUniq
import IGBlueprint.Lib.N27_5FinLRRead
import IGBlueprint.Lib.N27_3K4

/-!
# Node 27.5, the heights read from the field: the tip chart of a passage

`mem_past`: the trace of a ray up to a live time and the past of its passage. `rg_eq`: the component of the disc
without the past, seen from the start. `move_pull`: the moved field in a chart. `nchart_of`: the tip chart, moved
to its place, is the normalized chart of the passage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5FinHR

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_3Fin (rb isOpen_H Tip)
open IGBlueprint.Lib.N27_5Fin (chartMap)
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N25_1Fin (mem_around)
open IGBlueprint.Lib.N30_2Fin (cell cell_subset)

/-- The centre of a rational disc. -/
def rc (c : ℚ × ℚ × ℚ) : ℂ := ⟨(c.1 : ℝ), (c.2.1 : ℝ)⟩

theorem mem_rb {c : ℚ × ℚ × ℚ} {x z : ℂ} : x + z ∈ rb c ↔ x ∈ ball (rc c - z) (c.2.2 : ℝ) := by
  show x + z ∈ ball (rc c) _ ↔ _
  rw [mem_ball_iff_norm, mem_ball_iff_norm]
  have : x + z - rc c = x - (rc c - z) := by ring
  rw [this]

variable {U : Window} {z : ℂ} {g : Ray} {p : Seed} {θ T : ℝ} {m : ℤ} {n : ℕ} {c : ℚ × ℚ × ℚ} {w : ℚ × ℚ}

theorem ray_ne {t : ℝ} : (Passage.fromRay U z g p θ m).pos t ≠ z := fun h => by
  have h1 : Complex.exp ((deck m ∘ Ray.logPath (around U z) g) t) + z = z := h
  exact Complex.exp_ne_zero _ (add_eq_right.1 h1)

theorem ray_pos (hF : Fine (around U z) g) (hT : T ≤ Ray.endTime (around U z) g n) {t : ℝ} (ht : t ≤ T) :
    (Passage.fromRay U z g p θ m).pos t = (g n).η t + z := by
  rw [hF.pos_eq ⟨n, ht.trans hT⟩, (hF.walks.read (ht.trans hT)).2]

/-- **The trace and the past.** -/
theorem mem_past (hF : Fine (around U z) g) (hT : T ≤ Ray.endTime (around U z) g n) {x : ℂ} (hx : x ≠ z) :
    x - z ∈ (g n).trace T ↔ x ∈ (Passage.fromRay U z g p θ m).earlier T := by
  constructor
  · rintro (h | ⟨t, ht, h⟩)
    · exact absurd (sub_eq_zero.1 h) hx
    · refine subset_closure ⟨t, ⟨⟨n, le_trans ht hT⟩, ht⟩, ?_⟩
      rw [ray_pos hF hT ht, h, sub_add_cancel]
  · intro h
    rcases hF.earlier_subset ⟨n, hT⟩ h with h | ⟨t, ht, h⟩
    · exact absurd h hx
    · rw [ray_pos hF hT ht] at h
      exact mem_insert_of_mem _ ⟨t, ht, by rw [← h, add_sub_cancel_right]⟩

theorem ball_past (hF : Fine (around U z) g) (hT : T ≤ Ray.endTime (around U z) g n) (hz : z ∉ rb c) :
    (fun x => x + z) '' (ball (rc c - z) (c.2.2 : ℝ) \ (g n).trace T) =
      rb c \ (Passage.fromRay U z g p θ m).earlier T := by
  ext y
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    have h3 := mem_rb.2 h1
    refine ⟨h3, fun h4 => h2 ?_⟩
    have := (mem_past (p := p) (θ := θ) (m := m) hF hT (fun h => hz (h ▸ h3))).2 h4
    rwa [add_sub_cancel_right] at this
  · rintro ⟨h1, h2⟩
    refine ⟨y - z, ⟨mem_rb.1 (by rwa [sub_add_cancel]), fun h3 => h2 ?_⟩, sub_add_cancel _ _⟩
    exact (mem_past hF hT fun h => hz (h ▸ h1)).1 h3

/-- **The component of the disc without the past, seen from the start.** -/
theorem rg_eq (hF : Fine (around U z) g) (hT : T ≤ Ray.endTime (around U z) g n) (hz : z ∉ rb c)
    (hw : rp w ∈ rb c \ (Passage.fromRay U z g p θ m).earlier T) :
    Rg (Passage.fromRay U z g p θ m) T c (rp w) =
      (fun x => x + z) '' cell (rc c - z) (c.2.2 : ℝ) (rp w - z) ((g n).trace T) := by
  have h0 : rp w - z ∈ ball (rc c - z) (c.2.2 : ℝ) \ (g n).trace T := by
    rw [← ball_past hF hT hz] at hw
    obtain ⟨x, hx, he⟩ := hw
    rw [← he, add_sub_cancel_right]; exact hx
  have h1 := (Homeomorph.addRight z).image_connectedComponentIn h0
  have h2 : (Homeomorph.addRight z : ℂ → ℂ) = fun x => x + z := rfl
  rw [h2, ball_past (p := p) (θ := θ) (m := m) hF hT hz] at h1
  beta_reduce at h1
  rw [sub_add_cancel] at h1
  exact h1.symm

/-- **The moved field in a chart.** -/
theorem move_pull {O : Window} (hO : O ≤ U) {φ : ℂ → ℂ} {b : ℂ → ℝ} {s : ℝ} (hd : DifferentiableOn ℂ φ IGBlueprint.H)
    (hi : InjOn φ IGBlueprint.H) (hm : MapsTo φ IGBlueprint.H (points (around O z))) (hb : ContinuousOn b IGBlueprint.H)
    (h : Fld U) : pullAdd hWin φ b (restrictField (around O z) (moveField (around U z) z s h)) =
      pullAdd hWin (fun u => φ u + z) (fun u => s + b u) h := by
  have hO' : around O z ≤ around U z := fun w hw => mem_around.2 (hO (mem_around.1 hw))
  have h1 : ∀ V : Window, DifferentiableOn ℂ (fun w : ℂ => w + z) (points V) := fun V => by fun_prop
  have h2 : ∀ V : Window, InjOn (fun w : ℂ => w + z) (points V) := fun V => (add_left_injective z).injOn
  have h3 : MapsTo (fun w : ℂ => w + z) (points (around U z)) (points U) := fun w hw => mem_around.1 hw
  unfold moveField
  rw [restrict_pull hO' (h1 _) (h2 _) h3 continuousOn_const,
    N4_6FieldCompose.pullAdd_comp (h1 _) (h2 _) (h3.mono_left hO') continuousOn_const hd hi hm hb]
  rfl

/-- **The tip chart at its place is the normalized chart.** -/
theorem nchart_of (hF : Fine (around U z) g) (hT : T ≤ Ray.endTime (around U z) g n) (hz : z ∉ rb c)
    (hfr : (Passage.fromRay U z g p θ m).fresh T) {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ IGBlueprint.H)
    (hb : BijOn φ IGBlueprint.H (cell (rc c - z) (c.2.2 : ℝ) (rp w - z) ((g n).trace T))) (hI : φ Complex.I = rp w - z)
    (ht : ∀ ε > 0, ∃ s > 0, ball ((g n).η T) s \ (g n).trace T ⊆ φ '' (IGBlueprint.H ∩ ball 0 ε)) :
    NChart (Rg (Passage.fromRay U z g p θ m) T c (rp w)) (rp w) (Passage.fromRay U z g p θ m).pos T
      fun u => φ u + z := by
  set a := Passage.fromRay U z g p θ m with ha
  have hw : rp w ∈ rb c \ a.earlier T := by
    rw [← ball_past hF hT hz]
    exact ⟨φ Complex.I, cell_subset _ _ _ _ (hb.mapsTo mem_I), by show φ Complex.I + z = _; rw [hI, sub_add_cancel]⟩
  have hinj : InjOn (fun u => φ u + z) IGBlueprint.H := fun x hx y hy h => hb.injOn hx hy (add_right_cancel h)
  refine ⟨hd.add_const z, ?_, by show φ Complex.I + z = _; rw [hI, sub_add_cancel], ?_⟩
  · rw [rg_eq hF hT hz hw]
    exact ((add_left_injective z).injOn.bijOn_image).comp hb
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨s, hs, hs'⟩ := ht ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((localArc_cont hfr.1).eventually_mem (ball_mem_nhds _ hs)),
      fresh_after hfr] with t t1 t2
    have h1 : a.pos t - z ∈ ball ((g n).η T) s \ (g n).trace T := by
      refine ⟨?_, fun h => t2 ((mem_past hF hT ray_ne).1 h)⟩
      rw [ray_pos hF hT le_rfl, mem_ball_iff_norm] at t1
      rw [mem_ball_iff_norm]
      have : a.pos t - z - (g n).η T = a.pos t - ((g n).η T + z) := by ring
      rw [this]; exact t1
    obtain ⟨u, hu, he⟩ := hs' h1
    have h2 : a.pos t = (fun u => φ u + z) u := by show _ = φ u + z; rw [he, sub_add_cancel]
    rw [h2, hinj.leftInvOn_invFunOn hu.1]
    exact hu.2

end IGBlueprint.Lib.N27_5FinHR
