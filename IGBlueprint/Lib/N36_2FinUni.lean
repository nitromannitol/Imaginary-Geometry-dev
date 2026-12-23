import IGBlueprint.Lib.N36_2FinCmp
import IGBlueprint.Lib.N34_5FinReaC
import IGBlueprint.Lib.N34_5FinClkA

/-!
# Node 36.2, step `GapStep`: the components off the past, in the plane

`rm c u t` is the component of `u` off the past at the time `t`. `uni`: the contour visits each component off the past without
interruption. `rm_right`, `rm_far`, `rm_enter`: behaviour in the time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin

local notation "I" => unitInterval

/-- Two points of an open connected set of the plane are in a compact connected subset. -/
theorem exists_cpt' {V : Set ℂ} (hV : IsOpen V) (hc : IsPreconnected V) {a b : ℂ} (ha : a ∈ V) (hb : b ∈ V) :
    ∃ P ⊆ V, IsCompact P ∧ IsPreconnected P ∧ a ∈ P ∧ b ∈ P := by
  obtain ⟨γ, hγ⟩ := (hV.isConnected_iff_isPathConnected.1 ⟨⟨a, ha⟩, hc⟩).joinedIn a ha b hb
  refine ⟨range γ, ?_, isCompact_range γ.continuous, isPreconnected_range γ.continuous, ⟨0, γ.source⟩, ⟨1, γ.target⟩⟩
  rintro _ ⟨t, rfl⟩
  exact hγ t

/-- The component of `u` off the past at the time `t`. -/
def rm (c : Contour) (u : ℂ) (t : ℝ) : Set ℂ := connectedComponentIn (c.η '' Iic t)ᶜ u

variable {k : ℝ} {u v : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i m n : ℕ} {t s : ℝ}

theorem rm_open (h : c.atArea) (u : ℂ) (t : ℝ) : IsOpen (rm c u t) := (N34_5Fin.Rea.past_closed h t).isOpen_compl.connectedComponentIn

theorem rm_sub (u : ℂ) (t : ℝ) : rm c u t ⊆ (c.η '' Iic t)ᶜ := connectedComponentIn_subset _ _

theorem rm_anti (u : ℂ) (h : s ≤ t) : rm c u t ⊆ rm c u s := connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono (Iic_subset_Iic.2 h)))

theorem rm_eq (h : v ∈ rm c u t) : rm c u t = rm c v t := connectedComponentIn_eq h

theorem rm_self (h : v ∈ rm c u t) : u ∈ rm c u t := mem_connectedComponentIn (by
  by_contra hn
  have h1 : rm c u t = ∅ := connectedComponentIn_eq_empty hn
  rw [h1] at h; exact h)

/-- A compact set off the past is off the past for a while. -/
theorem cpt_right (h : c.atArea) {P : Set ℂ} (hP : IsCompact P) (hd : P ⊆ (c.η '' Iic t)ᶜ) :
    ∃ ε > 0, P ⊆ (c.η '' Iic (t + ε))ᶜ := by
  have h1 : ∀ᶠ r in 𝓝 t, c.η r ∉ P :=
    h.1.1.continuousAt.eventually_mem (hP.isClosed.isOpen_compl.mem_nhds fun h => hd h ⟨t, mem_Iic.2 le_rfl, rfl⟩)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε/2, half_pos hε, ?_⟩
  rintro _ hx ⟨r, hr, rfl⟩
  rcases le_or_gt r t with h3 | h3
  · exact hd hx ⟨r, h3, rfl⟩
  · have hr : r ≤ t + ε/2 := hr
    exact h2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) hx

theorem rm_right (h : c.atArea) (hv : v ∈ rm c u t) : ∃ ε > 0, v ∈ rm c u (t + ε) := by
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := exists_cpt' (rm_open h u t) isPreconnected_connectedComponentIn (rm_self hv) hv
  obtain ⟨ε, hε, h6⟩ := cpt_right h h2 (h1.trans (rm_sub u t))
  exact ⟨ε, hε, h3.subset_connectedComponentIn h4 h6 h5⟩

theorem rm_far (h : c.atArea) (u v : ℂ) (t : ℝ) : ∃ s ≤ t, v ∈ rm c u s := by
  obtain ⟨s, h1, h2⟩ := N34_5Fin.past_far h t (segment ℝ u v) (by
    rw [segment_eq_image_lineMap]; exact isCompact_Icc.image (by fun_prop))
  refine ⟨s, h1.le, (convex_segment u v).isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ u v) ?_ (right_mem_segment ℝ u v)⟩
  exact fun x hx hn => disjoint_left.1 h2 hn hx

/-- The contour enters the component of `u` at once if this component changes at once. -/
theorem rm_enter (hts : t < s) (hu : u ∉ c.η '' Iic s) (hne : rm c u s ≠ rm c u t) : ∃ r, t < r ∧ r ≤ s ∧ c.η r ∈ rm c u t := by
  by_contra hn
  push Not at hn
  refine hne (Subset.antisymm (rm_anti u hts.le) ?_)
  have hu' : u ∈ (c.η '' Iic t)ᶜ := fun ⟨r, hr, e⟩ => hu ⟨r, le_trans hr hts.le, e⟩
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hu') ?_
  rintro _ hx ⟨r, hr, rfl⟩
  rcases le_or_gt r t with h1 | h1
  · exact rm_sub u t hx ⟨r, h1, rfl⟩
  · exact hn r h1 hr hx

/-- The first version, at a mark. -/
theorem uni_mark (hS : Sites q u) (G : Geo k q L R c) (m : ℕ) {U : Set ℂ} (hU : IsComp (c.η '' Iic (c.through (q m)))ᶜ U)
    {a b x y : ℝ} (ha : c.η a ∈ U) (hb : c.η b ∈ U) (h1 : a < x) (h2 : x < y) (h3 : y < b) : ∃ r, x < r ∧ r < y ∧ c.η r ∈ U := by
  have hUO : U ⊆ (c.η '' Iic (c.through (q m)))ᶜ := by obtain ⟨z, -, rfl⟩ := hU; exact connectedComponentIn_subset _ _
  have hc := cvx_iff.1 (cvx_fut G m (U := U) (by rw [G.future hS m]; exact hU))
  have h0 : c.through (q m) < a := by
    by_contra hn
    exact hUO ha ⟨a, not_lt.1 hn, rfl⟩
  have key : ∀ {r : ℝ}, a ≤ r → 0 ≤ r - c.through (q m) := fun hr => by linarith
  have h4 : ∀ {r r' : ℝ} (hr : a ≤ r) (hr' : a ≤ r'), r < r' → (⟨_, (usr_mem (key hr)).1⟩ : I) < ⟨_, (usr_mem (key hr')).1⟩ :=
    fun hr hr' h => usr_lt (key hr) (by linarith)
  obtain ⟨t, ⟨w, hw, e⟩, h5, h6⟩ := hc ⟨_, (usr_mem (key le_rfl)).1⟩ ⟨_, ha, (fw_usr h0.le).symm⟩
    ⟨_, (usr_mem (key ((h1.trans h2).trans h3).le)).1⟩ ⟨_, hb, (fw_usr (h0.trans ((h1.trans h2).trans h3)).le).symm⟩
    ⟨_, (usr_mem (key h1.le)).1⟩ ⟨_, (usr_mem (key (h1.trans h2).le)).1⟩ (h4 le_rfl h1.le h1) (h4 h1.le (h1.trans h2).le h2)
    (h4 (h1.trans h2).le ((h1.trans h2).trans h3).le h3)
  have h6 : (t : ℝ) < usr (y - c.through (q m)) := h6
  have h5 : usr (x - c.through (q m)) < t := h5
  have h7 : (t : ℝ) < 1 := h6.trans (usr_mem (key (h1.trans h2).le)).2
  have h8 := inv_nonneg t.2.1 h7
  rw [← inv_usr h7] at h5 h6
  have h9 := (usr_lt_iff (key h1.le) h8).1 h5
  have h10 := (usr_lt_iff h8 (key (h1.trans h2).le)).1 h6
  rw [fw_lt h7] at e
  refine ⟨c.through (q m) + (t:ℝ)/(1-t), by linarith, by linarith, ?_⟩
  rwa [← OnePoint.coe_injective e]

/-- **The contour visits each component off the past without interruption.** -/
theorem uni (hS : Sites q u) (G : Geo k q L R c) {t : ℝ} {U : Set ℂ} (hU : IsComp (c.η '' Iic t)ᶜ U)
    {a b x y : ℝ} (ha : c.η a ∈ U) (hb : c.η b ∈ U) (h1 : a < x) (h2 : x < y) (h3 : y < b) : ∃ r, x < r ∧ r < y ∧ c.η r ∈ U := by
  have hA := contour_area G
  obtain ⟨z, -, rfl⟩ := hU
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := exists_cpt' (rm_open hA z t) isPreconnected_connectedComponentIn ha hb
  obtain ⟨ε, hε, h4⟩ := cpt_right hA p2 (p1.trans (rm_sub z t))
  obtain ⟨m, m1, m2⟩ := time_dense G (show t < t + ε by linarith)
  have h5 : P ⊆ (c.η '' Iic (c.through (q m)))ᶜ := h4.trans (compl_subset_compl.2 (image_mono (Iic_subset_Iic.2 m2.le)))
  have h6 := p3.subset_connectedComponentIn p4 h5
  obtain ⟨r, r1, r2, r3⟩ := uni_mark hS G m ⟨_, h5 p4, rfl⟩ (h6 p4) (h6 p5) h1 h2 h3
  refine ⟨r, r1, r2, ?_⟩
  have h7 : rm c z t = rm c (c.η a) t := rm_eq ha
  show c.η r ∈ rm c z t
  rw [h7]
  exact rm_anti _ m1.le r3

end IGBlueprint.Lib.N36_2Fin
