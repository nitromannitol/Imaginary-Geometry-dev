import IGBlueprint.Lib.N40_4FinPrt

/-!
# Node 40.4: a line between the walls does not see a gap before its entry

`cl_dom`: the gap region is one sheet of the exponential map, so a point of its closure which lies over a point of an open part
`U` of it is this point. So the walls lie nowhere over the gap `l` (`wall_dom`), and the line between them lies nowhere over `l` up
to the time at which it comes to the entry of `l` (`exists_hit`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident

variable {a b c : Passage}

theorem deck_zero_iff {k : ℤ} {z : ℂ} (h : z = z + k * (2 * Real.pi * Complex.I)) : k = 0 := by
  have h1 : (k : ℂ) * (2 * Real.pi * Complex.I) = 0 := by linear_combination -h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact_mod_cast h2
  · exact absurd h2 Complex.two_pi_I_ne_zero

/-- **One sheet.** -/
theorem cl_dom {G U : Set ℂ} (hG : InjOn Complex.exp G) (hU : IsOpen U) (hUG : U ⊆ G) {z w : ℂ} (hz : z ∈ closure G)
    (hw : w ∈ U) (h : Complex.exp z = Complex.exp w) : z = w := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : (fun x : ℂ => x + -(k * (2 * Real.pi * Complex.I))) ⁻¹' U ∈ 𝓝 z :=
    (hU.preimage (continuous_id.add continuous_const)).mem_nhds (show z + _ ∈ U by rw [hk, add_neg_cancel_right]; exact hw)
  obtain ⟨x, hx, hxG⟩ := mem_closure_iff_nhds.1 hz _ h1
  have h2 : x = x + -(k * (2 * Real.pi * Complex.I)) :=
    hG hxG (hUG hx) (Complex.exp_eq_exp_iff_exists_int.2 ⟨k, by ring⟩)
  have h3 : -k = 0 := deck_zero_iff (z := x) (by push_cast; linear_combination h2)
  rw [hk, show k = 0 by omega]; simp

/-- The line lies in the closure of the gap region. -/
theorem line_cl (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hC : ProperLine c.pos)
    (h1 : Below a.pos b.pos) (h2 : Below b.pos c.pos)
    (hf : ∀ u v, u < v → ¬ b.pos '' Icc u v ⊆ range a.pos ∧ ¬ b.pos '' Icc u v ⊆ range c.pos) (t : ℝ) :
    b.pos t ∈ closure (a.gapRegion c) := by
  refine mem_closure_iff_nhds.2 fun V hV => ?_
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 (hb.cont.continuousAt hV)
  have k1 := (hf (t - δ/2) (t + δ/2) (by linarith)).1
  obtain ⟨_, ⟨s, hs, rfl⟩, hsa⟩ := not_subset.1 k1
  have hcl : IsClosed (range a.pos) := by
    have := ha.sides'.2.2.2.1
    rw [← isOpen_compl_iff, ← this]; exact ha.sides'.1.union ha.sides'.2.1
  obtain ⟨δ', hδ', h4⟩ := Metric.mem_nhds_iff.1 (hb.cont.continuousAt (hcl.isOpen_compl.mem_nhds hsa))
  have h5 : max (t - δ/2) (s - δ'/2) < min (t + δ/2) (s + δ'/2) :=
    max_lt (lt_min (by linarith) (by linarith [hs.1, hs.2])) (lt_min (by linarith [hs.1, hs.2]) (by linarith))
  obtain ⟨_, ⟨r, hr, rfl⟩, hrc⟩ := not_subset.1 (hf _ _ h5).2
  have r1 := (le_max_left _ _).trans hr.1
  have r2 := (le_max_right _ _).trans hr.1
  have r3 := hr.2.trans (min_le_left _ _)
  have r4 := hr.2.trans (min_le_right _ _)
  have hrV : b.pos r ∈ V := h3 (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hra : b.pos r ∉ range a.pos := h4 (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  refine ⟨_, hrV, ?_, ?_⟩
  · show b.pos r ∈ upSet a.pos
    by_contra h
    refine hra (mem_range_of_notMem ha h fun h' => ?_)
    exact (range_notMem_sides hb r).2 (h1.1 h')
  · show b.pos r ∈ downSet c.pos
    by_contra h
    refine hrc (mem_range_of_notMem hC (fun h' => ?_) h)
    exact (range_notMem_sides hb r).1 (h2.2 h')

/-- The walls lie in the closure of the gap region. -/
theorem wall_cl (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hC : ProperLine c.pos)
    (h1 : Below a.pos b.pos) (h2 : Below b.pos c.pos)
    (hf : ∀ u v, u < v → ¬ b.pos '' Icc u v ⊆ range a.pos ∧ ¬ b.pos '' Icc u v ⊆ range c.pos) (t : ℝ) :
    a.pos t ∈ closure (a.gapRegion c) ∧ c.pos t ∈ closure (a.gapRegion c) := by
  have h12 := h1.trans h2
  have key : ∀ z ∈ range a.pos, z ∈ range c.pos → z ∈ closure (a.gapRegion c) := by
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    obtain ⟨s, hs⟩ := mem_range_of_notMem hb (z := a.pos x) (fun h => (range_notMem_sides ha x).1 (h1.2 h))
      fun h => (range_notMem_sides hC y).2 (hy ▸ h2.1 h)
    rw [← hs]; exact line_cl ha hb hC h1 h2 hf s
  constructor
  · by_cases h : a.pos t ∈ range c.pos
    · exact key _ ⟨t, rfl⟩ h
    · have h3 : a.pos t ∈ downSet c.pos := by
        by_contra h'
        exact h (mem_range_of_notMem hC (fun h'' => (range_notMem_sides ha t).1 (h12.2 h'')) h')
      have h4 := (mem_closure_upSet ha).2 (range_notMem_sides ha t).2
      exact hC.sides'.2.1.closure_inter ⟨h4, h3⟩
  · by_cases h : c.pos t ∈ range a.pos
    · exact key _ h ⟨t, rfl⟩
    · have h3 : c.pos t ∈ upSet a.pos := by
        by_contra h'
        exact h (mem_range_of_notMem ha h' (fun h'' => (range_notMem_sides hC t).2 (h12.1 h'')))
      have h4 := (mem_closure_downSet hC).2 (range_notMem_sides hC t).1
      exact ha.sides'.1.inter_closure ⟨h3, h4⟩

/-- **The walls lie nowhere over a gap.** -/
theorem wall_dom (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hC : ProperLine c.pos)
    (h1 : Below a.pos b.pos) (h2 : Below b.pos c.pos)
    (hf : ∀ u v, u < v → ¬ b.pos '' Icc u v ⊆ range a.pos ∧ ¬ b.pos '' Icc u v ⊆ range c.pos)
    (hi : InjOn Complex.exp (a.gapRegion c)) {l : Lens} (hl : l.incident a c) (t : ℝ) :
    Complex.exp (a.pos t) ∉ Complex.exp '' points l.dom ∧ Complex.exp (c.pos t) ∉ Complex.exp '' points l.dom := by
  have hUG : points l.dom ⊆ a.gapRegion c := by
    obtain ⟨z, hz, hU⟩ := hl.2.1
    rw [hU]; exact connectedComponentIn_subset _ _
  obtain ⟨k1, k2⟩ := wall_cl ha hb hC h1 h2 hf t
  constructor
  · rintro ⟨w, hw, he⟩
    have := cl_dom hi l.dom.isOpen hUG k1 hw he.symm
    exact (range_notMem_sides ha t).1 (this ▸ (hUG hw).1)
  · rintro ⟨w, hw, he⟩
    have := cl_dom hi l.dom.isOpen hUG k2 hw he.symm
    exact (range_notMem_sides hC t).2 (this ▸ (hUG hw).2)

/-- **The line comes to the entry, and before this it lies nowhere over the gap.** -/
theorem exists_hit (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hC : ProperLine c.pos)
    (h1 : Below a.pos b.pos) (h2 : Below b.pos c.pos)
    (hf : ∀ u v, u < v → ¬ b.pos '' Icc u v ⊆ range a.pos ∧ ¬ b.pos '' Icc u v ⊆ range c.pos)
    (hi : InjOn Complex.exp (a.gapRegion c)) {l : Lens} (hl : l.incident a c) (hne : l.entry ≠ pt (-1)) :
    ∃ s, packed (b.pos s) = l.entry ∧ ∀ t ≤ s, Complex.exp (b.pos t) ∉ Complex.exp '' points l.dom := by
  have hUG : points l.dom ⊆ a.gapRegion c := by
    obtain ⟨z, hz, hU⟩ := hl.2.1
    rw [hU]; exact connectedComponentIn_subset _ _
  obtain ⟨s₀, s₁, t₀, t₁, h, hen, hex, hroom⟩ := cell_of_incident ha hC (h1.trans h2) hl
  obtain ⟨σ₀, σ₁, hσ₀, hσ₁, hσ, e0, e1⟩ := h.exists_times ha hb hC h1 h2
  have hs : σ₀ ∈ Ioo (0:ℝ) 1 := by
    rcases Icc_cases hσ₀ with h' | h' | h'
    · rw [hen, ← e0, h', lineArc_zero] at hne; exact absurd rfl hne
    · exact absurd (h' ▸ hσ) (not_lt.2 hσ₁.2)
    · exact h'
  have hen' : packed (b.pos (lt σ₀)) = l.entry := by
    rw [hen, ← e0, lineArc_mid hs]; rfl
  refine ⟨lt σ₀, hen', fun t ht hm => ?_⟩
  obtain ⟨w, hw, he⟩ := hm
  have h3 := cl_dom hi l.dom.isOpen hUG (line_cl ha hb hC h1 h2 hf t) hw he.symm
  obtain ⟨τ, hτ, rfl⟩ := N29_5Fin.exists_lt t
  have h4 : pt (lineArc b.pos τ) ∈ l.room := by
    rw [lineArc_mid hτ]; exact ⟨_, h3 ▸ hw, rfl⟩
  rw [hroom] at h4
  obtain ⟨x, hx, hxe⟩ := h4
  have h5 : x = lineArc b.pos τ := OnePoint.coe_injective hxe
  have h6 := h.mem_times ha hb hC h1 h2 hσ₀ hσ₁ hσ e0 e1 (Ioo_subset_Icc_self hτ) (subset_closure (h5 ▸ hx))
  have h7 : τ = σ₀ := le_antisymm (lt_strictMono.le_iff_le hτ hs |>.1 ht) h6.1
  have h8 := InteractingSLE.WangWu.jordanIn_subset_compl _ hx
  exact h8 (by rw [h5, h7, e0]; exact h.open_mem)

end IGBlueprint.Lib.N40_4Fin
