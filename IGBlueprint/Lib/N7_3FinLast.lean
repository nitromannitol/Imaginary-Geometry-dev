import IGBlueprint.Lib.N7_3FinChart

/-!
# Node 7.3: the last piece of a walk

`Last s θ c`: the chart `θ` of the domain on the side opposite to `s` of a complete chord `c`.
`retained_chart`: after a walk with chart `f` and a last piece with chart `θ`, the retained pocket
has the chart `f ∘ θ` up to an affine map.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open N17_2Chart (aff)

structure Last (s : Side) (θ : SphereMap) (c : Curve) : Prop where
  walk : Walk s c
  simple : c.Simple
  fin : c.finish = pole
  emb : Emb θ
  left : θ '' shut s = shut s
  right : ∀ x : ℝ, 0 ≤ s.sign * x → θ (realPt x) ∈ c.trace
  disj : ∀ p ∈ half, θ p ∉ c.trace

theorem Side1.last {s : Side} {A : Curve} {r : Pocket} (h : Side1 s A r) : Last s r.chart A where
  walk := h.walk
  simple := h.simple
  fin := h.fin
  emb := h.emb
  left := h.shut_image
  right := fun _ hx => h.right hx
  disj := fun p hp hm => by
    have h1 : r.chart p ∈ onSphere r.dom := by rw [← h.image]; exact ⟨p, hp, rfl⟩
    obtain ⟨z, hz, e⟩ := h1
    rw [← e] at hm
    exact (h.dom_sub hz).2 hm

theorem sign_ne (s : Side) : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]

/-- The pocket chosen by `incident` on the side that a simple chord avoids. -/
theorem side1_incident {s : Side} {A : Curve} (hw : Walk s A) (hs : A.Simple)
    (hf : A.finish = pole) :
    N9_8.ispec A s.opp.sign (incident A s.opp.sign) ∧ Side1 s A (incident A s.opp.sign) := by
  have h0 : realPt s.opp.sign ∉ A.trace := fun hm =>
    disjoint_left.1 hw.off hm ⟨_, by show 0 < s.opp.sign * s.opp.sign; rw [sign_sq]; exact one_pos,
      rfl⟩
  have h := N9_8.incident_spec (N6_6Pocket.exists_ispec hs hw.start hf hw.sub h0)
  refine ⟨h, hw, hs, hf, h.1, ?_⟩
  have h1 := N6_6.ispec_sign h
  generalize (incident A s.opp.sign).side = t at h1
  cases s <;> cases t <;> first | rfl | (norm_num [Side.sign, Side.opp] at h1)

/-- **The chart of the retained pocket.** -/
theorem retained_chart {s : Side} {f θ : SphereMap} {P c : Curve} (h : Trav s f P)
    (hl : Last s θ c) {r : Pocket} (hr : Side1 s (P.join (c.map f)) r) :
    ∃ a b : ℝ, 0 < a ∧ s.sign * b ≤ 0 ∧ EqOn r.chart (f ∘ θ ∘ aff a b) (closure half) := by
  obtain ⟨-, -, -, htr⟩ := h.ext hl.walk hl.simple
  have hF : Emb (f ∘ θ) := h.emb.comp hl.emb
  have hleft : (f ∘ θ) '' shut s = s.opp.physicalRay ∪ P.trace := by
    rw [image_comp, hl.left, h.left]
  have hsh : ∀ p ∈ half, p ∉ shut s := by
    rintro p hp ⟨x, -, rfl⟩
    exact realPt_not_half x hp
  have h1 : ∀ p ∈ half, (f ∘ θ) p ∉ (P.join (c.map f)).trace := by
    intro p hp hm
    rw [htr] at hm
    rcases hm with hm | ⟨q, hq, e⟩
    · exact hsh _ (hl.emb.up hp) (h.of_trace (hl.emb.maps (subset_closure hp)) hm)
    · have h2 := h.emb.inj (hl.walk.sub hq) (hl.emb.maps (subset_closure hp)) e
      exact hl.disj p hp (h2 ▸ hq)
  have h2 : ∀ p ∈ closure half, p ∉ half → (f ∘ θ) p ∈ half →
      (f ∘ θ) p ∈ (P.join (c.map f)).trace := by
    intro p hp hph hm
    rw [htr]
    rcases closed_cases hp with h3 | rfl | ⟨x, rfl⟩
    · exact absurd h3 hph
    · rw [hF.inf] at hm
      obtain ⟨w, -, hw⟩ := hm
      exact (OnePoint.coe_ne_infty w hw).elim
    · rcases le_total (s.sign * x) 0 with hx | hx
      · have h3 : (f ∘ θ) (realPt x) ∈ s.opp.physicalRay ∪ P.trace := by
          rw [← hleft]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        rcases h3 with ⟨y, -, hy⟩ | h3
        · rw [← hy] at hm
          exact (realPt_not_half y hm).elim
        · exact Or.inl h3
      · exact Or.inr ⟨_, hl.right x hx, rfl⟩
  have h3 : ∃ u v : ℝ, (f ∘ θ) (realPt u) = realPt v ∧ s.sign * v < 0 := by
    have h4 : realPt (-s.sign) ∈ s.opp.physicalRay :=
      mem_opp.2 (by rw [mul_neg, sign_sq]; norm_num)
    have h5 : realPt (-s.sign) ∈ (f ∘ θ) '' shut s := by rw [hleft]; exact Or.inl h4
    obtain ⟨_, ⟨u, -, rfl⟩, e⟩ := h5
    exact ⟨u, _, e, by rw [mul_neg, sign_sq]; norm_num⟩
  have h4 := range_of_region hr hF.pre h1 h2 h3
  obtain ⟨a, b, ha, he⟩ := aff_of_range hr.emb.pre hF h4.symm
  refine ⟨a, b, ha, ?_, he⟩
  -- the joint of the pocket is the start of the walk
  have h5 := he N17_2Chart.pt_zero_mem
  rw [hr.ends.1] at h5
  have h6 : N17_2Chart.aff a b (pt 0) = realPt b := by
    rw [N17_2Chart.aff_pt, mul_zero, zero_add]
    rfl
  have h7 : pt 0 ∈ (f ∘ θ) '' shut s := by
    rw [hleft, ← h.walk.start]
    exact Or.inr (start_mem P)
  obtain ⟨q, ⟨y, hy, rfl⟩, e⟩ := h7
  rw [Function.comp_apply, Function.comp_apply, h6] at h5
  have h8 := hF.inj (realPt_mem b) (realPt_mem y) (h5.symm.trans e.symm)
  rw [realPt_inj h8]
  exact hy

end IGBlueprint.Lib.N7_3Fin
