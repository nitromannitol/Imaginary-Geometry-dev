import IGBlueprint.Lib.N4_1TransportAC
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Short time-space cells suffice to transport absolute
continuity through a moving chart on a compact path. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 600000 in
theorem short_cell_dist_bound {T : ℝ} (hT : 0≤T) {x F : ℝ → ℝ}
    {K B δ : ℝ}
    (hK : 0≤K) (hB : 0≤B) (hδ : 0<δ) (hb : ∀ t∈Icc 0 T, |F t|≤B)
    (hshort : ∀ u v : ℝ, u∈Icc 0 T → v∈Icc 0 T → u≤v → v-u≤δ →
      |F v-F u|≤K*((v-u)+|x v-x u|)) :
    ∀ u v : ℝ, u∈Icc 0 T → v∈Icc 0 T → u≤v →
      dist (F v) (F u) ≤ max (2*K) (2*B/δ)*dist (v,x v) (u,x u) := by
  let L := max (2*K) (2*B/δ)
  have hL : 0≤L := (by positivity : 0≤2*K).trans (le_max_left _ _)
  intro u v hu hv huv
  change dist (F v) (F u) ≤ L*dist (v,x v) (u,x u)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 huv)]
  let m := max (v-u) |x v-x u|
  change |F v-F u|≤L*m
  by_cases h : v-u≤δ
  · have h₁ := hshort u v hu hv huv h
    have h₂ : K*((v-u)+|x v-x u|)≤2*K*m := by
      have ht : v-u≤m := le_max_left _ _
      have hx' : |x v-x u|≤m := le_max_right _ _
      exact (mul_le_mul_of_nonneg_left (add_le_add ht hx') hK).trans_eq (by ring)
    exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ((abs_nonneg _).trans (le_max_right _ _))))
  · have h₁ : |F v-F u|≤2*B := (abs_sub _ _).trans ((add_le_add (hb v hv) (hb u hu)).trans_eq (two_mul B).symm)
    have h₂ : δ≤m := (le_of_lt (lt_of_not_ge h)).trans (le_max_left _ _)
    have h₃ : 2*B≤L*δ := (div_le_iff₀ hδ).1 (le_max_right _ _)
    exact h₁.trans (h₃.trans (mul_le_mul_of_nonneg_left h₂ hL))

set_option maxHeartbeats 2000000 in
theorem ac_of_short_cell_bound {T : ℝ} (hT : 0≤T) {x F : ℝ → ℝ}
    (hx : AbsolutelyContinuousOnInterval x 0 T) {K B δ : ℝ}
    (hK : 0≤K) (hB : 0≤B) (hδ : 0<δ) (hb : ∀ t∈Icc 0 T, |F t|≤B)
    (hshort : ∀ u v : ℝ, u∈Icc 0 T → v∈Icc 0 T → u≤v → v-u≤δ →
      |F v-F u|≤K*((v-u)+|x v-x u|)) :
    AbsolutelyContinuousOnInterval F 0 T := by
  let L := max (2*K) (2*B/δ)
  have hL : 0≤L := (by positivity : 0≤2*K).trans (le_max_left _ _)
  let G : Set (ℝ × ℝ) := (fun t => (t,x t)) '' Icc 0 T
  have hbound := short_cell_dist_bound (x := x) (F := F) hT hK hB hδ hb hshort
  have hl : LipschitzOnWith L.toNNReal (fun p : ℝ × ℝ => F p.1) G := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro p hp q hq
    change p ∈ (fun t => (t,x t)) '' Icc 0 T at hp
    change q ∈ (fun t => (t,x t)) '' Icc 0 T at hq
    rcases hp with ⟨u,hu,rfl⟩
    rcases hq with ⟨v,hv,rfl⟩
    change dist (F u) (F v) ≤ (L.toNNReal:ℝ)*dist (u,x u) (v,x v)
    rw [Real.coe_toNNReal _ hL]
    rcases le_total u v with h|h
    · rw [dist_comm (F u),dist_comm (u,x u)]
      exact hbound u v hu hv h
    · exact hbound v u hv hu h
  have hm : MapsTo (fun t => (t,x t)) (uIcc 0 T) G := by
    rw [uIcc_of_le hT]
    exact fun t ht => ⟨t,ht,rfl⟩
  have hAc := LipschitzOnWith.comp_absolutelyContinuousOnInterval (f := fun p : ℝ × ℝ => F p.1)
    (g := fun t : ℝ => (t,x t)) hl hm (ac_time_path hx)
  exact hAc

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ac_of_short_cell_bound
