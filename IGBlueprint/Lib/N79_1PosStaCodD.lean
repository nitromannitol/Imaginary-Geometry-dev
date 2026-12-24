import IGBlueprint.Lib.N79_1PosStaCodB
import IGBlueprint.Lib.N79_1PosStaCodC

/-!
# Step 1a of 79.1, `CodeStep`: the nests of the narrow band

`cn g k n`: the nest of three images of circle caps with height `n + 1`. `caps_limit`: a path from 0 in the closed half-plane, stopped at the inner
edges of these nests, tends to the path stopped at `V`, when `V` is the complement of the union of the caps.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint

attribute [-instance] curveTopology
open IGBlueprint.Lib.N27_1Fin (CapChart CapRegion hat hat_up kcap karc icap kcap_region closure_kcap capW_valid isOpen_kcap edge_trace)

variable {g k : ℂ → ℂ}

/-- The base of the caps. -/
def bs (i : ℝ) (n : ℕ) : ℝ := 4 - i / (n + 1)

theorem bs_pos {i : ℝ} (hi : i ≤ 3) (n : ℕ) : 0 < bs i n := by
  have h : i / (n + 1) ≤ 3 := (div_le_iff₀ (by positivity)).2 (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  unfold bs; linarith

theorem bs_lt {i j : ℝ} (h : j < i) (n : ℕ) : bs i n < bs j n := by
  have : j / ((n : ℝ) + 1) < i / (n + 1) := div_lt_div_of_pos_right h (by positivity)
  unfold bs; linarith

theorem bs_lt_four {i : ℝ} (hi : 0 < i) (n : ℕ) : bs i n < 4 := by
  have : 0 < i / ((n : ℝ) + 1) := by positivity
  unfold bs; linarith

theorem bs_succ {i : ℝ} (hi : 0 < i) (n : ℕ) : bs i n < bs i (n + 1) := by
  have : i / (((n + 1 : ℕ) : ℝ) + 1) < i / ((n : ℝ) + 1) := div_lt_div_of_pos_left hi (by positivity) (by push_cast; linarith)
  unfold bs; linarith

theorem bs_lim (i : ℝ) : Tendsto (bs i) atTop (𝓝 4) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul i
  rw [mul_zero] at h
  have h' := h.const_sub 4
  rw [sub_zero] at h'
  exact h'.congr fun n => by unfold bs; rw [mul_one_div]

theorem ht_pos (n : ℕ) : (0 : ℝ) < n + 1 := by positivity

/-- The nest number `n`. -/
def cn (g k : ℂ → ℂ) (n : ℕ) : Nest := ⟨icap g k (n + 1) (bs 3 n), icap g k (n + 1) (bs 2 n), icap g k (n + 1) (bs 1 n)⟩

variable (h : CapChart g 4 k)
include h

theorem cn_region {i : ℝ} (hi : 0 < i) (hi' : i ≤ 3) (n : ℕ) : CapRegion (hat g k ((-bs i n : ℝ) : ℂ)).re (hat g k (bs i n : ℂ)).re
    (hat g k ∘ karc (n + 1) (bs i n)) (g '' kcap (n + 1) (bs i n)) :=
  h.icap_region (ht_pos n) (bs_pos hi' n) (bs_lt_four hi n)

theorem cn_valid (n : ℕ) : (cn g k n).valid := by
  refine ⟨capW_valid (cn_region h (by norm_num) le_rfl n), capW_valid (cn_region h (by norm_num) (by norm_num) n),
    capW_valid (cn_region h (by norm_num) (by norm_num) n), ?_, ?_⟩
  · exact h.icap_within (ht_pos n) le_rfl (bs_pos le_rfl n) (bs_lt (by norm_num) n) (bs_lt_four (by norm_num) n)
  · exact h.icap_within (ht_pos n) le_rfl (bs_pos (by norm_num) n) (bs_lt (by norm_num) n) (bs_lt_four (by norm_num) n)

theorem cn_middle (n : ℕ) : points (cn g k n).middle.inside = g '' kcap (n + 1) (bs 2 n) :=
  (cn_region h (by norm_num) (by norm_num) n).op.interior_eq

theorem cn_edge (n : ℕ) : (cn g k n).inner.edge.trace = pt '' (hat g k ∘ karc (n + 1) (bs 3 n) '' unitInterval) :=
  edge_trace (cn_region h (by norm_num) le_rfl n).arc.cont

/-- The points of the inner caps: images of the points of the half-plane and of the base. -/
theorem cn_dom (n : ℕ) {z : ℂ} (hz : z ∈ closure (kcap (n + 1) (bs 3 n))) : 0 < z.im ∨ z.im = 0 ∧ z ∈ ball (0 : ℂ) 4 :=
  h.dom (kcap_region (ht_pos n) (bs_pos le_rfl n)) (by have := bs_lt_four (i := 3) (by norm_num) n; linarith) (bs_lt_four (by norm_num) n) hz

theorem cn_closure (n : ℕ) : closure (g '' kcap (n + 1) (bs 3 n)) = hat g k '' closure (kcap (n + 1) (bs 3 n)) :=
  h.closure_image (kcap_region (ht_pos n) (bs_pos le_rfl n)) (by have := bs_lt_four (i := 3) (by norm_num) n; linarith)
    (bs_lt_four (by norm_num) n)

omit h in
theorem cap_cover {z : ℂ} (hz : 0 < z.im ∨ z.im = 0 ∧ z ∈ ball (0 : ℂ) 4) : ∃ n : ℕ, z ∈ closure (kcap (n + 1) (bs 3 n)) := by
  by_cases h1 : 0 < z.im
  · obtain ⟨n₀, h2⟩ := N27_1Fin.kcap_exhaust h1 0
    obtain ⟨n, hn⟩ := exists_nat_ge n₀
    refine ⟨n, ?_⟩
    rw [closure_kcap (ht_pos n) (bs_pos le_rfl n)]
    have h3 := (h2 (n + 1) (by linarith)).2
    exact ⟨h1.le, by nlinarith [sq_nonneg (bs 3 n)]⟩
  · obtain ⟨h2, h3⟩ := hz.resolve_left h1
    have h4 : |z.re| < 4 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 h3)
    obtain ⟨n, hn⟩ := ((bs_lim 3).eventually (lt_mem_nhds h4)).exists
    refine ⟨n, ?_⟩
    rw [closure_kcap (ht_pos n) (bs_pos le_rfl n)]
    refine ⟨h2.ge, ?_⟩
    rw [h2, ← sq_abs z.re]
    nlinarith [abs_nonneg z.re]

/-- **The path stopped at the inner edges.** -/
theorem caps_limit {V : Set Sph} {c : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half)
    (h1 : ∀ z, (0 < z.im ∨ z.im = 0 ∧ z ∈ ball (0 : ℂ) 4) → pt (hat g k z) ∉ V)
    (h2 : ∀ u ∈ closure half, u ∉ V → ∃ z, (0 < z.im ∨ z.im = 0 ∧ z ∈ ball (0 : ℂ) 4) ∧ pt (hat g k z) = u) :
    Tendsto (fun n => c.through (cn g k n).inner.edge.trace) atTop (𝓝 (c.through V)) := by
  have hR := cn_region h (i := 3) (by norm_num) le_rfl
  have hcl : ∀ n, closure (onSphere (cn g k n).inner.inside) = pt '' closure (g '' kcap (n + 1) (bs 3 n)) := fun n => by
    show closure (onSphere (icap g k (n + 1) (bs 3 n)).inside) = _
    unfold icap
    rw [(hR n).onS, (hR n).closure_pt]
  refine through_limit (C := fun n => closure (onSphere (cn g k n).inner.inside)) (fun n => isClosed_closure) (fun n => ?_) (fun n => ?_)
    (fun n => ?_) (fun n => ?_) (fun u hu hV => ?_)
  · have h3 := (hR n).zero_mem
    show c.start ∈ closure (onSphere (cn g k n).inner.inside) \ (cn g k n).inner.edge.trace
    rw [h0, hcl, cn_edge h]
    refine ⟨⟨0, h3.1, rfl⟩, ?_⟩
    rintro ⟨w, hw, e⟩
    rw [OnePoint.coe_injective e] at hw; exact h3.2 hw
  · obtain ⟨W, hW, a1, a2⟩ := (hR n).rel_open
    refine ⟨pt '' W, OnePoint.isOpenEmbedding_coe.isOpenMap _ hW, ?_, ?_⟩
    · rw [hcl, cn_edge h]
      rintro _ ⟨⟨w, hw, rfl⟩, h3⟩
      exact ⟨w, a1 ⟨hw, fun h4 => h3 ⟨w, h4, rfl⟩⟩, rfl⟩
    · rintro _ hu ⟨w, hw, rfl⟩
      have h3 := a2 w hw (N1_1.mem_closure_half (hc hu))
      rw [hcl, cn_edge h]
      refine ⟨⟨w, h3.1, rfl⟩, ?_⟩
      rintro ⟨v, hv, e⟩
      rw [OnePoint.coe_injective e] at hv; exact h3.2 hv
  · have h3 : (cn g k n).inner.within (cn g k (n + 1)).inner :=
      h.icap_within (ht_pos n) (by push_cast; linarith) (bs_pos le_rfl n) (bs_succ (by norm_num) n) (bs_lt_four (by norm_num) (n + 1))
    exact fun u hu => ⟨closure_mono h3.2.2.1 hu, disjoint_left.1 h3.2.2.2 hu⟩
  · rw [hcl, cn_closure h, disjoint_left]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact h1 z (cn_dom h n hz)
  · obtain ⟨z, hz, rfl⟩ := h2 u (hc hu) hV
    obtain ⟨n, hn⟩ := cap_cover hz
    refine ⟨n, ?_⟩
    rw [hcl, cn_closure h]
    exact ⟨_, ⟨z, hn, rfl⟩, rfl⟩

end IGBlueprint.Lib.N79_1PosSta
