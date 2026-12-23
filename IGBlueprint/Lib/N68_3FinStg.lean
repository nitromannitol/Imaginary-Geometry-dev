import IGBlueprint.Lib.N68_3FinRot
import IGBlueprint.Lib.N68_3FinDefs
import IGBlueprint.Lib.N67_2FinTim
import IGBlueprint.Lib.N67_2FinShr
import IGBlueprint.Lib.N11_1FinStaSep

/-!
# Node 68.3: the past of `u` before its end

`B` is a proper beginning of the past `P` of `u`. It is the image of the radial path up to a time `s` (`stage`). The rest of `P` is in the closure of the region of `u`
(`later`), so another region of `B` with an untouched boundary point stays as it is (`keep`). If a boundary point `cis γ` is free for `u`, then the region of `u` in the
disc is close to it (`near_of`), and a closed region has a lift in the fill (`closed_lift`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem Whole)
open IGBlueprint.Lib.N49_3Fin (toH toD toH_toD toD_toH toH_mem toH_mem_half toD_mem_D continuous_toH comp_toH cut_strict cut_trace trace_prefix)
open IGBlueprint.Lib.N51_1Fin (toH_zero)
open IGBlueprint.Lib.N51_1Fin.Tre (toH_inj Cut atPoint_sub atPoint_open atPoint_anti closed_trace mem_atPoint)
open IGBlueprint.Lib.N57_2Fin (liftC lc)

local notation "I" => unitInterval

variable {d : Fusion} {c B : Curve} {p : ℂ} {γ : ℝ} {s : ℝ≥0}

/-- What is used of `u`. -/
structure Stg (d : Fusion) (c : Curve) : Prop where
  good : N65_2Fin.Good d
  cut : Cut c (Fusion.past d) d.u

namespace Stg

variable (h : Stg d c)
include h

/-- **A proper beginning of the past** is an earlier past of the radial path. -/
theorem stage (hB : B.StrictPrefix (Fusion.past d)) : ∃ s < Fusion.time d, B.trace = toH d.u '' (Fusion.r d).trace s ∧ toH d.u '' (Fusion.r d).dom s = B.atPoint d.u := by
  obtain ⟨s, hs, e⟩ := cut_strict h.good.run.whole h.good.pos h.good.time hB
  refine ⟨s, hs, e, ?_⟩
  show N64_8Fin.Dm d.u (Fusion.r d) s = connectedComponentIn (half \ B.trace) (pt d.u)
  rw [N64_8Fin.dom_eq h.good.run.whole h.good.pos, e]
  rfl

theorem zero_mem (e : B.trace = toH d.u '' (Fusion.r d).trace s) : pt 0 ∈ B.trace := by
  rw [e]
  refine ⟨_, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩, ?_⟩
  show toH d.u ((Fusion.r d).tip 0) = pt 0
  have h1 : (Fusion.r d).tip 0 = cis ((Fusion.r d).W 0) := N20_2.radialTip_time_zero (h.good.run.gen.gen0 0)
  rw [h1, h.good.start, N67_2Fin.cis_two_arg h.good.pos]

/-- The rest of the past is in the closure of the region of `u`. -/
theorem later (e : B.trace = toH d.u '' (Fusion.r d).trace s) (e' : toH d.u '' (Fusion.r d).dom s = B.atPoint d.u) :
    (Fusion.past d).trace ⊆ B.trace ∪ closure (B.atPoint d.u) := by
  intro x hx
  have h1 : (Fusion.past d).trace = toH d.u '' (Fusion.r d).trace (Fusion.time d) := cut_trace h.good.run.whole h.good.pos _
  rw [h1] at hx
  obtain ⟨_, ⟨t, -, rfl⟩, rfl⟩ := hx
  rcases le_total t s with h2 | h2
  · exact Or.inl (by rw [e]; exact ⟨_, ⟨t, ⟨zero_le, h2⟩, rfl⟩, rfl⟩)
  · refine Or.inr ?_
    rw [← e']
    exact image_closure_subset_closure_image (continuous_toH h.good.pos) ⟨_, N67_2Fin.tip_cl h.good.run.whole h.good.run.gen h2, rfl⟩

/-- **Another region with an untouched boundary point stays.** -/
theorem keep (hB : B.StrictPrefix (Fusion.past d)) (hp : p ∈ H) (hpB : pt p ∉ B.trace) (hne : pt p ∉ B.atPoint d.u) {v : Sph} (hv : v ∈ closure half) (hvB : v ∉ B.trace)
    (hvp : v ∈ closure (B.atPoint p)) : v ∉ (Fusion.past d).trace ∧ v ∈ closure ((Fusion.past d).atPoint p) := by
  obtain ⟨s, -, e, e'⟩ := h.stage hB
  have hl := h.later e e'
  have hd : Disjoint (B.atPoint p) (B.atPoint d.u) := disjoint_left.2 fun x h1 h2 => hne (by
    have h3 : B.atPoint p = B.atPoint d.u := (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
    rw [← h3]; exact mem_atPoint hp hpB)
  have hoff : ∀ x ∈ B.atPoint p, x ∉ (Fusion.past d).trace := fun x hx h1 => by
    rcases hl h1 with h2 | h2
    · exact (atPoint_sub hx).2 h2
    · obtain ⟨y, h3, h4⟩ := mem_closure_iff.1 h2 _ atPoint_open hx
      exact disjoint_left.1 hd h3 h4
  refine ⟨fun h1 => ?_, ?_⟩
  · rcases hl h1 with h2 | h2
    · exact hvB h2
    · have cl := N36_2Fin.exists_cell (closed_trace B) hv hvB
      obtain ⟨N, n1, n2, n3⟩ := cl.near
      obtain ⟨x, x1, x2⟩ := mem_closure_iff.1 hvp N n1 n2
      obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 h2 N n1 n2
      have h5 := cl.comp_eq (n3 ⟨x1, (atPoint_sub x2).1⟩)
      have h6 := cl.comp_eq (n3 ⟨y1, (atPoint_sub y2).1⟩)
      have h7 : B.atPoint p = B.atPoint d.u := (connectedComponentIn_eq x2).trans (h5.symm.trans (h6.trans (connectedComponentIn_eq y2).symm))
      exact hne (h7 ▸ mem_atPoint hp hpB)
  · refine closure_mono ?_ hvp
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_atPoint hp hpB) fun x hx => ⟨(atPoint_sub hx).1, hoff x hx⟩

/-- **The region of `u` in the disc is close to a free boundary point.** -/
theorem near_of (e : B.trace = toH d.u '' (Fusion.r d).trace s) (e' : toH d.u '' (Fusion.r d).dom s = B.atPoint d.u) (h1 : toH d.u (cis γ) ∉ B.trace)
    (h2 : toH d.u (cis γ) ∈ closure (B.atPoint d.u)) : ∃ ε, Near (Fusion.r d) s γ ε := by
  have hu := h.good.pos
  have hw := h.good.run.whole
  have hd := N67_2Fin.dom_sub hw s
  have h3 : cis γ ∈ closure ((Fusion.r d).dom s) := by
    have h4 : closure ((Fusion.r d).dom s) ⊆ closedBall 0 1 := closure_minimal ((hd.trans sdiff_subset).trans ball_subset_closedBall) isClosed_closedBall
    have hK : IsCompact (closure ((Fusion.r d).dom s)) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure h4
    rw [← e'] at h2
    obtain ⟨w, hw', ew⟩ := closure_minimal (image_mono subset_closure) (hK.image (continuous_toH hu)).isClosed h2
    have h5 := toD_toH hu (mem_closedBall_zero_iff.1 (h4 hw'))
    rw [ew, toD_toH hu (N41_1Fin.norm_cis γ).le] at h5
    rwa [h5]
  have h5 : cis γ ∉ (Fusion.r d).trace s := fun h' => h1 (by rw [e]; exact ⟨_, h', rfl⟩)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (N64_8Fin.trace_closed hw s).isClosed.isOpen_compl _ h5
  refine ⟨δ, hδ, disjoint_left.2 fun z hz => hb hz, ?_⟩
  obtain ⟨p, hp, hp'⟩ := Metric.mem_closure_iff.1 h3 δ hδ
  exact ⟨p, by rwa [mem_ball, dist_comm], hp⟩

/-- **A closed region has a lift in the fill.** -/
theorem closed_lift (e : B.trace = toH d.u '' (Fusion.r d).trace s) (e' : toH d.u '' (Fusion.r d).dom s = B.atPoint d.u)
    (hγ : γ ∈ Ioo (2 * d.u.arg - 2 * π) (2 * d.u.arg)) (h1 : toH d.u (cis γ) ∉ B.trace) (h2 : toH d.u (cis γ) ∈ closure (B.atPoint d.u)) (hp : p ∈ H)
    (hpB : pt p ∉ B.trace) (hne : pt p ∉ B.atPoint d.u) (hcl : ¬ B.collarAt (B.atPoint p)) :
    pt p ∈ coverIn d.u '' coverFill (liftC (Fusion.r d)).trace := by
  have hu := h.good.pos
  have hw := h.good.run.whole
  obtain ⟨ε, hN⟩ := h.near_of e e' h1 h2
  have hph : pt p ∈ half := ⟨p, hp, rfl⟩
  have hback : toH d.u (toD d.u (pt p)) = pt p := toH_toD hu (subset_closure hph)
  obtain ⟨c1, c2⟩ := N67_2Fin.comp_tr hw hu s hph (by rw [← e]; exact hpB)
  rw [← e] at c2
  obtain ⟨x, x1, x2, x3⟩ := enclosed' hw h.good.run.gen h.good.start hγ hN c1 (fun h3 => hne (by rw [← e', ← hback]; exact ⟨_, h3, rfl⟩)) (by
    intro z hz
    by_contra hzt
    have hzc := frontier_subset_closure hz
    have h1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 (closure_minimal ((connectedComponentIn_subset _ _).trans (sdiff_subset.trans ball_subset_closedBall))
      isClosed_closedBall hzc)
    have hO : IsOpen (D \ (Fusion.r d).trace s) := isOpen_ball.sdiff (N64_8Fin.trace_closed hw s).isClosed
    rcases h1.lt_or_eq with h3 | h3
    · -- an inner point is in the region
      have h4 : z ∈ D \ (Fusion.r d).trace s := ⟨mem_ball_zero_iff.2 h3, hzt⟩
      obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 hzc _ hO.connectedComponentIn (mem_connectedComponentIn h4)
      rw [hO.connectedComponentIn.frontier_eq] at hz
      exact hz.2 (by rw [connectedComponentIn_eq y2, ← connectedComponentIn_eq y1]; exact mem_connectedComponentIn h4)
    · refine hcl ⟨toH d.u z, ⟨?_, ?_⟩, ?_⟩
      · rw [N1_1.isOpen_half.frontier_eq]
        refine ⟨toH_mem hu h1, fun h4 => ?_⟩
        have h5 := toD_mem_D hu h4
        rw [toD_toH hu h1] at h5
        exact absurd (mem_ball_zero_iff.1 h5) (by rw [h3]; exact lt_irrefl _)
      · rw [e]; rintro ⟨y, hy, e2⟩; rw [toH_inj hu e2] at hy; exact hzt hy
      · show _ ∈ closure (connectedComponentIn (half \ B.trace) (pt p))
        rw [← c2]
        exact image_closure_subset_closure_image (continuous_toH hu) ⟨z, hzc, rfl⟩)
  refine ⟨x, x3, ?_⟩
  show diskToHalf d.u (coverDisk d.u x) = pt p
  rw [x2]; exact hback

end Stg

/-- Each boundary point except the start is `cis γ` with `γ` in the lap before the start. -/
theorem angle_of {u : ℂ} (hu : u ∈ H) {x : Sph} (hx : x ∈ frontier half) (h0 : x ≠ pt 0) : ∃ γ ∈ Ioo (2 * u.arg - 2 * π) (2 * u.arg), toH u (cis γ) = x := by
  have h1 := N67_2Fin.two_arg hu
  have hper : ∀ θ : ℝ, cis (θ - 2 * π) = cis θ := fun θ => by
    unfold cis; rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, show ((2 * π : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I,
      div_one]
  rcases (N11_1FinSta.closed_cases (frontier_subset_closure hx)).resolve_left fun h => by rw [N1_1.isOpen_half.frontier_eq] at hx; exact hx.2 h with
    rfl | ⟨v, rfl⟩
  · exact ⟨0, ⟨by linarith [h1.2], h1.1⟩, by rw [show cis 0 = 1 by simp [cis]]; exact N67_2Fin.toH_one u⟩
  · obtain ⟨θ, hθ, e⟩ := N67_2Fin.sh_surj hu v
    have h2 : θ ≠ 2 * u.arg := fun h => h0 (by rw [← e, h, N67_2Fin.sh_zero hu, N7_3Fin.realPt_zero])
    rcases h2.lt_or_gt with h3 | h3
    · exact ⟨θ, ⟨by linarith [h1.2, hθ.1], h3⟩, by rw [N67_2Fin.toH_cis hθ, e]⟩
    · exact ⟨θ - 2 * π, ⟨by linarith, by linarith [h1.1, hθ.2]⟩, by rw [hper, N67_2Fin.toH_cis hθ, e]⟩

end IGBlueprint.Lib.N68_3Fin
