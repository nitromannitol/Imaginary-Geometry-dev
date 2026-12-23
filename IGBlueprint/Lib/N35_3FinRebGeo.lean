import IGBlueprint.Lib.N35_3FinRebBase
import IGBlueprint.Lib.N35_3FinRebMrkC
import IGBlueprint.Lib.N35_3FinDetOrd

/-!
# Node 35.3: a common cut of the two branches gives equal domains at all earlier times
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib

namespace Reb

/-- The branch is defined for all times and ends at its target. -/
def Full (r : Radial) : Prop := r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0)

theorem Full.gen {r : Radial} (hr : Full r) (t : ℝ≥0) : diskGenerated r.W t :=
  hr.2.1.2 t (by rw [hr.1]; exact ENNReal.coe_lt_top)

/-- The inverse maps send the closed disk to itself. -/
theorem inv_mem {W : Angle} {t : ℝ≥0} (h : diskGenerated W t) {d : ℂ} (hd : d ∈ closure D) :
    radialInv W t d ∈ closure D := by
  obtain ⟨hc, -, hb, -, -, hU⟩ := h
  refine hc.image_closure ⟨d, hd, rfl⟩ |> closure_mono ?_
  rintro _ ⟨y, hy, rfl⟩
  have h1 : radialInv W t y ∈ radialDomain W t := hb.1 hy
  rw [hU] at h1
  exact (connectedComponentIn_subset _ _ h1).1

theorem tip_mem {W : Angle} {t : ℝ≥0} (h : diskGenerated W t) : radialTip W t ∈ closure D :=
  inv_mem h (mem_clD.2 (IGBlueprint.Lib.norm_cis _).le)

/-- Every part of a cut is a cut. -/
theorem part_cut {r : Radial} (hr : Full r) {v : ℂ} (hv : v ∈ H) (σ : ℝ≥0) (a : unitInterval) :
    ∃ s ≤ σ, (radialCut35 r v σ).part 0 a = radialCut35 r v s := by
  have hF : ContinuousOn (fun s : ℝ => diskToHalf v (pt (r.tip ((σ:ℝ)*s).toNNReal))) unitInterval :=
    ((N59_2.diskToHalf_continuous hv).comp (OnePoint.continuous_coe.comp
      ((continuous_tip35 hr).comp (continuous_real_toNNReal.comp
        (continuous_const.mul continuous_id))))).continuousOn
  obtain ⟨φ, hm, hsur, hφ⟩ := N5_2Fin.exists_clock hF
  obtain ⟨x, rfl⟩ := hsur a
  have hx0 : 0 ≤ (x:ℝ) := x.2.1
  have hx1 : (x:ℝ) ≤ 1 := x.2.2
  refine ⟨σ * (x:ℝ).toNNReal, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hx0]
    exact mul_le_of_le_one_right σ.2 hx1
  rw [(radialCut_eq35 r hr v hv σ).1, (radialCut_eq35 r hr v hv _).1]
  refine (part_zero_ofFun35 hF hm hsur hφ x).trans (N5_2.ofFun_congr fun s _ => ?_)
  show diskToHalf v (pt (r.tip ((σ:ℝ)*((x:ℝ)*s)).toNNReal)) = _
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hx0, mul_assoc]

variable {v u : ℂ}

/-- Equal cuts have equal tips in the disk at `v`. -/
theorem tips_eq {r r2 : Radial} (hr : Full r) (hr2 : Full r2) (hv : v ∈ H) (hu : u ∈ H) {t s : ℝ≥0}
    (h : radialCut35 r2 u s = radialCut35 r v t) :
    mob35 (ang0 v u) (cen0 v u) '' (r2.tip '' Icc 0 s) = r.tip '' Icc 0 t := by
  have h1 := congrArg Curve.trace h
  rw [trace_radialCut35 hr2 hu, trace_radialCut35 hr hv] at h1
  have hinj : Function.Injective (fun z => diskToHalf v (pt z)) :=
    (N59_2.diskToHalf_injective hv).comp OnePoint.coe_injective
  refine (hinj.image_injective) ?_
  show (fun z => diskToHalf v (pt z)) '' (mob35 (ang0 v u) (cen0 v u) '' (r2.tip '' Icc 0 s)) = _
  rw [← h1, image_image]
  refine image_congr fun z hz => ?_
  obtain ⟨x, _, rfl⟩ := hz
  exact (base_map hv hu (mem_clD.1 (tip_mem (hr2.gen x)))).symm

/-- Equal cuts have equal domains. -/
theorem dom_eq {r r2 : Radial} (hr : Full r) (hr2 : Full r2) (hv : v ∈ H) (hu : u ∈ H) {t s : ℝ≥0}
    (ha : tgt v u ∈ radialDomain r.W t) (h : radialCut35 r2 u s = radialCut35 r v t) :
    mob35 (ang0 v u) (cen0 v u) '' radialDomain r2.W s = radialDomain r.W t := by
  have hT := tips_eq hr hr2 hv hu h
  have hc := cen0_mem hv hu
  set θ := ang0 v u with hθ
  set c := cen0 v u with hcc
  obtain ⟨-, -, hb1, -, -, hU1⟩ := hr.gen t
  obtain ⟨-, -, hb2, -, -, hU2⟩ := hr2.gen s
  have h02 : (0:ℂ) ∈ D := mem_ball_self one_pos
  set A := D \ radialTip r.W '' Icc 0 t with hA
  set B := D \ radialTip r2.W '' Icc 0 s with hB
  have hm0 : mob35 θ c 0 = tgt v u := by
    rw [mob_zero, hcc, cen0, ← mul_assoc, ← cadd, ← hθ, add_neg_cancel, czero, one_mul]
  have hT' : mob35 θ c '' (radialTip r2.W '' Icc 0 s) = radialTip r.W '' Icc 0 t := hT
  have hcl : ∀ x ∈ radialTip r2.W '' Icc 0 s, ‖x‖ ≤ 1 := by
    rintro _ ⟨x, _, rfl⟩
    exact mem_clD.1 (tip_mem (hr2.gen x))
  -- the map and its inverse exchange the two complements
  have hAB : ∀ d ∈ B, mob35 θ c d ∈ A := fun d hd => by
    refine ⟨mob_lt hc hd.1, fun hx => ?_⟩
    rw [← hT'] at hx
    obtain ⟨y, hy, hyd⟩ := hx
    have h1 := congrArg (mobi35 θ c) hyd
    rw [mobi_mob hc (hcl y hy), mobi_mob hc (mem_D.1 hd.1).le] at h1
    exact hd.2 (h1 ▸ hy)
  have hBA : ∀ d ∈ A, mobi35 θ c d ∈ B := fun d hd => by
    refine ⟨mobi_lt hc hd.1, fun hx => hd.2 ?_⟩
    rw [← hT']
    exact ⟨_, hx, mob_mobi hc (mem_D.1 hd.1).le⟩
  have hcm : ContinuousOn (mob35 θ c) D := fun d hd =>
    (hasDerivAt_mob hc (mem_D.1 hd).le).continuousAt.continuousWithinAt
  have hcmi : ContinuousOn (mobi35 θ c) D := fun d hd =>
    (hasDerivAt_mobi hc (mem_D.1 hd).le).continuousAt.continuousWithinAt
  -- the inverse of a generated domain is nonempty, so the origin is not on the trace
  have h0dom : (0:ℂ) ∈ radialDomain r2.W s := by
    obtain ⟨y, hy⟩ : (radialDomain r2.W s).Nonempty := ⟨_, hb2.1 h02⟩
    rw [hU2] at hy ⊢
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩)
  have h0B : (0:ℂ) ∈ B := by rw [hU2] at h0dom; exact connectedComponentIn_subset _ _ h0dom
  have haA : tgt v u ∈ A := hm0 ▸ hAB 0 h0B
  have hcomp : radialDomain r.W t = connectedComponentIn A (tgt v u) := by
    rw [hU1] at ha ⊢
    exact connectedComponentIn_eq ha
  rw [hcomp, hU2]
  refine Subset.antisymm ?_ ?_
  · refine IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.image _ (hcm.mono fun x hx => (connectedComponentIn_subset _ _ hx).1))
      ⟨0, mem_connectedComponentIn h0B, hm0⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hAB x (connectedComponentIn_subset _ _ hx)
  · intro x hx
    have hxA := connectedComponentIn_subset _ _ hx
    refine ⟨mobi35 θ c x, ?_, mob_mobi hc (mem_D.1 hxA.1).le⟩
    refine IsPreconnected.subset_connectedComponentIn (s := mobi35 θ c '' connectedComponentIn A (tgt v u))
      (isPreconnected_connectedComponentIn.image _ (hcmi.mono fun x hx => (connectedComponentIn_subset _ _ hx).1))
      ⟨tgt v u, mem_connectedComponentIn haA, ?_⟩ ?_ ⟨x, hx, rfl⟩
    · rw [← hm0]
      exact mobi_mob hc (by rw [norm_zero]; exact zero_le_one)
    · rintro _ ⟨y, hy, rfl⟩
      exact hBA y (connectedComponentIn_subset _ _ hy)

theorem cen0_eq (v u : ℂ) : cis (-ang0 v u) * tgt v u = cen0 v u := rfl

/-- A common cut gives the chain of common domains, and the time of the second branch. -/
theorem chain_of_cut {r r2 : Radial} (hr : Full r) (hr2 : Full r2) (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v)
    (cW : Continuous r.W) (cW2 : Continuous r2.W) {p σ : ℝ≥0} (ha : tgt v u ∈ radialDomain r.W p)
    (h : radialCut35 r2 u σ = radialCut35 r v p)
    (h0 : r2.W 0 = lift35 (ang0 v u) (cen0 v u) (r.W 0)) :
    Chain r.W r2.W (tgt v u) (ang0 v u) p ∧ (σ:ℝ) = clk r.W (tgt v u) p ∧
      mob35 (ang0 v u) (cen0 v u) '' radialDomain r2.W σ = radialDomain r.W p := by
  have hd := dom_eq hr hr2 hv hu ha h
  refine ⟨⟨cW, cW2, ha, ?_, fun t ht => ?_, h0⟩, (conj_at cW cW2 ha _ hd).1, hd⟩
  · exact div_ne_zero (sub_ne_zero.2 hne) (sub_star_ne hv hu)
  · obtain ⟨a, h1⟩ := radialCut_part35 hr hv ht
    rw [← h] at h1
    obtain ⟨s, -, h2⟩ := part_cut hr2 hu σ a
    exact ⟨s, dom_eq hr hr2 hv hu (dom_le ha ht) (h2.symm.trans h1)⟩

end Reb

end IGBlueprint.Lib.N35_3
