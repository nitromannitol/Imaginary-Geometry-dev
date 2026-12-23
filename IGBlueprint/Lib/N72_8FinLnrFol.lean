import IGBlueprint.Lib.N72_8FinLnrLaw
import IGBlueprint.Lib.N72_4FinPrbJoi

/-!
# Node 72.8, `LandRun`: the walk follows the wall

`lead`: a probe and a walk whose fields agree in the chart `cq r` have the same path in this chart, as long as the probe is close to `0` (`N62_8Fin.Rigid`). `join_small`: a probe which joins
the wall in a small disc, with its clock. `ride`: the clock of the walk along the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Lnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Rigid)
open IGBlueprint.Lib.N72_4Fin (Joins)
open IGBlueprint.Lib.N72_4Fin.Prb (Mv exists_mv tr_ball)
open IGBlueprint.Lib.N72_7Fin.Abf (mu)

theorem sites_wd (h : ℝ) (s : Side) {y : ℝ} (hy : y ∈ (wd h).sites s) : y = 0 := by
  obtain ⟨b, hb⟩ := hy
  cases s
  · have h1 : (y, b) ∈ [((0 : ℝ), h)] := hb
    simp only [List.mem_singleton, Prod.mk.injEq] at h1; exact h1.1
  · have h1 : (y, b) ∈ [((0 : ℝ), -2-h)] := hb
    simp only [List.mem_singleton, Prod.mk.injEq] at h1; exact h1.1

/-- The inverse of a strict clock from `0`. -/
theorem inv_mono {σ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hc : ContinuousOn σ (Icc 0 t)) (hm : StrictMonoOn σ (Icc 0 t)) :
    ∃ χ : ℝ → ℝ, ContinuousOn χ (Icc (σ 0) (σ t)) ∧ StrictMonoOn χ (Icc (σ 0) (σ t)) ∧ ∀ u ∈ Icc (σ 0) (σ t), χ u ∈ Icc 0 t ∧ σ (χ u) = u := by
  have hex : ∀ u : ℝ, ∃ v, u ∈ Icc (σ 0) (σ t) → v ∈ Icc 0 t ∧ σ v = u := fun u => by
    by_cases hu : u ∈ Icc (σ 0) (σ t)
    · obtain ⟨v, hv, e⟩ := intermediate_value_Icc ht hc hu; exact ⟨v, fun _ => ⟨hv, e⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose χ hχ using hex
  have hs : StrictMonoOn χ (Icc (σ 0) (σ t)) := fun a ha b hb hab => by
    refine (hm.lt_iff_lt (hχ a ha).1 (hχ b hb).1).1 ?_
    rwa [(hχ a ha).2, (hχ b hb).2]
  refine ⟨χ, ?_, hs, hχ⟩
  have mσ : ∀ v ∈ Icc 0 t, σ v ∈ Icc (σ 0) (σ t) := fun v hv => ⟨hm.monotoneOn ⟨le_rfl, ht⟩ hv hv.1, hm.monotoneOn hv ⟨ht, le_rfl⟩ hv.2⟩
  have h1 : Continuous (fun x : Icc (σ 0) (σ t) => (⟨χ x, (hχ x x.2).1⟩ : Icc 0 t)) := by
    refine Monotone.continuous_of_surjective (fun x y hxy => hs.monotoneOn x.2 y.2 hxy) fun y => ⟨⟨σ y, mσ y y.2⟩, Subtype.ext ?_⟩
    exact hm.injOn (hχ _ (mσ y y.2)).1 y.2 (hχ _ (mσ y y.2)).2
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h1)

/-- **The walk leads the probe.** -/
theorem lead {k h r : ℝ} {S : Set Sample} (hS : Rigid k S) (hr : 0 < r) {R C : Curve} {g G : HField} (m1 : (wd h, (R, g)) ∈ S) (m2 : (wd h, (C, G)) ∈ S)
    (hg : restrictField (hCap (1/4)) g = coordField (hCap (1/4)) (cq r) (fun z => (ct r z).im) (chi k) G) {c : ℝ}
    (hs : ∀ u ∈ Icc 0 c, ∃ z : ℂ, C.run u = pt z ∧ ‖z‖ < r / 16) :
    ∃ χ : ℝ → ℝ, ContinuousOn χ (Icc 0 c) ∧ StrictMonoOn χ (Icc 0 c) ∧ MapsTo χ (Icc 0 c) (Ico 0 1) ∧
      ∀ u ∈ Icc 0 c, ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < 1/4 ∧ R.run (χ u) = pt z ∧ C.run u = pt (r * mu z) := by
  have hq := cq_sym hr
  have hb : ball (0 : ℂ) (1/4) ⊆ ball 0 (1/2) := ball_subset_ball (by norm_num)
  obtain ⟨t, ht, σ, s0, sc, sm, smap, srun, ζ, e1, e2⟩ := hS _ _ _ _ _ _ m1 m2 rfl (cq r) (ct r) (1/4) (by norm_num) (hq.diff.mono hb) (hq.inj.mono hb) hq.zero
    (fun z hz => hq.up z (hb hz.2) hz.1) (ct_diff.mono hb) (fun z hz => (cq_deriv (hb hz) hr).symm)
    (fun x hx => ⟨hq.real x (hx.trans (by norm_num)), ct_real (hx.trans (by norm_num))⟩) (fun s y hy _ => sites_wd _ s hy) (fun s y hy _ _ _ => sites_wd _ s hy) hg
    (1/8) ⟨by norm_num, by norm_num⟩
  have ht0 : (0 : ℝ) ≤ t := ht.1.le
  have hc : c < σ t := by
    by_contra hn
    obtain ⟨z, -, z2, z3, z4⟩ := srun t ⟨ht0, le_rfl⟩
    obtain ⟨w, w1, w2⟩ := hs (σ t) ⟨(smap ⟨ht0, le_rfl⟩).1, not_lt.1 hn⟩
    have q1 : cq r z = w := OnePoint.coe_injective (z4.symm.trans w1)
    have q2 : z = ζ := OnePoint.coe_injective (z3.symm.trans e1)
    have q3 := cq_low hr (z := z) (z2.trans (by norm_num))
    rw [q1] at q3; rw [← q2] at e2
    nlinarith
  obtain ⟨χ, x1, x2, x3⟩ := inv_mono ht0 sc sm
  rw [s0] at x1 x2 x3
  have sub : Icc 0 c ⊆ Icc 0 (σ t) := Icc_subset_Icc le_rfl hc.le
  refine ⟨χ, x1.mono sub, x2.mono sub, fun u hu => ⟨(x3 u (sub hu)).1.1, (x3 u (sub hu)).1.2.trans_lt ht.2⟩, fun u hu => ?_⟩
  obtain ⟨z, z1, z2, z3, z4⟩ := srun _ (x3 u (sub hu)).1
  rw [(x3 u (sub hu)).2, cq_mu z1 (z2.trans (by norm_num))] at z4
  exact ⟨z, z1, z2, z3, z4⟩

/-- **A probe which joins the wall in a small disc.** -/
theorem join_small {A C : Curve} (hA : A.Simple) (hC : C.Simple) {q x ε t : ℝ} (hq : |q - x| < ε) (hJ : Joins (C.map (translate (q : ℂ))) A x ε t) :
    ∃ v b c₁ c₂ θ, v ∈ Ioo 0 t ∧ b ∈ Ioo t 1 ∧ Mv A C (translate (q : ℂ)) v b c₁ c₂ θ ∧ c₁ < c₂ ∧ ∀ u ∈ Icc 0 c₂, ∃ z : ℂ, C.run u = pt z ∧ ‖z‖ < 2 * ε := by
  obtain ⟨σ, hσ, v, hv, σ', hσ', b, hb, h1, h2, h3, h4, h5⟩ := hJ
  have hFc : Continuous (translate (q : ℂ)) := N5_2.continuous_translate _
  have hFi : Function.Injective (translate (q : ℂ)) := N5_2L.translate_injective _
  obtain ⟨c₁, c₂, θ, hM, hlt, e1, e2⟩ := exists_mv hA hC hFc hFi hσ.1 hσ'.1 hσ'.2 hv.1.le (hv.2.trans hb.1) hb.2.le h4
  refine ⟨v, b, c₁, c₂, θ, hv, hb, hM, hlt, fun u hu => ?_⟩
  have h6 : translate (q : ℂ) (C.run u) ∈ ((C.map (translate (q : ℂ))).part 0 σ').trace := by
    rw [← e2, N30_2Trace.trace_map _ hFc]
    refine ⟨C.run u, ?_, rfl⟩
    rw [N60_4Fin.part_tr C le_rfl (hM.pos.trans hlt).le hM.lt.le]; exact ⟨u, hu, rfl⟩
  obtain ⟨z, hz, e⟩ := tr_ball hq (h5 h6)
  exact ⟨z, e.symm, mem_ball_zero_iff.1 hz⟩

/-- **The clock of the walk along the wall.** -/
theorem ride {k h r : ℝ} {S : Set Sample} (hS : Rigid k S) (hr : 0 < r) {R C A : Curve} {g G : HField} (m1 : (wd h, (R, g)) ∈ S) (m2 : (wd h, (C, G)) ∈ S)
    (hg : restrictField (hCap (1/4)) g = coordField (hCap (1/4)) (cq r) (fun z => (ct r z).im) (chi k) G) (hA : A.Simple) (hC : C.Simple) {q x t : ℝ}
    (hq : |q - x| < r / 32) (hJ : Joins (C.map (translate (q : ℂ))) A x (r / 32) t) :
    ∃ v ∈ Ioo 0 t, ∃ b ∈ Ioo t 1, ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Icc v b) ∧ StrictMonoOn ψ (Icc v b) ∧ MapsTo ψ (Icc v b) (Ioo 0 1) ∧
      ∀ u ∈ Icc v b, ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < 1/4 ∧ R.run (ψ u) = pt z ∧ A.run u = pt (r * mu z + q) := by
  obtain ⟨v, b, c₁, c₂, θ, hv, hb, hM, hlt, hs⟩ := join_small hA hC hq hJ
  obtain ⟨χ, x1, x2, x3, x4⟩ := lead hS hr m1 m2 hg fun u hu => by
    obtain ⟨z, z1, z2⟩ := hs u hu; exact ⟨z, z1, z2.trans_le (by linarith)⟩
  have mθ : ∀ u ∈ Icc v b, θ u ∈ Icc 0 c₂ := fun u hu => ⟨hM.pos.le.trans (hM.mem hu).1, (hM.mem hu).2⟩
  refine ⟨v, hv, b, hb, fun u => χ (θ u), x1.comp (hM.cont (hv.2.trans hb.1).le) mθ, fun u hu u' hu' h => x2 (mθ u hu) (mθ u' hu') (hM.mono hu hu' h), fun u hu => ⟨?_, (x3 (mθ u hu)).2⟩,
    fun u hu => ?_⟩
  · have h1 := x2 ⟨le_rfl, (hM.pos.trans hlt).le⟩ (mθ u hu) (hM.pos.trans_le (hM.mem hu).1)
    exact (x3 (show (0 : ℝ) ∈ Icc 0 c₂ from ⟨le_rfl, (hM.pos.trans hlt).le⟩)).1.trans_lt h1
  · obtain ⟨z, z1, z2, z3, z4⟩ := x4 _ (mθ u hu)
    refine ⟨z, z1, z2, z3, ?_⟩
    rw [← hM.run u hu, z4]; rfl

end IGBlueprint.Lib.N72_8Fin.Lnr
