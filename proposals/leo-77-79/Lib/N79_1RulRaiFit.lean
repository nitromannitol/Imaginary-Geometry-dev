import IGBlueprint.Lib.N79_1RulRaiPts
import IGBlueprint.Lib.N79_1RulOrdGrf
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N27_6FinDia
import IGBlueprint.Lib.N27_6FinSec
import IGBlueprint.Lib.N29_7FinScale
import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N29_1Secants

/-!
# `RailStepOf` and `SureStep`: every chart on a side of the line has a turn which fits

`exists_fit`: for a chart `f` on one side of the line there are `T` and `a` with `Fit`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Rai

open IGBlueprint IGBlueprint.Lib.N79_1Rul
open IGBlueprint.Lib.N79_1RulOrd (Graph graph_of)
open IGBlueprint.Lib.N79_1Cross (ext)

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cis_pi : cis π = -1 := Complex.exp_pi_mul_I

/-- The argument of a quotient by a positive number. -/
theorem argOf_pos {x c : ℝ} {w : ℂ} (hc : 0 < c) (h : ArgOf x (w / (c : ℂ))) : ArgOf x w := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h0 : w ≠ 0 := fun e => h.1 (by rw [e, zero_div])
  refine ⟨h0, ?_⟩
  have h2 := h.2
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] at h2
  push_cast at h2
  field_simp at h2
  exact h2

theorem argOf_neg {x c : ℝ} {w : ℂ} (hc : c < 0) (h : ArgOf x (w / (c : ℂ))) : ArgOf (x + π) w := by
  have h1 : ArgOf x ((-w) / ((-c : ℝ) : ℂ)) := by rw [Complex.ofReal_neg, neg_div_neg_eq]; exact h
  obtain ⟨h2, h3⟩ := argOf_pos (neg_pos.2 hc) h1
  refine ⟨fun e => h2 (by rw [e, neg_zero]), ?_⟩
  rw [cis_add, cis_pi, mul_neg_one, mul_neg, ← norm_neg w, ← h3, neg_neg]

theorem real_mem {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (-r) r) : (x : ℂ) ∈ closure (halfDisk r) := by
  have h1 : Icc (-r) r = closure (Ioo (-r) r) := (closure_Ioo (by linarith : -r ≠ r)).symm
  rw [h1] at hx
  have h2 : MapsTo (fun t : ℝ => (t : ℂ)) (Ioo (-r) r) (closure (halfDisk r)) := fun t ht =>
    N27_6Fin.mem_clHalf (by simp) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 ht)
  have h3 := map_mem_closure Complex.continuous_ofReal hx h2
  rwa [closure_closure] at h3

variable {I : AnnularCut} {A : Curve} {M : ℝ} {W : ℂ} {e : Side} {u v r : ℝ} {f : ℂ → ℂ}

/-- **The turn which fits.** -/
theorem exists_fit (g : Graph M A W) (hu : 0 ≤ u) (hv : v ≤ 1) (b : Bank I A e u v r f) :
    ∃ (T : ℂ → ℂ → ℝ) (a : ℂ → ℝ), Fit I A e r f T a := by
  obtain ⟨hr, hc, hi, hd, hm, hs, ho⟩ := b
  have hop : IsOpen (halfDisk r) := N26_2.isOpen_halfDisk r
  have hcv : Convex ℝ (halfDisk r) := (convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_ball _ _)
  have hz₀ : (r / 2 : ℝ) * Complex.I ∈ halfDisk r := by
    refine ⟨?_, ?_⟩
    · show 0 < (((r / 2 : ℝ) : ℂ) * Complex.I).im
      simpa using half_pos hr
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr), Complex.norm_I, mul_one]
      linarith
  obtain ⟨T₀, hT⟩ := N27_2.lift_convex hop hcv hz₀ hc hi hd
  obtain ⟨a₀, -, ha₀⟩ := N27_6Fin.diag_lift hop hd (hi.mono subset_closure) (N27_3Fin.pairLift_mono hT subset_closure)
  -- the times
  choose! σ hσ hfσ using hs
  have hσ1 : ∀ x ∈ Icc (-r) r, σ x ∈ Icc (0 : ℝ) 1 := fun x hx => ⟨hu.trans (hσ x hx).1.le, (hσ x hx).2.le.trans hv⟩
  have hσ0 : ∀ x ∈ Icc (-r) r, σ x ∈ Ioo (0 : ℝ) 1 := fun x hx => ⟨hu.trans_lt (hσ x hx).1, (hσ x hx).2.trans_le hv⟩
  have hfq : ∀ x ∈ Icc (-r) r, f (x : ℝ) = ext A (σ x) := fun x hx => by rw [Graph.ext_mid (hσ1 x hx)]; exact hfσ x hx
  have hcσ : ContinuousOn σ (Icc (-r) r) := by
    let q : Icc (0 : ℝ) 1 → ℂ := fun t => ext A t
    have hq : Topology.IsClosedEmbedding q :=
      (g.proper.cont.comp continuous_subtype_val).isClosedEmbedding (g.proper.inj.comp Subtype.val_injective)
    let τ : Icc (-r) r → Icc (0 : ℝ) 1 := fun x => ⟨σ x, hσ1 x x.2⟩
    have hτ : Continuous τ := by
      rw [hq.isEmbedding.continuous_iff]
      have h1 : Continuous fun x : Icc (-r) r => f ((x : ℝ) : ℂ) :=
        hc.comp_continuous (Complex.continuous_ofReal.comp continuous_subtype_val) fun x => real_mem hr x.2
      exact h1.congr fun x => hfq x x.2
    exact continuousOn_iff_continuous_restrict.2 (continuous_subtype_val.comp hτ)
  -- the secants
  obtain ⟨⟨hSc, hSa⟩, -⟩ := N29_1.logSecants_spec g.proper
  set S := logSecants univ (ext A) with hS
  let D : Set (ℝ × ℝ) := {z | z.1 ∈ Icc (-r) r ∧ z.2 ∈ Icc (-r) r ∧ e.select (z.1 < z.2) (z.2 < z.1)}
  have hDS : ∀ z ∈ D, σ z.1 < σ z.2 := by
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    cases e
    · exact ho x hx y hy hxy _ (hσ0 x hx) _ (hσ0 y hy) (hfσ x hx) (hfσ y hy)
    · exact ho y hy x hx hxy _ (hσ0 y hy) _ (hσ0 x hx) (hfσ y hy) (hfσ x hx)
  have hDne : ∀ z ∈ D, z.1 ≠ z.2 := by
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    cases e
    · exact ne_of_lt hxy
    · exact ne_of_gt hxy
  have hDc : Convex ℝ D := by
    have h1 : Convex ℝ {z : ℝ × ℝ | e.select (z.1 < z.2) (z.2 < z.1)} := by
      cases e
      · have : {z : ℝ × ℝ | Side.left.select (z.1 < z.2) (z.2 < z.1)} = {z : ℝ × ℝ | z.1 - z.2 < 0} := by
          ext z; show z.1 < z.2 ↔ _; exact sub_neg.symm
        rw [this]
        exact convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear 0
      · have : {z : ℝ × ℝ | Side.right.select (z.1 < z.2) (z.2 < z.1)} = {z : ℝ × ℝ | z.2 - z.1 < 0} := by
          ext z; show z.2 < z.1 ↔ _; exact sub_neg.symm
        rw [this]
        exact convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ).isLinear 0
    have h2 : D = (Icc (-r) r ×ˢ Icc (-r) r) ∩ {z : ℝ × ℝ | e.select (z.1 < z.2) (z.2 < z.1)} := by
      ext z; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [h2]
    exact ((convex_Icc _ _).prod (convex_Icc _ _)).inter h1
  let d : ℝ × ℝ → ℝ := fun z => S (σ z.1) (σ z.2) - (T₀ (z.1 : ℝ) (z.2 : ℝ) + e.select 0 π)
  have hdc : ContinuousOn d D := by
    refine ContinuousOn.sub ?_ (ContinuousOn.add ?_ continuousOn_const)
    · refine hSc.comp ((hcσ.comp continuous_fst.continuousOn fun z hz => hz.1).prodMk
        (hcσ.comp continuous_snd.continuousOn fun z hz => hz.2.1)) fun z hz => ?_
      exact ⟨mem_univ _, mem_univ _, hDS z hz⟩
    · refine hT.1.comp (((Complex.continuous_ofReal.comp continuous_fst).prodMk
        (Complex.continuous_ofReal.comp continuous_snd)).continuousOn) fun z hz => ?_
      exact ⟨real_mem hr hz.1, real_mem hr hz.2.1, fun h => hDne z hz (Complex.ofReal_injective h)⟩
  have hint : ∀ z ∈ D, ∃ j : ℤ, d z = j * fullTurn := by
    rintro ⟨x, y⟩ hz
    have h1 := hSa (σ x, σ y) ⟨mem_univ _, mem_univ _, hDS _ hz⟩
    have h2 := (hT.2 (x : ℝ) (real_mem hr hz.1) (y : ℝ) (real_mem hr hz.2.1) fun h => hDne _ hz (Complex.ofReal_injective h)).1
    simp only at h1
    rw [← hfq x hz.1, ← hfq y hz.2.1] at h1
    rw [← Complex.ofReal_sub] at h2
    have h3 : ArgOf (T₀ (x : ℝ) (y : ℝ) + e.select 0 π) (f (y : ℝ) - f (x : ℝ)) := by
      have h4 := hz.2.2
      cases e
      · show ArgOf (_ + 0) _
        rw [add_zero]
        exact argOf_pos (sub_pos.2 h4) h2
      · exact argOf_neg (sub_neg.2 h4) h2
    exact N27_3Fin.argOf_diff h1 h3
  have hD0 : ∃ z₁, z₁ ∈ D := by
    have h1 : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
    have h2 : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
    cases e
    · exact ⟨(-r, r), h1, h2, show -r < r by linarith⟩
    · exact ⟨(r, -r), h2, h1, show -r < r by linarith⟩
  obtain ⟨z₁, hz₁⟩ := hD0
  obtain ⟨j, hj⟩ := hint z₁ hz₁
  refine ⟨fun z w => T₀ z w - (-j : ℤ) * (2 * π), fun z => a₀ z - (-j : ℤ) * (2 * π), N29_7Fin.pairLift_sub hT (-j),
    fun z hz => (ha₀ z hz).sub_const _, fun x hx y hy s hs t ht hxs hyt hst => ?_⟩
  have e1 : s = σ x := g.proper.inj (by rw [← hfq x hx, Graph.ext_mid ⟨hs.1.le, hs.2.le⟩, ← hxs])
  have e2 : t = σ y := g.proper.inj (by rw [← hfq y hy, Graph.ext_mid ⟨ht.1.le, ht.2.le⟩, ← hyt])
  have hz : (x, y) ∈ D := by
    refine ⟨hx, hy, ?_⟩
    have hne : x ≠ y := fun h => by rw [e1, e2, h] at hst; exact lt_irrefl _ hst
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := ho x hx y hy h s hs t ht hxs hyt
      cases e
      · exact h
      · exact absurd (show t < s from h1) hst.not_gt
    · have h1 := ho y hy x hx h t ht s hs hyt hxs
      cases e
      · exact absurd (show t < s from h1) hst.not_gt
      · exact h
  have h1 := N29_1.connected_turn_constant hDc.isPreconnected hdc hint hz hz₁
  rw [hj] at h1
  show S s t = _
  rw [e1, e2]
  have h2 : S (σ x) (σ y) - (T₀ (x : ℝ) (y : ℝ) + e.select 0 π) = j * fullTurn := h1
  unfold fullTurn at h2
  push_cast
  linarith

end IGBlueprint.Lib.N79_1Rul.Rai
