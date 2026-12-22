import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1LiveSecants

/-! # Piece 5c of node 27.1: a Borel reader of the secant angles -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2
open N29_1

namespace Items

section
namespace WallReadout

-- 5c
theorem angleReader {U : Window} {R : Reader} (hr : correct U R) : ∃ A, angles U A := by
  obtain ⟨-, hZm, hZ⟩ := hr
  let u : ℕ → ℕ → ℕ → ℝ → ℝ := fun n m i s => s - n + (i : ℝ) * (n / m)
  let Zt : Ray × ℝ × ℝ → ℂ := fun p => R.Z (p.1, p.2.2)
  have hZt : Measurable Zt := hZm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hZu (g : ℝ → ℝ) (hg : Measurable g) : Measurable fun p : Ray × ℝ × ℝ => R.Z (p.1, g p.2.1) :=
    hZm.comp (measurable_fst.prodMk (hg.comp (measurable_fst.comp measurable_snd)))
  have hu (n m i : ℕ) : Measurable (u n m i) :=
    (measurable_id.sub_const _).add_const _
  let S : ℕ → ℕ → Ray × ℝ × ℝ → ℝ := fun n m p =>
    (Zt p - R.Z (p.1, p.2.1 - n)).arg +
      ∑ i ∈ Finset.range m,
        ((Zt p - R.Z (p.1, u n m (i+1) p.2.1)) / (Zt p - R.Z (p.1, u n m i p.2.1))).arg
  have hS (n m : ℕ) : Measurable (S n m) := by
    refine (Complex.measurable_arg.comp (hZt.sub (hZu _ (measurable_id.sub_const _)))).add ?_
    exact Finset.measurable_sum _ fun i _ =>
      Complex.measurable_arg.comp ((hZt.sub (hZu _ (hu n m (i+1)))).div (hZt.sub (hZu _ (hu n m i))))
  let L : Ray × ℝ × ℝ → ℝ := fun p => limUnder atTop fun n : ℕ => limUnder atTop fun m : ℕ => S n m p
  have hL : Measurable L := by
    refine (StronglyMeasurable.limUnder fun n => ?_).measurable
    exact StronglyMeasurable.limUnder fun m => (hS n m).stronglyMeasurable
  let E : Ray × ℝ × ℝ → ℝ := fun p => expTurn (R.Z (p.1, p.2.1)) (Zt p)
  have hE : Measurable E := by
    have h1 : Measurable fun p : Ray × ℝ × ℝ => R.Z (p.1, p.2.1) := hZu _ measurable_id
    refine (Complex.measurable_im.comp h1).add ?_
    exact Measurable.ite (measurableSet_eq_fun h1 hZt) measurable_const
      (Complex.measurable_arg.comp (((Complex.measurable_exp.comp (hZt.sub h1)).sub_const _).div
        (hZt.sub h1)))
  refine ⟨fun p => L p + E p, hL.add hE, fun v hv s t hst ht => ?_⟩
  intro J f
  obtain ⟨hJo, hJne, hJd, hfc, hfi, hfre, -⟩ := hv.1
  obtain ⟨ha, hnorm⟩ := LiveSecants.logSecants_spec_of hJo hJne hJd hfc hfi hfre
  have hfZ (r : ℝ) (hr : r ∈ J) : R.Z (v, r) = f r := (hZ v hv).2 r hr
  have hsJ : s ∈ J := hJd t ht hst.le
  have htJ : t ∈ J := ht
  let a := logSecants J f
  have hinner : ∀ᶠ n : ℕ in atTop, (limUnder atTop fun m : ℕ => S n m (v,s,t)) = a s t := by
    obtain ⟨c, hc⟩ := eventually_atBot.1 (hnorm t htJ)
    have hlarge : ∀ᶠ n : ℕ in atTop, s - c ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [hlarge] with n hn
    have hsn : s - (n : ℝ) ≤ c := by linarith
    have hsns : s - (n : ℝ) ≤ s := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hsub (r : ℝ) (hr : r ∈ Icc (s - (n : ℝ)) s) : r ∈ J ∧ r < t :=
      ⟨hJd s hsJ hr.2, hr.2.trans_lt hst⟩
    let g : ℝ → ℝ := fun r => a r t
    have hg : ContinuousOn g (Icc (s - (n : ℝ)) s) :=
      ha.1.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr => ⟨(hsub r hr).1, htJ, (hsub r hr).2⟩
    have huc := (isCompact_Icc.uniformContinuousOn_of_continuous hg)
    obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.1 huc 1 one_pos
    have hfine : ∀ᶠ m : ℕ in atTop, 0 < m ∧ (n : ℝ) / m < δ := by
      have h0 : Tendsto (fun m : ℕ => (n : ℝ) / m) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact (eventually_gt_atTop 0).and (h0.eventually_lt_const hδ)
    have hev : ∀ᶠ m : ℕ in atTop, S n m (v,s,t) = a s t := by
      filter_upwards [hfine] with m hm
      obtain ⟨hm0, hmδ⟩ := hm
      have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm0
      have hstep : (0 : ℝ) ≤ (n : ℝ) / m := by positivity
      have humem (i : ℕ) (hi : i ≤ m) : u n m i s ∈ Icc (s - (n : ℝ)) s := by
        have h1 : (i : ℝ) * ((n : ℝ) / m) ≤ n := by
          have : (i : ℝ) * ((n : ℝ) / m) ≤ (m : ℝ) * ((n : ℝ) / m) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) hstep
          rwa [mul_div_cancel₀ _ hm'.ne'] at this
        have h2 : (0 : ℝ) ≤ (i : ℝ) * ((n : ℝ) / m) := mul_nonneg (Nat.cast_nonneg i) hstep
        simp only [u, mem_Icc]
        constructor <;> linarith
      have hfu (i : ℕ) (hi : i ≤ m) : R.Z (v, u n m i s) = f (u n m i s) :=
        hfZ _ (hsub _ (humem i hi)).1
      have harg (r : ℝ) (hr : r ∈ Icc (s - (n : ℝ)) s) : ArgOf (g r) (f t - f r) :=
        ha.2 (r,t) ⟨(hsub r hr).1, htJ, (hsub r hr).2⟩
      have hinc (i : ℕ) (hi : i ∈ Finset.range m) :
          ((Zt (v,s,t) - R.Z (v, u n m (i+1) s)) / (Zt (v,s,t) - R.Z (v, u n m i s))).arg =
            g (u n m (i+1) s) - g (u n m i s) := by
        have him : i + 1 ≤ m := Finset.mem_range.1 hi
        have hi0 : i ≤ m := (Nat.le_succ i).trans him
        have h1 := harg _ (humem (i+1) him)
        have h0 := harg _ (humem i hi0)
        have hz : Zt (v,s,t) = f t := hfZ t htJ
        rw [hz, hfu _ him, hfu _ hi0]
        have hclose : dist (g (u n m (i+1) s)) (g (u n m i s)) < 1 := by
          refine hδg _ (humem (i+1) him) _ (humem i hi0) ?_
          have : u n m (i+1) s - u n m i s = (n : ℝ) / m := by
            simp only [u]
            push_cast
            ring
          rw [Real.dist_eq, this, abs_of_nonneg hstep]
          exact hmδ
        rw [Real.dist_eq, abs_lt] at hclose
        have hpi : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
        set x := g (u n m (i+1) s)
        set y := g (u n m i s)
        set w1 := f t - f (u n m (i+1) s)
        set w0 := f t - f (u n m i s)
        have hr1 : 0 < ‖w1‖ := norm_pos_iff.2 h1.1
        have hr0 : 0 < ‖w0‖ := norm_pos_iff.2 h0.1
        have hquot : w1 / w0 = ((‖w1‖ / ‖w0‖ : ℝ) : ℂ) *
            (Complex.cos ((x - y : ℝ) : ℂ) + Complex.sin ((x - y : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_mul_I]
          conv_lhs => rw [h1.2, h0.2]
          have hc : cis x = cis y * Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) := by
            unfold cis
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          have hcy : cis y ≠ 0 := Complex.exp_ne_zero _
          have hw0 : ((‖w0‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
          rw [hc, Complex.ofReal_div]
          field_simp
        rw [hquot]
        exact Complex.arg_mul_cos_add_sin_mul_I (div_pos hr1 hr0)
          ⟨by linarith, by linarith⟩
      have hstart : (Zt (v,s,t) - R.Z (v, s - (n : ℝ))).arg = g (s - (n : ℝ)) := by
        have hz : Zt (v,s,t) = f t := hfZ t htJ
        have hr : s - (n : ℝ) ∈ J := (hsub _ ⟨le_rfl, hsns⟩).1
        rw [hz, hfZ _ hr]
        exact (hc _ hsn).symm
      change (Zt (v,s,t) - R.Z (v, s - (n : ℝ))).arg + _ = _
      rw [hstart, Finset.sum_congr rfl hinc, Finset.sum_range_sub (fun i => g (u n m i s))]
      have h0 : u n m 0 s = s - (n : ℝ) := by simp [u]
      have h1 : u n m m s = s := by
        simp only [u]
        rw [mul_div_cancel₀ _ hm'.ne']
        ring
      rw [h0, h1]
      change g (s - (n : ℝ)) + (g s - g (s - (n : ℝ))) = g s
      ring
    exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).limUnder_eq
  have hLv : L (v,s,t) = a s t :=
    (tendsto_const_nhds.congr' (hinner.mono fun _ h => h.symm)).limUnder_eq
  have hEv : E (v,s,t) = expTurn (f s) (f t) := by
    change expTurn (R.Z (v,s)) (R.Z (v,t)) = _
    rw [hfZ s hsJ, hfZ t htJ]
  change L (v,s,t) + E (v,s,t) = _
  rw [hLv, hEv]

end WallReadout
end
end Items
end IGBlueprint.Lib.N27_1.Q025
