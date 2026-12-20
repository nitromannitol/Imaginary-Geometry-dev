import IGBlueprint.Lib.N10_1Tail
import InteractingSLE.Spec.Sec7.ContinuityProb2Join
import InteractingSLE.Spec.Supplement.RLCG8DetRelBoundary
import QuantumZipper.Proofs.RS.GenerationBasic

/-!
# Node 10.1: the Koebe step with the cut-off (`koebeCut`)

IG.tex 3594-3597 and 3643-3645 ("any relative half-disk about 1 missed through swallowing is cut
off then"). If the path of a generated stage enters `B(x, h x)`, take `ρ` strictly between the
distance of a visiting trace point and `h x`, and the first time `τ` at which the trace comes within
`ρ` of `x`. Then:

* the open half-disk `B(x, ρ) ∩ ℍ` misses the track `η[0, τ]`, so it lies in one component of
  `ℍ \ η[0, τ]`;
* if `x` were in the closed hull at `τ`, that component would be bounded, so the half-disk would lie
  in the hull `K_τ`; but the later visiting tip is in the closure of `ℍ \ K_{s₁} ⊆ ℍ \ K_τ`
  (`tip_mem_closure`), a contradiction;
* hence `x` keeps a forward solution up to `τ` (Leo's `alive_of_notMem_closure`), and Koebe at `τ`
  (`N9_2Track.koebe_track`) gives the ratio bound.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_1

open IGBlueprint

theorem convex_H : Convex ℝ QuantumZipper.H := by
  intro z hz w hw p q hp hq hpq
  have hz' : 0 < z.im := hz
  have hw' : 0 < w.im := hw
  show 0 < (p • z + q • w).im
  rw [Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
  have hm : 0 < min z.im w.im := lt_min hz' hw'
  have h1 := mul_le_mul_of_nonneg_left (min_le_left z.im w.im) hp
  have h2 := mul_le_mul_of_nonneg_left (min_le_right z.im w.im) hq
  have h3 : p * min z.im w.im + q * min z.im w.im = min z.im w.im := by
    rw [← add_mul, hpq, one_mul]
  linarith

theorem zero_mem_closure_H : (0 : ℂ) ∈ closure QuantumZipper.H := by
  refine Metric.mem_closure_iff.2 fun ε hε => ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · show 0 < (((ε / 2 : ℝ) : ℂ) * Complex.I).im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
      mul_one, mul_zero, add_zero]
    linarith
  · rw [dist_zero_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith

/-- **The tip is in the closure of the current domain.** -/
theorem tip_mem_closure {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) :
    a.η s ∈ closure (QuantumZipper.H \ QuantumZipper.fwdHull a.realDriver s) := by
  have hT := (InteractingSLE.Sec7.IsGeneratingTrace.isGeneratingTraceIcc hg.1 hW.continuousOn
    hW0 hs).2.2
  haveI : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 zero_mem_closure_H
  exact mem_closure_of_tendsto hT (eventually_mem_nhdsWithin.mono fun z hz =>
    QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (N9_2Track.continuous_realDriver hW)
      (N9_2Track.realDriver_zero hW0) s.2 hz)

/-- **The Koebe step with the cut-off.** -/
theorem koebeCut : KoebeCut := by
  intro a hg hW hW0 x h hx hh0 hh1 hc
  have hη := N4_3Start.eta_continuous hg
  have hWc := N9_2Track.continuous_realDriver hW
  have hW0' := N9_2Track.realDriver_zero hW0
  have hη0 : a.η 0 = 0 := hg.1.1
  obtain ⟨t₀, ht₀, hd⟩ := N9_2Path.track_near hg hx hh1 hc
  have hne : (a.track t₀).Nonempty := ⟨a.η 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩
  obtain ⟨_, ⟨s₁, hs₁, rfl⟩, hd₁⟩ := (Metric.infDist_lt_iff hne).1 hd
  set ρ : ℝ := (dist (x : ℂ) (a.η s₁) + h * x) / 2 with hρ
  have hρ1 : dist (x : ℂ) (a.η s₁) < ρ := by rw [hρ]; linarith
  have hρ2 : ρ < h * x := by rw [hρ]; linarith
  have hρ0 : 0 < ρ := lt_of_le_of_lt dist_nonneg hρ1
  have hhx : h * x ≤ x := by nlinarith
  have hcd : Continuous fun s : ℝ≥0 => dist (x : ℂ) (a.η s) := continuous_const.dist hη
  -- the first time within `ρ` of `x`
  have hSc : IsCompact (Icc 0 s₁ ∩ {s : ℝ≥0 | dist (x : ℂ) (a.η s) ≤ ρ}) :=
    isCompact_Icc.inter_right (isClosed_le hcd continuous_const)
  have hSne : (Icc 0 s₁ ∩ {s : ℝ≥0 | dist (x : ℂ) (a.η s) ≤ ρ}).Nonempty :=
    ⟨s₁, ⟨zero_le, le_rfl⟩, hρ1.le⟩
  obtain ⟨τ, hτS, hτmin⟩ := hSc.exists_isLeast hSne
  have hτs₁ : τ ≤ s₁ := hτS.1.2
  have hs₁l : (s₁ : ℝ≥0∞) < a.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs₁.2) ht₀
  have hτl : (τ : ℝ≥0∞) < a.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hτs₁) hs₁l
  have hτd : dist (x : ℂ) (a.η τ) ≤ ρ := hτS.2
  have hτ0 : 0 < τ := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have h' := hτd
    rw [h0, hη0, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] at h'
    linarith
  have hbefore : ∀ s : ℝ≥0, s < τ → ρ < dist (x : ℂ) (a.η s) := by
    intro s hs
    by_contra hle
    push_neg at hle
    exact absurd (hτmin ⟨⟨zero_le, hs.le.trans hτs₁⟩, hle⟩) (not_le.2 hs)
  have hτρ : ρ ≤ dist (x : ℂ) (a.η τ) := by
    haveI : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ0⟩
    refine ge_of_tendsto ((hcd.tendsto τ).mono_left (nhdsWithin_le_nhds (s := Set.Iio τ))) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hbefore s hs).le
  have havoid : ∀ w ∈ a.η '' Icc 0 τ, ρ ≤ dist (x : ℂ) w := by
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.2.lt_or_eq with hlt | heq
    · exact (hbefore s hlt).le
    · rw [heq]
      exact hτρ
  -- `x` is off the closed hull at `τ`
  have hoff : (x : ℂ) ∉ closure (QuantumZipper.fwdHull a.realDriver τ) := by
    intro hxK
    obtain ⟨z, hzK, hzx⟩ := Metric.mem_closure_iff.1 hxK ρ hρ0
    obtain ⟨⟨z₀, -, hcomp⟩, -⟩ := hg.1.2.2 τ hτl
    have hOconv : Convex ℝ (Metric.ball (x : ℂ) ρ ∩ QuantumZipper.H) :=
      (convex_ball _ _).inter convex_H
    have hOA : Metric.ball (x : ℂ) ρ ∩ QuantumZipper.H ⊆ QuantumZipper.H \ a.η '' Icc 0 τ :=
      fun w hw => ⟨hw.2, fun hwA => absurd (Metric.mem_ball'.1 hw.1) (not_lt.2 (havoid w hwA))⟩
    have hOK : ∀ w ∈ Metric.ball (x : ℂ) ρ ∩ QuantumZipper.H,
        w ∈ QuantumZipper.fwdHull a.realDriver τ := by
      intro w hw
      by_contra hwK
      have hwc : w ∈ connectedComponentIn (QuantumZipper.H \ a.η '' Icc 0 τ) z₀ := by
        rw [hcomp]
        exact ⟨hw.2, hwK⟩
      have hsub := hOconv.isPreconnected.subset_connectedComponentIn hw hOA
      rw [← connectedComponentIn_eq hwc, hcomp] at hsub
      have hzO : z ∈ Metric.ball (x : ℂ) ρ ∩ QuantumZipper.H := ⟨Metric.mem_ball'.2 hzx, hzK.1⟩
      exact (hsub hzO).2 hzK
    have htip := tip_mem_closure hg hW hW0 hs₁l
    obtain ⟨w, hwb, hwH, hwK⟩ :=
      mem_closure_iff.1 htip _ Metric.isOpen_ball (Metric.mem_ball'.2 hρ1)
    have hwτ := hOK w ⟨hwb, hwH⟩
    exact hwK ⟨hwτ.1, hwτ.2.trans (ENNReal.ofReal_le_ofReal (show (τ : ℝ) ≤ s₁ from hτs₁))⟩
  obtain ⟨vx, hvx⟩ := InteractingSLE.RLC.G8Det.alive_of_notMem_closure hWc
    (by rw [hW0']; exact_mod_cast hx.ne') τ.2 hoff
  refine ⟨τ, hτl, ⟨vx, hvx⟩, fun y vx' vy hy0 hyx hvx' hvy => ?_⟩
  have hk := N9_2Track.koebe_track hg hW hW0 hτl hy0 hyx hvx' hvy
  have hdist : Metric.infDist (x : ℂ) (a.track τ) ≤ ρ :=
    (Metric.infDist_le_dist_of_mem (show a.η τ ∈ a.track τ from ⟨τ, ⟨zero_le, le_rfl⟩, rfl⟩)).trans
      hτd
  have hk' := hk.trans_lt (hdist.trans_lt hρ2)
  have Fx := N9_2Unhit.fwdSol_of_isForwardSol hWc τ.2 hvx'
  have Fy := N9_2Unhit.fwdSol_of_isForwardSol hWc τ.2 hvy
  have hD : 0 < (vx' τ).re - (vy τ).re := sub_pos.2 (N9_2Unhit.FwdSol.lt hWc hW0' τ.2 Fy Fx hyx)
  have hE := Real.exp_pos (∫ s in (0 : ℝ)..τ, 2 / ((vx' s).re) ^ 2)
  rw [Real.exp_neg, div_lt_div_iff₀ (mul_pos hh0 hx) hD]
  rw [inv_mul_eq_div, lt_div_iff₀ hE]
  nlinarith

/-- **`CapPower` from the stage tail alone.** -/
theorem capPower_of_stage_tail' {k B r m a C' : ℝ} (hk : ordinary k) (ha : 0 < a) (hC' : 0 < C')
    (h : ∀ w : Word, w.ready → (∀ z, 0 ≤ z → w.cum .left z ≤ B) → ∀ x : ℝ, 0 < x →
      (∀ z ∈ Ico 0 (2 * x), r ≤ w.cum .right z) → (∀ z, 2 * x ≤ z → m ≤ w.cum .right z) →
      ∀ u : ℝ, 2 < u → ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
        e.law {ω | QExceeds x (QuantumZipper.CA.Koebe.koebeCovConst / (1 / (4 * u) * x))
          (X ω)} ≤ ENNReal.ofReal (C' * u ^ (-a))) :
    N9_2.CapPower k B r m a (C' * 4 ^ a) :=
  capPower_of_stage_tail koebeCut hk ha hC' h

end IGBlueprint.Lib.N10_1
