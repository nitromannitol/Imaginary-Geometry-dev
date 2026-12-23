import IGBlueprint.Lib.N77_5FinPrdPts
import IGBlueprint.Lib.N77_5Tips
import IGBlueprint.Lib.N17_2Glue
import IGBlueprint.Lib.N31_6

/-!
# 77.5, the product clause: times of a curve on another representative

`pull`: for two times of a curve there are two times of any other representative with the same points, the same piece between them, the
same past and the same future. `stub_times`: the inner stub is the part of the first path up to its tip, the outer one the part after
its tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N77_5FinPrd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "𝕀" => unitInterval

/-- **Times on another representative.** -/
theorem pull {g : RawCurve} {c : Curve} (hg : c = Curve.ofRaw g) {s t : 𝕀} (hst : s ≤ t) :
    ∃ u v : 𝕀, u ≤ v ∧ g u = c.rep s ∧ g v = c.rep t ∧ (∀ w, u < w → w < v → g w ∈ c.rep '' Icc s t) ∧
      (∀ r ≤ s, ∃ w ≤ u, g w = c.rep r) ∧ ∀ r, t ≤ r → ∃ w, v ≤ w ∧ g w = c.rep r := by
  have hcost : matchCost g c.rep = 0 := by
    rw [← CurveBorel.fd_ofRaw, N17_2Chart.ofRaw_rep, ← hg]
    exact dist_self c
  have hm : ∀ n : ℕ, ∃ e : 𝕀 ≃o 𝕀, mc g c.rep e < 1 / ((n:ℝ) + 1) :=
    fun n => CurveBorel.exists_mc_lt (by rw [hcost]; positivity)
  choose e he using hm
  have hd : ∀ n u, dist (g u) (c.rep (e n u)) ≤ 1 / ((n:ℝ) + 1) := fun n u =>
    (dist_le_sdist _ _).trans ((le_mc g c.rep (e n) u).trans (he n).le)
  -- a limit of the times of `r`
  have lim : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ (r w : 𝕀), Tendsto (fun n => (e (ψ n)).symm r) atTop (𝓝 w) → g w = c.rep r := by
    intro ψ hψ r w hw
    have h1 : Tendsto (fun n => g ((e (ψ n)).symm r)) atTop (𝓝 (g w)) := (g.continuous.tendsto w).comp hw
    have h2 : Tendsto (fun n => g ((e (ψ n)).symm r)) atTop (𝓝 (c.rep r)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
      have := hd (ψ n) ((e (ψ n)).symm r)
      rwa [OrderIso.apply_symm_apply] at this
    exact tendsto_nhds_unique h1 h2
  obtain ⟨v, φ, hφ, hv⟩ := CompactSpace.tendsto_subseq (fun n => ((e n).symm s, (e n).symm t))
  have hv1 : Tendsto (fun n => (e (φ n)).symm s) atTop (𝓝 v.1) := (continuous_fst.tendsto v).comp hv
  have hv2 : Tendsto (fun n => (e (φ n)).symm t) atTop (𝓝 v.2) := (continuous_snd.tendsto v).comp hv
  refine ⟨v.1, v.2, le_of_tendsto_of_tendsto' hv1 hv2 fun n => (e (φ n)).symm.monotone hst, lim φ hφ s _ hv1, lim φ hφ t _ hv2, ?_, ?_, ?_⟩
  · intro w h1 h2
    have hK : IsClosed (c.rep '' Icc s t) := (isCompact_Icc.image c.rep.continuous).isClosed
    have h3 : Tendsto (fun n => c.rep (e (φ n) w)) atTop (𝓝 (g w)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      rw [dist_comm]; exact hd _ _
    refine hK.mem_of_tendsto h3 ?_
    filter_upwards [hv1.eventually_lt_const h1, hv2.eventually_const_lt h2] with n a1 a2
    exact ⟨_, ⟨((e (φ n)).symm_apply_le).1 a1.le, ((e (φ n)).le_symm_apply).1 a2.le⟩, rfl⟩
  · intro r hr
    obtain ⟨w, ψ, hψ, hw⟩ := CompactSpace.tendsto_subseq (fun n => (e (φ n)).symm r)
    exact ⟨w, le_of_tendsto_of_tendsto' hw (hv1.comp hψ.tendsto_atTop) fun n => (e (φ (ψ n))).symm.monotone hr,
      lim _ (hφ.comp hψ) r w hw⟩
  · intro r hr
    obtain ⟨w, ψ, hψ, hw⟩ := CompactSpace.tendsto_subseq (fun n => (e (φ n)).symm r)
    exact ⟨w, le_of_tendsto_of_tendsto' (hv2.comp hψ.tendsto_atTop) hw fun n => (e (φ (ψ n))).symm.monotone hr,
      lim _ (hφ.comp hψ) r w hw⟩

/-- A point which is visited once is visited at its first time only. -/
theorem one_time {c : Curve} {x : Sph} (h : c.visits x = 1) {t : ℝ} (ht : t ∈ 𝕀) (e : c.run t = x) : c.firstTime {x} = t := by
  obtain ⟨τ, hτ⟩ := encard_eq_one.1 h
  have h1 := N17_2Step.firstTime_spec (c := c) (z := x) ⟨t, ht, e⟩
  have h2 : c.firstTime {x} ∈ c.times x := h1
  have h3 : t ∈ c.times x := ⟨ht, e⟩
  rw [hτ] at h2 h3
  exact h2.trans h3.symm

/-- **The two stubs in the time of the first path.** -/
theorem stub_times {A D : Curve} {j : ℤ} {x : DirectedPair} (h : keepsStubs A D j x) :
    x.1.firstTime {A.finish} ∈ 𝕀 ∧ x.1.firstTime {D.start} ∈ 𝕀 ∧
    A.trace = x.1.run '' Icc 0 (x.1.firstTime {A.finish}) ∧ D.trace ⊆ x.1.run '' Icc (x.1.firstTime {D.start}) 1 := by
  obtain ⟨⟨a, ha, rfl⟩, ⟨d, hd, hD⟩, v1, v2, -⟩ := h
  have e1 : x.1.firstTime {(x.1.part 0 a).finish} = a := one_time v1 ha (N31_6.finish_part _ _ _).symm
  have hrun : ∀ u : 𝕀, N17_2Glue.partRaw x.1 1 0 u = x.1.run (1 - u) := fun u => by
    rw [N17_2Glue.partRaw_apply]; congr 1; ring
  obtain ⟨u, v, huv, f1, -, -, f2, -⟩ := pull (c := x.1.rev) (g := N17_2Glue.partRaw x.1 1 0) rfl (le_refl (⟨d, hd⟩ : 𝕀))
  have hs : D.start = x.1.run (1 - u) := by
    rw [← hrun, f1, ← N17_2Chart.run_coe]
    have : D.rev.finish = x.1.rev.run d := by rw [← hD]; exact N31_6.finish_part _ _ _
    rw [← this, N31_6.finish_rev]
  have hu : (1 - (u:ℝ)) ∈ 𝕀 := ⟨by linarith [u.2.2], by linarith [u.2.1]⟩
  have e2 : x.1.firstTime {D.start} = 1 - u := one_time v2 hu hs.symm
  refine ⟨by rw [e1]; exact ha, by rw [e2]; exact hu, ?_, ?_⟩
  · rw [e1, N15_1.trace_part _ le_rfl ha.1 ha.2]
  · rw [e2, ← N14_1.trace_rev_eq, ← hD, N15_1.trace_part _ le_rfl hd.1 hd.2]
    rintro _ ⟨r, hr, rfl⟩
    have hr' : r ∈ 𝕀 := ⟨hr.1, hr.2.trans hd.2⟩
    obtain ⟨w, hw, f3⟩ := f2 ⟨r, hr'⟩ hr.2
    refine ⟨1 - w, ⟨by have : (w:ℝ) ≤ u := hw; linarith, by linarith [w.2.1]⟩, ?_⟩
    rw [← hrun, f3]; exact (N17_2Chart.run_coe _ ⟨r, hr'⟩).symm

end IGBlueprint.Lib.N77_5FinPrd
