import IGBlueprint.Lib.N27_3FinCode
import IGBlueprint.Lib.N27_3FinTip

/-!
# Node 27.3: the code of a stopped ray is read from the edge curve of a nest

`own_code`: for a nest at the tip whose inner cap covers `D' \ K`, the code of the ray after the stop is the
code of its edge curve, seen through the physical chart of the opening.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N24_3Fin (F mapOf ext Hull hull_trace)
open IGBlueprint.Lib.N4_1Chain (clos)
open IGBlueprint.Lib.N27_1Fin (phys)

/-- The half-plane without the pole of an opening. -/
def Hp (o : Opening) : Set ℂ := H \ {o.z}

theorem isOpen_Hp (o : Opening) : IsOpen (Hp o) := N27_1Fin.isOpen_H.sdiff isClosed_singleton

theorem Hp_sub (o : Opening) : Hp o ⊆ H := sdiff_subset

theorem f_punc {o : Opening} (hz : 0 < o.z.im) {z : ℂ} (h : z ∈ Hp o) : o.f z ∈ (N21_3.puncDisc : Set ℂ) := by
  have h1 : o.f z ∈ ball (0 : ℂ) 1 := N24_1Fin.f_mem_D hz h.1
  refine N24_3Fin.mem_punc.2 ⟨by simpa using h1, fun h2 => h.2 ?_⟩
  have h3 : o.f o.z = 0 := by unfold Opening.f; simp
  have h4 := N24_1Fin.inv_f hz (le_of_lt h.1 : 0 ≤ z.im)
  rw [h2, ← h3, N24_1Fin.inv_f hz hz.le] at h4
  exact h4.symm

section

variable {K : Set ℂ} (hK : Hull K) {o : Opening} (hz : 0 < o.z.im)
include hK hz

theorem phys_ext {z : ℂ} (h : z ∈ Hp o) : phys K o z ∈ ext K := hK.F_mem (f_punc hz h)

theorem phys_injOn : InjOn (phys K o) (Hp o) := fun z hz' w hw he => by
  have h1 := hK.F_inj (f_punc hz hz') (f_punc hz hw) he
  rw [← N24_1Fin.inv_f hz (le_of_lt hz'.1 : 0 ≤ z.im), h1, N24_1Fin.inv_f hz (le_of_lt hw.1 : 0 ≤ w.im)]

omit hK in
theorem f_closed {z : ℂ} (h : z ∈ Hp o) : o.f z ∈ closedBall (0 : ℂ) 1 \ {0} := by
  have h1 := N24_3Fin.mem_punc.1 (f_punc hz h)
  exact ⟨mem_closedBall_zero_iff.2 h1.1.le, h1.2⟩

theorem phys_cont : ContinuousOn (phys K o) (Hp o) :=
  hK.F_cont.comp ((N24_1Fin.continuousOn_f hz).mono fun _ h => le_of_lt (show 0 < Complex.im _ from h.1)) fun z h => f_closed hz h

theorem phys_zero : Tendsto (phys K o) (𝓝[Hp o] 0) (𝓝 (F K (o.f 0))) := by
  have hn : ‖o.f 0‖ = 1 := by
    rw [N24_1Fin.f_zero hz]; exact N24_3Fin.norm_cis' _
  have h1 : Tendsto o.f (𝓝[Hp o] 0) (𝓝[closedBall 0 1 \ {0}] (o.f 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun _ h => f_closed hz h⟩
    exact ((N24_1Fin.continuousOn_f hz) 0 (by simp)).tendsto.mono_left
      (nhdsWithin_mono _ fun _ h => le_of_lt (show 0 < Complex.im _ from h.1))
  exact (hK.F_cont (o.f 0) ⟨mem_closedBall_zero_iff.2 hn.le, fun h => by
    rw [mem_singleton_iff] at h; rw [h, norm_zero] at hn; norm_num at hn⟩).tendsto.comp h1

end

/-- **The code of a stopped ray.** -/
theorem own_code {e : PlaneRay} {T τ : ℝ} (hg : e.geometricTo T) (hτ : τ < T) {o : Opening} (hz : 0 < o.z.im)
    (ho : o.a.w = -e.U τ) {N : Nest} (hN : N.valid) (hpole : o.z ∉ closure (points N.outer.inside)) {V : Window}
    (hT : e.η T ∉ points V)
    (hmap : MapsTo (fun z => F (e.trace τ) (o.f z)) (closure (points N.outer.inside)) (points V))
    {D : Set ℂ} (hD : IsOpen D) (hcov : D \ e.trace τ ⊆ phys (e.trace τ) o '' points N.inner.inside)
    (hin : ∀ y ∈ (o.toEdge N (e.inward τ)).trace, ∃ z ∈ insert 0 H, y = pt z) :
    cod e.η τ D = ccod (phys (e.trace τ) o) (e.η τ) D (o.toEdge N (e.inward τ)) ∧
      ∃ p : RawCurve, InH (Hp o) p ∧ o.toEdge N (e.inward τ) = Curve.ofRaw p := by
  have hK := hull_trace hg hτ.le
  obtain ⟨hpos, hlt, hedge, hclos⟩ := clock_of hg hτ hz ho hN hT hmap
  set K := e.trace τ with hKd
  set r := e.inward τ with hr
  set L := o.exitClock N r with hL
  have hL0 : (0 : ℝ) < L := NNReal.coe_pos.2 hpos
  set zz : ℝ≥0 → ℂ := fun t => o.inv (r.tip t) with hzz
  have hle : ∀ t : ℝ≥0, t ≤ L → τ + t ≤ T := fun t ht => by
    have : (t : ℝ) ≤ L := NNReal.coe_le_coe.2 ht
    linarith
  have hF : ∀ t ≤ L, F K (o.f (zz t)) = e.η (τ + t) := fun t ht => by
    rw [hzz]; beta_reduce
    rw [N24_1Fin.f_inv hz (hclos t ht).1]
    exact (N27_1Fin.inward_tip_spec hg (hle t ht)).2.2
  have hcont : ContinuousOn zz (Icc 0 L) := by
    have h1 : ContinuousOn r.tip (Icc 0 L) := ((hg.2.2.2 τ hτ.le).2.2.1).mono fun t ht => hle t ht.2
    exact fun t ht => (N27_1Fin.continuousAt_inv (hclos t ht.2).1).comp_continuousWithinAt (h1 t ht)
  have hmem : ∀ u : unitInterval, ((L : ℝ) * u).toNNReal ≤ L := fun u => by
    rw [Real.toNNReal_le_iff_le_coe]; exact mul_le_of_le_one_right hL0.le u.2.2
  have hpc : Continuous fun u : unitInterval => pt (zz ((L : ℝ) * u).toNNReal) :=
    (OnePoint.continuous_coe (X := ℂ)).comp (hcont.comp_continuous (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_subtype_val)) fun u => ⟨zero_le, hmem u⟩)
  set p : RawCurve := ⟨_, hpc⟩ with hp
  have hedgeq : o.toEdge N r = Curve.ofRaw p := N17_2Chart.ofFun_eq fun u => rfl
  have hzH : ∀ t ≤ L, zz t = 0 ∨ zz t ∈ Hp o := fun t ht => by
    have h1 : pt (zz t) ∈ (o.toEdge N r).trace := by
      rw [hedgeq, N4_1.trace_ofRaw]
      refine ⟨⟨t / L, by positivity, (div_le_one hL0).2 (NNReal.coe_le_coe.2 ht)⟩, ?_⟩
      show pt (zz ((L : ℝ) * (t / L)).toNNReal) = _
      rw [mul_div_cancel₀ _ hL0.ne', Real.toNNReal_coe]
    obtain ⟨z, hz', he⟩ := hin _ h1
    have he := OnePoint.coe_injective he
    rcases hz' with h2 | h2
    · exact Or.inl (he.trans h2)
    · refine Or.inr ⟨he ▸ h2, fun h3 => hpole ?_⟩
      rw [← mem_singleton_iff.1 h3, ← N25_6Fin.clos_eq_closure]
      exact N25_6Fin.clos_mono hN.2.2.2.2 (N25_6Fin.clos_mono hN.2.2.2.1 (hclos t ht).2)
  have hInH : InH (Hp o) p := fun u => ⟨_, hzH _ (hmem u), rfl⟩
  have h00 : e.η τ = F K (o.f 0) := by
    have h1 := hF 0 zero_le
    have h2 : r.tip 0 = o.f 0 := by
      have h1 := N28_1Fin.inward_W0 e τ
      have h2 : radialTip (e.inward τ).W 0 = cis ((e.inward τ).W 0) :=
        N23_1.radialTip_at_zero ((hg.2.2.2 τ hτ.le).2.2.2 0 (by simpa using hτ.le)).1
      show radialTip _ 0 = _
      rw [h2, N24_3Fin.cis_inward, N24_1Fin.f_zero hz, ho]
      simp
    have h3 : zz 0 = 0 := by
      show o.inv (r.tip 0) = 0
      rw [h2, N24_1Fin.inv_f hz (by simp)]
    rw [h3, NNReal.coe_zero, add_zero] at h1
    exact h1.symm
  have hval : ∀ t ≤ L, lift0 (phys K o) (e.η τ) (zz t) = e.η (τ + t) := fun t ht => by
    rcases hzH t ht with h1 | h1
    · rw [h1, lift0_zero, ← hF t ht, h1, h00]
    · rw [lift0_up h1.1]; exact hF t ht
  refine ⟨?_, p, hInH, hedgeq⟩
  have hvp : ∀ u : unitInterval, lift0 (phys K o) (e.η τ) (value (p u)) = e.η (τ + L * u) := fun u => by
    show lift0 (phys K o) (e.η τ) (zz ((L : ℝ) * u).toNNReal) = _
    rw [hval _ (hmem u), Real.coe_toNNReal _ (mul_nonneg hL0.le u.2.1)]
  -- the ray leaves `D` before the edge
  have hout : e.η (τ + L) ∉ D := fun h1 => by
    have h2 : zz L ∈ Hp o := (hzH L le_rfl).resolve_left fun h3 => N25_6Fin.zero_not_edge hN.1 (by
      show pt 0 ∈ N.inner.edge.trace
      rw [← h3]; exact hedge)
    have h3 : phys K o (zz L) = e.η (τ + L) := hF L le_rfl
    have h4 : e.η (τ + L) ∉ K := by rw [← h3]; exact Hull.ext_disjoint (phys_ext hK hz h2)
    obtain ⟨w, hw, he⟩ := hcov ⟨h1, h4⟩
    have hwH : w ∈ Hp o := ⟨N37_3.inside_le_hWin hN.1 hw, fun h5 => hpole (by
      rw [← mem_singleton_iff.1 h5]
      exact subset_closure (N4_1.inner_subset_outer hN hw))⟩
    have h5 := phys_injOn hK hz hwH h2 (he.trans h3.symm)
    have h6 : pt w ∈ frontier (onSphere N.inner.inside) := by
      rw [N37_3.frontier_of_valid hN.1]
      exact Or.inl (h5 ▸ hedge)
    rw [(N37_3.isOpen_onSphere _).frontier_eq] at h6
    exact h6.2 ⟨w, hw, rfl⟩
  rw [hedgeq, ccod_raw (isOpen_Hp o) (Hp_sub o) (phys_cont hK hz) (h00 ▸ phys_zero hK hz) hD hInH]
  funext b
  refine propext ⟨?_, ?_⟩
  · rintro ⟨t, ht, h1, h2⟩
    have h3 : t < τ + L := by
      by_contra h4
      exact hout (h2 _ ⟨by linarith, not_lt.1 h4⟩)
    have h4 : (t - τ) / L ∈ unitInterval := ⟨div_nonneg (sub_nonneg.2 ht) hL0.le, (div_le_one hL0).2 (by linarith)⟩
    refine ⟨⟨_, h4⟩, ?_, fun s hs => ?_⟩
    · rw [hvp]
      show e.η (τ + L * ((t - τ) / L)) ∈ _
      rw [mul_div_cancel₀ _ hL0.ne', add_sub_cancel]; exact h1
    · rw [hvp]
      refine h2 _ ⟨le_add_of_nonneg_right (mul_nonneg hL0.le s.2.1), ?_⟩
      have h5 : (s : ℝ) ≤ (t - τ) / L := hs
      rw [le_div_iff₀ hL0] at h5
      linarith
  · rintro ⟨u, h1, h2⟩
    rw [hvp] at h1
    refine ⟨_, le_add_of_nonneg_right (mul_nonneg hL0.le u.2.1), h1, fun s hs => ?_⟩
    have h4 : (s - τ) / L ≤ u := by rw [div_le_iff₀ hL0]; linarith [hs.2]
    have h5 := h2 ⟨(s - τ) / L, div_nonneg (sub_nonneg.2 hs.1) hL0.le, h4.trans u.2.2⟩ h4
    rw [hvp] at h5
    have h6 : τ + L * ((s - τ) / L) = s := by rw [mul_div_cancel₀ _ hL0.ne', add_sub_cancel]
    rwa [show ((⟨(s - τ) / L, div_nonneg (sub_nonneg.2 hs.1) hL0.le, h4.trans u.2.2⟩ : unitInterval) : ℝ) = (s - τ) / L from rfl,
      h6] at h5

end IGBlueprint.Lib.N27_3Fin
