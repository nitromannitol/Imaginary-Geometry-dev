import IGBlueprint.Lib.N3_2BankCutRule
import IGBlueprint.Lib.N3_2ActiveComponent
import InteractingSLE.Spec.Sec7.Lemma71LComp

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE Sec7.Lemma71L Sec7.Lemma71C

/-- Continuous strictly ordered visit clocks of the same actual
normalized simple branch are unique. At a physical interior visit
both clocks have the same chart value, and interior visits are
cofinal in every local time interval. -/
theorem visit_clock_eqOn {C : Set ℂ} {F : ℂ→ℂ} {R : ℝ≥0→ℂ} {Γ : ℝ→ℂ} {κ λ : ℝ→ℝ}
    (hF : ContinuousOn F C) (hΓ : InjOn Γ (Ici 0))
    (hκ : IsVisitClock C F R Γ κ) (hλ : IsVisitClock C F R Γ λ) : EqOn κ λ (Ici 0) := by
  obtain ⟨hκc,hκm,hκ0,hκlim,hκcov,hκdense⟩:=hκ
  obtain ⟨hλc,hλm,hλ0,hλlim,hλcov,hλdense⟩:=hλ
  have hEq (u : ℝ) (hu : 0≤u) (hmem : R (κ u).toNNReal∈C) : κ u=λ u := by
    obtain ⟨v,hv,hvEq⟩:=hλcov (κ u).toNNReal hmem
    have hκu : 0≤κ u := hκ0.trans (hκm.monotoneOn (mem_Ici.2 le_rfl) hu hu)
    have he : R (λ v).toNNReal=R (κ u).toNNReal := by rw [hvEq,Real.toNNReal_coe]
    have h₁ := Sec7.Lemma71Pin.eq_of_tendsto_of_mem hF hmem (hκlim u hu)
    have h₂ := Sec7.Lemma71Pin.eq_of_tendsto_of_mem hF hmem (he ▸ hλlim v hv)
    have huv := hΓ hu hv (h₁.symm.trans h₂)
    rw [←huv] at hvEq
    simpa [Real.coe_toNNReal _ hκu] using hvEq.symm
  intro u hu
  by_contra hne
  have hnot : {v : ℝ|κ v≠λ v}∈𝓝[Ici 0] u :=
    by
      have ht := ((hκc u hu).sub (hλc u hu)).tendsto
      exact ht.eventually_ne (sub_ne_zero.2 hne) |>.mono (fun v hv=>sub_ne_zero.1 hv)
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhdsWithin_iff.1 hnot
  obtain ⟨v,hv,hmem⟩ := hκdense u (u+ε/2) hu (by linarith)
  have hvB : v∈ball u ε∩Ici 0 := by
    refine ⟨?_,hu.trans hv.1.le⟩
    rw [mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith [hv.1,hv.2]
  exact hεsub hvB (hEq v (hu.trans hv.1.le) hmem)

end IGBlueprint.Lib.N3_2
