import IGBlueprint.Lib.MathlibAll
import InteractingSLE.Foundations.Loewner.FiniteEndpoint
import InteractingSLE.Foundations.Loewner.TraceClose

/-!
# Node 5.1: a real point at the tip is swallowed there

Lemma (F) of the 5.1 plan. Let `γ` be continuous on `[0, T]` with `K_t = fill(γ[0, t])` for
`t < T`, and let a real point `b > 0` be alive before `T` with `γ(T) = b`. Then
`G_t(b) = g_t(b) - U_t → 0` as `t ↑ T`.

Proof. The tip `γ(T)` lies in the closure of `K_T` (Leo's
`TraceClose.tendsto_fwdMapInv_tip_of_isLoewnerTraceLT` with
`YuanCorollary13.mem_closure_fwdHull_of_tendsto`). If `b` were alive on `[0, T]`, a ball around
`b` would avoid `K_T` (`not_mem_fwdHull_of_isForwardSol`). So `b` is swallowed exactly at `T`,
and the real flow tends to `0` there (`tendsto_fwdMap_of_realSwallowAt`).
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology
open QuantumZipper (H fwdHull fwdMap IsForwardSol)

namespace IGBlueprint.Lib.N5_1F

open InteractingSLE

variable {U : ℝ → ℝ}

/-- A real point visited by the trace at `T` is not alive on `[0, T]`: the tip lies in the
closure of the hull, while a ball around an alive point avoids it. -/
theorem not_alive_of_tip (hU : Continuous U) (hU0 : U 0 = 0) {T b : ℝ} (hT : 0 < T)
    {γ : ℝ → ℂ} (hγ0 : γ 0 = 0) (hγc : ContinuousOn γ (Icc 0 T))
    (hfill : ∀ t ∈ Ico (0 : ℝ) T, IsFilling (fwdHull U t) (γ '' Icc 0 t))
    (hend : γ T = b) : ¬ ∃ v, IsForwardSol U (b : ℂ) T v := by
  have hcpt : ∀ t ∈ Icc (0 : ℝ) T, IsCompact (γ '' Icc 0 t) := fun t ht =>
    isCompact_Icc.image_of_continuousOn (hγc.mono (Icc_subset_Icc le_rfl ht.2))
  have hfillH : ∀ t ∈ Ico (0 : ℝ) T, fwdHull U t = fillH (γ '' Icc 0 t) := fun t ht =>
    (fillH_eq_iff_isFilling_of_isClosed (hcpt t (Ico_subset_Icc_self ht)).isBounded
      (hcpt t (Ico_subset_Icc_self ht)).isClosed (fun z hz => hz.1)).1 (hfill t ht)
  have htrace : IsLoewnerTraceLT U T γ :=
    ⟨hγ0, hγc.mono Ico_subset_Icc_self, fun t ht htT => hfillH t ⟨ht, htT⟩⟩
  rintro ⟨v, hv⟩
  obtain ⟨δ, hδ, hδv⟩ := exists_two_mul_le_norm_of_isForwardSol hT.le hv
  have htip := TraceClose.tendsto_fwdMapInv_tip_of_isLoewnerTraceLT htrace hU hU0 hT hγc
  have hcl := YuanCorollary13.mem_closure_fwdHull_of_tendsto hU hU0 hT htip
  rw [hend] at hcl
  have hρ : 0 < δ / Real.exp (2 / δ ^ 2 * T) := div_pos hδ (Real.exp_pos _)
  obtain ⟨z, hzK, hzb⟩ := Metric.mem_closure_iff.1 hcl _ hρ
  have hzb' : ‖z - (b : ℂ)‖ < δ / Real.exp (2 / δ ^ 2 * T) := by
    rw [← dist_eq_norm, dist_comm]; exact hzb
  exact not_mem_fwdHull_of_isForwardSol hU hv hδ hδv hzK.1
    ((lt_div_iff₀ (Real.exp_pos _)).1 hzb') hzK

/-- **Lemma (F).** A real point `b > 0`, alive before `T` and visited by the trace at `T`, is
swallowed at `T`: `G_r(b) → 0` as `r ↑ T`. -/
theorem tendsto_fwdMap_of_tip (hU : Continuous U) (hU0 : U 0 = 0) {T b : ℝ} (hT : 0 < T)
    (hb : 0 < b) {γ : ℝ → ℂ} (hγ0 : γ 0 = 0) (hγc : ContinuousOn γ (Icc 0 T))
    (hfill : ∀ t ∈ Ico (0 : ℝ) T, IsFilling (fwdHull U t) (γ '' Icc 0 t))
    (halive : ∀ r ∈ Ico (0 : ℝ) T, ∃ u, IsForwardSol U (b : ℂ) r u) (hend : γ T = b) :
    Tendsto (fun r => fwdMap U r b) (𝓝[<] T) (𝓝 0) :=
  tendsto_fwdMap_of_realSwallowAt hU hU0 hb
    ⟨hT, halive, not_alive_of_tip hU hU0 hT hγ0 hγc hfill hend⟩

end IGBlueprint.Lib.N5_1F
