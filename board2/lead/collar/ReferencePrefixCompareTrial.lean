import IGBlueprint.Lib.N4_1PrefixCapacity

/-! Inverting a common image prefix gives the same original
capacity prefix, both at the endpoint and along the entire driver. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem reference_prefix_from_clocks {a b c : Stage} (ha : a.generated) (hc : c.generated)
    (hW : Continuous a.W) (hV : Continuous c.W) (hW0 : a.W 0=0) (hV0 : c.W 0=0)
    {τ T : ℝ≥0} (hτ : 0<τ) (hτl : (τ:ℝ≥0∞)≤a.life)
    {s r : ℝ≥0 → ℝ≥0} (hs : ContinuousOn s (Icc 0 τ))
    (hsm : StrictMonoOn s (Icc 0 τ)) (hs0 : s 0=0)
    (hr : ContinuousOn r (Icc 0 T)) (hrm : StrictMonoOn r (Icc 0 T))
    (hr0 : r 0=0) (hrT : (r T:ℝ≥0∞)=c.life) (hle : s τ≤T)
    {C : Set ℂ} {f : ℂ → ℂ} (hfi : InjOn f C)
    (hC : ∀ t∈Icc 0 τ, a.η t∈C)
    (he : ∀ t∈Icc 0 τ, b.η (s t)=f (a.η t))
    (hback : ∀ u∈Icc 0 T, c.η (r u)∈C ∧ f (c.η (r u))=b.η u) :
    τ=r (s τ) ∧ (τ:ℝ≥0∞)≤c.life ∧ EqOn a.W c.W (Icc 0 τ) ∧
      EqOn a.η c.η (Icc 0 τ) ∧ (s τ=T → c.life=τ) := by
  have hspos : 0<s τ := hs0 ▸ hsm ⟨bot_le,bot_le⟩ ⟨bot_le,le_rfl⟩ hτ
  have hmap : MapsTo s (Icc 0 τ) (Icc 0 T) := fun t ht =>
    ⟨bot_le,(hsm.monotoneOn ht ⟨bot_le,le_rfl⟩ ht.2).trans hle⟩
  let p := r ∘ s
  have hp : ContinuousOn p (Icc 0 τ) := hr.comp hs hmap
  have hpm : MonotoneOn p (Icc 0 τ) :=
    fun u hu v hv huv => hrm.monotoneOn (hmap hu) (hmap hv) (hsm.monotoneOn hu hv huv)
  have hp0 : p 0=0 := by simp [p,hs0,hr0]
  have hpp : 0<p τ := hr0 ▸ hrm ⟨bot_le,bot_le⟩ ⟨bot_le,hle⟩ hspos
  have hpl : (p τ:ℝ≥0∞)≤c.life := by
    rw [←hrT]
    exact ENNReal.coe_le_coe.2 (hrm.monotoneOn ⟨bot_le,hle⟩ ⟨bot_le,le_rfl⟩ hle)
  have hη (t : ℝ≥0) (ht : t∈Icc 0 τ) : c.η (p t)=a.η t := by
    obtain ⟨hmem,hf⟩ := hback (s t) (hmap ht)
    exact hfi hmem (hC t ht) (hf.trans (he t ht))
  have hA := stopped_stage_path_of_clock ha hW hτ hτl hτ continuous_id.continuousOn
    (fun _ _ _ _ h => h) rfl rfl (N4_3Start.eta_continuous ha).continuousOn (fun _ _ => rfl)
  have hB := stopped_stage_path_of_clock hc hV hpp hpl hτ hp hpm hp0 rfl
    (N4_3Start.eta_continuous ha).continuousOn hη
  obtain ⟨hpT,hW',hη'⟩ := stopped_stage_same_path ha hc hW hV hW0 hV0 hτ hτl hpl (hA.trans hB.symm)
  refine ⟨hpT,hpT ▸ ?_,hW',hη',?_⟩
  · exact hpl
  · intro h
    rw [←hrT,show r T=p τ by simp [p,h],←hpT]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reference_prefix_from_clocks
