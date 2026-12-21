import IGBlueprint.Lib.N28_2TrialClockGlue

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The glued actual chart clock also preserves the remote past,
is continuous on its live interval, and covers every physical
clock sufficiently near its finite landing. -/
theorem glued_clock_full {τ : ℕ→ℝ} (hτ : StrictMono τ) {σ : ℕ→ℝ≃oℝ}
    {r : ℝ→ℝ} (hr : ∀ n u,u≤τ n→r u=σ n u)
    {T : ℝ} (hLim : Tendsto (fun n=>σ n (τ n)) atTop (𝓝 T)) :
    let I := {u|∃ n,u≤τ n}
    ContinuousOn r I ∧ Tendsto r atBot atBot ∧
      ∀ s∈I,∀ v∈Ioo (r s) T,∃ u∈I,s<u ∧ r u=v := by
  intro I
  refine ⟨?_,?_,?_⟩
  · intro u hu
    obtain ⟨n,hn⟩ := hu
    have hlt := hn.trans_lt (hτ (Nat.lt_succ_self n))
    have hEq : r=ᶠ[𝓝 u] σ (n+1) := by
      filter_upwards [Iic_mem_nhds hlt] with v hv
      exact hr (n+1) v hv
    exact (((σ (n+1)).continuous.continuousAt).congr hEq.symm).continuousWithinAt
  · apply ((σ 0).tendsto_atBot).congr'
    filter_upwards [eventually_le_atBot (τ 0)] with u hu
    exact (hr 0 u hu).symm
  · intro s hs v hv
    obtain ⟨n,hn⟩ := hs
    obtain ⟨m,hm,hvm⟩ := ((eventually_ge_atTop n).and
      (hLim.eventually (gt_mem_nhds hv.2))).exists
    have hsM : s≤τ m := hn.trans (hτ.monotone hm)
    let u := (σ m).symm v
    have huv : u≤τ m := by
      simpa [u] using (σ m).symm.monotone hvm.le
    have hsu : s<u := by
      have hlt : σ m s<v := by simpa only [hr m s hsM] using hv.1
      simpa [u] using (σ m).symm.strictMono hlt
    exact ⟨u,⟨m,huv⟩,hsu,by rw [hr m u huv];exact (σ m).apply_symm_apply v⟩

/-- Every eventual assertion on the normalized late clock whose
truth depends on the physical time is eventual on the entire
physical left neighborhood, rather than just a discrete sequence. -/
theorem eventually_of_glued_clock {τ : ℕ→ℝ} (hτ : StrictMono τ) {σ : ℕ→ℝ≃oℝ}
    {r : ℝ→ℝ} (hr : ∀ n u,u≤τ n→r u=σ n u)
    {T : ℝ} (hLim : Tendsto (fun n=>σ n (τ n)) atTop (𝓝 T))
    (hBelow : ∀ n,σ n (τ n)<T) {P : ℝ→Prop}
    (hP : ∀ᶠ u in late {u|∃ n,u≤τ n},P (r u)) :
    ∀ᶠ v in 𝓝[<] T,P v := by
  let I := {u|∃ n,u≤τ n}
  obtain ⟨s,hs,hS⟩ := (eventually_late_iff (show I.Nonempty from ⟨τ 0,0,le_rfl⟩)).1 hP
  obtain ⟨n,hn⟩ := hs
  have hLT : r s<T := by rw [hr n s hn];exact ((σ n).monotone hn).trans_lt (hBelow n)
  have hMap := (glued_clock_full hτ hr hLim).2.2
  filter_upwards [Ioo_mem_nhdsLT hLT] with v hv
  obtain ⟨u,hu,hsu,he⟩ := hMap s ⟨n,hn⟩ v hv
  exact he ▸ hS u hu hsu

end IGBlueprint.Lib.N28_2
