import IGBlueprint.Lib.N28_2LateBankFilter

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The compact-level normalized-to-physical clock maps glue on
the whole prelanding live interval. Their cofinal physical
compact exits converge to the actual physical landing, even when
the normalized terminal clock is infinite. -/
theorem trial_clock_glue (τ : ℕ→ℝ) (hτ : StrictMono τ) (σ : ℕ→ℝ≃oℝ)
    (hAgree : ∀ n m u,u≤τ n → u≤τ m → σ n u=σ m u)
    (T : ℝ) (hBelow : ∀ n,σ n (τ n)<T)
    (hLim : Tendsto (fun n=>σ n (τ n)) atTop (𝓝 T)) :
    let I := {u|∃ n,u≤τ n}
    ∃ r : ℝ→ℝ,StrictMonoOn r I ∧
      (∀ n u,u≤τ n → r u=σ n u) ∧
      (∀ u∈I,r u<T) ∧ Tendsto r (late I) (𝓝[<] T) := by
  intro I
  let r (u : ℝ) := σ (sInf {n|u≤τ n}) u
  have hr (n : ℕ) (u : ℝ) (hu : u≤τ n) : r u=σ n u :=
    hAgree _ n u (Nat.sInf_mem ⟨n,hu⟩) hu
  have hMono : StrictMonoOn r I := by
    rintro u ⟨n,hn⟩ v ⟨m,hm⟩ huv
    let k := max n m
    have hu' := hn.trans (hτ.monotone (le_max_left n m))
    have hv' := hm.trans (hτ.monotone (le_max_right n m))
    rw [hr k u hu',hr k v hv']
    exact (σ k).strictMono huv
  have hLT : ∀ u∈I,r u<T := by
    rintro u ⟨n,hn⟩
    rw [hr n u hn]
    exact ((σ n).monotone hn).trans_lt (hBelow n)
  have hCof (u : ℝ) (hu : u<T) : ∃ s∈I,u<r s := by
    obtain ⟨n,hn⟩ := (hLim.eventually (gt_mem_nhds hu)).exists
    refine ⟨τ n,⟨n,le_rfl⟩,?_⟩
    rw [hr n _ le_rfl]
    exact hn
  exact ⟨r,hMono,hr,hLT,late_clock_tendsto ⟨τ 0,0,le_rfl⟩ hMono.monotoneOn hLT hCof⟩

/-- A single physical coordinate read on every common compact
normalized prefix is therefore the actual global prelanding
coordinate read through the glued clock. -/
theorem trial_clock_position {τ : ℕ→ℝ} {σ : ℕ→ℝ≃oℝ}
    {r : ℝ→ℝ} (hr : ∀ n u,u≤τ n → r u=σ n u)
    {p q : ℝ→ℂ} {F : ℂ→ℂ}
    (hPos : ∀ n u,u≤τ n → q (σ n u)=F (p u)) :
    ∀ u∈{t|∃ n,t≤τ n},q (r u)=F (p u) := by
  rintro u ⟨n,hn⟩
  rw [hr n u hn]
  exact hPos n u hn

end IGBlueprint.Lib.N28_2
