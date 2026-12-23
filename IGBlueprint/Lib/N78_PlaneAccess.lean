import IGBlueprint.Lib.N78_SideFree
import IGBlueprint.Lib.N78_FreeTimes
import IGBlueprint.Lib.N78_RingLift
import IGBlueprint.Lib.N77_2FinCuts

/-! The free part of a path is locally connected, from the free times, where the path touches its own
old stub (lem:singlestub). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_PlaneAccess

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5
open IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N78_SideFree
open IGBlueprint.Lib.N78_CutMap (stubFill)
open IGBlueprint.Lib.N78_RingLift (freeTimes)

variable {f : ℝ → ℂ}

lemma notMem_downSet_self (f : ℝ → ℂ) (s : ℝ) : f s ∉ downSet f := by
  intro h
  obtain ⟨y, hy⟩ := h.exists
  exact connectedComponentIn_subset _ _ hy (mem_range_self s)

lemma mem_closure_upSet (hf : ProperLine f) (s : ℝ) : f s ∈ closure (upSet f) := by
  have h := mem_closure_downSet (properLine_conj hf) s
  have h2 := image_closure_subset_closure_image Complex.continuous_conj
    (mem_image_of_mem (starRingEnd ℂ) h)
  rw [Complex.conj_conj] at h2
  refine closure_mono ?_ h2
  rintro _ ⟨z, hz, rfl⟩
  exact upSet_of_downSet_conj hz

/-- Near a point of the line after the time `T`, the points of the line off the stub lie in one
connected set off the stub: the old translates there are all on one side of the line. -/
theorem line_loc (h : Cuts f) {T τ : ℝ} (hτ : T ≤ τ) {N : Set ℂ} (hN : N ∈ 𝓝 (exp (f τ))) :
    ∃ C ⊆ N, IsPreconnected C ∧ Disjoint C (exp '' (f '' Iic T)) ∧
      ∀ᶠ t in 𝓝 τ, exp (f t) ∉ exp '' (f '' Iic T) → exp (f t) ∈ C := by
  have hdeck : ∀ (k : ℤ) (z : ℂ), deck k z = z + (k : ℂ) * (2 * Real.pi * I) := fun k z => by
    simp only [deck, fullTurn]; push_cast; ring
  by_cases hex : ∃ k : ℤ, 0 < k ∧ ∃ σ ≤ T, f τ = deck k (f σ)
  · obtain ⟨k₀, hk₀, σ₀, hσ₀, e₀⟩ := hex
    refine free_loc h.line (fun s N hN => N78_SideLoc.down_loc h.line s hN)
      (mem_closure_downSet h.line) (notMem_downSet_self f) T τ (fun k hk => ?_) hN
    rcases lt_or_gt_of_ne hk with hk | hk
    · refine Or.inr fun σ hσ e => ?_
      rw [← hdeck] at e
      exact h.order (m := -k) hk₀ (neg_pos.2 hk) (hσ₀.trans hτ) (hσ.trans hτ) e₀
        (by rwa [neg_neg])
    · refine Or.inl fun σ _ => ?_
      rw [← hdeck]
      exact (h.le0 hk.le).up (proper_deck h.line k) σ
  · refine free_loc h.line (fun s N hN => N78_SideLoc.up_loc h.line s hN)
      (mem_closure_upSet h.line) (fun s hs => ?_) T τ (fun k hk => ?_) hN
    · have := h.le0 (le_refl 0)
      rw [deck_zero_comp] at this
      exact this.down h.line s hs
    rcases lt_or_gt_of_ne hk with hk | hk
    · refine Or.inl fun σ _ => ?_
      rw [← hdeck]
      have := (h.le hk.le).down (proper_deck h.line k) σ
      rwa [deck_zero_comp] at this
    · refine Or.inr fun σ hσ e => hex ⟨k, hk, σ, hσ, ?_⟩
      rwa [hdeck]

/-- The hypothesis of `lift_closed` at a time where the path touches the stub. -/
theorem stub_loc (h : Cuts f) {M : OuterObservation} {S : Curve} {γ : ℝ → Sph} {u T τ : ℝ}
    (hτ : T ≤ τ) (hR : IsOpen M.region) (hreg : γ u ∈ M.region)
    (htr : S.trace = pt '' insert 0 (exp '' (f '' Iic T))) (hu : γ u = pt (exp (f τ)))
    (σ : ℝ → ℝ) (hσ : Tendsto σ (𝓝[freeTimes M S γ] u) (𝓝 τ))
    (hγσ : ∀ᶠ t in 𝓝[freeTimes M S γ] u, γ t = pt (exp (f (σ t))))
    (hcl : u ∈ closure (freeTimes M S γ)) {N : Set Sph} (hN : N ∈ 𝓝 (γ u)) :
    ∃ C ⊆ N ∩ (M.region \ stubFill S), IsPreconnected C ∧
      ∀ᶠ t in 𝓝[freeTimes M S γ] u, γ t ∈ C := by
  have hpt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  have hN' : pt ⁻¹' (N ∩ M.region) ∩ {0}ᶜ ∈ 𝓝 (exp (f τ)) := by
    refine inter_mem (hpt.continuousAt.preimage_mem_nhds ?_)
      (isOpen_compl_singleton.mem_nhds (exp_ne_zero _))
    rw [← hu]; exact inter_mem hN (hR.mem_nhds hreg)
  obtain ⟨C, hC, hCc, hCd, hCe⟩ := line_loc h hτ hN'
  have hoff : pt '' C ⊆ S.traceᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hz'
    rw [htr] at hz'
    obtain ⟨w, hw, e⟩ := hz'
    obtain rfl := OnePoint.coe_injective e
    rcases hw with hw | hw
    · exact (hC hz).2 hw
    · exact disjoint_left.1 hCd hz hw
  have hev : ∀ᶠ t in 𝓝[freeTimes M S γ] u, γ t ∈ pt '' C := by
    filter_upwards [hγσ, hσ.eventually hCe, self_mem_nhdsWithin] with t ht hC' hfree
    refine ht ▸ mem_image_of_mem pt (hC' fun hstub => hfree.2.2 ?_)
    refine fun hcomp => connectedComponentIn_subset _ _ hcomp ?_
    rw [htr, ht]
    exact mem_image_of_mem pt (mem_insert_of_mem _ hstub)
  have : (𝓝[freeTimes M S γ] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  obtain ⟨t, ht, hfree⟩ := (hev.and self_mem_nhdsWithin).exists
  have hcomp : γ t ∈ connectedComponentIn S.traceᶜ pole := by
    have := hfree.2.2
    simpa [stubFill] using this
  have hsub : pt '' C ⊆ connectedComponentIn S.traceᶜ pole := by
    rw [connectedComponentIn_eq hcomp]
    exact (hCc.image _ hpt.continuousOn).subset_connectedComponentIn ht hoff
  refine ⟨pt '' C, ?_, hCc.image _ hpt.continuousOn, hev⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(hC hz).1.1, (hC hz).1.2, fun hfill => hfill (hsub (mem_image_of_mem pt hz))⟩

#print axioms stub_loc
end IGBlueprint.Lib.N78_PlaneAccess
