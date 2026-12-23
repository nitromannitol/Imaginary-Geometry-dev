import IGBlueprint.Lib.N35_1PortRead
import IGBlueprint.Lib.N27_3ReportPast

/-! Node 35.1: a line whose stops on an exhaustion of a region all stay in a closed part of the
region never leaves the region. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N35_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 N25_2 N27_5 LQGMetric InteractingSLE.GFF

theorem stays_of_traces {e : PlaneRay} (hcont : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    {Ω K : Set ℂ} (hΩ : IsOpen Ω) (hK : IsClosed K) (hKΩ : K ⊆ Ω) (h0K : (0:ℂ) ∈ K)
    (V : ℕ → Window) (hmono : Monotone fun k => points (V k)) (hU : ⋃ k, points (V k) = Ω)
    (h0V : (0:ℂ) ∈ points (V 0)) (hexit : ∀ k, ∃ t, e.η t ∉ points (V k))
    (htr : ∀ k t, t ≤ e.exitTime (V k) → e.η t ∈ K) :
    (∀ t, e.η t ∈ K) ∧ ∀ t, ∃ k, t ≤ e.exitTime (V k) := by
  have h0Ω : (0:ℂ) ∈ Ω := hKΩ h0K
  -- as long as the past lies in `Ω`, it lies in one window
  have hwin : ∀ t, (∀ s ≤ t, e.η s ∈ Ω) → ∃ k, t ≤ e.exitTime (V k) := by
    intro t ht
    have hco : IsCompact (insert 0 (e.η '' Iic t)) :=
      N27_3.isCompact_insert_image_Iic hcont h0 t
    have hsub : insert 0 (e.η '' Iic t) ⊆ ⋃ k, points (V k) := by
      rw [hU]
      exact insert_subset h0Ω (image_subset_iff.2 fun s hs => ht s hs)
    obtain ⟨k, hk⟩ := hco.elim_directed_cover (fun k => points (V k))
      (fun k => (V k).2) hsub (directed_of_isDirected_le hmono)
    refine ⟨k, le_csInf (hexit k) fun s hs => ?_⟩
    refine le_of_lt (lt_of_not_ge fun hle => hs ?_)
    exact hk (mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 hle)))
  have hmem : ∀ t, (∀ s ≤ t, e.η s ∈ Ω) → e.η t ∈ K := by
    intro t ht
    obtain ⟨k, hk⟩ := hwin t ht
    exact htr k t hk
  have hall : ∀ t, e.η t ∈ Ω := by
    by_contra hne
    push Not at hne
    obtain ⟨t1, ht1⟩ := hne
    set S : Set ℝ := {s | e.η s ∉ Ω} with hS
    have hSc : IsClosed S := hΩ.isClosed_compl.preimage hcont
    have hbdd : BddBelow S := by
      have hev : ∀ᶠ s in atBot, e.η s ∈ Ω := h0 (hΩ.mem_nhds h0Ω)
      obtain ⟨b, hb⟩ := eventually_atBot.1 hev
      exact ⟨b, fun s hs => le_of_lt (lt_of_not_ge fun h => hs (hb s h))⟩
    have hT : sInf S ∈ S := hSc.csInf_mem ⟨t1, ht1⟩ hbdd
    have hlt : ∀ s < sInf S, e.η s ∈ K := by
      intro s hs
      refine hmem s fun r hr => ?_
      by_contra h
      exact absurd (csInf_le hbdd h) (not_le.2 (hr.trans_lt hs))
    have hend : e.η (sInf S) ∈ K := by
      have hcl : sInf S ∈ closure (Iio (sInf S)) := by
        rw [closure_Iio]
        exact self_mem_Iic
      exact (hK.preimage hcont).closure_subset_iff.2 (fun s hs => hlt s hs) hcl
    exact hT (hKΩ hend)
  exact ⟨fun t => hmem t fun s _ => hall s, fun t => hwin t fun s _ => hall s⟩

end IGBlueprint.Lib.N35_1
