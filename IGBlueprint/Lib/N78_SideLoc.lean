import IGBlueprint.Lib.N29_5Access
import IGBlueprint.Lib.N29_5Jordan

/-!
A side of a proper line is locally connected at every point of the line. Used to lift a path that
touches the stub of a cut (lem:singlestub).
-/

set_option autoImplicit false

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_SideLoc

open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5
open InteractingSLE.Foundations.ThetaCurve (arc)

variable {f : ℝ → ℂ}

theorem down_loc (hf : ProperLine f) (s : ℝ) {N : Set ℂ} (hN : N ∈ 𝓝 (f s)) :
    ∃ M ∈ 𝓝 (f s), ∃ V : Set ℂ, IsPreconnected V ∧ downSet f ∩ M ⊆ V ∧ V ⊆ downSet f ∩ N := by
  obtain ⟨-, hD, -, -, -, hDc, -, ⟨Y, hY⟩, -⟩ := hf.sides'
  have hopen : IsOpen (dia '' downSet f) := isOpen_image_dia hD
  have hconn : IsConnected (dia '' downSet f) :=
    ⟨⟨_, mem_image_of_mem dia (hY Y le_rfl)⟩, hDc.image _ continuous_dia.continuousOn⟩
  have hsub : dia '' downSet f ⊆ ball 0 1 := by
    rintro w ⟨z, -, rfl⟩
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) (dia_mem z)
  have hp : dia (f s) ∈ arc (phi f) ∪ arc lowerEdge :=
    Or.inl ⟨logistic s, Ioo_subset_Icc_self (logistic_mem s), phi_logistic f s⟩
  have hopenmap : IsOpenMap dia := fun W hW => isOpen_image_dia hW
  have hN' : dia '' interior N ∈ 𝓝 (dia (f s)) :=
    (hopenmap _ isOpen_interior).mem_nhds (mem_image_of_mem dia (mem_interior_iff_mem_nhds.2 hN))
  obtain ⟨M, hM, S, hS, h1, h2⟩ := (N29_5.jordan_domain (jordan_lower hf) hopen hconn hsub
    (frontier_lower hf)).2 _ hp _ hN'
  refine ⟨dia ⁻¹' M, continuous_dia.continuousAt.preimage_mem_nhds hM, dia ⁻¹' S, ?_, ?_, ?_⟩
  · refine hS.preimage_of_isOpenMap dia_injective hopenmap fun w hw => ?_
    obtain ⟨z, -, rfl⟩ := (h2 hw).1
    exact ⟨z, rfl⟩
  · intro z hz
    exact h1 ⟨mem_image_of_mem dia hz.1, hz.2⟩
  · intro z hz
    obtain ⟨⟨a, ha, haz⟩, ⟨b, hb, hbz⟩⟩ := h2 hz
    exact ⟨dia_injective haz ▸ ha, interior_subset (dia_injective hbz ▸ hb)⟩

theorem up_loc (hf : ProperLine f) (s : ℝ) {N : Set ℂ} (hN : N ∈ 𝓝 (f s)) :
    ∃ M ∈ 𝓝 (f s), ∃ V : Set ℂ, IsPreconnected V ∧ upSet f ∩ M ⊆ V ∧ V ⊆ upSet f ∩ N := by
  set g : ℝ → ℂ := fun t => (starRingEnd ℂ) (f t) with hg
  have hgl : ProperLine g := properLine_conj hf
  have hN' : (starRingEnd ℂ) ⁻¹' N ∈ 𝓝 (g s) := by
    refine Complex.continuous_conj.continuousAt.preimage_mem_nhds ?_
    simpa [hg] using hN
  obtain ⟨M, hM, V, hV, h1, h2⟩ := down_loc hgl s hN'
  have hup : ∀ z ∈ downSet g, (starRingEnd ℂ) z ∈ upSet f := fun z hz =>
    upSet_of_downSet_conj hz
  have hdown : ∀ z ∈ upSet f, (starRingEnd ℂ) z ∈ downSet g := by
    intro z hz
    show ∀ᶠ y : ℝ in atBot, (starRingEnd ℂ) z ∈ connectedComponentIn (range g)ᶜ (y * I)
    filter_upwards [tendsto_neg_atBot_atTop.eventually hz] with y hy
    set C := connectedComponentIn (range f)ᶜ (((-y : ℝ) : ℂ) * I) with hC
    have hbase : (((-y : ℝ) : ℂ) * I) ∈ (range f)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨z, hy⟩
    have hsub : (starRingEnd ℂ) '' C ⊆ (range g)ᶜ := by
      rintro w ⟨v, hv, rfl⟩ ⟨t, ht⟩
      exact connectedComponentIn_subset _ _ hv ⟨t, (starRingEnd ℂ).injective ht⟩
    have hmem : (y : ℂ) * I ∈ (starRingEnd ℂ) '' C := by
      refine ⟨_, mem_connectedComponentIn hbase, ?_⟩
      simp
    exact (isPreconnected_connectedComponentIn.image _
      Complex.continuous_conj.continuousOn).subset_connectedComponentIn hmem hsub
      (mem_image_of_mem _ hy)
  have hM' : (starRingEnd ℂ) ⁻¹' M ∈ 𝓝 (f s) :=
    Complex.continuous_conj.continuousAt.preimage_mem_nhds hM
  refine ⟨_, hM', (starRingEnd ℂ) '' V, hV.image _ Complex.continuous_conj.continuousOn, ?_, ?_⟩
  · intro z hz
    exact ⟨_, h1 ⟨hdown z hz.1, hz.2⟩, Complex.conj_conj z⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨hup v (h2 hv).1, (h2 hv).2⟩

end IGBlueprint.Lib.N78_SideLoc
