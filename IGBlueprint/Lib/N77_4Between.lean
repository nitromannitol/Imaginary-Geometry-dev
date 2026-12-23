import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-! For node 77.4: between two disjoint closed sets of the plane, which may be unbounded, there is still a way from
`a` to `b` if there is one beside each of them (Janiszewski's theorem in the chart `z ↦ (z - w)⁻¹`). -/

set_option autoImplicit false
open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N77_4Between

/-- The image of a closed set which stays away from `w`, with the image `0` of infinity added. -/
def invSet (w : ℂ) (F : Set ℂ) : Set ℂ := {z | z = 0 ∨ w + z⁻¹ ∈ F}

theorem isCompact_invSet {w : ℂ} {F : Set ℂ} (hF : IsClosed F) (hw : w ∉ F) : IsCompact (invSet w F) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl w hw
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    have hz0 : z ≠ 0 := fun h => hz (Or.inl h)
    have hc : ContinuousAt (fun y : ℂ => w + y⁻¹) z := continuousAt_const.add (continuousAt_inv₀ hz0)
    have h1 : ∀ᶠ y in 𝓝 z, w + y⁻¹ ∈ Fᶜ := hc (hF.isOpen_compl.mem_nhds fun h => hz (Or.inr h))
    filter_upwards [h1, isOpen_ne.mem_nhds hz0] with y hy hy0
    exact fun h => h.elim hy0 hy
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := δ⁻¹)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    rcases hz with rfl | hz
    · simp [hδ.le]
    by_contra h
    have h' : δ⁻¹ < ‖z‖ := not_le.1 h
    have : w + z⁻¹ ∈ ball w δ := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_inv]
      exact inv_lt_of_inv_lt₀ hδ h'
    exact hball this hz

/-- A way from `a` to `b` that misses `F` and `w` is a way in the chart that misses `invSet w F`. -/
theorem mem_comp_invSet {w a b : ℂ} {F : Set ℂ} (h : JoinedIn (F ∪ {w})ᶜ a b) :
    (b - w)⁻¹ ∈ connectedComponentIn (invSet w F)ᶜ (a - w)⁻¹ := by
  obtain ⟨γ, hγ⟩ := h
  have hne : ∀ t, γ t - w ≠ 0 := fun t e => hγ t (Or.inr (sub_eq_zero.1 e))
  have hc : Continuous fun t => (γ t - w)⁻¹ := (γ.continuous.sub continuous_const).inv₀ hne
  have hsub : range (fun t => (γ t - w)⁻¹) ⊆ (invSet w F)ᶜ := by
    rintro _ ⟨t, rfl⟩ (h0 | h1)
    · exact hne t (inv_eq_zero.1 h0)
    · rw [inv_inv, add_sub_cancel] at h1
      exact hγ t (Or.inl h1)
  refine (isPreconnected_range hc).subset_connectedComponentIn ⟨0, ?_⟩ hsub ⟨1, ?_⟩
  · simp
  · simp

theorem joinedIn_compl_union {w a b : ℂ} {F G : Set ℂ} (hF : IsClosed F) (hG : IsClosed G)
    (hFG : Disjoint F G) (hwF : w ∉ F) (hwG : w ∉ G)
    (h1 : JoinedIn (F ∪ {w})ᶜ a b) (h2 : JoinedIn (G ∪ {w})ᶜ a b) : JoinedIn (F ∪ G)ᶜ a b := by
  have haw : a - w ≠ 0 := fun e => h1.source_mem (Or.inr (sub_eq_zero.1 e))
  have hbw : b - w ≠ 0 := fun e => h1.target_mem (Or.inr (sub_eq_zero.1 e))
  have hint : invSet w F ∩ invSet w G = {0} := by
    ext z
    refine ⟨fun ⟨x, y⟩ => ?_, fun h => ⟨Or.inl h, Or.inl h⟩⟩
    rcases x with x | x
    · exact x
    rcases y with y | y
    · exact y
    exact (hFG.le_bot ⟨x, y⟩).elim
  have m1 := mem_comp_invSet h1
  have m2 := mem_comp_invSet h2
  have ha0 : (a - w)⁻¹ ∉ invSet w F ∪ invSet w G := by
    rintro (h | h)
    · exact connectedComponentIn_nonempty_iff.1 ⟨_, m1⟩ h
    · exact connectedComponentIn_nonempty_iff.1 ⟨_, m2⟩ h
  have hb0 : (b - w)⁻¹ ∉ invSet w F ∪ invSet w G := by
    rintro (h | h)
    · exact connectedComponentIn_subset _ _ m1 h
    · exact connectedComponentIn_subset _ _ m2 h
  have key := QuantumZipper.CA.Topo.janiszewski (isCompact_invSet hF hwF) (isCompact_invSet hG hwG)
    (by rw [hint]; exact isPreconnected_singleton) ha0 hb0 m1 m2
  have ha' : (a - w)⁻¹ ∈ (invSet w F ∪ invSet w G)ᶜ :=
    connectedComponentIn_nonempty_iff.1 ⟨_, key⟩
  have hopen : IsOpen (connectedComponentIn (invSet w F ∪ invSet w G)ᶜ (a - w)⁻¹) :=
    ((isCompact_invSet hF hwF).union (isCompact_invSet hG hwG)).isClosed.isOpen_compl.connectedComponentIn
  have hconn : IsPathConnected (connectedComponentIn (invSet w F ∪ invSet w G)ᶜ (a - w)⁻¹) :=
    hopen.isConnected_iff_isPathConnected.1
      ⟨⟨_, mem_connectedComponentIn ha'⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hconn.joinedIn _ (mem_connectedComponentIn ha') _ key
  have hγ' : ∀ t, γ t ∉ invSet w F ∪ invSet w G := fun t => connectedComponentIn_subset _ _ (hγ t)
  have hne : ∀ t, γ t ≠ 0 := fun t e => hγ' t (Or.inl (Or.inl e))
  have hc : Continuous fun t => w + (γ t)⁻¹ := continuous_const.add (γ.continuous.inv₀ hne)
  refine ⟨⟨⟨fun t => w + (γ t)⁻¹, hc⟩, ?_, ?_⟩, fun t h => ?_⟩
  · simp [γ.source]
  · simp [γ.target]
  · rcases h with h | h
    · exact hγ' t (Or.inl (Or.inr h))
    · exact hγ' t (Or.inr (Or.inr h))

end IGBlueprint.Lib.N77_4Between

