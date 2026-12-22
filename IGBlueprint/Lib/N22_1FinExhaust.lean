import IGBlueprint.Lib.N22_1FinDefs

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

/-! # Node 22.1: every proper domain containing zero is exhausted by exit windows -/

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint

/-- Points of `U` at distance more than `δ/(n+2)` from the complement and of norm below `n+1`. -/
def core (U : Set ℂ) (δ : ℝ) (n : ℕ) : Set ℂ :=
  {z | δ / (n + 2) < infDist z Uᶜ ∧ ‖z‖ < n + 1}

theorem isOpen_core (U : Set ℂ) (δ : ℝ) (n : ℕ) : IsOpen (core U δ n) :=
  (isOpen_lt continuous_const (continuous_infDist_pt _)).inter
    (isOpen_lt continuous_norm continuous_const)

/-- The component of zero in `core`. -/
def coreWin (U : Set ℂ) (δ : ℝ) (n : ℕ) : Window :=
  ⟨connectedComponentIn (core U δ n) 0, (isOpen_core U δ n).connectedComponentIn⟩

theorem exists_exhausts {U : Window} (hc : IsConnected (points U)) (h0 : (0 : ℂ) ∈ points U)
    (hne : U ≠ ⊤) : ∃ V, Exhausts U V := by
  have hUo : IsOpen (points U) := U.isOpen
  have hUc : IsClosed (points U)ᶜ := hUo.isClosed_compl
  have hUn : ((points U)ᶜ).Nonempty := by
    rw [nonempty_compl]
    exact fun h => hne (TopologicalSpace.Opens.ext h)
  set δ : ℝ := infDist 0 (points U)ᶜ with hδ
  have hδ0 : 0 < δ := (hUc.notMem_iff_infDist_pos hUn).1 fun h => h h0
  have hpos : ∀ n : ℕ, (0 : ℝ) < δ / (n + 2) := fun n => by positivity
  have hsubU : ∀ n, core (points U) δ n ⊆ points U := fun n z hz => by
    by_contra h
    have : infDist z (points U)ᶜ = 0 := infDist_zero_of_mem h
    have h1 := hz.1
    rw [this] at h1
    exact absurd h1 (not_lt.2 (hpos n).le)
  have hzero : ∀ n, (0 : ℂ) ∈ core (points U) δ n := fun n => by
    refine ⟨?_, by rw [norm_zero]; positivity⟩
    have : δ / (n + 2) < δ := div_lt_self hδ0 (by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith)
    exact this
  have hstep : ∀ n : ℕ, δ / ((n + 1 : ℕ) + 2) < δ / (n + 2) := fun n =>
    div_lt_div_of_pos_left hδ0 (by positivity) (by push_cast; linarith)
  -- the closed version of the core
  set F : ℕ → Set ℂ := fun n => {z | δ / (n + 2) ≤ infDist z (points U)ᶜ ∧ ‖z‖ ≤ n + 1} with hF
  have hFcl : ∀ n, IsClosed (F n) := fun n =>
    (isClosed_le continuous_const (continuous_infDist_pt _)).inter
      (isClosed_le continuous_norm continuous_const)
  have hFb : ∀ n, IsCompact (F n) := fun n => by
    refine (isCompact_closedBall (0 : ℂ) (n + 1)).of_isClosed_subset (hFcl n) fun z hz => ?_
    rw [mem_closedBall_zero_iff]; exact hz.2
  have hcl : ∀ n, closure (points (coreWin (points U) δ n)) ⊆ F n := fun n =>
    closure_minimal (fun z hz => by
      have := connectedComponentIn_subset _ _ hz
      exact ⟨this.1.le, this.2.le⟩) (hFcl n)
  have hFcore : ∀ n, F n ⊆ core (points U) δ (n + 1) := fun n z hz => by
    refine ⟨(hstep n).trans_le hz.1, ?_⟩
    have := hz.2
    push_cast
    linarith
  have hconn : ∀ n, IsConnected (points (coreWin (points U) δ n)) := fun n =>
    isConnected_connectedComponentIn_iff.2 (hzero n)
  have hmem : ∀ n, (0 : ℂ) ∈ points (coreWin (points U) δ n) := fun n =>
    mem_connectedComponentIn (hzero n)
  refine ⟨coreWin (points U) δ, ⟨fun n => ⟨⟨hmem n, hconn n, ?_, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · exact (hFb n).of_isClosed_subset isClosed_closure (hcl n)
  · exact (hcl n).trans ((hFcore n).trans (hsubU _))
  · exact (hFb n).of_isClosed_subset isClosed_closure (hcl n)
  · exact (hconn n).closure.isPreconnected.subset_connectedComponentIn (subset_closure (hmem n))
      ((hcl n).trans (hFcore n))
  · refine Subset.antisymm (iUnion_subset fun n => (connectedComponentIn_subset _ _).trans
      (hsubU n)) fun z hz => ?_
    have hpc : IsPathConnected (points U) := hUo.isConnected_iff_isPathConnected.1 hc
    obtain ⟨γ, hγ⟩ := hpc.joinedIn 0 h0 z hz
    have hK : IsCompact (range γ) := isCompact_range γ.continuous
    have hKU : range γ ⊆ points U := by rintro _ ⟨t, rfl⟩; exact hγ t
    have hKn : (range γ).Nonempty := ⟨_, mem_range_self 0⟩
    obtain ⟨a, ha, hamin⟩ := hK.exists_isMinOn hKn (continuous_infDist_pt (points U)ᶜ).continuousOn
    have ha0 : 0 < infDist a (points U)ᶜ :=
      (hUc.notMem_iff_infDist_pos hUn).1 fun h => h (hKU ha)
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_gt (max R (δ / infDist a (points U)ᶜ))
    have hsub : range γ ⊆ core (points U) δ n := fun w hw => by
      refine ⟨lt_of_lt_of_le ?_ (hamin hw), ?_⟩
      · rw [div_lt_iff₀ (by positivity)]
        have h1 : δ / infDist a (points U)ᶜ < n := (le_max_right _ _).trans_lt hn
        rw [div_lt_iff₀ ha0] at h1
        nlinarith
      · have h1 : R < n := (le_max_left _ _).trans_lt hn
        linarith [hR w hw]
    refine mem_iUnion.2 ⟨n, ?_⟩
    exact (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩ hsub
      ⟨1, γ.target⟩

end IGBlueprint.Lib.N22_1Fin
