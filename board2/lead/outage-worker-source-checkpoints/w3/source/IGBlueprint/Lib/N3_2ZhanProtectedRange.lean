import IGBlueprint.Lib.N3_2ZhanUniformJets

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2

/-- The numerical exhaustion of the actual raw parameter domain is
compact and stays a positive distance from its singular set. -/
def protectedRawRange (δ M : ℝ) : Set (Fin 13→ℝ) :=
  closedBall 0 M∩{v|δ≤infDist v safeRawLogᶜ}

theorem isCompact_protectedRawRange (δ M : ℝ) : IsCompact (protectedRawRange δ M) := by
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_infDist_pt)

theorem protectedRawRange_subset {δ M : ℝ} (hδ : 0<δ) :
    protectedRawRange δ M⊆safeRawLog := by
  intro v hv
  by_contra hn
  have hz : infDist v safeRawLogᶜ=0 := infDist_zero_of_mem hn
  have hh := hv.2
  rw [hz] at hh
  exact hδ.not_ge hh

theorem safeRawLog_distance_pos {v : Fin 13→ℝ} (hv : v∈safeRawLog) :
    0<infDist v safeRawLogᶜ := by
  have hn : (safeRawLogᶜ).Nonempty := ⟨0,by simp [safeRawLog]⟩
  exact (isOpen_safeRawLog.isClosed_compl.notMem_iff_infDist_pos hn).1
    (by simpa only [mem_compl_iff,not_not] using hv)

/-- Every positive protected numerical range has path-independent
bounds for the physical log density and its first three spatial and
one temporal derivatives. -/
theorem actual_raw_jet_bound {k ρ δ M J : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hδ : 0<δ) :
    ∃ K : ℝ,0≤K ∧ ∀ v∈protectedRawRange δ M,
      ∀ v₁∈closedBall (0:Fin 13→ℝ) J,∀ v₂∈closedBall (0:Fin 13→ℝ) J,
      ∀ v₃∈closedBall (0:Fin 13→ℝ) J,∀ vt∈closedBall (0:Fin 13→ℝ) J,
      |intermediateRawLog k ρ v|≤K ∧ |jetLift (intermediateRawLog k ρ) (v,v₁)|≤K ∧
      |jetLift (jetLift (intermediateRawLog k ρ)) ((v,v₁),(v₁,v₂))|≤K ∧
      |jetLift (jetLift (jetLift (intermediateRawLog k ρ)))
        (((v,v₁),(v₁,v₂)),((v₁,v₂),(v₂,v₃)))|≤K ∧
      |jetLift (intermediateRawLog k ρ) (v,vt)|≤K :=
  uniform_parameter_jet_bound isOpen_safeRawLog (isCompact_protectedRawRange δ M)
    (isCompact_closedBall _ _) (protectedRawRange_subset hδ) (intermediateRawLog_smooth hk hk4 hρ)

end IGBlueprint.Lib.N3_2
