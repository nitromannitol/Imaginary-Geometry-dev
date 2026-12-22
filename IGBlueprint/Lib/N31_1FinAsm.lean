import IGBlueprint.Lib.Stm31_1
import IGBlueprint.Lib.N31_1FinDefs

/-!
# Node 31.1: the assembly from the pieces

`n31_1_asm`: the frozen statement of 31.1 from the core estimate (`CoreEst`) and the pieces `JoinedLaw`, `HubOfCore`,
`NetsOfHub`, `ExitsOfHub`, `ExitTransfer` of `N31_1FinDefs`, and the frozen statements of 27.5 and 28.2 (which give the
ray as a function of the field).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin

theorem mem_seeds {z : ℂ} : z ∈ dyadicSeeds ⊤ ↔ ∃ l, z ∈ mesh l :=
  ⟨fun ⟨_, l, a, b, h⟩ => ⟨l, a, b, h⟩, fun ⟨l, a, b, h⟩ => ⟨trivial, l, a, b, h⟩⟩

theorem countable_mesh (l : ℕ) : (mesh l).Countable := by
  have : mesh l = range fun p : ℤ × ℤ => ((p.1 : ℂ) + p.2 * Complex.I) / 2 ^ l := by
    ext z; constructor
    · rintro ⟨a, b, h⟩; exact ⟨(a, b), h.symm⟩
    · rintro ⟨⟨a, b⟩, h⟩; exact ⟨a, b, h.symm⟩
  rw [this]; exact countable_range _

/-- A first exit is unique. -/
theorem exitsAt_unique {U : Window} {z o x y : ℂ} {γ : Ray} {r : ℝ} (hx : exitsAt U z γ o r x)
    (hy : exitsAt U z γ o r y) : x = y := by
  obtain ⟨s, -, hs, hs', hs''⟩ := hx
  obtain ⟨t, -, ht, ht', ht''⟩ := hy
  rcases lt_trichotomy s t with h | h | h
  · have := ht'' s h
    rw [hs, mem_ball, hs'] at this
    exact absurd this (lt_irrefl _)
  · rw [← hs, ← ht, h]
  · have := hs'' t h
    rw [ht, mem_ball, ht'] at this
    exact absurd this (lt_irrefl _)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- The rays from the dyadic points are transient and avoid the other seeds. -/
theorem ae_tame (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) :
    ∀ᵐ h ∂plaw (sd k), Tame fun z => ln F θ z h := by
  have h1 : ∀ᵐ h ∂plaw (sd k), ∀ l, ∀ z ∈ mesh l, Ridge (ln F θ z h) z :=
    ae_all_iff.2 fun l => (ae_ball_iff (countable_mesh l)).2 fun z _ =>
      (ae_ray hk hF θ z).mono fun h hh => hh.ridge z
  have h2 : ∀ᵐ h ∂plaw (sd k), ∀ l, ∀ z ∈ mesh l, ∀ w ∈ mesh l, z ≠ w → ∀ s, ln F θ z h s ≠ w := by
    refine ae_all_iff.2 fun l => (ae_ball_iff (countable_mesh l)).2 fun z _ =>
      (ae_ball_iff (countable_mesh l)).2 fun w _ => ?_
    by_cases hzw : z = w
    · exact .of_forall fun h hn => absurd hzw hn
    · exact (ae_ne hk hF θ hzw).mono fun h hh _ => hh
  filter_upwards [h1, h2] with h h1 h2 using ⟨h1, h2⟩

/-- **The frozen statement of 31.1 from the pieces.** -/
theorem n31_1_asm (hcore : CoreEst) (hjl : JoinedLaw) (hhub : HubOfCore) (hnet : NetsOfHub) (hexit : ExitsOfHub)
    (htr : ExitTransfer) (h27 : Frozen27_5) (h28 : Frozen28_2) : IGBlueprint.Lib.Stm.n31_1 := by
  intro Ω _ P b k θ z h γ hs hz
  have hk : flowing k := hs.1
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hk
  have hQ : ∀ᵐ g ∂plaw (sd k), g ∈ {g | (Tame fun z => ln F θ z g) ∧ HubAt fun z => ln F θ z g} := by
    filter_upwards [ae_tame hk hF θ, hhub hcore hjl hk hF θ] with g h1 h2 using ⟨h1, h2⟩
  constructor
  · intro hU
    obtain ⟨-, hb, -, hh, hs'⟩ := hs
    rcases N25_1Fin.bg_cases hb with ⟨h1, -⟩ | ⟨-, rfl⟩
    · exact absurd hU h1
    have hh' : P.map h = plaw (sd k) := hh.2
    have h1 : ∀ᵐ x ∂P, ∀ i, ∃ j : ℤ, γ x i = ((ray F θ (z i) (h x)).addIndex j).sequence :=
      ae_all_iff.2 fun i => sample_ray hk hF hh (hs' i)
    have h2 : ∀ᵐ x ∂P, ∀ i, Nice (ray F θ (z i) (h x)) := by
      refine ae_all_iff.2 fun i => ?_
      have := ae_ray hk hF θ (z i)
      rw [← hh'] at this
      exact ae_of_ae_map hh.1 this
    have h3 := hQ
    rw [← hh'] at h3
    filter_upwards [h1, h2, ae_of_ae_map hh.1 h3] with x h1 h2 h3
    refine hnet _ h3.1 h3.2 z (γ x) hz fun i => ?_
    obtain ⟨j, hj⟩ := h1 i
    rw [hj]
    exact (h2 i).limitPath j (z i)
  · intro o s hs0 hos
    filter_upwards [htr hk hG hF P b θ z h γ hs o s hs0 hos _ hQ] with x ⟨g, hg, hx⟩
    refine ⟨fun i hi => ?_, (hexit _ hg.1 hg.2 o s hs0).subset ?_⟩
    · obtain ⟨p, hp, -⟩ := hx i hi
      exact ⟨p, hp⟩
    · rintro p ⟨i, hi, hp⟩
      obtain ⟨p', hp', he⟩ := hx i hi
      obtain rfl := exitsAt_unique hp hp'
      have hzi : z i ∈ dyadicSeeds b.U := hz ▸ mem_range_self i
      obtain ⟨-, l, a, c, hl⟩ := hzi
      exact ⟨l, z i, ⟨a, c, hl⟩, hi, he⟩

end IGBlueprint.Lib.N31_1Fin
