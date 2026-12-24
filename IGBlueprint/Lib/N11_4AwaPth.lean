import IGBlueprint.Lib.N11_4ArwSlt
import IGBlueprint.Lib.N11_4ArwTwin
import IGBlueprint.Lib.N11_4WlkFlk

/-!
# Node 11.4, the arrival at `redraw` and `walk s`: the flanks (B1 and B2), the clauses of one chord

`BoxPath`: a flank with a shield as a path from the end, in the coordinates of the box. `flanksA_of`: all clauses of `FlanksA` from
such paths, when the closed set `M` which holds the flanks up to the level `14L` misses the central arcs of the box label.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint
namespace Lib.N11_4Awa

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg IGBlueprint.Lib.N11_4Rfl
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Arw
open IGBlueprint.Lib.N11_4Wlk (Fit twin)

local notation "I" => unitInterval

/-- A flank with a shield, from the end, in the coordinates of the box: up to the time `σ` it is outside its own box. -/
structure BoxPath (J : Junction) (M Z : Set Sph) (F : ℝ → Sph) (σ : ℝ) : Prop where
  cont : ContinuousOn F I
  inj : InjOn F I
  half : ∀ u ∈ I, F u ∈ closure half
  start : F 0 = J.e.turn (pt 0)
  mem : σ ∈ I
  near : ∀ u ∈ Icc 0 σ, F u ∈ J.e.near (-(5 * J.L))
  hold : ∀ u ∈ I, F u ∈ J.e.near (-(14 * J.L)) → F u ∈ M
  core : ∀ u ∈ Icc σ 1, F u ∈ J.e.near (-(14 * J.L)) → F u ∈ Z
  late : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → F u ∉ J.e.near (-(12 * J.L)) → F v ∉ J.e.near (-(5 * J.L))

variable {J : Junction} {M P Z : Set Sph} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- The path of the flank on the side `t`, with the time `τ` where the key ends. -/
def PathOn (J : Junction) (M Z : Set Sph) (x : ArrChord) (t : Side) : Prop := ∃ (F : ℝ → Sph) (σ τ : ℝ), BoxPath J M Z F σ ∧
  flk J (dep x) t = F '' I ∧ τ ∈ I ∧ bar J (x.key J .redraw) t = F '' Icc 0 τ ∧ F τ ∉ J.e.near (-(19 * J.L))

/-- The slit is a part of a central arc of the box label. -/
theorem slit_off (hJ : Fit J) (hA : Arcs J) (ok : ChdA J x r N₀ B₀) (hM : ∀ c ∈ J.midK J.i, Disjoint M c.trace) :
    Disjoint M (x.key J .redraw).2.trace := by
  obtain ⟨c, hc, -, -, h⟩ := (slitStepG J hJ hA r N₀ B₀ x ok).1.fam
  exact (hM c hc).mono_right h

/-- **All clauses of `FlanksA`.** -/
theorem flanksA_of (hJ : Fit J) (hA : Arcs J) (ok : ChdA J x r N₀ B₀) (hM : ∀ c ∈ J.midK J.i, Disjoint M c.trace) (hlow : halfᶜ ⊆ P)
    (hMP : M ⊆ P) (wall : ∀ t, J.e.wallValue (J.p.wall t) = 0 → flk J (dep x) t ∩ J.e.near (-(20 * J.L)) ⊆ closure t.physicalRay)
    (simple : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → (x.c t).Simple)
    (path : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → PathOn J M Z x t) : FlanksA J P Z x := by
  have hL := hJ.pos
  refine ⟨⟨fun t ht => ⟨wall t ht, fun q hq => ?_⟩, fun t ht => ⟨simple t ht, ?_⟩, fun t ht => ⟨bar_sub J (dep x) t, ?_⟩, fun t => ?_⟩,
    fun t ht => ?_, fun t ht => ?_⟩
  · by_cases k : q ∈ J.e.near (-(19 * J.L))
    · exact Or.inl (wall t ht ⟨bar_sub J (dep x) t hq, near_mono (by linarith) k⟩)
    · exact Or.inr k
  · obtain ⟨F, σ, τ, B, hf, hτ, hb, hl⟩ := path t ht
    have hτ0 : 0 < τ := by
      refine hτ.1.lt_of_ne fun h => hl ?_
      rw [← h, B.start]; exact end_near _ _
    have hm : ∀ u ∈ I, τ * u ∈ I := fun u hu => ⟨mul_nonneg hτ.1 hu.1, (mul_le_of_le_one_right hτ.1 hu.2).trans hτ.2⟩
    refine ⟨?_, fun u => F (τ * u), B.cont.comp (by fun_prop) hm, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf]
      rintro _ ⟨u, hu, rfl⟩
      exact B.half u hu
    · exact fun u hu v hv h => mul_left_cancel₀ hτ0.ne' (B.inj (hm u hu) (hm v hv) h)
    · refine Eq.trans ?_ hb.symm
      ext q
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨τ * u, ⟨mul_nonneg hτ.1 hu.1, mul_le_of_le_one_right hτ.1 hu.2⟩, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u / τ, ⟨div_nonneg hu.1 hτ.1, (div_le_one hτ0).2 hu.2⟩, ?_⟩
        show F (τ * (u / τ)) = _
        rw [mul_div_cancel₀ _ hτ0.ne']
    · show F (τ * 0) = _
      rw [mul_zero]; exact B.start
    · show F (τ * 1) ∉ _
      rwa [mul_one]
    · exact fun u hu v hv huv k => B.late _ (hm u hu) _ (hm v hv) (mul_le_mul_of_nonneg_left huv hτ.1) k
  · obtain ⟨F, σ, τ, B, hf, hτ, hb, hl⟩ := path t ht
    rw [hf, show bar J ((dep x).key J) t = F '' Icc 0 τ from hb]
    rintro _ ⟨⟨u, hu, rfl⟩, k⟩
    have h1 : τ ≤ u := by
      by_contra h
      exact k ⟨u, ⟨hu.1, (not_le.1 h).le⟩, rfl⟩
    exact B.late τ hτ u hu h1 (not_near_mono (by linarith) hl)
  · rintro q ⟨hq, hn⟩
    by_cases ht : J.e.wallValue (J.p.wall t) = 0
    · exact hlow (physicalRay_compl_half t (wall t ht ⟨hq, near_mono (by linarith) hn⟩))
    · obtain ⟨F, σ, τ, B, hf, -⟩ := path t ht
      rw [hf] at hq
      obtain ⟨u, hu, rfl⟩ := hq
      exact hMP (B.hold u hu hn)
  · obtain ⟨F, σ, τ, B, hf, hτ, hb, hl⟩ := path t ht
    refine ⟨F, σ, τ, B.mem.1, ?_, hτ.2, B.cont, B.inj, hf.symm, hb.symm, B.start, B.near, fun u hu => ?_⟩
    · by_contra k
      exact hl (near_mono (by linarith) (B.near τ ⟨hτ.1, (not_le.1 k).le⟩))
    · by_cases k : F u ∈ J.e.near (-(14 * J.L))
      · exact Or.inl (B.core u hu k)
      · exact Or.inr k
  · obtain ⟨F, σ, τ, B, hf, -⟩ := path t ht
    refine (slit_off hJ hA ok hM).mono_left ?_
    rw [hf]
    rintro _ ⟨⟨u, hu, rfl⟩, hn⟩
    exact B.hold u hu (near_mono (by linarith) hn)

end Lib.N11_4Awa
end IGBlueprint
