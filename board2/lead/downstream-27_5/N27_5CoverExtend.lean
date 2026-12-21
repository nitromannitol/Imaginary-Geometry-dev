import IGBlueprint.Lib.N27_5CoverEvent
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N6_1Curve

/-! Extending an actual stopped observation preserves its first-hit
covering test. The prefix's canonical clock is the scaled full clock,
including when the full earlier history is not simple. -/

set_option autoImplicit false
noncomputable section
open Set
open scoped unitInterval

namespace IGBlueprint.Lib.N27_5CoverExtend
open N27_5CoverEvent

theorem firstTime_of_prefix_hit (c : Curve) {τ : ℝ} (hτ : τ∈unitInterval)
    (hτ₀ : 0<τ) {A : Set Sph}
    (hhit : (c.part 0 τ).run ((c.part 0 τ).firstTime A)∈A) :
    c.firstTime A=τ*(c.part 0 τ).firstTime A := by
  let a := (c.part 0 τ).firstTime A
  have ha : a∈unitInterval := N4_1.firstTime_mem _ _
  let b : unitInterval := ⟨τ*a,unitInterval.mul_mem hτ ha⟩
  change c.firstTime A=(b:ℝ)
  apply N6_1.firstTime_eq_of
  · intro u hu hm
    let v := (u:ℝ)/τ
    have hv : v∈unitInterval :=
      ⟨div_nonneg u.2.1 hτ₀.le,(div_le_one hτ₀).2
        (hu.le.trans (mul_le_of_le_one_right hτ.1 ha.2))⟩
    have hva : v<a := (div_lt_iff₀ hτ₀).2 (by rw [mul_comm a τ];exact hu)
    have he : τ*v=(u:ℝ) := by
      dsimp [v]
      rw [mul_comm,div_mul_cancel₀ _ hτ₀.ne']
    have hmem : (c.part 0 τ).run v∈A := by
      rw [N1_1.part_run c hτ hv,he,N1_2.run_eq_rep]
      exact hm
    exact hva.not_ge (N4_1.firstTime_le hv hmem)
  · left
    rw [←N1_2.run_eq_rep,←N1_1.part_run c hτ ha]
    exact hhit

/-- A success on a strictly positive compact prefix remains a success
on the whole directed observation. In particular one may enlarge the
helper's exit window after carrying a successful compact subarc. -/
theorem covers_of_prefix {c J : Curve} {τ : ℝ} (hτ : τ∈unitInterval)
    (hτ₀ : 0<τ) (h : Covers (c.part 0 τ,J)) : Covers (c,J) := by
  let d := c.part 0 τ
  obtain ⟨ha,hb,ha₀,hab,hb₁,haStart,hbFinish,hPart,_⟩ := covers_geometry h
  let a := entry (d,J)
  let b := leave (d,J)
  have hStart : d.run a∈J.trace := by
    rw [haStart]
    exact ⟨0,by constructor <;> norm_num,rfl⟩
  have hFinish : d.run b∈({J.finish}:Set Sph) := hbFinish
  have hEntry : entry (c,J)=τ*a := firstTime_of_prefix_hit c hτ hτ₀ hStart
  have hLeave : leave (c,J)=τ*b := firstTime_of_prefix_hit c hτ hτ₀ hFinish
  refine ⟨h.1,?_,?_,?_,?_⟩
  · rw [hEntry]
    exact mul_pos hτ₀ ha₀
  · rw [hEntry,hLeave]
    exact mul_lt_mul_of_pos_left hab hτ₀
  · rw [hLeave]
    exact (mul_lt_mul_of_pos_left hb₁ hτ₀).trans_le (by simpa using hτ.2)
  · change c.part (entry (c,J)) (leave (c,J))=J
    rw [hEntry,hLeave,←hPart]
    unfold Curve.part
    apply N1_2.ofFun_congr
    intro u hu
    rw [N1_1.part_run c hτ (StrongMarkov.affine_mem ha hb hab.le hu)]
    congr 1
    ring

end IGBlueprint.Lib.N27_5CoverExtend

#print axioms IGBlueprint.Lib.N27_5CoverExtend.firstTime_of_prefix_hit
#print axioms IGBlueprint.Lib.N27_5CoverExtend.covers_of_prefix
