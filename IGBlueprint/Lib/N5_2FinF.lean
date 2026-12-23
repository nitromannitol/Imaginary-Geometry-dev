import IGBlueprint.Lib.N5_2FinA
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N4_1Seg

/-!
# Node 5.2, final assembly, part F: the launches of the symmetric univalent maps

* `nst r₁ r₂ r₃`: the nest of half discs; `nst_valid`;
* `lau w Q a`: the launch of `Q` for the word `w`; it is valid on `nst r₁ r₂ r₃` if `Q` is
  symmetric on a disc of radius `R > r₃` (`lau_valid`);
* `lau_matches`: two launches match if the marks and the heights agree along the diameter;
* `lau_field`: the field read by the launch.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib.N6_3Nest

/-- The nest of half discs with radii `r₁ < r₂ < r₃`. -/
def nst (r₁ r₂ r₃ : ℝ) : Nest := ⟨semiCap r₁, semiCap r₂, semiCap r₃⟩

theorem nst_valid {r₁ r₂ r₃ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) (h₃ : r₂ < r₃) :
    (nst r₁ r₂ r₃).valid :=
  ⟨semiCap_valid h₁, semiCap_valid (h₁.trans h₂), semiCap_valid ((h₁.trans h₂).trans h₃),
    semiCap_within h₁ h₂, semiCap_within (h₁.trans h₂) h₃⟩

/-- The launch of a map of the plane. -/
def lau (w : Word) (Q : ℂ → ℂ) (a : ℂ → ℝ) : Launch := ⟨w, atInfinity Q, a⟩

theorem lau_pt (w : Word) (Q : ℂ → ℂ) (a : ℂ → ℝ) (z : ℂ) : (lau w Q a).embed (pt z) = pt (Q z) :=
  rfl

theorem lau_coord (w : Word) (Q : ℂ → ℂ) (a : ℂ → ℝ) : localCoord (lau w Q a).embed = Q := rfl

theorem lau_wall (w : Word) (Q : ℂ → ℂ) (a : ℂ → ℝ) (x : ℝ) :
    (lau w Q a).wall x = (Q (x : ℂ)).re := rfl

theorem points_hCap (ρ : ℝ) : points (hCap ρ) = halfDisk ρ := by
  have h := onSphere_hCap ρ
  exact (image_injective.2 OnePoint.coe_injective) h

theorem halfDisk_sub (ρ : ℝ) {R : ℝ} (h : ρ ≤ R) :
    halfDisk ρ ⊆ IGBlueprint.H ∩ ball (0 : ℂ) R :=
  inter_subset_inter_right _ (ball_subset_ball h)

theorem cdisk_sub_ball {ρ R : ℝ} (h : ρ < R) : cdisk ρ ⊆ ball (0 : ℂ) R := fun z hz => by
  rw [mem_ball_zero_iff]
  exact hz.2.trans_lt h

theorem closure_outer {ρ : ℝ} (hρ : 0 < ρ) :
    closure (onSphere (hCap ρ)) = pt '' cdisk ρ := by
  rw [onSphere_hCap]
  exact closure_semi hρ

theorem flat_mem {ρ x : ℝ} (hx : x ∈ (semiCap ρ).flat) : |x| ≤ ρ := abs_le.2 hx

/-- **The launch of a symmetric map is valid.** -/
theorem lau_valid {R r₁ r₂ r₃ : ℝ} {Q : ℂ → ℂ} (hQ : Sym R Q) (h₃ : 0 < r₃) (hR : r₃ < R)
    {w : Word} (hw : w.ready) {a : ℂ → ℝ} (ha : Lift (ball 0 R) Q a) :
    (lau w Q a).valid (nst r₁ r₂ r₃) := by
  have hcl : closure (onSphere (nst r₁ r₂ r₃).outer.inside) = pt '' cdisk r₃ := closure_outer h₃
  have hU : onSphere (nst r₁ r₂ r₃).outer.inside = pt '' halfDisk r₃ := onSphere_hCap r₃
  have hp : points (nst r₁ r₂ r₃).outer.inside = halfDisk r₃ := points_hCap r₃
  have hdb : halfDisk r₃ ⊆ ball 0 R := (halfDisk_sub r₃ hR.le).trans inter_subset_right
  unfold Launch.valid
  dsimp only
  rw [hcl, hU, hp]
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lau_pt, hQ.zero]
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : ContinuousAt Q z := (hQ.diff.differentiableAt
      (isOpen_ball.mem_nhds (cdisk_sub_ball hR hz))).continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff (f := (OnePoint.some : ℂ → OnePoint ℂ))).1 ?_
    exact (OnePoint.continuous_coe.continuousAt (x := Q z)).comp h1
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ he
    exact congrArg pt (hQ.inj (cdisk_sub_ball hR hz) (cdisk_sub_ball hR hz')
      (OnePoint.coe_injective he))
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨Q z, hQ.up z (hdb hz) hz.1, rfl⟩
  · rintro ⟨_, ⟨z, -, rfl⟩, he⟩
    exact OnePoint.coe_ne_infty _ he
  · exact hQ.diff.mono hdb
  · exact ⟨ha.1.mono hdb, fun z hz => ha.2 z (hdb hz)⟩
  · intro x hx y hy hxy
    exact hQ.strictMono ((flat_mem hx).trans_lt hR) ((flat_mem hy).trans_lt hR) hxy
  · intro x hx
    show pt (Q (x : ℂ)) = pt (((Q (x : ℂ)).re : ℝ) : ℂ)
    exact congrArg pt (hQ.real_eq ((flat_mem hx).trans_lt hR))

theorem lift_tendsto {R r₃ : ℝ} {Q : ℂ → ℂ} {a : ℂ → ℝ} (ha : Lift (ball 0 R) Q a)
    (ha0 : ∀ x : ℝ, |x| < R → a x = 0) {x : ℝ} (hx : |x| < R) :
    Tendsto a (𝓝[points (hCap r₃)] (x : ℂ)) (𝓝 0) := by
  have h1 := (ha.1.continuousAt (isOpen_ball.mem_nhds (Sym.mem_ball_real.2 hx))).tendsto
  rw [ha0 x hx] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-- **Two launches of symmetric maps match** if the marks and heights agree. -/
theorem lau_matches {R r₁ r₂ r₃ : ℝ} {Q E : ℂ → ℂ} (hR : r₃ < R) {w v : Word}
    {a b : ℂ → ℝ} (ha : Lift (ball 0 R) Q a) (ha0 : ∀ x : ℝ, |x| < R → a x = 0)
    (hb : Lift (ball 0 R) E b) (hb0 : ∀ x : ℝ, |x| < R → b x = 0) (k : ℝ)
    (hm : ∀ x : ℝ, |x| < r₃ → (((Q x).re ∈ w.marks ↔ (E x).re ∈ v.marks) ∧
      ((Q x).re ∉ w.marks → w.heights k (Q x).re = v.heights k (E x).re))) :
    (lau w Q a).matchesOn (nst r₁ r₂ r₃) k (lau v E b) := by
  intro x hx
  have hx3 : |x| < r₃ := abs_lt.2 hx
  exact ⟨(hm x hx3).1, ⟨0, lift_tendsto ha ha0 (hx3.trans hR),
    lift_tendsto hb hb0 (hx3.trans hR)⟩, (hm x hx3).2⟩

/-- The field read by the launch. -/
theorem lau_field (w : Word) (Q : ℂ → ℂ) (a : ℂ → ℝ) (r₁ r₂ r₃ k : ℝ) (h : HField) :
    (lau w Q a).localField (nst r₁ r₂ r₃) k h = coordField (hCap r₂) Q a (chi k) h := rfl

end IGBlueprint.Lib.N5_2Fin
