import IGBlueprint.Lib.N23_1CoverSew

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- The lift of an original boundary access cannot equal the lift of
an interior point under the actual inverse radial chart. -/
theorem radialCoverInv_boundary_ne_interior {W : Angle} {t : ℝ≥0}
    (hW : Continuous W) (hg : diskGenerated W t) {z u : ℂ} (hz : z ∈ H)
    (hu : u.im = 0) : radialCoverInv W t z ≠ radialCoverInv W t u := by
  intro he
  have hspec := radialCoverInv_spec hW hg
  have he1 := hspec.2.2.2.2.2.1 z hz.le
  have he2 := hspec.2.2.2.2.2.1 u (by rw [hu])
  rw [he,he2] at he1
  let F := radialInv W t
  let E : ℂ → ℂ := fun z => Complex.exp (Complex.I*z)
  have hEnorm (z : ℂ) : ‖E z‖ = Real.exp (-z.im) := by
    dsimp [E]
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have hED : E z ∈ D := by
    rw [D,mem_ball_zero_iff,hEnorm,Real.exp_lt_one_iff]
    exact neg_neg_of_pos hz
  have hEuc : ‖E u‖ = 1 := by rw [hEnorm,hu,neg_zero,Real.exp_zero]
  have hEu : E u ∈ closure D := by rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff,hEuc]
  have hEun : E u ∉ D := by rw [D,mem_ball_zero_iff,hEuc]; exact lt_irrefl _
  have hOpen (s : Set ℂ) (hs : s ⊆ D) (ho : IsOpen s) : IsOpen (F '' s) :=
    QuantumZipper.CA.isOpen_image_of_injOn' ho (hg.2.1.mono hs) (hg.2.2.1.injOn.mono hs)
  exact RadSew.not_mem_image_of_frontier hg.1 hg.2.2.1.injOn hOpen hEu hEun
    ⟨E z,hED,he1.symm⟩

/-- On a set in the closed cover, injectivity on the real accesses is
enough for full injectivity of the lifted inverse chart on that set.
Interior points are already injective and are disjoint from the
images of every real access. -/
theorem radialCoverInv_injOn_of_boundary {W : Angle} {t : ℝ≥0}
    (hW : Continuous W) (hg : diskGenerated W t) {A : Set ℂ}
    (hA : A ⊆ {z | 0 ≤ z.im})
    (hboundary : InjOn (radialCoverInv W t) (A ∩ {z | z.im = 0})) :
    InjOn (radialCoverInv W t) A := by
  have hi := (radialCoverInv_spec hW hg).2.2.2.2.1
  intro z hz u hu he
  have hz' : 0 ≤ z.im := hA hz
  have hu' : 0 ≤ u.im := hA hu
  rcases hz'.eq_or_lt with hz0 | hzi <;>
    rcases hu'.eq_or_lt with hu0 | hui
  · exact hboundary ⟨hz,hz0.symm⟩ ⟨hu,hu0.symm⟩ he
  · exact False.elim (radialCoverInv_boundary_ne_interior hW hg hui hz0.symm he.symm)
  · exact False.elim (radialCoverInv_boundary_ne_interior hW hg hzi hu0.symm he)
  · exact hi hzi hui he

/-- One-step preservation of injectivity of an already lifted strand.
The new local arc is read through the old inverse chart. It is simple
after this reading when its real accesses are in an injective part of
the old frontier, and it cannot repeat the old strand if its images
after launch miss that strand. -/
theorem injective_lift_extension {W : Angle} {s : ℝ≥0} (hW : Continuous W)
    (hg : diskGenerated W s) {l γ : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hprev : InjOn l (Icc a b)) (hγ : InjOn γ (Icc b c))
    (hγH : MapsTo γ (Icc b c) {z | 0 ≤ z.im})
    (hboundary : InjOn (radialCoverInv W s) ((γ '' Icc b c) ∩ {z | z.im = 0}))
    (hsew : ∀ t ∈ Icc b c, l t = radialCoverInv W s (γ t))
    (hdisj : ∀ t ∈ Ioc b c, radialCoverInv W s (γ t) ∉ l '' Icc a b) :
    InjOn l (Icc a c) := by
  have hnew := radialCoverInv_injOn_of_boundary hW hg
    (show γ '' Icc b c ⊆ {z | 0 ≤ z.im} from fun z hz => by obtain ⟨u,hu,rfl⟩ := hz; exact hγH hu)
    hboundary
  have hright : InjOn l (Icc b c) := by
    intro t ht u hu he
    apply hγ ht hu
    exact hnew (mem_image_of_mem γ ht) (mem_image_of_mem γ hu)
      ((hsew t ht).symm.trans (he.trans (hsew u hu)))
  intro t ht u hu he
  rcases le_or_gt t b with htb | hbt <;> rcases le_or_gt u b with hub | hbu
  · exact hprev ⟨ht.1,htb⟩ ⟨hu.1,hub⟩ he
  · exact False.elim (hdisj u ⟨hbu,hu.2⟩ ⟨t,⟨ht.1,htb⟩,he.trans (hsew u ⟨hbu.le,hu.2⟩)⟩)
  · exact False.elim (hdisj t ⟨hbt,ht.2⟩ ⟨u,⟨hu.1,hub⟩,he.symm.trans (hsew t ⟨hbt.le,ht.2⟩)⟩)
  · exact hright ⟨hbt.le,ht.2⟩ ⟨hbu.le,hu.2⟩ he

end IGBlueprint.Lib.N23_1
