import IGBlueprint.Lib.N4_2Core
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.N5_3LiftDivide

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N5_3LiftBase

/-- The quotient of two upper-half-plane secants based at the same
real endpoint never lies on the nonpositive real slit. -/
theorem upper_quotient_slit {u v : ℂ} (hu : 0<u.im) (hv : 0<v.im) : u/v∈slitPlane := by
  by_contra h
  have hn : ¬ 0<(u/v).re ∧ (u/v).im=0 := by
    simpa [mem_slitPlane_iff,not_or] using h
  have hv0 : v≠0 := fun he=>by simpa [he] using hv
  have he : u=(u/v)*v := (div_mul_cancel₀ _ hv0).symm
  have him := congrArg Complex.im he
  rw [Complex.mul_im,hn.2,zero_mul,add_zero] at him
  have hle : (u/v).re*v.im≤0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn.1) hv.le
  linarith

/-- The continuous lift of a nonzero secant quotient on the slit
plane stays on its initially calibrated principal branch. -/
theorem calibrated_secant_branch {d : ℝ→ℝ} {r : ℝ→ℂ}
    (hd : ContinuousOn d (Icc 0 1)) (hr : ContinuousOn r (Icc 0 1))
    (hslit : MapsTo r (Icc 0 1) slitPlane)
    (harg : ∀ t∈Icc 0 1,ArgOf (d t) (r t))
    (h0 : 0<(r 0).re) (h0i : (r 0).im=0) (hd0 : d 0=0)
    (h1 : 0<(r 1).re) (h1i : (r 1).im=0) : d 1=0 := by
  have hp (z : ℂ) (hr : 0<z.re) (hi : z.im=0) : arg z=0 := by
    have hz : z=(z.re:ℂ) := Complex.ext rfl (by simp [hi])
    rw [hz,Complex.arg_ofReal_of_nonneg hr.le]
  have h0arg := hp _ h0 h0i
  have h1arg := hp _ h1 h1i
  have h := arg_lifts_eqOn (convex_Icc (0:ℝ) 1).isPreconnected hd
    (continuousOn_arg.comp hr hslit) harg
    (fun t ht=>N4_2.argOf_arg ((harg t ht).1)) (show (0:ℝ)∈Icc 0 1 from by norm_num)
    (hd0.trans h0arg.symm)
  exact (h (show (1:ℝ)∈Icc 0 1 from by norm_num)).trans h1arg

/-- The two boundary edges of the same-cut divided-difference
comparison transmit the calibrated zero turn from the launch diagonal
to the receiving diagonal. Both ratio paths are actual secants of the
common open crosscut, and the outer endpoint derivatives are positive. -/
theorem two_edge_turn_transport {γ₁ γ₂ : ℝ→ℂ} {d₀ d₁ : ℝ→ℝ} {r₀ r₁ : ℝ→ℂ}
    (hγ₁ : ∀ t∈Ioo 0 1,0<(γ₁ t).im) (hγ₂ : ∀ t∈Ioo 0 1,0<(γ₂ t).im)
    (hd₀ : ContinuousOn d₀ (Icc 0 1)) (hd₁ : ContinuousOn d₁ (Icc 0 1))
    (hr₀ : ContinuousOn r₀ (Icc 0 1)) (hr₁ : ContinuousOn r₁ (Icc 0 1))
    (hr₀' : ∀ t∈Ioo 0 1,r₀ t=γ₂ t/γ₁ t)
    (hr₁' : ∀ t∈Ioo 0 1,r₁ t=(γ₂ t-1)/(γ₁ t-1))
    (harg₀ : ∀ t∈Icc 0 1,ArgOf (d₀ t) (r₀ t))
    (harg₁ : ∀ t∈Icc 0 1,ArgOf (d₁ t) (r₁ t))
    (hends₀ : 0<(r₀ 0).re ∧ (r₀ 0).im=0 ∧ r₀ 1=1)
    (hends₁ : r₁ 0=1 ∧ 0<(r₁ 1).re ∧ (r₁ 1).im=0)
    (hstart : d₀ 0=0) (hjoin : d₀ 1=d₁ 0) : d₁ 1=0 := by
  have hs₀ : MapsTo r₀ (Icc 0 1) slitPlane := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with he|hpos
    · subst t;exact mem_slitPlane_iff.2 (Or.inl hends₀.1)
    rcases eq_or_lt_of_le ht.2 with he|hlt
    · subst t;rw [hends₀.2.2];exact mem_slitPlane_iff.2 (Or.inl (by simp))
    rw [hr₀' t ⟨hpos,hlt⟩]
    exact upper_quotient_slit (hγ₂ t ⟨hpos,hlt⟩) (hγ₁ t ⟨hpos,hlt⟩)
  have hs₁ : MapsTo r₁ (Icc 0 1) slitPlane := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with he|hpos
    · subst t;rw [hends₁.1];exact mem_slitPlane_iff.2 (Or.inl (by simp))
    rcases eq_or_lt_of_le ht.2 with he|hlt
    · subst t;exact mem_slitPlane_iff.2 (Or.inl hends₁.2.1)
    rw [hr₁' t ⟨hpos,hlt⟩]
    exact upper_quotient_slit (by simpa using hγ₂ t ⟨hpos,hlt⟩) (by simpa using hγ₁ t ⟨hpos,hlt⟩)
  have hmid := calibrated_secant_branch hd₀ hr₀ hs₀ harg₀ hends₀.1 hends₀.2.1 hstart
    (by rw [hends₀.2.2];simp) (by rw [hends₀.2.2];simp)
  exact calibrated_secant_branch hd₁ hr₁ hs₁ harg₁ (by rw [hends₁.1];simp)
    (by rw [hends₁.1];simp) (hjoin.symm.trans hmid) hends₁.2.1 hends₁.2.2

end IGBlueprint.Lib.N25_6
