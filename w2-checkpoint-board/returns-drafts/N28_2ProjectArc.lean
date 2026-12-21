import IGBlueprint.Lib.N28_2InitialSecants

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- Projection gives genuine local lifted secants at every interior
positive visit of the actual finite or infinite log-time interval. -/
theorem project_localArc_of_initial_secants {a : Passage}
    (hI : IsOpen a.I) (ha : ContinuousOn a.pos a.I) (hai : InjOn a.pos a.I)
    (h : liftedSecants a.I a.pos a.arg) (z : ℂ) {s : ℝ} (hs : s ∈ a.I) :
    (a.project z).localArc s := by
  obtain ⟨ε, hε, hpos⟩ := exp_slope_pos
  let r := min 1 (ε / 3)
  have hr : 0 < r := lt_min one_pos (by linarith)
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hrε : r ≤ ε / 3 := min_le_right _ _
  have hsc : ContinuousAt a.pos s := (ha s hs).continuousAt (hI.mem_nhds hs)
  obtain ⟨δ₀,hδ₀,hδc⟩ := Metric.continuousAt_iff.1 hsc r hr
  obtain ⟨δ₁,hδ₁,hδI⟩ := Metric.mem_nhds_iff.1 (hI.mem_nhds hs)
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  let J := Icc (s - δ / 2) (s + δ / 2)
  have hJ : J ⊆ a.I := by
    intro t ht
    apply hδI
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,min_le_right δ₀ δ₁]
  have hrad (t : ℝ) (ht : t ∈ J) : dist (a.pos t) (a.pos s) < r := by
    apply hδc
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2,min_le_left δ₀ δ₁]
  have hJball : MapsTo a.pos J (Metric.ball (a.pos s) 1) := fun t ht => (hrad t ht).trans_le hr₁
  have hpc : ContinuousOn (a.project z).pos J :=
    (Complex.continuous_exp.comp_continuousOn (ha.mono hJ)).add continuousOn_const
  have hinj : InjOn (a.project z).pos J := fun x hx y hy hxy =>
    hai (hJ hx) (hJ hy) (exp_injOn_ball _ (hJball hx) (hJball hy) (add_right_cancel hxy))
  have hsub : secantDomain J ⊆ secantDomain a.I := fun p hp => ⟨hJ hp.1, hJ hp.2.1, hp.2.2⟩
  let d := fun p : ℝ × ℝ => a.pos p.2 - a.pos p.1
  let q := fun p => (Complex.exp (d p) - 1) / d p
  have hdc : ContinuousOn d (secantDomain J) :=
    (ha.comp continuous_snd.continuousOn (fun p hp => hJ hp.2.1)).sub
      (ha.comp continuous_fst.continuousOn (fun p hp => hJ hp.1))
  have hdne (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : d p ≠ 0 :=
    sub_ne_zero.2 (fun he => hp.2.2.ne' (hai (hJ hp.2.1) (hJ hp.1) he))
  have hdlt (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : ‖d p‖ < ε := by
    calc
      ‖d p‖ ≤ dist (a.pos p.2) (a.pos s) + dist (a.pos p.1) (a.pos s) := by
        simpa [d, dist_eq_norm, norm_sub_rev] using dist_triangle (a.pos p.2) (a.pos s) (a.pos p.1)
      _ < ε := by linarith [hrad p.2 hp.2.1, hrad p.1 hp.1]
  have hqc : ContinuousOn q (secantDomain J) :=
    ((Complex.continuous_exp.comp_continuousOn hdc).sub continuousOn_const).div hdc hdne
  have hqpos (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : 0 < (q p).re := hpos _ (hdlt p hp) (hdne p hp)
  have hqarg : ContinuousOn (fun p => (q p).arg) (secantDomain J) :=
    Complex.continuousOn_arg.comp hqc fun p hp => Complex.mem_slitPlane_iff.2 (Or.inl (hqpos p hp))
  have hrewrite (p : ℝ × ℝ) (hp : p ∈ secantDomain J) :
      (a.project z).arg p.1 p.2 = a.arg p.1 p.2 + ((a.pos p.1).im + (q p).arg) := by
    have hne : a.pos p.1 ≠ a.pos p.2 := fun he => hp.2.2.ne (hai (hJ hp.1) (hJ hp.2.1) he)
    simp [Passage.project, expTurn, q, d, hne]
  refine ⟨δ / 2, by linarith, hJ, hpc, hinj, ?_, fun p hp => ?_⟩
  · exact ((h.1.mono hsub).add ((Complex.continuous_im.comp_continuousOn
      (ha.comp continuous_fst.continuousOn (fun p hp => hJ hp.1))).add hqarg)).congr hrewrite
  · rw [hrewrite p hp]
    have heq : (a.project z).pos p.2 - (a.project z).pos p.1 =
        d p * (Complex.exp (a.pos p.1) * q p) := by
      change Complex.exp (a.pos p.2) + z - (Complex.exp (a.pos p.1) + z) = _
      have hne := hdne p hp
      dsimp only [d, q] at hne ⊢
      rw [Complex.exp_sub]
      field_simp [hne, Complex.exp_ne_zero]
      ring
    rw [heq]
    have hqne : q p ≠ 0 := fun he => by simpa [he] using hqpos p hp
    exact argOf_product (h.2 p (hsub hp))
      (argOf_product (argOf_exp_im _) ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩)


end IGBlueprint.Lib.N28_2
