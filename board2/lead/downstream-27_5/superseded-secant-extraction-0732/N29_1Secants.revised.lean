import IGBlueprint.Lib.N29_1LogSecantBase
import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.N29_1Deck
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint


theorem localArc_of_logSecants {a : Passage} (hI : a.I = univ) (ha : ProperLine a.pos)
    (harg : a.arg = logSecants a.I a.pos) (s : ℝ) : a.localArc s := by
  have h := (logSecants_spec ha).1
  rw [← hI, ← harg] at h
  have hsub : Icc (s - 1) (s + 1) ⊆ a.I := by rw [hI]; exact subset_univ _
  have hsec : secantDomain (Icc (s - 1) (s + 1)) ⊆ secantDomain a.I :=
    fun _ hp => ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩
  exact ⟨1, zero_lt_one, hsub, ha.cont.continuousOn, ha.inj.injOn,
    h.1.mono hsec, fun p hp => h.2 p (hsec hp)⟩

theorem exp_slope_pos : ∃ ε > (0 : ℝ), ∀ z : ℂ, ‖z‖ < ε → z ≠ 0 →
    0 < ((Complex.exp z - 1) / z).re := by
  let Q := Function.update (fun z : ℂ => (Complex.exp z - Complex.exp 0) / (z - 0)) 0
    (Complex.exp 0)
  have hQ : ContinuousAt Q 0 := (Complex.hasDerivAt_exp 0).continuousAt_div
  have hQ0 : 0 < (Q 0).re := by simp [Q]
  have hpos : ∀ᶠ z in 𝓝 (0 : ℂ), (0 : ℝ) < (Q z).re :=
    (Complex.continuous_re.continuousAt.comp hQ).preimage_mem_nhds (Ioi_mem_nhds hQ0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hpos
  refine ⟨ε, hε, fun z hz hz0 => ?_⟩
  have h := hball (show dist z 0 < ε by simpa using hz)
  simpa [Q, Function.update_of_ne hz0] using h

theorem argOf_product {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) :
    ArgOf (x + y) (z * w) := by
  refine ⟨mul_ne_zero hz.1 hw.1, ?_⟩
  rw [norm_mul, Complex.ofReal_mul, N21_2.cis_add, ← mul_mul_mul_comm, ← hz.2, ← hw.2]

/-- Projection preserves the local arc property of a proper log line, with exactly the
`expTurn` correction in the frozen projected secants. -/
theorem project_localArc_of_logSecants {a : Passage} (hI : a.I = univ) (ha : ProperLine a.pos)
    (harg : a.arg = logSecants a.I a.pos) (z : ℂ) (s : ℝ) : (a.project z).localArc s := by
  have h := (logSecants_spec ha).1
  rw [← hI, ← harg] at h
  obtain ⟨ε, hε, hpos⟩ := exp_slope_pos
  let r := min 1 (ε / 3)
  have hr : 0 < r := lt_min one_pos (by linarith)
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hrε : r ≤ ε / 3 := min_le_right _ _
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 ha.cont.continuousAt r hr
  let J := Icc (s - δ / 2) (s + δ / 2)
  have hJ : J ⊆ a.I := by rw [hI]; exact subset_univ _
  have hrad (t : ℝ) (ht : t ∈ J) : dist (a.pos t) (a.pos s) < r := by
    apply hδc
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hJball : MapsTo a.pos J (Metric.ball (a.pos s) 1) := fun t ht => (hrad t ht).trans_le hr₁
  have hpc : Continuous (a.project z).pos := (Complex.continuous_exp.comp ha.cont).add continuous_const
  have hinj : InjOn (a.project z).pos J := fun x hx y hy hxy =>
    ha.inj (exp_injOn_ball _ (hJball hx) (hJball hy) (add_right_cancel hxy))
  have hsub : secantDomain J ⊆ secantDomain a.I := fun p hp => ⟨hJ hp.1, hJ hp.2.1, hp.2.2⟩
  let d := fun p : ℝ × ℝ => a.pos p.2 - a.pos p.1
  let q := fun p => (Complex.exp (d p) - 1) / d p
  have hdc : Continuous d := (ha.cont.comp continuous_snd).sub (ha.cont.comp continuous_fst)
  have hdne (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : d p ≠ 0 :=
    sub_ne_zero.2 (ha.inj.ne hp.2.2.ne')
  have hdlt (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : ‖d p‖ < ε := by
    calc
      ‖d p‖ ≤ dist (a.pos p.2) (a.pos s) + dist (a.pos p.1) (a.pos s) := by
        simpa [d, dist_eq_norm, norm_sub_rev] using dist_triangle (a.pos p.2) (a.pos s) (a.pos p.1)
      _ < ε := by linarith [hrad p.2 hp.2.1, hrad p.1 hp.1]
  have hqc : ContinuousOn q (secantDomain J) :=
    (((Complex.continuous_exp.comp hdc).sub continuous_const).continuousOn).div hdc.continuousOn hdne
  have hqpos (p : ℝ × ℝ) (hp : p ∈ secantDomain J) : 0 < (q p).re := hpos _ (hdlt p hp) (hdne p hp)
  have hqarg : ContinuousOn (fun p => (q p).arg) (secantDomain J) :=
    Complex.continuousOn_arg.comp hqc fun p hp => Complex.mem_slitPlane_iff.2 (Or.inl (hqpos p hp))
  have hrewrite (p : ℝ × ℝ) (hp : p ∈ secantDomain J) :
      (a.project z).arg p.1 p.2 = a.arg p.1 p.2 + ((a.pos p.1).im + (q p).arg) := by
    simp [Passage.project, expTurn, q, d, ha.inj.ne hp.2.2.ne]
  refine ⟨δ / 2, by linarith, hJ, hpc.continuousOn, hinj, ?_, fun p hp => ?_⟩
  · exact ((h.1.mono hsub).add ((Complex.continuous_im.comp (ha.cont.comp continuous_fst)).continuousOn.add
      hqarg)).congr hrewrite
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

end IGBlueprint.Lib.N29_1
