import IGBlueprint.Lib.N62_4CorView
import IGBlueprint.Lib.N62_4CorSup
import IGBlueprint.Lib.N5_2FinP

/-! The beginning of the two paths: launches in the two charts. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N62_4Cor

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest

/-- The chart maps `(l, u)` increasingly to the real line. -/
structure Base (Φ : SphereMap) (l u : ℝ) : Prop where
  mono : StrictMonoOn (fun x => (value (Φ (realPt x))).re) (Ioo l u)
  real : ∀ x ∈ Ioo l u, Φ (realPt x) = realPt (value (Φ (realPt x))).re

variable {r l u c : ℝ} {Q : ℂ → ℂ} {Φ : SphereMap} {a b : ℂ → ℝ} {w : Word}

/-- The launch seen through `Q`. -/
def lnch (w : Word) (Φ : SphereMap) (a : ℂ → ℝ) (c : ℝ) (Q : ℂ → ℂ) (b : ℂ → ℝ) : Launch :=
  ⟨w, (view w Φ a c Q b).f, (view w Φ a c Q b).a⟩

theorem lnch_valid (hΦ : Phys r Φ a) (hw : w.ready) (hB : Base Φ l u)
    (h : Unc r l u c Q) (hb : Lift (ball 0 1) Q b) (h0 : Φ (realPt c) = pt 0) (n : ℕ) :
    (lnch w Φ a c Q b).valid (nestOf n) := by
  set ρ := rad (1 / 4) n with hρd
  have h0ρ : 0 < ρ := rad_pos (by norm_num) n
  have hρ : ρ < 1 := rad_lt_one (by norm_num) n
  have hcl : closure (onSphere (nestOf n).outer.inside) = pt '' cdisk ρ := closure_outer h0ρ
  have hon : onSphere (nestOf n).outer.inside = pt '' halfDisk ρ := onSphere_hCap ρ
  have hp : points (nestOf n).outer.inside = halfDisk ρ := points_hCap ρ
  have hE : ContinuousOn (atInfinity fun z => (c : ℂ) + Q z) (pt '' cdisk ρ) := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ContinuousAt (fun z => (c : ℂ) + Q z) z := continuousAt_const.add
      (h.1.diff.differentiableAt (isOpen_ball.mem_nhds (cdisk_sub_ball hρ hz))).continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff (f := (OnePoint.some : ℂ → OnePoint ℂ))).1 ?_
    exact ContinuousAt.comp (f := fun z => (c : ℂ) + Q z) OnePoint.continuous_coe.continuousAt h1
  have hreal {x : ℝ} (hx : |x| < 1) : (view w Φ a c Q b).f (realPt x) = Φ (realPt (c + (Q x).re)) :=
    congrArg (fun z => Φ (pt z)) (h.real_mem hx).2
  have hfl {x : ℝ} (hx : x ∈ (nestOf n).outer.flat) : |x| < 1 :=
    (flat_mem (ρ := ρ) hx).trans_lt hρ
  unfold Launch.valid
  dsimp only
  rw [hcl, hon, hp]
  refine ⟨hw, ?_, hΦ.cont.comp hE (h.maps hρ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hreal (x := 0) (by simp)
    rw [Complex.ofReal_zero, h.1.zero, Complex.zero_re, add_zero, h0] at this
    exact this
  · refine hΦ.inj.comp ?_ (h.maps hρ)
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ he
    exact congrArg pt (h.1.inj (cdisk_sub_ball hρ hz) (cdisk_sub_ball hρ hz')
      (add_left_cancel (OnePoint.coe_injective he)))
  · rintro _ ⟨z, hz, rfl⟩
    exact hΦ.up ⟨_, h.half hρ hz, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
    rcases hz.1.eq_or_lt with hi | hi
    · have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [← hi])
      have hz1 : |z.re| < 1 := Sym.mem_ball_real.1 (hzr ▸ cdisk_sub_ball hρ hz)
      have he' : (view w Φ a c Q b).f (realPt z.re) = pole := by rw [← he]; exact congrArg _ (congrArg pt hzr.symm)
      rw [hreal hz1, hB.real _ (h.real_mem hz1).1] at he'
      exact OnePoint.coe_ne_infty _ he'
    · have hzn : ‖z‖ < 1 := hz.2.trans_lt hρ
      obtain ⟨y, -, hy⟩ := hΦ.up ⟨_, h.half (ρ := (‖z‖ + 1) / 2) (by linarith)
        ⟨hi, mem_ball_zero_iff.2 (by linarith)⟩, rfl⟩
      exact OnePoint.coe_ne_infty y (hy.trans he)
  · exact hΦ.diff.comp (h.diff hρ) (h.half hρ)
  · exact N14_1.lift_comp_on (N26_2.isOpen_halfDisk ρ) (N26_2.isOpen_halfDisk r) hΦ.diff
      (h.diff hρ) (h.half hρ) hΦ.lift (h.lift hρ hb)
  · intro x hx y hy hxy
    show (value ((view w Φ a c Q b).f (realPt x))).re < (value ((view w Φ a c Q b).f (realPt y))).re
    rw [hreal (hfl hx), hreal (hfl hy)]
    exact hB.mono (h.real_mem (hfl hx)).1 (h.real_mem (hfl hy)).1
      ((add_lt_add_iff_left c).2 (h.1.strictMono (hfl hx) (hfl hy) hxy))
  · intro x hx
    show (view w Φ a c Q b).f (realPt x) = realPt (value ((view w Φ a c Q b).f (realPt x))).re
    rw [hreal (hfl hx)]
    exact hB.real _ (h.real_mem (hfl hx)).1

/-- The restriction to an initial piece seen through an injective map. -/
theorem piece_raw {f : SphereMap} {K : Set Sph} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hi : InjOn f K) {c : Curve} {D : ℝ} (hD : 0 < D)
    (hc : ∀ τ ∈ Icc 0 D, c.run τ ∈ f '' K) (hinj : InjOn c.run (Ico 0 D)) :
    ∃ p : RawCurve, (c.part 0 D).map (InverseOn f K) = Curve.ofRaw p ∧
      (∀ θ : unitInterval, p θ = InverseOn f K (c.run (0 + (D - 0) * θ))) ∧
      InjOn p {θ : unitInterval | θ < 1} := by
  have hm (θ : unitInterval) : 0 + (D - 0) * (θ : ℝ) ∈ Icc 0 D := by
    constructor <;> nlinarith [θ.2.1, θ.2.2]
  have hP (θ : unitInterval) : N4_5B.partP c 0 D θ ∈ f '' K := hc _ (hm θ)
  have hinv := N14_1.continuousOn_inverseOn hK hf hi
  refine ⟨N17_2Chart.comp (InverseOn f K) (N4_5B.partP c 0 D) hinv hP, ?_, fun θ => rfl, ?_⟩
  · rw [N4_5B.part_eq, N17_2Chart.map_ofRaw (hK.image_of_continuousOn hf) hP hinv]
  · intro α hα β hβ he
    have h1 := congrArg f he
    rw [N17_2Chart.comp_apply, N17_2Chart.comp_apply, (N14_1.inverseOn_spec (hP α)).2,
      (N14_1.inverseOn_spec (hP β)).2] at h1
    have hlt (θ : unitInterval) (h : θ < 1) : 0 + (D - 0) * (θ : ℝ) ∈ Ico 0 D :=
      ⟨(hm θ).1, by nlinarith [show (θ : ℝ) < 1 from h]⟩
    have h2 : 0 + (D - 0) * (α : ℝ) = 0 + (D - 0) * (β : ℝ) := hinj (hlt α hα) (hlt β hβ) h1
    exact Subtype.ext (by nlinarith)

theorem firstTime_pos {c : Curve} {A : Set Sph} (hA : IsClosed A) (h : c.run 0 ∉ A) :
    0 < c.firstTime A := by
  have hc : ContinuousWithinAt c.run (Icc 0 1) 0 := N1_2.continuousOn_run c 0 ⟨le_rfl, zero_le_one⟩
  have hev := hc.eventually (hA.isOpen_compl.mem_nhds h)
  obtain ⟨δ, hδ, hδA⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  refine (lt_min hδ one_pos).trans_le (le_csInf (insert_nonempty _ _) ?_)
  rintro t (rfl | ⟨ht, htA⟩)
  · exact min_le_right _ _
  · by_contra! hlt
    refine hδA ?_ ht htA
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact hlt.trans_le (min_le_left _ _)

/-- The second path follows the first one from the beginning. -/
def Starts (Φ Γ : SphereMap) (r l u : ℝ) (c d : Curve) : Prop :=
  ∀ d', 0 < d' → d' < 1 →
    (∀ τ ∈ Icc 0 d', ∃ z ∈ slitDisc r l u, 0 ≤ z.im ∧ c.run τ = Φ (pt z)) →
    ∀ s ∈ Ico 0 d', SameTo Φ Γ (pt '' cdisk r) c d s

end IGBlueprint.Lib.N62_4Cor
