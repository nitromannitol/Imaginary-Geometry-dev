import IGBlueprint.Lib.N27_1FinTps
import IGBlueprint.Lib.N27_1FinZ
import IGBlueprint.Lib.N27_1FinOpn
import IGBlueprint.Lib.N27_1FinComp
import IGBlueprint.Lib.N27_1FinTra

/-!
# Node 27.1: the landing for one record

`RecLaw`: the conditional law of the rays and the field given a stopped record. `Wall`: the wall seen
through the corridor has the wanted winding number. `RecLaw.pos`: then the ray lands on the bottom
line with the wanted height with positive conditional probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N28_2Fin

local notation "V₀" => around hWin Complex.I

theorem points_V₀ : points V₀ = {z | -1 < z.im} := by ext w; exact mem_V₀

theorem adm_V₀ : LQGMetric.ZBAdmissible V₀ :=
  N30_2Around.zbAdmissible_translate (U := hWin) (V := V₀) Complex.I
    (LQGMetric.zbAdmissible_of_subset_H subset_rfl)
    (by ext w; exact N30_1SelectedCut.mem_around_iff)

/-- The wall is seen with winding number `n` at the first stop of the record. -/
def Wall (d : Side) (n : ℤ) (E : PlaneRay) (ρ s : ℝ) : Prop :=
  ∃ (o : Opening) (G k₀ Q : ℂ → ℂ) (δ : ℝ) (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (c : ℝ), o.a = E.lifted ρ s ∧ o.valid ∧
    o.unforced ∧ 0 < c ∧ Clear o.word c ∧ Corr (E.trace s) o d.sign G k₀ Q δ ∧
    Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃ ∧ ∀ x ∈ Ioo (d.sign - δ) (d.sign + δ),
      Tendsto (aC (E.trace s) ℓ₁ ℓ₂ ℓ₃) (𝓝[H] (x : ℂ)) (𝓝 (n * fullTurn))

theorem Corr.exists_eps {K : Set ℂ} {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} (C : Corr K o s G k₀ Q δ)
    {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) :
    ∃ ε > 0, ε ≤ 1 / 2 ∧ ∀ x : ℝ, |x - s| < ε → x ∈ Ioo (s - δ) (s + δ) ∧ (Q x).re ∈ J ∧ |(Q x).re| < 2 := by
  have hδ := C.chart.pos
  have h1 : ContinuousAt (fun x : ℝ => (Q x).re) s := by
    have h2 : ContinuousAt Q (s : ℂ) := C.flat1.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
    exact Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ)) (g := Q) h2 Complex.continuous_ofReal.continuousAt)
  have h3 : (Q s).re = 0 := by rw [C.Qs]; rfl
  rw [ContinuousAt, h3] at h1
  have h4 : ∀ᶠ y : ℝ in 𝓝 0, y ∈ J ∧ |y| < 2 := by
    have h5 := (continuous_abs (G := ℝ)).tendsto 0
    rw [abs_zero] at h5
    filter_upwards [hJ.mem_nhds h0, h5.eventually (gt_mem_nhds (show (0 : ℝ) < 2 by norm_num))] with y h6 h7
    exact ⟨h6, h7⟩
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually h4)
  refine ⟨min ε (min δ (1 / 2)), lt_min hε (lt_min hδ (by norm_num)), (min_le_right _ _).trans (min_le_right _ _),
    fun x hx => ⟨?_, h5 x (mem_ball_iff_norm.2 (hx.trans_le (min_le_left _ _)))⟩⟩
  have h6 := abs_lt.1 (hx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  exact ⟨by linarith [h6.1], by linarith [h6.2]⟩

variable {K : Set ℂ} {o : Opening} {G k₀ Q G₂ k₂ : ℂ → ℂ} {δ δ₂ dd r : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} {γ : Ray}

/-- **From the matched curve to the landing**, for one ray. -/
theorem landed_of_curve (h : Fine V₀ γ) {k : ℝ} {d : Side} {E : PlaneRay} {τ : ℝ} {n₀ : ℕ}
    (hE : (γ n₀).absolute τ = E) (C : Corr (E.trace τ) o d.sign G k₀ Q δ) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃)
    (hw : ∀ x ∈ Ioo (d.sign - δ) (d.sign + δ),
      Tendsto (aC (E.trace τ) ℓ₁ ℓ₂ ℓ₃) (𝓝[H] (x : ℂ)) (𝓝 (d.sign * fullTurn)))
    (ho : o.a.w = -E.U τ) (hKs : E.trace τ ⊆ closedBall 0 (1 / 2)) (hτ : τ < Ray.endTime V₀ γ n₀)
    (R : Rig (E.trace τ) o d.sign G k₀ Q δ G₂ k₂ δ₂ dd) (hG₂ : G₂ '' H ⊆ H)
    (hxv : ∀ v ∈ S0 δ₂, ∀ x : ℝ, 1 / 2 ≤ |x| → hat G₂ k₂ v ≠ x) {ι : ℕ → ℕ} (hι : ∀ n, n₀ ≤ ι n)
    (hmaps : ∀ n, MapsTo (localCoord (E.inv τ) ∘ o.f) (closure (points (nst G k₀ G₂ k₂ dd n).outer.inside))
      (points (exhauster V₀ (ι n)))) {w : Word} (hwr : w.ready) {J : Set ℝ}
    {c : Curve} (hs : c.Simple) (h0 : c.start = pt 0) {t x : ℝ} (ht : t ∈ Ioc 0 1) (hx : |x - d.sign| ≤ 1 / 2)
    (hxδ : x ∈ Ioo (d.sign - δ) (d.sign + δ)) (hxJ : (Q x).re ∈ J) (hx2 : |(Q x).re| < 2)
    (hct : c.run t = pt x) (hcH : ∀ u ∈ Ioo 0 t, ∃ z ∈ G₂ '' H, c.run u = pt z)
    (hedge : ∀ n, o.toEdge (nst G k₀ G₂ k₂ dd n) ((γ (ι n)).inward τ) =
      (lch w G k₀ δ ℓ₃).segment (nst G k₀ G₂ k₂ dd n) c) : Lands k d J γ := by
  have htr : (γ n₀).trace τ = E.trace τ := by
    rw [← hE]
    show insert 0 _ = insert 0 _
    congr 1
    refine image_congr fun u hu => ?_
    show _ = (γ n₀).η (min τ u)
    rw [min_eq_right (mem_Iic.1 hu)]
  have hinv : (γ n₀).inv τ = E.inv τ := by unfold PlaneRay.inv; rw [htr]
  have hU : (γ n₀).U τ = E.U τ := by rw [← hE]; show _ = (γ n₀).U (min τ τ); rw [min_self]
  obtain ⟨P, hF⟩ := exists_tips h.walks C htr (ho.trans (by rw [hU])) hKs hτ hι (fun n => by rw [hinv]; exact hmaps n)
  have hxa : 1 / 2 ≤ |x| := by
    have h1 : |d.sign| = 1 := by rcases sign_cases d with h | h <;> rw [h] <;> norm_num
    have h2 := abs_sub_abs_le_abs_sub d.sign x
    rw [abs_sub_comm] at h2
    linarith
  obtain ⟨e, he, hlt, hup, q, hqc, hqi, hq0, hqe, hqH, htip⟩ := R.track L hwr P hs h0 ht hcH hct
    (fun v hv => hxv v hv x hxa) hedge
  have hb : ∀ n, ∀ u : ℝ, 0 ≤ u → u ≤ o.exitClock (nst G k₀ G₂ k₂ dd n) ((γ (ι n)).inward τ) →
      u.toNNReal ≤ (Ray.endTime V₀ γ (ι n) - τ).toNNReal ∧ τ + u < Ray.endTime V₀ γ (ι n) := fun n u hu0 hu => by
    have h1 := (R.clock P n).2.1
    have h2 : (o.exitClock (nst G k₀ G₂ k₂ dd n) ((γ (ι n)).inward τ) : ℝ) < Ray.endTime V₀ γ (ι n) - τ := by
      have h3 : (o.exitClock (nst G k₀ G₂ k₂ dd n) ((γ (ι n)).inward τ) : ℝ) <
          ((Ray.endTime V₀ γ (ι n) - τ).toNNReal : ℝ) := by exact_mod_cast h1
      rwa [Real.coe_toNNReal _ (sub_nonneg.2 (hτ.le.trans (h.walks.past (hι n)).1))] at h3
    exact ⟨Real.toNNReal_le_toNNReal (hu.trans h2.le), by linarith⟩
  have hxs : 0 < d.sign * x := by
    rcases sign_cases d with h | h <;> rw [h] at hx ⊢ <;> linarith [(abs_le.1 hx).1, (abs_le.1 hx).2]
  have Rn : Run γ τ n₀ o d.sign G k₀ Q δ ℓ₁ ℓ₂ ℓ₃ :=
    ⟨h, hτ.le, htr ▸ C, L, ho.trans (by rw [hU]), htr ▸ hKs⟩
  refine Rn.landed rfl (by rw [htr]; exact hw) he hxδ hxs hqc hqi hq0 hqe
    (fun u hu => hG₂ (hqH u hu)) (fun u hu => ?_) (fun u hu => ?_) hxJ hx2
  · rcases lt_or_ge u 0 with h1 | h1
    · exact low_alive (N25_6Fin.endTime_alive n₀) (mem_Iic.2 (by linarith [hτ]))
    · obtain ⟨n, hn⟩ := hup u hu
      exact low_alive (N25_6Fin.endTime_alive (ι n)) (mem_Iic.2 (hb n u h1 hn.le).2.le)
  · obtain ⟨n, hn⟩ := hup u hu.2
    have h1 := hb n u hu.1.le hn.le
    rw [(h.walks.read h1.2.le).2]
    have h2 := hF n _ h1.1
    rw [Real.coe_toNNReal _ hu.1.le] at h2
    rw [← h2, htip n u ⟨hu.1.le, hn.le⟩, htr, hat_up (hG₂ (hqH u hu))]
    rfl

end IGBlueprint.Lib.N27_1Fin
