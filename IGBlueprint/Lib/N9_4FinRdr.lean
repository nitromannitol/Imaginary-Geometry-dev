import IGBlueprint.Lib.N9_4FinBtw
import IGBlueprint.Lib.N8_1FinWeak

/-!
# Node 9.4: the redraw is continuous in the two shields

`btw_lim`: when middle paths and their shields converge, suitable charts of the regions between the
shields converge. `redraw_lim`: the laws of the redrawn paths converge weakly.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N8_1Fin (fold fold_mem continuous_fold fold_eq CC)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- `kap` on the whole sphere. -/
theorem kfold_cont : ContinuousOn (fun y : ℂ × Sph => kap y.1 (fold y.2)) ({ω : ℂ | 0 < ω.im} ×ˢ univ) :=
  kap_joint.comp (continuousOn_fst.prodMk (continuous_fold.comp_continuousOn continuousOn_snd))
    fun y hy => ⟨hy.1, fold_mem y.2⟩

theorem kfold_cont' {w : ℂ} (hw : 0 < w.im) : Continuous fun p : Sph => kap w (fold p) :=
  continuousOn_univ.1 (kfold_cont.comp (f := fun p : Sph => (w, p)) (by fun_prop) fun _ _ => ⟨hw, mem_univ _⟩)

/-- The time of a circle point on its half circle. -/
def tt (u : Circle) : unitInterval := ⟨(1 - (u : ℂ).re) / 2, by
  have h1 : |(u : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe u).le
  constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]⟩

theorem tt_cont : Continuous tt :=
  Continuous.subtype_mk (by fun_prop) _

theorem circ_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h1 : ‖(u : ℂ)‖ ^ 2 = 1 := by rw [Circle.norm_coe, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at h1
  linarith

/-- The loop that runs along `ρ` on the upper half circle and along `ℓ` on the lower one. -/
def loopC (w : ℂ) (hw : 0 < w.im) (ℓ ρ : RawCurve) (h0 : ℓ 0 = ρ 0) (h1 : ℓ 1 = ρ 1) : C(Circle, ℂ) where
  toFun u := if 0 ≤ (u : ℂ).im then kap w (fold (ρ (tt u))) else kap w (fold (ℓ (tt u)))
  continuous_toFun := by
    refine Continuous.if_le ((kfold_cont' hw).comp (ρ.continuous.comp tt_cont))
      ((kfold_cont' hw).comp (ℓ.continuous.comp tt_cont)) continuous_const
      (by fun_prop) fun u hu => ?_
    have h2 := circ_sq u
    rw [← hu] at h2
    have h3 : (u : ℂ).re = 1 ∨ (u : ℂ).re = -1 := by
      have : ((u : ℂ).re - 1) * ((u : ℂ).re + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have h4 : tt u = 0 ∨ tt u = 1 := by
      rcases h3 with h | h
      · exact Or.inl (Subtype.ext (by show (1 - (u : ℂ).re) / 2 = 0; rw [h]; norm_num))
      · exact Or.inr (Subtype.ext (by show (1 - (u : ℂ).re) / 2 = 1; rw [h]; norm_num))
    show kap w (fold (ρ (tt u))) = kap w (fold (ℓ (tt u)))
    rcases h4 with h | h <;> rw [h]
    · rw [h0]
    · rw [h1]

theorem loopC_apply (w : ℂ) (hw : 0 < w.im) (ℓ ρ : RawCurve) (h0 : ℓ 0 = ρ 0) (h1 : ℓ 1 = ρ 1) (u : Circle) :
    loopC w hw ℓ ρ h0 h1 u = if 0 ≤ (u : ℂ).im then kap w (fold (ρ (tt u))) else kap w (fold (ℓ (tt u))) :=
  rfl

/-- The point of the circle at a given time. -/
theorem exists_circ (t : unitInterval) : (∃ u : Circle, 0 ≤ (u : ℂ).im ∧ tt u = t) ∧
    ((0 : ℝ) < t → (t : ℝ) < 1 → ∃ u : Circle, (u : ℂ).im < 0 ∧ tt u = t) := by
  have h0 := t.2.1
  have h1 := t.2.2
  set x : ℝ := 1 - 2 * t
  set y : ℝ := Real.sqrt (1 - x ^ 2)
  have hx : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hy : y ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hx
  have hn : ∀ v : ℝ, v ^ 2 = 1 - x ^ 2 → (⟨x, v⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := fun v hv => by
    rw [Submonoid.unitSphere, Submonoid.mem_mk]
    show (⟨x, v⟩ : ℂ) ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply]
    simp only
    linarith
  refine ⟨⟨⟨⟨x, y⟩, hn y hy⟩, Real.sqrt_nonneg _, Subtype.ext ?_⟩, fun h2 h3 =>
    ⟨⟨⟨x, -y⟩, hn (-y) (by rw [neg_sq]; exact hy)⟩, ?_, Subtype.ext ?_⟩⟩
  · show (1 - x) / 2 = _; simp only [x]; ring
  · show -y < 0
    have : 0 < y := Real.sqrt_pos.2 (by nlinarith)
    linarith
  · show (1 - x) / 2 = _; simp only [x]; ring

theorem loopC_range {w : ℂ} (hw : 0 < w.im) {ℓ ρ : RawCurve} (h0 : ℓ 0 = ρ 0) (h1 : ℓ 1 = ρ 1)
    (hℓ : ∀ t, ℓ t ∈ closure half) (hρ : ∀ t, ρ t ∈ closure half) :
    range (loopC w hw ℓ ρ h0 h1) = kap w '' (range ℓ ∪ range ρ) := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    rw [loopC_apply]
    split_ifs
    · exact ⟨_, Or.inr ⟨tt u, rfl⟩, by rw [fold_eq (hρ _)]⟩
    · exact ⟨_, Or.inl ⟨tt u, rfl⟩, by rw [fold_eq (hℓ _)]⟩
  · have hu : ∀ t, kap w (ρ t) ∈ range (loopC w hw ℓ ρ h0 h1) := fun t => by
      obtain ⟨u, h2, rfl⟩ := (exists_circ t).1
      exact ⟨u, by rw [loopC_apply, ite_eq_left h2, fold_eq (hρ _)]⟩
    rintro ⟨_, ⟨t, rfl⟩ | ⟨t, rfl⟩, rfl⟩
    · rcases t.2.1.eq_or_lt with h | h
      · have : t = 0 := Subtype.ext h.symm
        rw [this, h0]; exact hu 0
      rcases t.2.2.eq_or_lt with h' | h'
      · have : t = 1 := Subtype.ext h'
        rw [this, h1]; exact hu 1
      obtain ⟨u, h2, rfl⟩ := (exists_circ t).2 h h'
      exact ⟨u, by rw [loopC_apply, ite_eq_right (not_le.2 h2), fold_eq (hℓ _)]⟩
    · exact hu t

theorem loopC_inj {w : ℂ} (hw : 0 < w.im) {ℓ ρ : RawCurve} (h0 : ℓ 0 = ρ 0) (h1 : ℓ 1 = ρ 1)
    (hℓ : ∀ t, ℓ t ∈ closure half) (hρ : ∀ t, ρ t ∈ closure half) (hiℓ : Function.Injective ℓ)
    (hiρ : Function.Injective ρ) (hm : ∀ s t, ℓ s = ρ t → s = 0 ∨ s = 1) :
    Function.Injective (loopC w hw ℓ ρ h0 h1) := by
  have key : ∀ {u v : Circle}, tt u = tt v → (0 ≤ (u : ℂ).im ↔ 0 ≤ (v : ℂ).im) → u = v := by
    intro u v h h2
    have h3 : (u : ℂ).re = (v : ℂ).re := by
      have : (1 - (u : ℂ).re) / 2 = (1 - (v : ℂ).re) / 2 := congrArg Subtype.val h
      linarith
    have h4 := circ_sq u
    have h5 := circ_sq v
    rw [h3] at h4
    refine Circle.ext (Complex.ext h3 ?_)
    have h6 : ((u : ℂ).im - (v : ℂ).im) * ((u : ℂ).im + (v : ℂ).im) = 0 := by linarith
    rcases mul_eq_zero.1 h6 with h7 | h7
    · linarith
    · by_cases h8 : 0 ≤ (u : ℂ).im
      · linarith [h2.1 h8]
      · have h9 := mt h2.2 h8
        push Not at h8 h9
        linarith
  have low : ∀ {u : Circle}, ¬ 0 ≤ (u : ℂ).im → tt u ≠ 0 ∧ tt u ≠ 1 := by
    intro u hu
    push Not at hu
    have h4 := circ_sq u
    have h5 : 0 < (u : ℂ).im ^ 2 := by nlinarith
    constructor <;> intro h <;> have h6 := congrArg Subtype.val h
    · change (1 - (u : ℂ).re) / 2 = 0 at h6
      have : (u : ℂ).re = 1 := by linarith
      rw [this] at h4; linarith
    · change (1 - (u : ℂ).re) / 2 = 1 at h6
      have : (u : ℂ).re = -1 := by linarith
      rw [this] at h4; linarith
  intro u v huv
  rw [loopC_apply, loopC_apply] at huv
  split_ifs at huv with a b b
  · rw [fold_eq (hρ _), fold_eq (hρ _)] at huv
    exact key (hiρ (kap_inj hw (hρ _) (hρ _) huv)) (iff_of_true a b)
  · rw [fold_eq (hρ _), fold_eq (hℓ _)] at huv
    have := hm _ _ (kap_inj hw (hρ _) (hℓ _) huv).symm
    rcases this with h | h
    · exact absurd h (low b).1
    · exact absurd h (low b).2
  · rw [fold_eq (hℓ _), fold_eq (hρ _)] at huv
    have := hm _ _ (kap_inj hw (hℓ _) (hρ _) huv)
    rcases this with h | h
    · exact absurd h (low a).1
    · exact absurd h (low a).2
  · rw [fold_eq (hℓ _), fold_eq (hℓ _)] at huv
    exact key (hiℓ (kap_inj hw (hℓ _) (hℓ _) huv)) (iff_of_false a b)

theorem loopC_lim {w : ℕ → ℂ} {w' : ℂ} (hw : ∀ n, 0 < (w n).im) (hw' : 0 < w'.im)
    (hwl : Tendsto w atTop (𝓝 w')) {ℓ ρ : ℕ → RawCurve} {ℓ' ρ' : RawCurve} (h0 : ∀ n, ℓ n 0 = ρ n 0)
    (h1 : ∀ n, ℓ n 1 = ρ n 1) (h0' : ℓ' 0 = ρ' 0) (h1' : ℓ' 1 = ρ' 1)
    (hℓ : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, dist (ℓ n t) (ℓ' t) < ε)
    (hρ : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, dist (ρ n t) (ρ' t) < ε) :
    Tendsto (fun n => loopC (w n) (hw n) (ℓ n) (ρ n) (h0 n) (h1 n)) atTop
      (𝓝 (loopC w' hw' ℓ' ρ' h0' h1')) := by
  obtain ⟨r, hr, hrs⟩ : ∃ r > 0, closedBall w' r ⊆ {ω : ℂ | 0 < ω.im} :=
    Metric.nhds_basis_closedBall.mem_iff.1
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw')
  have hu := ((isCompact_closedBall w' r).prod (isCompact_univ (X := Sph))).uniformContinuousOn_of_continuous
    (kfold_cont.mono (prod_mono hrs subset_rfl))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.1 hwl (min δ r) (by positivity), hℓ δ hδ, hρ δ hδ] with n a b c
  have a1 : w n ∈ closedBall w' r := (a.le.trans (min_le_right _ _))
  have a2 : w' ∈ closedBall w' r := mem_closedBall_self hr.le
  have key : ∀ p q : Sph, dist p q < δ → dist (kap (w n) (fold p)) (kap w' (fold q)) < ε / 2 :=
    fun p q hpq => h (w n, p) ⟨a1, mem_univ _⟩ (w', q) ⟨a2, mem_univ _⟩
      (max_lt (a.trans_le (min_le_left _ _)) hpq)
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun u => ?_) (half_lt_self hε)
  rw [loopC_apply, loopC_apply]
  split_ifs
  · exact (key _ _ (c _)).le
  · exact (key _ _ (b _)).le

/-- Close representatives of converging curves. -/
theorem rep_close {c : ℕ → Curve} {a : Curve} (h : Tendsto c atTop (𝓝 a)) :
    ∃ e : ℕ → unitInterval ≃o unitInterval, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t,
      dist ((c n).rep (e n t)) (a.rep t) < ε := by
  have h1 : ∀ n, ∃ e : unitInterval ≃o unitInterval, CurveBorel.mc a.rep (c n).rep e <
      dist a (c n) + 1 / ((n : ℝ) + 1) := fun n => by
    refine CurveBorel.exists_mc_lt ?_
    rw [← CurveBorel.dist_ofRaw, N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep]
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose e he using h1
  refine ⟨e, fun ε hε => ?_⟩
  have h2 : Tendsto (fun n : ℕ => dist a (c n) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 + 0)) :=
    ((tendsto_iff_dist_tendsto_zero.1 h).congr fun n => dist_comm _ _).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds hε)] with n hn t
  rw [dist_comm]
  exact (CurveBorel.dist_le_sdist _ _).trans_lt
    ((CurveBorel.le_mc a.rep (c n).rep (e n) t).trans_lt ((he n).trans hn))

end IGBlueprint.Lib.N9_4Fin
