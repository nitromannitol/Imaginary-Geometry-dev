import IGBlueprint.Lib.N28_4FinFld
import IGBlueprint.Lib.N28_4FinFresh
import IGBlueprint.Lib.N24_5Closed

/-!
# Node 28.4: the plane rays as a function of the seed and the field

`measurable_nf_joint`: the field seen from `z` is measurable in the pair. `ln_dil`: a dilation of the
field dilates the rays of all seeds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- Translation of a fixed test is continuous in the translation. -/
theorem continuous_bk (φ : PlaneTest) : Continuous fun z : ℂ => bk z (maps_top z) φ := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let S := Metric.closedBall x₀ 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ y : ℂ, R < ‖y‖ → φ y = 0 := by
    obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
    refine ⟨R, fun y hy => ?_⟩
    by_contra hne
    have := hR (subset_tsupport (φ : ℂ → ℝ) hne)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  let K : Compacts ℂ := ⟨Metric.closedBall 0 (|R| + ‖x₀‖ + 1), isCompact_closedBall _ _⟩
  have hs : ∀ x : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => φ (y + -(x : ℂ)) :=
    fun x => φ.contDiff.comp (contDiff_id.add contDiff_const)
  have hK : ∀ x : S, ∀ y ∉ (K : Set ℂ), φ (y + -(x : ℂ)) = 0 := by
    intro x y hy
    apply hR
    have hx : ‖(x : ℂ) - x₀‖ ≤ 1 := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 x.2
    have hy' : |R| + ‖x₀‖ + 1 < ‖y‖ := by
      have : y ∉ Metric.closedBall (0 : ℂ) (|R| + ‖x₀‖ + 1) := hy
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at this
      exact this
    have h1 : ‖y‖ ≤ ‖y + -(x : ℂ)‖ + ‖(x : ℂ) - x₀‖ + ‖x₀‖ := by
      calc ‖y‖ = ‖(y + -(x : ℂ)) + ((x : ℂ) - x₀) + x₀‖ := by ring_nf
        _ ≤ _ := norm_add₃_le
    linarith [le_abs_self R]
  have hD : ∀ i : ℕ, Continuous fun p : S × ℂ =>
      iteratedFDeriv ℝ i (fun y => φ (y + -(p.1 : ℂ))) p.2 := by
    intro i
    simp_rw [iteratedFDeriv_comp_add_right]
    exact (φ.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_snd.add (continuous_subtype_val.comp continuous_fst).neg)
  have hc := LQGMetric.continuous_testFamK K (fun (x : S) y => φ (y + -(x : ℂ))) hs hK hD
  have hKT : (K : Set ℂ) ⊆ ((⊤ : Window) : Set ℂ) := fun _ _ => trivial
  have e : (fun x : S => bk (x : ℂ) (maps_top x) φ) =
      TestFunction.ofSupportedInCLM ℝ hKT ∘ LQGMetric.testFamK K _ hs hK := by
    funext x
    ext y
    show φ (y - x) = φ (y + -(x : ℂ))
    rw [sub_eq_add_neg]
  have h2 : Continuous fun x : S => bk (x : ℂ) (maps_top x) φ := by
    rw [e]; exact (TestFunction.ofSupportedInCLM ℝ hKT).continuous.comp hc
  exact (continuousOn_iff_continuous_domRestrict.2 h2).continuousAt
    (Metric.closedBall_mem_nhds _ one_pos)

theorem measurable_nf_joint (r c : ℝ) :
    Measurable fun p : ℂ × PlaneField => nf r p.1 c p.2 := by
  refine (N21_2.measurable_reduce r).comp (N25_2.measurable_fld_iff.2 fun φ => ?_)
  simp only [moveField_apply (maps_top _)]
  refine Measurable.add_const ?_ _
  exact measurable_uncurry_of_continuous_of_measurable
    (u := fun (z : ℂ) (h : PlaneField) => h (bk z (maps_top z) φ))
    (fun h => (map_continuous h).comp (continuous_bk φ)) fun z => N25_2.measurable_eval _

/-! ### Dilation -/

variable {k d : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- The dilated field. -/
def dil (k d : ℝ) (H : WPField (sd k).r) : WPField (sd k).r :=
  H.inChart ⊤ (fun z => (Real.exp d : ℂ) * z) (fun _ => -(sd k).b * d)

theorem exp_ne (d : ℝ) : (Real.exp d : ℂ) ≠ 0 := by
  exact_mod_cast (Real.exp_pos d).ne'

theorem dil_law (hk : flowing k) (d : ℝ) :
    MeasurePreserving (dil k d) (wpField (sd k).r) (wpField (sd k).r) :=
  N24_4.scale_preserving (exp_ne d) _ (N21_2.seed_r_pos (good hk))

theorem ae_dil (hk : flowing k) (hF : PlaneVersion (sd k) F) (d : ℝ) :
    ∀ᵐ H ∂wpField (sd k).r, F (dil k d H) = (F H).viewedAt d := by
  have h1 := N24_5.Closed.stationary (good hk) d
  have h2 : ∀ᵐ y ∂entrance (sd k), F (dil k d y.2) = (F y.2).viewedAt d := by
    filter_upwards [hF.2, h1.quasiMeasurePreserving.ae hF.2] with y h3 h4
    rw [h3]; exact h4
  rw [← graph_entrance (good hk) hF] at h2
  exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable h2

theorem rep_reduce_ex {r : ℝ} (hr : 0 < r) (g : PlaneField) :
    ∃ m : ℤ, (reduceField r g).rep = shift g (m * r) := by
  refine ⟨-⌊g (unitTest ⊤) / r⌋, ?_⟩
  rw [N21_2.rep_reduce hr, N21_2.canon]

/-- The dilated plane field. -/
def dilP (k d : ℝ) (h : PlaneField) : PlaneField := (dil k d (reduceField (sd k).r h)).rep

theorem nf_dilP (hk : flowing k) (d : ℝ) (z : ℂ) (c : ℝ) (h : PlaneField) :
    nf (sd k).r z c (dilP k d h) = dil k d (nf (sd k).r (Real.exp d * z) c h) := by
  have hr := N21_2.seed_r_pos (good hk)
  set r := (sd k).r
  set a : ℂ := (Real.exp d : ℂ) with ha0
  have ha : a ≠ 0 := exp_ne d
  -- representatives of both fields
  obtain ⟨m, hm⟩ : ∃ m : ℤ, dilP k d h =
      shift (pullAdd ⊤ (fun z => a * z) (fun _ => -(sd k).b * d) h) (m * r) := by
    obtain ⟨m₁, h1⟩ := rep_reduce_ex hr h
    obtain ⟨m₂, h2⟩ := rep_reduce_ex hr
      (pullAdd ⊤ (fun z => a * z) (fun _ => -(sd k).b * d) (reduceField r h).rep)
    refine ⟨m₁ + m₂, ?_⟩
    show (reduceField r (pullAdd ⊤ (fun z => a * z) (fun _ => -(sd k).b * d)
      (reduceField r h).rep)).rep = _
    rw [h2, h1]
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, N24_5.pullAdd_scale_apply ha, N25_2Pin.shift_apply,
      N25_2Pin.shift_apply, N24_5.pullAdd_scale_apply ha, N24_5.mass_push ha]
    push_cast; ring
  obtain ⟨m', hm'⟩ := rep_nf hr (a * z) c h
  rw [hm]
  show _ = reduceField r (pullAdd ⊤ (fun z => a * z) (fun _ => -(sd k).b * d) (nf r (a * z) c h).rep)
  rw [hm']
  have e1 : moveField (⊤ : Window) z c (shift (pullAdd ⊤ (fun z => a * z) (fun _ => -(sd k).b * d) h)
        (m * r)) =
      shift (moveField ⊤ z c (pullAdd ⊤ (fun z => a * z) (fun _ => -(sd k).b * d) h)) (m * r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, moveField_apply (maps_top z), moveField_apply (maps_top z),
      N25_2Pin.shift_apply, mass_bk]
    ring
  have e2 : pullAdd ⊤ (fun z => a * z) (fun _ => -(sd k).b * d)
        (shift (moveField (⊤ : Window) (a * z) c h) (m' * r)) =
      shift (moveField ⊤ z c (pullAdd ⊤ (fun z => a * z) (fun _ => -(sd k).b * d) h)) (m' * r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N24_5.pullAdd_scale_apply ha, N25_2Pin.shift_apply, N25_2Pin.shift_apply,
      moveField_apply (maps_top z), moveField_apply (maps_top (a * z)),
      N24_5.pullAdd_scale_apply ha, N24_5.mass_push ha, mass_bk]
    have : bk (a * z) (maps_top (a * z)) (N24_5.push ha φ) = N24_5.push ha (bk z (maps_top z) φ) := by
      ext w
      rw [bk_apply, N24_5.push_apply, N24_5.push_apply, bk_apply]
      congr 2
      field_simp
    rw [this]; ring
  rw [e2]
  show reduceField r _ = _
  rw [e1, reduce_shift_int, reduce_shift_int]

theorem dilP_law (hk : flowing k) (d : ℝ) :
    MeasurePreserving (dilP k d) (plaw (sd k)) (plaw (sd k)) := by
  have hr := N21_2.seed_r_pos (good hk)
  have hm := N21_2.measurable_rep hr
  have h0 := N28_3.plane_background_law (good hk)
  have h1 : MeasurePreserving (reduceField (U := ⊤) (sd k).r) (plaw (sd k)) (wpField (sd k).r) := by
    refine ⟨N21_2.measurable_reduce _, ?_⟩
    have h2 : ((wpField (sd k).r).map ModField.rep).map (reduceField (U := ⊤) (sd k).r) =
        wpField (sd k).r := by
      rw [Measure.map_map (N21_2.measurable_reduce _) hm]
      have h3 : reduceField (U := ⊤) (sd k).r ∘ ModField.rep = id :=
        funext fun H => N21_2.reduce_rep hr H
      rw [h3, Measure.map_id]
    have h4 := congrArg (fun μ : Measure PlaneField => μ.map (reduceField (U := ⊤) (sd k).r)) h0
    exact h4.trans h2
  have h2 : MeasurePreserving (ModField.rep (U := ⊤) (r := (sd k).r)) (wpField (sd k).r)
      (plaw (sd k)) := ⟨hm, h0.symm⟩
  exact h2.comp ((dil_law hk d).comp h1)

/-- A dilation of the field dilates the ray of every seed. -/
theorem ln_dil (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ d : ℝ) (z : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ t, (Real.exp d : ℂ) * ln F θ z (dilP k d h) t =
      ln F θ (Real.exp d * z) h (t + d) := by
  have h1 := ae_dil hk hF d
  rw [← law_nf (good hk) (Real.exp d * z) (θ * (sd k).σ)] at h1
  filter_upwards [ae_of_ae_map (measurable_nf _ _ _).aemeasurable h1] with h h2 t
  unfold ln ray pos
  rw [nf_dilP hk, h2]
  show (Real.exp d : ℂ) * ((Real.exp (-d) : ℂ) * _ + z) = _
  rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul]

end IGBlueprint.Lib.N28_4Fin
