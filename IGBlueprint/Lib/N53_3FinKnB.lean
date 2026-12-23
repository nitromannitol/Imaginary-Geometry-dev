import IGBlueprint.Lib.N46_2FinLocG
import IGBlueprint.Lib.N28_4FinDimD
import IGBlueprint.Lib.N53_1FinArm

/-!
# Node 53.3: the arms are thin

`arm_dim`: at almost every field the points of all arms from a given label, in all sections, have dimension at most `1 + q/8`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N46_2Fin (start_shift)

/-- A version of the graph whose rays are all thin. -/
theorem thin_version {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) :
    ∃ F', PlaneVersion (sd k) F' ∧ ∀ x, dimH (range (F' x).η) ≤ ENNReal.ofReal (1 + k / 8) := by
  have hp := good hk
  have h1 : ∀ᵐ e ∂(sd k).rayLaw, dimH (range e.η) ≤ ENNReal.ofReal (1 + k / 8) := ae_dimH_range hp hk.2
  set S := (toMeasurable (sd k).rayLaw {e : PlaneRay | dimH (range e.η) ≤ ENNReal.ofReal (1 + k / 8)}ᶜ)ᶜ with hS
  have hSm : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hS1 : ∀ᵐ e ∂(sd k).rayLaw, e ∈ S := by
    rw [ae_iff]
    have e1 : {e | e ∉ S} = toMeasurable (sd k).rayLaw {e : PlaneRay | dimH (range e.η) ≤ ENNReal.ofReal (1 + k / 8)}ᶜ := by
      ext e; simp [hS]
    rw [e1, measure_toMeasurable]
    exact ae_iff.1 h1
  have hS2 : ∀ e ∈ S, dimH (range e.η) ≤ ENNReal.ofReal (1 + k / 8) := fun e he => by
    by_contra h2
    exact he (subset_toMeasurable _ _ h2)
  have hS3 : ∀ᵐ x ∂entrance (sd k), x.1 ∈ S := by
    rw [← IGBlueprint.Lib.N24_5.Closed.map_fst_entrance hp] at hS1
    exact ae_of_ae_map measurable_fst.aemeasurable hS1
  classical
  refine ⟨fun x => if F x ∈ S then F x else ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩, ⟨Measurable.ite (hF.1 hSm) hF.1 measurable_const, ?_⟩, fun x => ?_⟩
  · filter_upwards [hF.2, hS3] with x h2 h3
    rw [h2, if_pos h3]
  · dsimp only
    split_ifs with h
    · exact hS2 _ h
    · show dimH (range fun _ : ℝ => (0 : ℂ)) ≤ _
      rw [range_const, dimH_singleton]; exact zero_le

theorem dim_ln {k : ℝ} {F : WPField (sd k).r → PlaneRay} {D : ℝ≥0∞} (hF : ∀ x, dimH (range (F x).η) ≤ D) (φ : ℝ) (z : ℂ) (g : PlaneField) :
    dimH (range (ln F φ z g)) ≤ D := by
  have e : range (ln F φ z g) = (fun w => w + z) '' range (ray F φ z g).η := by
    rw [← range_comp]; rfl
  rw [e]
  exact ((LipschitzWith.of_dist_le_mul (K := 1) fun a b => by simp).dimH_image_le _).trans (hF _)

/-- A path which locally stays in thin sets is thin. -/
theorem dim_local {f : ℝ → ℂ} {D : ℝ≥0∞} (h : ∀ t > 0, ∃ U ∈ 𝓝 t, dimH (f '' U) ≤ D) (h0 : ∀ t ≤ 0, f t = f 0) : dimH (range f) ≤ D := by
  choose! U hU hD using h
  obtain ⟨T, hT, hTc, hc⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := Ioi (0 : ℝ)) (f := U) fun t ht => mem_nhdsWithin_of_mem_nhds (hU t ht)
  have h1 : range f ⊆ {f 0} ∪ ⋃ t ∈ T, f '' U t := by
    rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact .inl (h0 t ht)
    · obtain ⟨s, hs, hts⟩ := mem_iUnion₂.1 (hc ht)
      exact .inr (mem_iUnion₂.2 ⟨s, hs, t, hts, rfl⟩)
  refine (dimH_mono h1).trans ?_
  rw [dimH_union, dimH_singleton, dimH_bUnion hTc]
  exact max_le zero_le (iSup₂_le fun t ht => hD t (hT ht))

/-- **The rays of all sheets from one point are thin.** -/
theorem off_dim (p : Seed) (hp : p.good) (hk : p.q < 4) (u : ℂ) (v : ℝ) :
    ∀ᵐ g ∂wpField p.r, ∀ m : ℤ, dimH (range (offGraph (.plane p.r) p (deck m u) v g.rep).pos) ≤ ENNReal.ofReal (1 + p.q / 8) := by
  have hf := flowing_of hp hk
  have hr := N21_2.seed_r_pos hp
  obtain ⟨hG, ⟨F₀, hF₀⟩, -⟩ := graph28_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hf
  obtain ⟨F, hF, hd⟩ := thin_version hf hF₀
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hk
  have h1 := ae_gh frozen27_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hp hf (fits_conic hp) hG hF (v / (sd p.q).σ) (Complex.exp u)
  have h2 := fun m : ℤ => (part_one frozen27_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hp hk (fits_conic hp) (u := deck m u) v
    trivial).2
  rw [N28_3.plane_background_law hp] at h1
  simp only [N28_3.plane_background_law hp] at h2
  filter_upwards [ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable h1,
    ae_all_iff.2 fun m => ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable (h2 m)] with g g1 g2 m
  obtain ⟨g3, -⟩ := g2 m
  refine dim_local (fun t ht => ?_) fun t ht => ?_
  · have hw : Complex.exp (deck m u) = Complex.exp u := by
      show Complex.exp (u + _) = _
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨m, by unfold fullTurn; push_cast; ring⟩
    obtain ⟨L, g', j, s, s', -, -, -, -, -, -, -, ε, hε, σ, -, hσ⟩ := fl_of_cont (div_mul_cancel₀ v hσ) g1 g3 ht
    refine ⟨Icc (t - ε) (t + ε), Icc_mem_nhds (by linarith) (by linarith), (dimH_mono ?_).trans (dim_ln hd (v / (sd p.q).σ) (rs j) g')⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨σ x, hσ.pos x hx⟩
  · show Complex.exp _ = Complex.exp _
    rw [g3.1.2.1 t ht, g3.1.2.1 0 le_rfl]

/-- **The arms from a label are thin**, in all sections. -/
theorem arm_dim {K : ℝ} {p : Seed} (hp : p.sector K) (hr : 0 < p.r) (hk : p.q < 4) (v : ℂ) : ∀ᵐ g ∂wpField p.r, ∀ n j : ℤ,
    dimH (range (regularArms p (shift g.rep (n * p.r)) (deck j v.log)).1.pos ∪ range (regularArms p (shift g.rep (n * p.r)) (deck j v.log)).2.pos) ≤
      ENNReal.ofReal (1 + p.q / 8) := by
  have h (α : ℝ) := ae_all_iff.2 fun j : ℤ => off_dim p hp.2.2.1 hk (deck j v.log) α
  filter_upwards [h (period p.q/4), h (3*period p.q/4)] with g g1 g2 n j
  rw [dimH_union]
  refine max_le ?_ ?_
  · show dimH (range (regularStart p _ _ _).pos) ≤ _
    rw [start_shift hr, N46_2Fin.translated_pos]
    exact g1 j (-n)
  · show dimH (range (regularStart p _ _ _).pos) ≤ _
    rw [start_shift hr, N46_2Fin.translated_pos]
    exact g2 j (-n)

end IGBlueprint.Lib.N53_3Fin
