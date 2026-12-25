import MoT.S03F3H
import MoT.S03F1F

/-!
# F3, part I: the modes are read off from the field

`Sys.recover`: the field `∑ a_i(x) e_i(y) + X(x)` determines `X` and all `a_i`, by a Borel map.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S03F3
open S03F1

/-! ## The radial field -/

theorem loc_of_ball {f : ℂ → ℝ} (h : ∀ R : ℕ, IntegrableOn f (Metric.ball 0 R)) : LocallyIntegrable f := by
  intro z
  obtain ⟨R, hR⟩ := exists_nat_gt ‖z‖
  exact ⟨_, Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hR), h R⟩

theorem exists_rad {v : ℝ} (hv : 0 ≤ v) (U : Window) : ∃ r : C(ℝ, ℝ) → Fld U, Measurable r ∧
    ∀ᵐ X ∂radLaw v, (∀ R : ℕ, IntegrableOn (fun z : ℂ => X (Real.log ‖z‖)) (Metric.ball 0 R)) ∧
      r X = radFld U X ∧ ∀ φ : Test U, r X φ = ∫ z, X (Real.log ‖z‖) * φ z := by
  have H := gpath_rad hv
  have h1 : ∀ᵐ X ∂radLaw v, ∀ R : ℕ, IntegrableOn (fun z : ℂ => X (Real.log ‖z‖)) (Metric.ball 0 R) := by
    refine ae_all_iff.2 fun R => ?_
    have mB : MeasurableSet (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball.measurableSet
    have hb : Bdf ⊤ 1 ((R : ℝ) + 1) ((Metric.ball (0 : ℂ) R).indicator 1) := by
      refine ⟨measurable_one.indicator mB, by positivity, fun z => ?_, fun z hz => ?_, fun z hz => absurd trivial hz⟩
      · by_cases h : z ∈ Metric.ball (0 : ℂ) R
        · rw [indicator_of_mem h]; simp
        · rw [indicator_of_notMem h]; simp
      · exact indicator_of_notMem (fun h => by have := mem_ball_zero_iff.1 h; linarith) _
    filter_upwards [H.ae_int (ν := (volume : Measure ℂ)) measurable_logn hb.meas hb.log_int] with X hX
    refine (integrable_indicator_iff mB).1 (hX.congr (Eventually.of_forall fun z => ?_))
    by_cases h : z ∈ Metric.ball (0 : ℂ) R
    · simp only [indicator_of_mem h]; simp
    · simp only [indicator_of_notMem h]; simp
  obtain ⟨G, hG, mG, hGF⟩ := h1.exists_measurable_mem
  have ev : ∀ X ∈ G, ∀ φ : Test U, radFld U X φ = ∫ z, X (Real.log ‖z‖) * φ z := fun X hX φ =>
    Lib.N25_2.regular_apply ((loc_of_ball (hGF X hX)).locallyIntegrableOn _) φ
  refine ⟨G.indicator (radFld U), Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_, ?_⟩
  · have e : (fun X => G.indicator (radFld U) X φ) = G.indicator fun X => ∫ z, X (Real.log ‖z‖) * φ z := by
      funext X
      by_cases h : X ∈ G
      · rw [indicator_of_mem h, indicator_of_mem h, ev X h]
      · rw [indicator_of_notMem h, indicator_of_notMem h]; rfl
    rw [e]
    exact (GPath.meas_int measurable_logn φ.continuous.measurable).indicator mG
  · filter_upwards [hG] with X hX
    refine ⟨hGF X hX, indicator_of_mem hX _, fun φ => ?_⟩
    rw [indicator_of_mem hX, ev X hX]

theorem measurable_J {g : ℝ → ℝ} (hg : Gb g) : Measurable fun X => J X g := by
  have e : (fun X => J X g) = fun X : C(ℝ, ℝ) => ∫ r, X (Real.log r) * (r * g r) ∂radM := by
    funext X; unfold J; congr 1; funext r; ring
  rw [e]
  exact GPath.meas_int Real.measurable_log (measurable_id.mul hg.smooth.continuous.measurable)

section Series
variable {ι : Type} [Countable ι] {e : ι → ℕ × Bool} {v : ℝ} {U : Window} {K : ℂ → ℂ → ℝ}

omit [Countable ι] in
theorem Bdf.sub {M R : ℝ} {f f' : ℂ → ℝ} (h : Bdf U M R f) (h' : Bdf U M R f') (t : ℝ) :
    Bdf U (|t| * (2 * M)) R fun z => t * (f z - f' z) := by
  refine ⟨(h.meas.sub h'.meas).const_mul t, h.pos, fun z => ?_, fun z hz => by rw [h.off z hz, h'.off z hz]; ring,
    fun z hz => by rw [h.supp z hz, h'.supp z hz]; ring⟩
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  linarith [abs_sub (f z) (f' z), h.bd z, h'.bd z]

theorem conv_int {R : ℕ} {f : ℕ → ℂ → ℝ} {f0 : ℂ → ℝ} (hf : ∀ k, Bdf U 1 R (f k)) 
    (hl : ∀ z, Tendsto (fun k => f k z) atTop (𝓝 (f0 z))) {X : ℂ → ℝ} (mX : Measurable X)
    (hX : IntegrableOn X (Metric.ball 0 R)) :
    Tendsto (fun k => ∫ z, X z * f k z) atTop (𝓝 (∫ z, X z * f0 z)) := by
  have mB : MeasurableSet (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball.measurableSet
  refine tendsto_integral_of_dominated_convergence ((Metric.ball (0 : ℂ) R).indicator fun z => |X z|)
    (fun k => (mX.mul (hf k).meas).aestronglyMeasurable) ((integrable_indicator_iff mB).2 hX.abs)
    (fun k => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => (hl z).const_mul _)
  by_cases h : z ∈ Metric.ball (0 : ℂ) R
  · rw [indicator_of_mem h, norm_mul]
    exact (mul_le_mul_of_nonneg_left ((hf k).bd z) (norm_nonneg _)).trans (mul_one _).le
  · rw [indicator_of_notMem h, (hf k).off z (by simpa using h)]; simp

theorem Sys.read (S : Sys e v U K) {v' : ℝ} {T : (ι → C(ℝ, ℝ)) → Fld U} (mT : Measurable T)
    (hT : ∀ᵐ a ∂mlaw e v, Fine (fun i => (e i).1) a ∧ Tame (fun i => (e i).1) a ∧
      ∀ φ : Test U, HasSum (fun i => cf e φ i (a i)) (T a φ)) {r : C(ℝ, ℝ) → Fld U}
    (hr : ∀ᵐ X ∂radLaw v', (∀ R : ℕ, IntegrableOn (fun z : ℂ => X (Real.log ‖z‖)) (Metric.ball 0 R)) ∧
      r X = radFld U X ∧ ∀ φ : Test U, r X φ = ∫ z, X (Real.log ‖z‖) * φ z)
    (j : Option ι) {g : ℝ → ℝ} (hg : Gb g) :
    ∃ (κ : ℝ) (φ : ℕ → Test U), κ ≠ 0 ∧ ∀ᵐ p ∂(radLaw v').prod (mlaw e v),
      Tendsto (fun n => (T p.2 + r p.1) (φ n)) atTop (𝓝 (κ * J (j.elim p.1 p.2) g)) := by
  obtain ⟨κ, R, f0, f, hκ, hf0, hf, hl, hp⟩ := S.probe j hg
  set tg : (ι → C(ℝ, ℝ)) → ℝ := fun a => j.elim 0 fun i => κ * J (a i) g with htg
  have mtg : Measurable tg := by
    cases j with
    | none => exact measurable_const
    | some i => exact ((measurable_J hg).comp (measurable_pi_apply i)).const_mul κ
  set D : ℕ → (ι → C(ℝ, ℝ)) → ℝ := fun k a => T a (f k) - tg a with hD
  have mD : ∀ k, Measurable (D k) := fun k => ((measurable_eval (f k)).comp mT).sub mtg
  set W : ℕ → ℝ := fun k => ∫ z, ∫ w, K z w * (1 * (f k z - f0 z)) * (1 * (f k w - f0 w)) with hW
  have hser : ∀ (k : ℕ) (t : ℝ), ∀ᵐ a ∂mlaw e v,
      HasSum (fun i => cf e (fun z => t * (f k z - f0 z)) i (a i)) (t * D k a) := by
    intro k t
    filter_upwards [hT] with a ha
    have hX : ∀ i, IntegrableOn (fun z : ℂ => a i (Real.log ‖z‖)) (Metric.ball 0 R) := fun i => (ha.1 R).1 i
    have h1 : HasSum (fun i => cf e f0 i (a i)) (tg a) := by
      have : (fun i => cf e f0 i (a i)) = fun i => if j = some i then κ * J (a i) g else 0 := by
        funext i; exact (hp (a i) (hX i)).1 i
      rw [this]
      cases j with
      | none => simp [htg, hasSum_zero]
      | some i =>
        have h2 := hasSum_single (f := fun i' => if some i = some i' then κ * J (a i') g else 0) i
          (fun i' hi' => by rw [ite_eq_right]; intro h; exact hi' (Option.some.inj h).symm)
        simpa [htg] using h2
    refine (((ha.2.2 (f k)).sub h1).mul_left t).congr_fun fun i => ?_
    unfold cf
    rw [← integral_sub (((hf k).ang (e i)).integrable_mul (hX i)) ((hf0.ang (e i)).integrable_mul (hX i)),
      ← integral_const_mul]
    congr 1; funext z; ring
  have hchar : ∀ (k : ℕ) (t : ℝ), ∫ a, cis (t * D k a) ∂mlaw e v = charGaussian 0 (t ^ 2 * W k) := by
    intro k t
    rw [S.char_series ((hf k).sub hf0 t) (hser k t)]
    congr 1
    rw [hW]; dsimp only
    rw [← integral_const_mul]
    congr 1; funext z
    rw [← integral_const_mul]
    congr 1; funext w; ring
  have hmom : ∀ k, MemLp (D k) 2 (mlaw e v) ∧ ∫ a, D k a ^ 2 ∂mlaw e v = W k := fun k => by
    obtain ⟨h1, h2⟩ := law_of_char (mD k).aemeasurable (hchar k)
    have h3 := moments_of_law (mD k).aemeasurable h1 h2
    exact ⟨h3.1, h3.2.2⟩
  have hW0 : Tendsto W atTop (𝓝 0) := by
    have mB : MeasurableSet (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball.measurableSet
    have h1 : Tendsto (fun k => ∫ z, |1 * (f k z - f0 z)|) atTop (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence ((Metric.ball (0 : ℂ) R).indicator fun _ => |(1 : ℝ)| * (2 * 1))
        (fun k => ((hf k).sub hf0 1).meas.abs.aestronglyMeasurable)
        ((integrable_indicator_iff mB).2 (integrableOn_const measure_ball_lt_top.ne))
        (fun k => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
      · by_cases h : z ∈ Metric.ball (0 : ℂ) R
        · rw [indicator_of_mem h, Real.norm_eq_abs, abs_abs]; exact ((hf k).sub hf0 1).bd z
        · rw [indicator_of_notMem h, ((hf k).sub hf0 1).off z (by simpa using h)]; simp
      · have := (((hl z).sub_const (f0 z)).const_mul 1).abs
        simpa using this
    rw [integral_zero] at h1
    have h2 := (h1.const_mul (v * (4 * π * (R : ℝ) ^ 2) * (|(1 : ℝ)| * (2 * 1)))).const_mul (cst e)
    rw [mul_zero, mul_zero] at h2
    exact squeeze_zero_norm (fun k => (S.ser_int ((hf k).sub hf0 1)).2.1) h2
  have hms : TendstoInMeasure (mlaw e v) D atTop fun _ => 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun k => (mD k).aestronglyMeasurable)
      aestronglyMeasurable_const ?_
    have e1 : ∀ k, eLpNorm (D k - fun _ => 0) 2 (mlaw e v) = ENNReal.ofReal √(W k) := fun k => by
      have : (D k - fun _ => 0) = D k := by funext a; simp
      rw [this, eLpNorm_two (hmom k).1, (hmom k).2]
    simp only [e1]
    have := (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0 |>.comp hW0
    simpa [Function.comp_def] using this
  obtain ⟨ns, hns, hae⟩ := hms.exists_seq_tendsto_ae
  refine ⟨κ, fun n => f (ns n), hκ, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae, Measure.quasiMeasurePreserving_fst.ae hr] with p h1 h2
  have h3 : Tendsto (fun n => T p.2 (f (ns n))) atTop (𝓝 (tg p.2)) := by
    have := h1.add_const (tg p.2)
    simpa [hD] using this
  have h4 := (conv_int (f := fun k => (f k : ℂ → ℝ)) hf hl (measurable_path p.1) (h2.1 R)).comp hns.tendsto_atTop
  rw [(hp p.1 (h2.1 R)).2] at h4
  have h5 := h3.add h4
  have e2 : tg p.2 + (if j = none then κ * J p.1 g else 0) = κ * J (j.elim p.1 p.2) g := by
    cases j <;> simp [htg]
  rw [e2] at h5
  refine h5.congr fun n => ?_
  show _ = T p.2 (f (ns n)) + r p.1 (f (ns n))
  rw [h2.2.2]; rfl

/-- The modes and the radial path are Borel functions of the field. -/
theorem Sys.recover (S : Sys e v U K) {v' : ℝ} {T : (ι → C(ℝ, ℝ)) → Fld U} (mT : Measurable T)
    (hT : ∀ᵐ a ∂mlaw e v, Fine (fun i => (e i).1) a ∧ Tame (fun i => (e i).1) a ∧
      ∀ φ : Test U, HasSum (fun i => cf e φ i (a i)) (T a φ)) {r : C(ℝ, ℝ) → Fld U} (mr : Measurable r)
    (hr : ∀ᵐ X ∂radLaw v', (∀ R : ℕ, IntegrableOn (fun z : ℂ => X (Real.log ‖z‖)) (Metric.ball 0 R)) ∧
      r X = radFld U X ∧ ∀ φ : Test U, r X φ = ∫ z, X (Real.log ‖z‖) * φ z) :
    ∃ Z : Fld U → C(ℝ, ℝ) × (ι → C(ℝ, ℝ)), Measurable Z ∧
      ∀ᵐ p ∂(radLaw v').prod (mlaw e v), Z (T p.2 + r p.1) = p := by
  obtain ⟨I, hI, G, hG, hsep⟩ := exists_bumps
  choose κ φ hκ hφ using fun (j : Option ι) (i : I) => S.read mT hT hr j (hG i)
  have hall : ∀ᵐ p ∂(radLaw v').prod (mlaw e v), ∀ (j : Option ι) (i : I),
      Tendsto (fun n => (T p.2 + r p.1) (φ j i n)) atTop (𝓝 (κ j i * J (j.elim p.1 p.2) (G i))) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => hφ j i
  obtain ⟨B, hB, mB, hBF⟩ := hall.exists_measurable_mem
  set F : C(ℝ, ℝ) × (ι → C(ℝ, ℝ)) → Fld U := fun p => T p.2 + r p.1 with hF
  have mF : Measurable F := Lib.N2_3R.measurable_fld_iff.2 fun ψ =>
    (((measurable_eval ψ).comp mT).comp measurable_snd).add (((measurable_eval ψ).comp mr).comp measurable_fst)
  have hinj : Function.Injective fun p : B => F p := by
    rintro ⟨p, hp⟩ ⟨p', hp'⟩ h
    have h : F p = F p' := h
    have key : ∀ j : Option ι, (j.elim p.1 p.2 : C(ℝ, ℝ)) = j.elim p'.1 p'.2 := fun j => by
      refine hsep _ _ fun i => ?_
      have h1 := hBF p hp j i
      have h2 := hBF p' hp' j i
      change Tendsto (fun n => F p (φ j i n)) _ _ at h1
      change Tendsto (fun n => F p' (φ j i n)) _ _ at h2
      rw [h] at h1
      exact mul_left_cancel₀ (hκ j i) (tendsto_nhds_unique h1 h2)
    exact Subtype.ext (Prod.ext (key none) (funext fun i => key (some i)))
  have := mB.standardBorel
  have hemb := (mF.comp measurable_subtype_coe).measurableEmbedding hinj
  obtain ⟨Z, mZ, hZ⟩ := hemb.exists_measurable_extend (g := fun p : B => (p : C(ℝ, ℝ) × (ι → C(ℝ, ℝ))))
    measurable_subtype_coe fun _ => ⟨(0, fun _ => 0)⟩
  refine ⟨Z, mZ, ?_⟩
  filter_upwards [hB] with p hp
  exact congrFun hZ ⟨p, hp⟩

end Series

end MoT.S03F3
