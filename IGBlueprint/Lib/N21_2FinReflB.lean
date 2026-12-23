import IGBlueprint.Lib.N21_2FinReflA

/-! # Node 21.2: the conditional mean as a field on the whole plane

The conditional means on the windows away from zero have an extension to the plane: the set of
sequences read off from fields is a Borel linear space, it carries the law of the field and the
law of the reflected field, hence it contains the means. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

theorem planeCov_smul (t : ℝ) (φ : PlaneTest) : planeCov (t • φ) (t • φ) = t ^ 2 * planeCov φ φ := by
  unfold planeCov
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show ∫ w, -Real.log ‖z - w‖ * (t * φ z) * (t * φ w) = t ^ 2 * ∫ w, -Real.log ‖z - w‖ * φ z * φ w
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun w => by ring)

theorem mass_smul {W : Window} (t : ℝ) (φ : Test W) : mass (t • φ) = t * mass φ := integral_const_mul _ _

namespace MeanData

variable {Z : Type} [MeasurableSpace Z] {r : ℝ} {Λ : Measure (Z × PlaneField)} {V : ℕ → Window}
  {μ : ∀ n, Z → Fld (V n)} {G : Z → (ℂ → ℝ) → ℝ} (D : MeanData r Λ V μ G)
include D

/-- The field on the cut parts of a test is small in probability. -/
theorem prob_cut (φ : PlaneTest) : TendstoInMeasure Λ (fun k (x : Z × PlaneField) => x.2 (cutPart φ k)) atTop fun _ => (0 : ℝ) := by
  have := D.prob
  refine tendstoInMeasure_iff_norm.2 fun ε hε => ?_
  simp only [sub_zero, Real.norm_eq_abs]
  have h1 : Tendsto (fun k => ENNReal.ofReal (planeCov (cutPart φ k) (cutPart φ k) / ε ^ 2)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((cut_planeCov φ).div_const (ε ^ 2))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun k => ?_
  refine small_of_char (P := Λ) (X := fun x => x.2 (cutPart φ k))
    ((LQGMetric.measurable_distOn_apply _).comp measurable_snd).aemeasurable (fun t => ?_) hε
  rw [← planeCov_smul, ← D.wp (t • cutPart φ k) (by rw [mass_smul, mass_cutPart, mul_zero])]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    show cis (t * x.2 (cutPart φ k)) = cis (x.2 (t • cutPart φ k))
    rw [map_smul, smul_eq_mul])

/-- **The means of the tests of mass zero come from one field on the plane.** -/
theorem exists_base [∀ n, Fact (points (V n)).Nonempty] : ∃ M0 : Z → PlaneField, Measurable M0 ∧ (∀ᵐ x ∂Λ, M0 x.1 refTest = 0) ∧
    (∀ᵐ x ∂Λ, ∀ (n : ℕ) (ψ : PlaneTest) (h : tsupport (ψ : ℂ → ℝ) ⊆ points (V n)), mass ψ = 0 →
      M0 x.1 ψ = μ n x.1 (toWin ψ h)) ∧
    ∀ φ : PlaneTest, ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ᵐ x ∂Λ, Tendsto (fun l => M0 x.1 (cutPart φ (s l))) atTop (𝓝 0)) ∧
      ∀ᵐ x ∂Λ, Tendsto (fun l => x.2 (cutPart φ (s l))) atTop (𝓝 0) := by
  have := D.prob
  let T : LQGMetric.CoordJ → PlaneTest := LQGMetric.comb ⊤
  choose s hs1 hs2 using fun j => (D.prob_cut (T j)).exists_seq_tendsto_ae
  choose Nr hNr using D.rest
  let d : (LQGMetric.CoordJ × ℕ) ⊕ (ℕ × LQGMetric.CoordJ) → PlaneTest :=
    Sum.elim (fun a => zp (T a.1 - cutPart (T a.1) (s a.1 a.2))) fun a => zp (liftTest (LQGMetric.comb (V a.1) a.2))
  let N : (LQGMetric.CoordJ × ℕ) ⊕ (ℕ × LQGMetric.CoordJ) → ℕ :=
    Sum.elim (fun a => Nr (T a.1) (s a.1 a.2)) fun a => a.1
  have hd : ∀ i, tsupport (d i : ℂ → ℝ) ⊆ points (V (N i)) := by
    rintro (a | a)
    · exact tsupport_zp (hNr _ _) (D.ref _)
    · exact tsupport_zp (tsupport_liftTest _) (D.ref _)
  have hd0 : ∀ i, mass (d i) = 0 := by rintro (a | a) <;> exact mass_zp _
  let m : Z → ((LQGMetric.CoordJ × ℕ) ⊕ (ℕ × LQGMetric.CoordJ)) → ℝ := fun z i => μ (N i) z (toWin (d i) (hd i))
  have hm : Measurable m := Measurable.of_eval fun i => (LQGMetric.measurable_distOn_apply _).comp (D.meas _)
  let R : PlaneField → ((LQGMetric.CoordJ × ℕ) ⊕ (ℕ × LQGMetric.CoordJ)) → ℝ := fun h i => h (d i)
  have hR : Measurable R := Measurable.of_eval fun i => LQGMetric.measurable_distOn_apply _
  let E : Set PlaneField := {h | h refTest = 0 ∧ ∀ j, Tendsto (fun l => h (cutPart (T j) (s j l))) atTop (𝓝 0)}
  have hE : MeasurableSet E := by
    refine (measurableSet_eq_fun (LQGMetric.measurable_distOn_apply _) measurable_const).inter ?_
    have h1 : {h : PlaneField | ∀ j, Tendsto (fun l => h (cutPart (T j) (s j l))) atTop (𝓝 0)} =
        ⋂ j, {h : PlaneField | Tendsto (fun l => h (cutPart (T j) (s j l))) atTop (𝓝 0)} := by
      ext h; simp only [mem_iInter, mem_ofPred_eq]
    show MeasurableSet {h : PlaneField | ∀ j, Tendsto (fun l => h (cutPart (T j) (s j l))) atTop (𝓝 0)}
    rw [h1]
    exact MeasurableSet.iInter fun j => measurableSet_tendsto (𝓝 0) fun l => LQGMetric.measurable_distOn_apply _
  have hsplit : ∀ h ∈ E, ∀ j l, h (d (.inl (j, l))) = h (T j) - h (cutPart (T j) (s j l)) := fun h hh j l => by
    show h (T j - cutPart (T j) (s j l) - mass (T j - cutPart (T j) (s j l)) • refTest) = _
    rw [map_sub, map_smul, hh.1, smul_zero, sub_zero, map_sub]
  have hinj : InjOn R E := fun h hh h' hh' heq => by
    refine LQGMetric.injective_pairJ ⊤ (funext fun j => ?_)
    have e1 : Tendsto (fun l => h (d (.inl (j, l)))) atTop (𝓝 (h (T j))) := by
      simp only [hsplit h hh]; simpa using tendsto_const_nhds.sub (hh.2 j)
    have e2 : Tendsto (fun l => h' (d (.inl (j, l)))) atTop (𝓝 (h' (T j))) := by
      simp only [hsplit h' hh']; simpa using tendsto_const_nhds.sub (hh'.2 j)
    exact tendsto_nhds_unique e1 (e2.congr fun l => (congrFun heq (.inl (j, l))).symm)
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have : StandardBorelSpace E := hE.standardBorel
  have hEmb : MeasurableEmbedding fun h : E => R h.1 := (hR.comp measurable_subtype_coe).measurableEmbedding
    fun h h' heq => Subtype.ext (hinj h.2 h'.2 heq)
  obtain ⟨Dc, hDc, hDe⟩ := hEmb.exists_measurable_extend (g := fun h : E => h.1) measurable_subtype_coe
    fun _ => ⟨(0 : PlaneField)⟩
  have hDe' : ∀ h ∈ E, Dc (R h) = h := fun h hh => congrFun hDe ⟨h, hh⟩
  let f0 : PlaneField → PlaneField := fun h => shift h (-h refTest)
  have hf0 : ∀ h φ, f0 h φ = h φ - h refTest * mass φ := fun h φ => by
    show shift h _ φ = _; rw [shift_apply]; ring
  have hf0z : ∀ h φ, mass φ = 0 → f0 h φ = h φ := fun h φ hφ => by rw [hf0, hφ]; ring
  have hf0E : ∀ᵐ x ∂Λ, f0 x.2 ∈ E := by
    filter_upwards [ae_all_iff.2 hs2] with x hx
    refine ⟨by rw [hf0, mass_refTest]; ring, fun j => ?_⟩
    simp only [hf0z _ _ (mass_cutPart _ _)]
    exact hx j
  have hRf0 : ∀ h, R (f0 h) = R h := fun h => funext fun i => hf0z h _ (hd0 i)
  have hlaw : Λ.map (fun x i => 2 * m x.1 i - R x.2 i) = Λ.map (fun x => R x.2) := D.refl_law d hd0 N hd
  have hrm : Measurable fun (x : Z × PlaneField) i => 2 * m x.1 i - R x.2 i :=
    Measurable.of_eval fun i => ((((measurable_pi_apply i).comp hm).comp measurable_fst).const_mul 2).sub
      (((measurable_pi_apply i).comp hR).comp measurable_snd)
  have hRm : Measurable fun x : Z × PlaneField => R x.2 := hR.comp measurable_snd
  have hrE : ∀ᵐ x ∂Λ, ∃ h ∈ E, R h = fun i => 2 * m x.1 i - R x.2 i := by
    have h1 : MeasurableSet (R '' E) := hE.image_of_measurable_injOn hR hinj
    have h2 : ∀ᵐ y ∂Λ.map (fun x => R x.2), y ∈ R '' E := (ae_map_iff hRm.aemeasurable h1).2
      (hf0E.mono fun x hx => ⟨_, hx, hRf0 _⟩)
    rw [← hlaw] at h2
    exact (ae_map_iff hrm.aemeasurable h1).1 h2
  have key : ∀ᵐ x ∂Λ, Dc (m x.1) ∈ E ∧ R (Dc (m x.1)) = m x.1 ∧
      ∀ φ, Dc (m x.1) φ = 1 / 2 * (f0 x.2 φ + Dc (fun i => 2 * m x.1 i - R x.2 i) φ) := by
    filter_upwards [hrE, hf0E] with x ⟨h, hh, hr⟩ h0
    have h1 : (1 / 2 : ℝ) • (f0 x.2 + h) ∈ E := by
      refine ⟨?_, fun j => ?_⟩
      · show (1 / 2 : ℝ) * (f0 x.2 refTest + h refTest) = 0
        rw [h0.1, hh.1]; ring
      · show Tendsto (fun l => (1 / 2 : ℝ) * (f0 x.2 (cutPart (T j) (s j l)) + h (cutPart (T j) (s j l)))) atTop (𝓝 0)
        have h2 := ((h0.2 j).add (hh.2 j)).const_mul (1 / 2 : ℝ)
        rw [add_zero, mul_zero] at h2
        exact h2
    have h2 : R ((1 / 2 : ℝ) • (f0 x.2 + h)) = m x.1 := funext fun i => by
      show (1 / 2 : ℝ) * (f0 x.2 (d i) + h (d i)) = _
      have e1 : f0 x.2 (d i) = R x.2 i := congrFun (hRf0 x.2) i
      have e2 : h (d i) = 2 * m x.1 i - R x.2 i := congrFun hr i
      rw [e1, e2]; ring
    have h3 : Dc (m x.1) = (1 / 2 : ℝ) • (f0 x.2 + h) := by rw [← h2]; exact hDe' _ h1
    refine ⟨h3 ▸ h1, by rw [h3, h2], fun φ => ?_⟩
    rw [h3, ← hr, hDe' h hh]; rfl
  refine ⟨fun z => Dc (m z), hDc.comp hm, key.mono fun x hx => hx.1.1, ?_, fun φ => ?_⟩
  · filter_upwards [key] with x hx n ψ h hψ
    have hzp : ∀ φ : Test (V n), Dc (m x.1) (liftTest φ) - mass φ * Dc (m x.1) refTest =
        Dc (m x.1) (zp (liftTest φ)) := fun φ => by
      unfold zp; rw [map_sub, map_smul, smul_eq_mul, mass_liftTest]
    have h1 : restrictField (V n) (Dc (m x.1)) = shift (μ n x.1) (-μ n x.1 (toWin refTest (D.ref n))) := by
      refine LQGMetric.injective_pairJ (V n) (funext fun j => ?_)
      show restrictField (V n) (Dc (m x.1)) (LQGMetric.comb (V n) j) = shift (μ n x.1) _ (LQGMetric.comb (V n) j)
      rw [restrict_eval (show V n ≤ ⊤ from le_top) _ _ (liftTest (LQGMetric.comb (V n) j)) rfl, shift_apply]
      have e1 := hzp (LQGMetric.comb (V n) j)
      rw [hx.1.1, mul_zero, sub_zero] at e1
      rw [e1]
      have e2 : Dc (m x.1) (zp (liftTest (LQGMetric.comb (V n) j))) =
          μ n x.1 (toWin (zp (liftTest (LQGMetric.comb (V n) j))) (hd (.inr (n, j)))) := congrFun hx.2.1 (.inr (n, j))
      rw [e2]
      have e3 : toWin (zp (liftTest (LQGMetric.comb (V n) j))) (hd (.inr (n, j))) =
          LQGMetric.comb (V n) j - mass (LQGMetric.comb (V n) j) • toWin refTest (D.ref n) := DFunLike.ext _ _ fun _ => rfl
      have e4 := congrArg (μ n x.1) e3
      rw [map_sub, map_smul, smul_eq_mul] at e4
      refine e4.trans ?_
      ring
    have h2 := congrArg (fun g : Fld (V n) => g (toWin ψ h)) h1
    simp only [shift_apply, mass_toWin, hψ, mul_zero, add_zero] at h2
    rw [← h2, restrict_eval (show V n ≤ ⊤ from le_top) _ _ ψ rfl]
  · obtain ⟨s1, hs1', hs2'⟩ := (D.prob_cut φ).exists_seq_tendsto_ae
    have hP : TendstoInMeasure Λ (fun k (x : Z × PlaneField) => Dc (fun i => 2 * m x.1 i - R x.2 i) (cutPart φ k)) atTop
        fun _ => (0 : ℝ) := by
      refine tendstoInMeasure_iff_norm.2 fun ε hε => ?_
      refine (tendstoInMeasure_iff_norm.1 (D.prob_cut φ) ε hε).congr fun k => ?_
      simp only [sub_zero]
      have hS : MeasurableSet {y | ε ≤ ‖Dc y (cutPart φ k)‖} :=
        measurableSet_le measurable_const ((LQGMetric.measurable_distOn_apply _).comp hDc).norm
      have e1 : Λ {x | ε ≤ ‖Dc (fun i => 2 * m x.1 i - R x.2 i) (cutPart φ k)‖} =
          Λ.map (fun x i => 2 * m x.1 i - R x.2 i) {y | ε ≤ ‖Dc y (cutPart φ k)‖} := (Measure.map_apply hrm hS).symm
      rw [e1, hlaw, Measure.map_apply hRm hS]
      refine measure_congr ?_
      filter_upwards [hf0E] with x hx
      refine propext ?_
      show ε ≤ ‖x.2 (cutPart φ k)‖ ↔ ε ≤ ‖Dc (R x.2) (cutPart φ k)‖
      rw [← hRf0, hDe' _ hx, hf0z _ _ (mass_cutPart _ _)]
    obtain ⟨s2, hs3, hs4⟩ := (hP.comp hs1'.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨s1 ∘ s2, hs1'.comp hs3, ?_, ?_⟩
    · filter_upwards [key, hs2', hs4] with x hx h1 h2
      have h3 : ∀ l, Dc (m x.1) (cutPart φ ((s1 ∘ s2) l)) = 1 / 2 * (x.2 (cutPart φ (s1 (s2 l))) +
          Dc (fun i => 2 * m x.1 i - R x.2 i) (cutPart φ (s1 (s2 l)))) := fun l => by
        rw [hx.2.2, hf0z _ _ (mass_cutPart _ _)]; rfl
      simp only [h3]
      have h4 := ((h1.comp hs3.tendsto_atTop).add h2).const_mul (1 / 2 : ℝ)
      rw [add_zero, mul_zero] at h4
      exact h4
    · filter_upwards [hs2'] with x hx
      exact hx.comp hs3.tendsto_atTop

/-- **The conditional mean on the plane.** -/
theorem exists_total [∀ n, Fact (points (V n)).Nonempty] (hr : 0 < r) : ∃ M : Z → PlaneField, Measurable M ∧
    (∀ φ : PlaneTest, resonant r φ → CE Λ Prod.fst (fun x => cis (x.2 φ)) fun z => charGaussian (M z φ) (G z φ)) ∧
    ∀ᵐ x ∂Λ, ∀ n : ℕ, ∃ k : ℤ, ∀ (ψ : PlaneTest) (h : tsupport (ψ : ℂ → ℝ) ⊆ points (V n)),
      M x.1 ψ = μ n x.1 (toWin ψ h) + k * r * mass ψ := by
  have := D.prob
  obtain ⟨M0, hM0, hu, hag, hcut⟩ := D.exists_base
  choose Nr hNr using D.rest
  have hsm : ∀ (n : ℕ) (a : ℝ), tsupport ((a • refTest : PlaneTest) : ℂ → ℝ) ⊆ points (V n) := fun n a => by
    have h1 : a • refTest = liftTest (a • toWin refTest (D.ref n)) := DFunLike.ext _ _ fun _ => rfl
    rw [h1]; exact tsupport_liftTest _
  have hsv : ∀ (n : ℕ) (a : ℝ) (z : Z), μ n z (toWin (a • refTest) (hsm n a)) = a * μ n z (toWin refTest (D.ref n)) := fun n a z => by
    rw [← smul_eq_mul, ← map_smul]; rfl
  have hzv : ∀ (n : ℕ) (ψ : PlaneTest) (h : tsupport (ψ : ℂ → ℝ) ⊆ points (V n)) (z : Z),
      μ n z (toWin ψ h) = μ n z (toWin (zp ψ) (tsupport_zp h (D.ref n))) + mass ψ * μ n z (toWin refTest (D.ref n)) := fun n ψ h z => by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    refine DFunLike.ext _ _ fun w => ?_
    show ψ w = (ψ w - mass ψ * refTest w) + mass ψ * refTest w
    ring
  have hMz : ∀ (ψ : PlaneTest) (z : Z), M0 z refTest = 0 → M0 z (zp ψ) = M0 z ψ := fun ψ z h => by
    unfold zp; rw [map_sub, map_smul, h, smul_zero, sub_zero]
  have hcg : ∀ {a b v : ℝ}, cis a = cis b → charGaussian a v = charGaussian b v := fun {a b v} h => by
    rw [← zero_add a, ← zero_add b, ← cis_charGaussian, ← cis_charGaussian, h]
  refine ⟨fun z => shift (M0 z) (μ 0 z (toWin refTest (D.ref 0))), ?_, fun φ hφ => ?_, ?_⟩
  · refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    simp only [shift_apply]
    exact ((LQGMetric.measurable_distOn_apply φ).comp hM0).add
      (((LQGMetric.measurable_distOn_apply _).comp (D.meas 0)).mul_const _)
  · obtain ⟨s, hs, hs1, hs2⟩ := hcut φ
    have hmass : ∀ l, mass (φ - cutPart φ (s l)) = mass φ := fun l => by
      have h1 : mass (φ - cutPart φ (s l)) = mass φ - mass (cutPart φ (s l)) :=
        integral_sub (test_integrable φ) (test_integrable _)
      rw [h1, mass_cutPart, sub_zero]
    have hres : ∀ l, resonant r (φ - cutPart φ (s l)) := fun l => by
      obtain ⟨k, hk⟩ := hφ
      exact ⟨k, by rw [hmass, hk]⟩
    have hB : resonant r (mass φ • refTest) := by
      obtain ⟨k, hk⟩ := hφ
      exact ⟨k, by rw [mass_smul, mass_refTest, mul_one, hk]⟩
    have hcis : ∀ᵐ x ∂Λ, ∀ l, cis (μ (Nr φ (s l)) x.1 (toWin (φ - cutPart φ (s l)) (hNr φ (s l)))) =
        cis (shift (M0 x.1) (μ 0 x.1 (toWin refTest (D.ref 0))) φ - M0 x.1 (cutPart φ (s l))) := by
      filter_upwards [hu, hag, ae_all_iff.2 fun l => D.consist (hsm (Nr φ (s l)) (mass φ)) (hsm 0 (mass φ)) hB] with x h1 h2 h3 l
      have h4 := h3 l
      rw [hsv, hsv] at h4
      rw [hzv, hmass, N21_2.cis_add, h4, ← N21_2.cis_add, ← h2 _ _ _ (mass_zp _), hMz _ _ h1, map_sub, shift_apply]
      congr 1; ring
    refine CE.lim (f := fun l x => cis (x.2 (φ - cutPart φ (s l))))
      (g := fun l z => charGaussian (μ (Nr φ (s l)) z (toWin (φ - cutPart φ (s l)) (hNr φ (s l))))
        (G z ((φ - cutPart φ (s l) : PlaneTest) : ℂ → ℝ)))
      (fun l => (measurable_cis_pair' _).aestronglyMeasurable)
      (fun l => ((D.measurable_char _ _ (hNr φ (s l))).comp measurable_fst).aestronglyMeasurable)
      (fun l => Eventually.of_forall fun x => (norm_cis _).le)
      (fun l => D.gnn.mono fun x hx => norm_charGaussian_le (hx _)) ?_ ?_
      (fun l => D.char _ _ (hNr φ (s l)) (hres l))
    · filter_upwards [hs2] with x hx
      refine (N21_2.continuous_cis.tendsto _).comp ?_
      simp only [map_sub]
      simpa using tendsto_const_nhds.sub hx
    · filter_upwards [hcis, hs1, D.glim] with x h1 h2 h3
      have h4 : Tendsto (fun l => (shift (M0 x.1) (μ 0 x.1 (toWin refTest (D.ref 0))) φ - M0 x.1 (cutPart φ (s l)),
          G x.1 ((φ - cutPart φ (s l) : PlaneTest) : ℂ → ℝ))) atTop
          (𝓝 (shift (M0 x.1) (μ 0 x.1 (toWin refTest (D.ref 0))) φ, G x.1 φ)) := by
        refine Tendsto.prodMk_nhds ?_ ((h3 φ).comp hs.tendsto_atTop)
        simpa using tendsto_const_nhds.sub h2
      refine ((N21_2FinK.continuous_charGaussian.tendsto _).comp h4).congr fun l => ?_
      exact (hcg (h1 l)).symm
  · have hres : resonant r ((2 * π / r) • refTest) := ⟨1, by
      rw [mass_smul, mass_refTest]; field_simp; push_cast; ring⟩
    filter_upwards [hu, hag, ae_all_iff.2 fun n => D.consist (hsm 0 (2 * π / r)) (hsm n (2 * π / r)) hres] with x h1 h2 h3 n
    have h4 := h3 n
    rw [hsv, hsv] at h4
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
    have h5 : 2 * π / r * μ 0 x.1 (toWin refTest (D.ref 0)) = 2 * π / r * μ n x.1 (toWin refTest (D.ref n)) + k * (2 * π) := by
      refine Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (hk.trans ?_))
      push_cast; ring
    have h6 : μ 0 x.1 (toWin refTest (D.ref 0)) = μ n x.1 (toWin refTest (D.ref n)) + k * r := by
      have hπ := Real.pi_pos
      field_simp at h5
      linarith
    refine ⟨k, fun ψ h => ?_⟩
    rw [shift_apply, h6, ← hMz ψ x.1 h1, h2 n _ (tsupport_zp h (D.ref n)) (mass_zp _), hzv n ψ h]
    ring

end MeanData

end IGBlueprint.Lib.N21_2Fin
