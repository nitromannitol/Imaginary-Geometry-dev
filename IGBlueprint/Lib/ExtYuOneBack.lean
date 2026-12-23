import IGBlueprint.Lib.ExtYuOneMean

/-!
# The mark moving to the start: the weighted means factor in the limit
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE.Sec2.Assembly2 (futC measurable_futC)
open QuantumZipper (drive)
open QuantumZipper.RS (CPath canonBM)
open IGBlueprint.Lib.N7_2Fin
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYuOne

open IGBlueprint IGBlueprint.Lib

open Classical in
theorem measurable_stage_V (s : Side) (i : ℕ) (t : ℝ≥0) : Measurable fun a : Stage => a.V s i t := by
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  have hDr : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  have h : Measurable fun a : Stage => a.V :=
    measurable_fst.comp (measurable_snd.comp (hDr.comp (measurable_fst.comp hS)))
  exact (measurable_pi_apply t).comp ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp h))

theorem measurable_vj (j : ℕ) (t : ℝ) : Measurable fun a : Stage => vj a j t :=
  (measurable_stage_V .right j _).sub (N1_1.measurable_stage_W _)

variable {n : ℕ} {p : Fin n → ℝ} {σ : Fin (n + 1) → ℝ} {k : ℝ} {μ : Measure CPath}
  {Y : CPath → Stage} {G : Set CPath}

theorem Run.agree (h : Run μ k p σ Y G) {f f' : CPath} (hf : f ∈ G) (hf' : f' ∈ G) {t : ℝ≥0}
    (hff : ∀ s ≤ t, f.1 s = f'.1 s) (j : Fin (n + 1)) {s : ℝ} (hs : s ≤ t) :
    vj (Y f) j s = vj (Y f') j s := by
  have := (h.at_ f hf).sol.agree (r := (rW p σ).right) (h.at_ f' hf').sol (h.at_ f hf).shore.top hff
    (t := s.toNNReal) (Real.toNNReal_le_iff_le_coe.2 hs)
  have h2 := this.2 (finCongr (len p σ) j)
  show (Y f).V .right j s.toNNReal - (Y f).W s.toNNReal = (Y f').V .right j s.toNNReal - (Y f').W s.toNNReal
  rw [this.1]
  exact congrArg (· - (Y f').W s.toNNReal) h2

/-- **The derivative at the first mark at time `t`, as a measurable functional of the past.** -/
theorem past_der [IsProbabilityMeasure μ] {p : Fin 2 → ℝ} {σ : Fin 3 → ℝ} (hp : Pos p) (h : Run μ k p σ Y G) (t : ℝ≥0) :
    ∃ g : CPath → ℝ, Measurable g ∧ (∀ f, g f ∈ Icc (0 : ℝ) 1) ∧
      (∀ f ∈ G, g f = dq (vj (Y f) 0) (vj (Y f) 1) t) ∧
      ∀ f ∈ G, ∀ f' ∈ G, (∀ s ≤ t, f.1 s = f'.1 s) → g f = g f' := by
  classical
  obtain ⟨f0, hf0⟩ : G.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    have := h.null
    rw [he, compl_empty, measure_univ] at this
    exact one_ne_zero this
  set ω : CPath → CPath := fun f => if f ∈ G then f else f0 with hω
  have hωm : Measurable ω := Measurable.ite h.setG measurable_id measurable_const
  have hωG : ∀ f, ω f ∈ G := fun f => by
    by_cases hf : f ∈ G
    · simp only [hω, hf, if_true]
    · simp only [hω, hf, if_false]; exact hf0
  have hωe : ∀ f ∈ G, ω f = f := fun f hf => by simp only [hω, hf, if_true]
  have mj : ∀ j : Fin 3, Measurable (Function.uncurry fun (s : ℝ) (f : CPath) => vj (Y (ω f)) j s) :=
    fun j => measurable_uncurry_of_continuous_of_measurable
      (fun f => ((h.at_ _ (hωG f)).tk j).cont)
      fun s => (measurable_vj j s).comp (h.meas.comp hωm)
  have m0 := (mj 0).comp measurable_swap
  have m1 := (mj 1).comp measurable_swap
  have mi : Measurable fun q : CPath × ℝ => 2 * (vj (Y (ω q.1)) 1 q.2 - vj (Y (ω q.1)) 0 q.2) /
      (vj (Y (ω q.1)) 1 q.2 ^ 2 * vj (Y (ω q.1)) 0 q.2) :=
    ((m1.sub m0).const_mul 2).div ((m1.pow_const 2).mul m0)
  refine ⟨fun f => dq (vj (Y (ω f)) 0) (vj (Y (ω f)) 1) t, ?_, fun f => ?_, fun f hf => ?_,
    fun f hf f' hf' hff => ?_⟩
  · refine Real.measurable_exp.comp (Measurable.neg ?_)
    simp only [intervalIntegral.integral_of_le t.coe_nonneg]
    exact (mi.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 (t : ℝ)))).measurable
  · have A := h.at_ _ (hωG f)
    exact ⟨(dq_pos _ _ _).le, Tk.dq_le A.tk0 (hp.pos 0) (A.tk 1) t.coe_nonneg⟩
  · show dq (vj (Y (ω f)) 0) (vj (Y (ω f)) 1) t = _
    rw [hωe f hf]
  · show dq (vj (Y (ω f)) 0) (vj (Y (ω f)) 1) t = dq (vj (Y (ω f')) 0) (vj (Y (ω f')) 1) t
    rw [hωe f hf, hωe f' hf']
    unfold dq
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    have e0 := h.agree hf hf' hff (0 : Fin 3) hs.2
    have e1 := h.agree hf hf' hff (1 : Fin 3) hs.2
    change vj (Y f) 0 s = vj (Y f') 0 s at e0
    change vj (Y f) 1 s = vj (Y f') 1 s at e1
    simp only [e0, e1]

theorem snd_lim {φ : ℕ → ℝ} (h : Tendsto (fun i : ℝ≥0 × ℕ => φ i.2) ((𝓝[>] (0 : ℝ≥0)).curry atTop) (𝓝 0)) :
    Tendsto φ atTop (𝓝 0) := fun s hs => by
  have h1 := h hs
  rw [Filter.mem_map] at h1
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), ∀ᶠ m in atTop, φ m ∈ s := Filter.eventually_curry_iff.1 h1
  exact h2.exists.choose_spec

variable {a b : ℝ}

/-- **The weighted means factor in the limit.** -/
theorem near_mean (hk : flowing k) (hcl : CloseS k μ) (hea : EarlyS k μ) (hla : LateS k μ)
    (hμ : IsBrownianReal canonBM μ) (ha : 0 ≤ a) (hab : a ≤ b)
    {θ : ℝ} (hθ : 0 ≤ θ) {l : List (ℝ × ℝ)} (hl : Prs l) :
    Tendsto (fun m : ℕ => ∫ c, wr ((m : ℝ) + 2)⁻¹ θ l c ∂chordal k (rW (nearP m) ![a, b, a]) -
      (∫ c, wr ((m : ℝ) + 2)⁻¹ θ [] c ∂chordal k (rW (nearP m) ![a, b, a])) *
        ∫ c, rat l c ∂chordal k (rW ![1] ![b, a])) atTop (𝓝 0) := by
  have := bm_prob hμ
  have hb := ha.trans hab
  obtain ⟨Y, G, hY⟩ := exists_run hμ hk oneP_pos (two_nn hb ha)
  choose Z H hZ using fun m => exists_run hμ hk (nearP_pos m) (three_nn ha hb)
  choose g gm g1 g2 g3 using fun (i : ℝ≥0 × ℕ) => past_der (nearP_pos i.2) (hZ i.2) i.1
  have x0 : ∀ m : ℕ, 0 < ((m : ℝ) + 2)⁻¹ := fun m => by positivity
  set F := (𝓝[>] (0 : ℝ≥0)).curry (atTop : Filter ℕ) with hF
  let A : ℝ≥0 × ℕ → CPath → ℝ := fun i => val (Z i.2) (H i.2) fun c => (sideD c ((i.2 : ℝ) + 2)⁻¹)⁻¹
  let P : ℝ × ℝ → ℝ≥0 × ℕ → CPath → ℝ := fun q i => val (Z i.2) (H i.2) fun c => sideRatio c q.1 q.2
  let Q : ℝ × ℝ → ℝ≥0 × ℕ → CPath → ℝ := fun q i f => val Y G (fun c => sideRatio c q.1 q.2) (futC i.1 f)
  have hA : ∀ i f, A i f ∈ Icc (0 : ℝ) 1 := fun i f => (hZ i.2).der_mem (x0 _) f
  have hP : ∀ i f, (l.map fun q => P q i f).prod ∈ Icc (0 : ℝ) 1 := fun i f => (hZ i.2).rat_mem hl f
  have hQ : ∀ i f, (l.map fun q => Q q i f).prod ∈ Icc (0 : ℝ) 1 := fun i f => hY.rat_mem hl _
  have s0 : Small μ F A g := fun η hη => by
    refine Filter.eventually_curry_iff.2 ?_
    filter_upwards [near_step hcl hea hla hμ ha hab hY hZ one_pos one_lt_two hη] with t ht
    filter_upwards [ht] with m ⟨E, h1, h2, h3⟩
    refine ⟨E, h1, h2, fun f hf => ?_⟩
    obtain ⟨-, k2, -, k4⟩ := h3 f hf
    show |val (Z m) (H m) (fun c => (sideD c ((m : ℝ) + 2)⁻¹)⁻¹) f - g (t, m) f| ≤ η
    rw [val_of k2, g2 (t, m) f k2]; exact k4
  have s1 := s0.rpow hθ hA g1
  have s2 : Small μ F (fun i f => (l.map fun q => P q i f).prod) fun i f => (l.map fun q => Q q i f).prod := by
    refine Small.prod l (fun q hq η hη => ?_) (fun q hq i f => (hZ i.2).ratio_mem (hl q hq).1 (hl q hq).2 f)
      fun q hq i f => hY.ratio_mem (hl q hq).1 (hl q hq).2 _
    refine Filter.eventually_curry_iff.2 ?_
    filter_upwards [near_step hcl hea hla hμ ha hab hY hZ (hl q hq).1 (hl q hq).2 hη] with t ht
    filter_upwards [ht] with m ⟨E, h1, h2, h3⟩
    refine ⟨E, h1, h2, fun f hf => ?_⟩
    obtain ⟨k1, k2, k3, -⟩ := h3 f hf
    show |val (Z m) (H m) (fun c => sideRatio c q.1 q.2) f -
      val Y G (fun c => sideRatio c q.1 q.2) (futC t f)| ≤ η
    rw [val_of k2, val_of k1]; exact k3
  have hAθ : ∀ i f, A i f ^ θ ∈ Icc (0 : ℝ) 1 := fun i f => rpow_mem (hA i f) hθ
  have hgθ : ∀ i f, g i f ^ θ ∈ Icc (0 : ℝ) 1 := fun i f => rpow_mem (g1 i f) hθ
  have s3 := s1.mul s2 hgθ hP
  -- measurability and means
  have fz := fun m => ae_free_r hk (nearP_pos m) (three_nn ha hb)
  have dz := fun m => aem_der hk (nearP_pos m) (three_nn ha hb) (0 : Fin 2)
  have mz : ∀ (m : ℕ) {l' : List (ℝ × ℝ)}, Prs l' →
      AEMeasurable (wr ((m : ℝ) + 2)⁻¹ θ l') (chordal k (rW (nearP m) ![a, b, a])) := fun m l' hl' =>
    aem_wr (fz m) hl' (dz m) θ
  have lz := fun m => legal_nn (nearP_pos m) (three_nn ha hb)
  have ly := legal_nn oneP_pos (two_nn hb ha)
  have hn : Prs [] := fun q hq => absurd hq List.not_mem_nil
  have ry := aem_rat (ae_free_r hk oneP_pos (two_nn hb ha)) hl
  have e1 : ∀ i : ℝ≥0 × ℕ, ∫ c, wr ((i.2 : ℝ) + 2)⁻¹ θ l c ∂chordal k (rW (nearP i.2) ![a, b, a]) =
      ∫ f, A i f ^ θ * (l.map fun q => P q i f).prod ∂μ := fun i =>
    ((hZ i.2).mean_val hk.1 (lz _) (mz _ hl)).trans (integral_congr_ae ((hZ i.2).val_wr _ θ l))
  have w0 : ∀ i : ℝ≥0 × ℕ, val (Z i.2) (H i.2) (wr ((i.2 : ℝ) + 2)⁻¹ θ []) =ᵐ[μ] fun f => A i f ^ θ :=
    fun i => ((hZ i.2).val_wr _ θ []).trans (ae_of_all _ fun f => by simp [A])
  have e2 : ∀ i : ℝ≥0 × ℕ, ∫ c, wr ((i.2 : ℝ) + 2)⁻¹ θ [] c ∂chordal k (rW (nearP i.2) ![a, b, a]) =
      ∫ f, A i f ^ θ ∂μ := fun i =>
    ((hZ i.2).mean_val hk.1 (lz _) (mz _ hn)).trans (integral_congr_ae (w0 i))
  set R : CPath → ℝ := fun f => (l.map fun q => val Y G (fun c => sideRatio c q.1 q.2) f).prod with hR
  have e3 : ∫ c, rat l c ∂chordal k (rW ![1] ![b, a]) = ∫ f, R f ∂μ :=
    (hY.mean_val hk.1 ly ry).trans (integral_congr_ae (hY.val_rat l))
  have mR : AEStronglyMeasurable R μ := (hY.aem hk.1 ly ry).congr (hY.val_rat l)
  have hqm : ∀ t, Measure.QuasiMeasurePreserving (futC t) μ μ := fun t =>
    ⟨measurable_futC t, by rw [map_futC hμ t]⟩
  have mA : ∀ i, AEStronglyMeasurable (fun f => A i f ^ θ) μ := fun i =>
    ((hZ i.2).aem hk.1 (lz _) (mz _ hn)).congr (w0 i)
  have mg : ∀ i, Measurable fun f => g i f ^ θ := fun i => (gm i).pow_const θ
  have t1 := s3.tendsto (fun i f => mem_mul (hAθ i f) (hP i f)) (fun i f => mem_mul (hgθ i f) (hQ i f))
    (fun i => ((hZ i.2).aem hk.1 (lz _) (mz _ hl)).congr ((hZ i.2).val_wr _ θ l))
    fun i => (mg i).aestronglyMeasurable.mul (mR.comp_quasiMeasurePreserving (hqm i.1))
  have t2 := s1.tendsto hAθ hgθ mA fun i => (mg i).aestronglyMeasurable
  have e4 : ∀ i, ∫ f, g i f ^ θ * (l.map fun q => Q q i f).prod ∂μ =
      (∫ f, g i f ^ θ ∂μ) * ∫ f, R f ∂μ := fun i => by
    have h1 := mean_mul hμ (hZ i.2).setG (hZ i.2).null (mg i) mR.stronglyMeasurable_mk.measurable
      (s := i.1) fun f hf f' hf' hff => by rw [g3 i f hf f' hf' hff]
    rw [integral_congr_ae mR.ae_eq_mk, ← h1]
    refine integral_congr_ae ?_
    filter_upwards [(hqm i.1).ae mR.ae_eq_mk] with f hf
    rw [← hf]
  refine snd_lim ?_
  have t3 := t1.sub (t2.mul_const (∫ f, R f ∂μ))
  rw [zero_mul, sub_zero] at t3
  refine t3.congr fun i => ?_
  rw [e1, e2, e3, e4]; ring

end IGBlueprint.Lib.ExtYuOne
