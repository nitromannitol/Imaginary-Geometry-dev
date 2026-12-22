import IGBlueprint.Lib.N61_4FinBro
import InteractingSLE.Foundations.Brownian.Existence

/-!
# Node 61.4: planar Brownian motion does not hit a polar set

`planar_of_pair`: two independent real Brownian motions have versions which form a planar Brownian motion for one filtration.
**`brownStep : BrownStep`.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N61_4Fin

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B C : ℝ≥0 → Ω → ℝ}

/-- The past of two processes. -/
def past (B C : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : (Iic t → ℝ) × (Iic t → ℝ) := (fun r => B r ω, fun r => C r ω)

theorem past_meas (hB : ∀ t, Measurable (B t)) (hC : ∀ t, Measurable (C t)) (t : ℝ≥0) : Measurable (past B C t) := by
  unfold past
  exact (measurable_pi_iff.2 fun r : Iic t => hB r).prodMk (measurable_pi_iff.2 fun r : Iic t => hC r)

/-- The filtration of two processes. -/
def pastF (B C : ℝ≥0 → Ω → ℝ) (hB : ∀ t, Measurable (B t)) (hC : ∀ t, Measurable (C t)) : Filtration ℝ≥0 mΩ where
  seq t := MeasurableSpace.comap (past B C t) inferInstance
  mono' s t hst := by
    have hres : Measurable (fun p : (Iic t → ℝ) × (Iic t → ℝ) =>
        ((fun r : Iic s => p.1 ⟨r, r.2.trans hst⟩), (fun r : Iic s => p.2 ⟨r, r.2.trans hst⟩))) :=
      (measurable_pi_iff.2 fun r => (measurable_pi_apply _).comp measurable_fst).prodMk
        (measurable_pi_iff.2 fun r => (measurable_pi_apply _).comp measurable_snd)
    exact (hres.comp (Measurable.of_comap_le (le_refl (MeasurableSpace.comap (past B C t) inferInstance)))).comap_le
  le' t := (past_meas hB hC t).comap_le

/-- Independence of two pairs from the independence of the processes and of each pair. -/
theorem indep_pairs [IsProbabilityMeasure P] {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] {a : Ω → α} {b : Ω → β} {c : Ω → γ} {d : Ω → δ} (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hd : Measurable d) (hab : IndepFun a b P) (hcd : IndepFun c d P)
    (h : IndepFun (fun ω => (a ω, b ω)) (fun ω => (c ω, d ω)) P) :
    IndepFun (fun ω => (a ω, c ω)) (fun ω => (b ω, d ω)) P := by
  have hac : IndepFun a c P := h.comp measurable_fst measurable_fst
  have hbd : IndepFun b d P := h.comp measurable_snd measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)] at hab hcd h hac hbd ⊢
  have e : (fun ω => ((a ω, c ω), (b ω, d ω))) =
      (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘ fun ω => ((a ω, b ω), (c ω, d ω)) := rfl
  have : IsProbabilityMeasure (P.map a) := (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map b) := (Measure.isProbabilityMeasure_map_iff hb.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map c) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map d) := (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).2 inferInstance
  rw [e, ← Measure.map_map PlanarBM.measurable_rearrange (by fun_prop), h, hab, hcd, PlanarBM.map_rearrange, hac, hbd]

theorem planar_of_good (hB : IsBrownianReal B P) (hC : IsBrownianReal C P) (hBm : ∀ t, Measurable (B t))
    (hCm : ∀ t, Measurable (C t)) (hBc : ∀ ω, Continuous (B · ω)) (hCc : ∀ ω, Continuous (C · ω))
    [IsProbabilityMeasure P] (h : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P) (z : ℂ) :
    IsPlanarBrownian (pastF B C hBm hCm) (fun t ω => z + (B t ω : ℂ) + (C t ω : ℂ) * Complex.I) P := by
  set Z : ℝ≥0 → Ω → ℂ := fun t ω => z + (B t ω : ℂ) + (C t ω : ℂ) * Complex.I with hZ
  have hinc : ∀ s t : ℝ≥0, (fun ω => Z t ω - Z s ω) = (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∘
      (fun ω => (B t ω - B s ω, C t ω - C s ω)) := by
    intro s t; funext ω; simp only [hZ, Function.comp_apply]; push_cast; ring
  have hemb : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
  refine ⟨fun t => ?_, fun ω => ?_, fun s t hst => ?_, fun s t hst => ?_⟩
  · have hg : Measurable (fun p : (Iic t → ℝ) × (Iic t → ℝ) =>
        z + (p.1 ⟨t, mem_Iic.2 le_rfl⟩ : ℂ) + (p.2 ⟨t, mem_Iic.2 le_rfl⟩ : ℂ) * Complex.I) := by fun_prop
    exact hg.comp (Measurable.of_comap_le (le_refl (MeasurableSpace.comap (past B C t) inferInstance)))
  · exact (continuous_const.add (Complex.continuous_ofReal.comp (hBc ω))).add
      ((Complex.continuous_ofReal.comp (hCc ω)).mul continuous_const)
  · have one : ∀ {A : ℝ≥0 → Ω → ℝ}, IsBrownianReal A P →
        IndepFun (fun ω => A t ω - A s ω) (fun ω => fun r : Iic s => A r ω) P := fun {A} hA => by
      have hkey : (fun ω => A t ω - A s ω) = (fun f : ℝ≥0 → ℝ => f (t - s)) ∘ (fun ω u => A (s + u) ω - A s ω) := by
        funext ω; simp [add_tsub_cancel_of_le hst]
      rw [hkey]
      exact (hA.toIsPreBrownianReal.indepFun_shift s).comp (measurable_pi_apply _) measurable_id
    have hr : Measurable fun f : ℝ≥0 → ℝ => (f t - f s, fun r : Iic s => f r) :=
      ((measurable_pi_apply t).sub (measurable_pi_apply s)).prodMk (measurable_pi_iff.2 fun r => measurable_pi_apply _)
    have hind := indep_pairs ((hBm t).sub (hBm s)) (measurable_pi_iff.2 fun r : Iic s => hBm r) ((hCm t).sub (hCm s))
      (measurable_pi_iff.2 fun r : Iic s => hCm r) (one hB) (one hC) (h.comp hr hr)
    rw [IndepFun_iff_Indep] at hind
    refine indep_of_indep_of_le_left hind ?_
    rw [hinc s t]
    exact (hemb.comp (Measurable.of_comap_le le_rfl)).comap_le
  · have hlaw : ∀ {A : ℝ≥0 → Ω → ℝ}, IsBrownianReal A P → P.map (fun ω => A t ω - A s ω) = gaussianReal 0 (t - s) := fun {A} hA => by
      have h := (hA.toIsPreBrownianReal.hasLaw_sub t s).map_eq
      have h0 : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
      have hd : nndist t.1 s.1 = t - s := by
        ext
        simp only [coe_nndist, NNReal.val_eq_coe, Real.dist_eq, NNReal.coe_sub hst]
        exact abs_of_nonneg h0
      rw [hd] at h
      exact h
    have hBC : IndepFun (fun ω => B t ω - B s ω) (fun ω => C t ω - C s ω) P :=
      h.comp ((measurable_pi_apply t).sub (measurable_pi_apply s)) ((measurable_pi_apply t).sub (measurable_pi_apply s))
    have mB : Measurable fun ω => B t ω - B s ω := (hBm t).sub (hBm s)
    have mC : Measurable fun ω => C t ω - C s ω := (hCm t).sub (hCm s)
    rw [indepFun_iff_map_prod_eq_prod_map_map mB.aemeasurable mC.aemeasurable, hlaw hB, hlaw hC] at hBC
    rw [hinc s t, ← Measure.map_map hemb (mB.prodMk mC), hBC, planarGaussian]
    congr 1
    funext p
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]

/-- A planar Brownian motion, restarted at the time `r`. -/
theorem planar_shift {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℂ} (h : IsPlanarBrownian 𝓕 Z P) (r : ℝ≥0) :
    IsPlanarBrownian (⟨fun t => 𝓕 (r + t), fun _ _ hst => 𝓕.mono (add_le_add_right hst r), fun _ => 𝓕.le _⟩ : Filtration ℝ≥0 mΩ)
      (fun t => Z (r + t)) P := by
  refine ⟨fun t => h.measurable _, fun ω => (h.continuous ω).comp (continuous_const.add continuous_id),
    fun s t hst => h.indep _ _ (add_le_add_right hst r), fun s t hst => ?_⟩
  rw [h.map_sub _ _ (add_le_add_right hst r), add_tsub_add_eq_tsub_left]

/-- **Step 5.** -/
theorem brownStep : BrownStep := by
  rintro D E ⟨hD, v, hv, hv0, hvE⟩ z e B C hP hB hC hBC r
  have : IsProbabilityMeasure e.law := hP
  obtain ⟨B', b1, b2, -, b4, b5⟩ := QuantumZipper.RS.exists_good_version0 hB
  obtain ⟨C', c1, c2, -, c4, c5⟩ := QuantumZipper.RS.exists_good_version0 hC
  have hind : IndepFun (fun x t => B' t x) (fun x t => C' t x) e.law := by
    refine hBC.congr ?_ ?_
    · filter_upwards [b5] with x hx; funext t; exact (hx t).symm
    · filter_upwards [c5] with x hx; funext t; exact (hx t).symm
  have h1 := ae_not_blow (planar_shift (planar_of_good b4 c4 b1 c1 b2 c2 hind z) r) hD hv hv0
  filter_upwards [h1, b5, c5] with x hx hb hc
  intro p t ht hs htE
  have hp : ∀ t, z + (B' t x : ℂ) + (C' t x : ℂ) * Complex.I = p t := fun t => by rw [hb, hc]
  simp only [hp] at hx
  have hpc : Continuous p := by
    have h2 : p = fun t => z + (B' t x : ℂ) + (C' t x : ℂ) * Complex.I := (funext hp).symm
    rw [h2]
    exact (continuous_const.add (Complex.continuous_ofReal.comp (b2 x))).add
      ((Complex.continuous_ofReal.comp (c2 x)).mul continuous_const)
  have htr : r + (t - r) = t := add_tsub_cancel_of_le ht.le
  refine hx ⟨t - r, tsub_pos_of_lt ht, fun s hst => hs _ ⟨le_self_add, ?_⟩, ?_⟩
  · calc r + s < r + (t - r) := by gcongr
      _ = t := htr
  · refine (hvE _ htE).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h2 : Tendsto (fun s => p (r + s)) (𝓝 (t - r)) (𝓝 (p (r + (t - r)))) :=
        (hpc.comp (continuous_const.add continuous_id)).tendsto _
      rw [htr] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hst
      refine hs _ ⟨le_self_add, ?_⟩
      calc r + s < r + (t - r) := by have : s < t - r := hst; gcongr
        _ = t := htr

end IGBlueprint.Lib.N61_4Fin
