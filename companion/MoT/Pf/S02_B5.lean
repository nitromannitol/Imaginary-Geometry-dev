import MoT.Pf.S02_B5a
import MoT.Pf.S02_B3b
import MoT.Pf.S02_B4

/-!
# Section 2, piece B5: the index fixes the law of a regenerative set

A scale invariant regenerative set whose next points have the Laplace transform of index `β < 1`
has the law of the closed range of the `β`-stable subordinator, as a whole process `t ↦ next F t`.
With `β = 1` the set is the half line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Pf.S02_B3 MoT.Pf.S02_B4a MoT.Pf.S02_B4
  MoT.Pf.S02_B5 MoT.Pf.S02_B3b
open scoped NNReal ENNReal

namespace MoT.Pf.S02_B5

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-! ## One time laws -/

def lapl {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ) (G : ℝ≥0 → Θ → ℝ≥0) (s : ℝ) (t : ℝ≥0) : ℝ :=
  ∫ ω, Real.exp (-(s * G t ω)) ∂Q

theorem meas_lapl {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ} [SFinite Q] {G : ℝ≥0 → Θ → ℝ≥0}
    (hG : Measurable (Function.uncurry G)) (s : ℝ) : Measurable (lapl Q G s) := by
  have h : Measurable fun p : ℝ≥0 × Θ => Real.exp (-(s * G p.1 p.2)) :=
    Real.measurable_exp.comp ((measurable_const.mul (measurable_coe_nnreal_real.comp hG)).neg)
  exact (h.stronglyMeasurable.integral_prod_right).measurable

theorem lapl_le {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ} [IsProbabilityMeasure Q] {G : ℝ≥0 → Θ → ℝ≥0}
    {s : ℝ} (hs : 0 ≤ s) (t : ℝ≥0) : ‖lapl Q G s t‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω => exp_le hs (G t ω))).trans ?_
  simp

theorem lapl_left {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ} [IsProbabilityMeasure Q] {G : ℝ≥0 → Θ → ℝ≥0}
    (h : Renews Q G) {s : ℝ} (hs : 0 ≤ s) {t : ℝ≥0} {x : ℕ → ℝ≥0} (hx : ∀ n, x n ≤ t) (hxt : Tendsto x atTop (𝓝 t)) :
    Tendsto (fun n => lapl Q G s (x n)) atTop (𝓝 (lapl Q G s t)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _)
    (fun n => ae_of_all _ fun ω => exp_le hs _) ?_
  · exact (Real.measurable_exp.comp ((measurable_const.mul
      (measurable_coe_nnreal_real.comp (h.meas_t (x n)))).neg)).aestronglyMeasurable
  · filter_upwards [h.good] with ω hω
    obtain ⟨A, hA, hv⟩ := hω
    have h1 : Tendsto (fun n => (G (x n) ω : ℝ)) atTop (𝓝 (G t ω : ℝ)) := by
      simp only [hv]
      exact NNReal.tendsto_coe.2 (tendsto_nx_left hA hx hxt)
    exact (Real.continuous_exp.tendsto _).comp (h1.const_mul s).neg

theorem eps_Ico {a b : ℝ≥0} (hab : a < b) : eps 1 (Ico a b) ≠ 0 := by
  have := isProb (lam := 1) one_pos
  have hreal : ∀ c : ℝ≥0, (eps 1).real (Ici c) = Real.exp (-(1 * c)) := by
    intro c
    rw [← tail_Ici one_pos c, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one]
  intro h0
  have h1 : (eps 1).real (Ici a) ≤ (eps 1).real (Ico a b) + (eps 1).real (Ici b) := by
    rw [← Ico_union_Ici_eq_Ici hab.le]
    exact measureReal_union_le _ _
  have h2 : (eps 1).real (Ico a b) = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
  rw [h2, zero_add, hreal, hreal, Real.exp_le_exp] at h1
  have : (a : ℝ) < b := by exact_mod_cast hab
  linarith

/-- From a property which holds at almost every time: a sequence of such times from below. -/
theorem exists_below {p : ℝ≥0 → Prop} (hp : ∀ᵐ t ∂eps 1, p t) {t : ℝ≥0} (ht : 0 < t) :
    ∃ x : ℕ → ℝ≥0, (∀ n, x n ≤ t) ∧ Tendsto x atTop (𝓝 t) ∧ ∀ n, p (x n) := by
  have h : ∀ n : ℕ, ∃ y, y ∈ Ico (t - 1 / (n + 1)) t ∧ p y := by
    intro n
    have hlt : t - 1 / ((n : ℝ≥0) + 1) < t := tsub_lt_self ht (by positivity)
    by_contra hc
    refine eps_Ico hlt (measure_mono_null (fun y hy hpy => hc ⟨y, hy, hpy⟩) (ae_iff.1 hp))
  choose x hx hpx using h
  refine ⟨x, fun n => (hx n).2.le, ?_, hpx⟩
  have h0 : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (t - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [tsub_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun n => (hx n).1) fun n => (hx n).2.le

/-- The double transforms fix the one time laws. -/
theorem identDistrib_one {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {D : ℝ≥0 → Ω → ℝ≥0} {D' : ℝ≥0 → Ω' → ℝ≥0} (h : Renews P D)
    (h' : Renews P' D')
    (heq : ∀ s lam : ℝ, 0 < s → 0 < lam → ∫ t, lapl P D s t ∂eps lam = ∫ t, lapl P' D' s t ∂eps lam)
    (t : ℝ≥0) : IdentDistrib (D t) (D' t) P P' := by
  have := isProb (lam := 1) one_pos
  have hg : ∀ s : ℝ, 0 < s → ∀ t : ℝ≥0, 0 < t → lapl P D s t = lapl P' D' s t := by
    intro s hs t ht
    have mg := meas_lapl (Q := P) h.meas s
    have mg' := meas_lapl (Q := P') h'.meas s
    have gi : Integrable (lapl P D s) (eps 1) := integrable_le_one mg (lapl_le hs.le)
    have gi' : Integrable (lapl P' D' s) (eps 1) := integrable_le_one mg' (lapl_le hs.le)
    have g0 : ∀ t, 0 ≤ lapl P D s t := fun t => integral_nonneg fun _ => (Real.exp_pos _).le
    have g0' : ∀ t, 0 ≤ lapl P' D' s t := fun t => integral_nonneg fun _ => (Real.exp_pos _).le
    set ν : Measure ℝ≥0 := (eps 1).withDensity fun t => ENNReal.ofReal (lapl P D s t) with hν
    set ν' : Measure ℝ≥0 := (eps 1).withDensity fun t => ENNReal.ofReal (lapl P' D' s t) with hν'
    have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal gi.2
    have : IsFiniteMeasure ν' := isFiniteMeasure_withDensity_ofReal gi'.2
    have lap : ∀ (k : ℝ≥0 → ℝ), Measurable k → (∀ t, 0 ≤ k t) → ∀ r : ℝ, 0 < r →
        ∫ x : ℝ≥0, Real.exp (-(r * x)) ∂(eps 1).withDensity (fun t => ENNReal.ofReal (k t))
          = 1 / (1 + r) * ∫ x, k x ∂eps (1 + r) := by
      intro k hk k0 r hr
      rw [integral_withDensity_eq_integral_toReal_smul hk.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        ← tilt hr.le one_pos hk]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [ENNReal.toReal_ofReal (k0 x), smul_eq_mul, mul_comm]
    have hνν : ν = ν' := by
      refine MoT.Pf.S02_Lap.ext_of_laplace fun r hr => ?_
      rw [hν, hν', lap _ mg g0 r hr, lap _ mg' g0' r hr]
      exact congrArg _ (heq s (1 + r) hs (by linarith))
    have hae : ∀ᵐ t ∂eps 1, lapl P D s t = lapl P' D' s t := by
      have h1 := (withDensity_eq_iff_of_sigmaFinite mg.ennreal_ofReal.aemeasurable
        mg'.ennreal_ofReal.aemeasurable).1 hνν
      filter_upwards [h1] with t ht
      exact (ENNReal.ofReal_eq_ofReal_iff (g0 t) (g0' t)).1 ht
    obtain ⟨x, hx, hxt, hxe⟩ := exists_below hae ht
    have l1 := lapl_left h hs.le hx hxt
    have l2 := lapl_left h' hs.le hx hxt
    exact tendsto_nhds_unique l1 (l2.congr fun n => (hxe n).symm)
  have mD := h.meas_t t
  have mD' := h'.meas_t t
  refine ⟨mD.aemeasurable, mD'.aemeasurable, ?_⟩
  rcases eq_zero_or_pos t with ht | ht
  · have z : ∀ᵐ ω ∂P, D t ω = 0 := by
      filter_upwards [h.good] with ω hω
      obtain ⟨A, hA, hv⟩ := hω
      rw [hv, ht, nx_zero hA]
    have z' : ∀ᵐ ω ∂P', D' t ω = 0 := by
      filter_upwards [h'.good] with ω hω
      obtain ⟨A, hA, hv⟩ := hω
      rw [hv, ht, nx_zero hA]
    rw [Measure.map_congr z, Measure.map_congr z', Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  · refine MoT.Pf.S02_Lap.ext_of_laplace fun s hs => ?_
    have m : Measurable fun x : ℝ≥0 => Real.exp (-(s * x)) := by fun_prop
    rw [integral_map mD.aemeasurable m.aestronglyMeasurable, integral_map mD'.aemeasurable m.aestronglyMeasurable]
    exact hg s hs t ht

/-! ## The regenerative set -/

variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E}

theorem renews_regen [IsProbabilityMeasure P] (h : MoT.Lev.IsRegen 𝓕 F X P) {D : ℝ≥0 → Ω → ℝ≥0} (hD : Ver P F D) :
    Renews P D := by
  have mafter : ∀ q, Measurable (after D q) := fun q => by
    refine Measurable.of_eval fun t => Measurable.sub ?_ (hD.meas_t q)
    exact hD.meas.comp (((hD.meas_t q).add measurable_const).prodMk measurable_id)
  have mD : Measurable fun ω t => D t ω := Measurable.of_eval fun t => hD.meas_t t
  have main : ∀ q, IdentDistrib (after D q) (fun ω t => D t ω) P P ∧
      ∀ G, MeasurableSet[(isStop h hD q).measurableSpace] G → ∀ B : Set (ℝ≥0 → ℝ≥0), MeasurableSet B →
        P (G ∩ after D q ⁻¹' B) = P G * P (after D q ⁻¹' B) := by
    intro q
    have hS := isStop h hD q
    have hSF : ∀ᵐ ω ∂P, D q ω ∈ F ω := by
      filter_upwards [hD.ae] with ω hω
      rw [hω.2 q]
      exact (nx_spec hω.1 q).1
    obtain ⟨hid, hind⟩ := h.restart (D q) hS hSF
    set D₁ : Ω → ℝ≥0 → ℝ≥0 := fun ω => MoT.Lev.next (MoT.Lev.shiftSet (F ω) (D q ω)) with hD₁
    have he : after D q =ᵐ[P] D₁ := by
      filter_upwards [hD.ae] with ω hω
      obtain ⟨hg, hv⟩ := hω
      funext u
      have e : nx (F ω) (D q ω + u) = D q ω + D₁ ω u := nx_add hg (D q ω) u
      show D (D q ω + u) ω - D q ω = D₁ ω u
      rw [hv (D q ω + u), e, add_tsub_cancel_left]
    refine ⟨?_, fun G hG B hB => ?_⟩
    · have h0 : IdentDistrib D₁ (fun ω => MoT.Lev.next (F ω)) P P := hid.comp measurable_fst
      have h2 : (fun ω => MoT.Lev.next (F ω)) =ᵐ[P] fun ω t => D t ω := by
        filter_upwards [hD.ae] with ω hω
        funext t
        exact (hω.2 t).symm
      exact (IdentDistrib.of_ae_eq (mafter q).aemeasurable he).trans
        (h0.trans (IdentDistrib.of_ae_eq h0.aemeasurable_snd h2))
    · have e1 : (G ∩ after D q ⁻¹' B : Set Ω) =ᵐ[P] (G ∩ D₁ ⁻¹' B : Set Ω) := by
        refine ae_eq_set_inter (ae_eq_refl G) ?_
        filter_upwards [he] with ω hω
        show (after D q ω ∈ B) = (D₁ ω ∈ B)
        rw [hω]
      have e2 : (after D q ⁻¹' B : Set Ω) =ᵐ[P] (D₁ ⁻¹' B : Set Ω) := by
        filter_upwards [he] with ω hω
        show (after D q ω ∈ B) = (D₁ ω ∈ B)
        rw [hω]
      rw [measure_congr e1, measure_congr e2]
      exact hind G hG (Prod.fst ⁻¹' B) (measurable_fst hB)
  refine ⟨hD.meas, ?_, fun q => (main q).1, fun n s q hsq => ?_⟩
  · filter_upwards [hD.ae] with ω hω
    exact ⟨F ω, hω.1, hω.2⟩
  · have hS := isStop h hD q
    set past : Ω → (Fin n → ℝ≥0) × ℝ≥0 := fun ω => (fun i => min (D (s i) ω) (D q ω), D q ω) with hpast
    have hm : ∀ (i : Fin n), Measurable[hS.measurableSpace] fun ω => min (D (s i) ω) (D q ω) := by
      intro i
      have hτ := (isStop h hD (s i)).min hS
      have h1 : Measurable[hτ.measurableSpace] fun ω => min (D (s i) ω) (D q ω) :=
        (WithTop.measurable_untopD (0 : ℝ≥0)).comp hτ.measurable
      exact h1.mono (hτ.measurableSpace_mono hS fun ω => min_le_right _ _) le_rfl
    have hSm : Measurable[hS.measurableSpace] (D q) := (WithTop.measurable_untopD (0 : ℝ≥0)).comp hS.measurable
    have mpast : Measurable[hS.measurableSpace] past := by
      let := hS.measurableSpace
      exact (Measurable.of_eval hm).prodMk hSm
    have hI : IndepFun past (after D q) P := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro C B hC hB
      exact (main q).2 (past ⁻¹' C) (mpast hC) B hB
    refine hI.congr ?_ EventuallyEq.rfl
    filter_upwards [hD.ae] with ω hω
    obtain ⟨hg, hv⟩ := hω
    refine Prod.ext ?_ rfl
    funext i
    show min (D (s i) ω) (D q ω) = D (s i) ω
    rw [min_eq_left]
    rw [hv, hv]
    exact nx_mono hg (hsq i)

/-! ## The closed range of the subordinator -/

section Range

/-- A dense sequence of labels. -/
def lab_seq (n : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 n

def rangeNext (w : ℝ≥0 → ℝ≥0) : ℝ≥0 → ℝ≥0 := next (closure (range fun n => w (lab_seq n)))

theorem measurable_rangeNext : Measurable rangeNext :=
  Measurable.of_eval fun t =>
    (measurable_next_closure t).comp (Measurable.of_eval fun n => measurable_pi_apply (lab_seq n))

/-- For a right continuous function the dense labels give the whole closed range. -/
theorem closure_lab {w : ℝ≥0 → ℝ≥0} (hw : ∀ v, ContinuousWithinAt w (Ioi v) v) :
    closure (range fun n => w (lab_seq n)) = closure (range w) := by
  refine Subset.antisymm (closure_mono (range_subset_iff.2 fun n => mem_range_self _))
    (closure_minimal (range_subset_iff.2 fun v => ?_) isClosed_closure)
  have h1 : v ∈ closure (Ioi v ∩ range (TopologicalSpace.denseSeq ℝ≥0)) := by
    have h2 := (TopologicalSpace.denseRange_denseSeq ℝ≥0).open_subset_closure_inter (isOpen_Ioi (a := v))
    have h3 : v ∈ closure (Ioi v) := by
      rw [closure_Ioi' ⟨v + 1, lt_add_one v⟩]
      exact self_mem_Ici
    exact closure_minimal h2 isClosed_closure h3
  have h4 := ((hw v).mono (inter_subset_left (t := range (TopologicalSpace.denseSeq ℝ≥0)))).mem_closure_image h1
  refine closure_mono ?_ h4
  rintro _ ⟨u, ⟨_, n, rfl⟩, rfl⟩
  exact ⟨n, rfl⟩

theorem rangeNext_eq {w : ℝ≥0 → ℝ≥0} (hw : ∀ v, ContinuousWithinAt w (Ioi v) v) (t : ℝ≥0) :
    rangeNext w t = next (closure (range w)) t := by rw [rangeNext, closure_lab hw]

/-- Up to a label at which it has passed `t`, the path stopped there gives the same next point. -/
theorem next_stopped {T : ℝ≥0 → ℝ≥0} (hT : Monotone T) {L t : ℝ≥0} (ht : t ≤ T L) :
    next (closure (range fun u => T (min u L))) t = next (closure (range T)) t := by
  set A := closure (range T) with hA
  set B := closure (range fun u => T (min u L)) with hB
  have hBA : B ⊆ A := closure_mono (range_subset_iff.2 fun u => mem_range_self _)
  have hL : T L ∈ B ∩ Ici t := ⟨subset_closure ⟨L, by simp⟩, ht⟩
  have hAne : (A ∩ Ici t).Nonempty := ⟨_, hBA hL.1, ht⟩
  show sInf (B ∩ Ici t) = sInf (A ∩ Ici t)
  refine le_antisymm ?_ (csInf_le_csInf (OrderBot.bddBelow _) ⟨_, hL⟩ (inter_subset_inter_left _ hBA))
  have hmem := (isClosed_closure.inter isClosed_Ici).csInf_mem hAne (OrderBot.bddBelow _)
  rcases le_or_gt (T L) (sInf (A ∩ Ici t)) with h1 | h1
  · exact (csInf_le (OrderBot.bddBelow _) hL).trans h1
  · refine csInf_le (OrderBot.bddBelow _) ⟨?_, hmem.2⟩
    set x := sInf (A ∩ Ici t)
    have h2 : x ∈ closure (Iio (T L) ∩ range T) := isOpen_Iio.inter_closure ⟨h1, hmem.1⟩
    refine closure_mono ?_ h2
    rintro _ ⟨h3, v, rfl⟩
    have hv : v ≤ L := (hT.reflect_lt h3).le
    exact ⟨v, by simp [min_eq_left hv]⟩

end Range

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {β : ℝ}
  {N : Ω' → Measure (ℝ≥0 × ℝ≥0)}

attribute [local irreducible] lc in
/-- A measurable version of the next points of the closed range. -/
theorem exists_range_ver (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P') :
    ∃ D : ℝ≥0 → Ω' → ℝ≥0, Measurable (Function.uncurry D) ∧ ∀ᵐ ω ∂P',
      ((∀ v, ContinuousWithinAt (subT (N ω)) (Ioi v) v) ∧ Monotone (subT (N ω))) ∧
        Good (subRange (N ω)) ∧ ∀ t, D t ω = next (subRange (N ω)) t := by
  have hV : ∀ n, AEMeasurable (fun ω => subT (N ω) (lab_seq n)) P' := fun n => aemeasurable_subT hN _
  obtain ⟨a, ma, hae⟩ : ∃ a : Ω' → ℕ → ℝ≥0, Measurable a ∧ ∀ᵐ ω ∂P', ∀ n, a ω n = subT (N ω) (lab_seq n) := by
    refine ⟨fun ω n => (hV n).mk _ ω, Measurable.of_eval fun n => (hV n).measurable_mk, ?_⟩
    rw [ae_all_iff]
    exact fun n => (hV n).ae_eq_mk.symm
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : Ω' → ℝ≥0 → ℝ≥0, ∀ ω t, D₀ ω t = next (closure (range (a ω))) t :=
    ⟨_, fun _ _ => rfl⟩
  have mD₀ : Measurable D₀ := by
    refine Measurable.of_eval fun t => ?_
    simp only [hD₀]
    exact (measurable_next_closure t).comp ma
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ≥0 → Ω' → ℝ≥0, ∀ t ω, D t ω = lc (D₀ ω) t := ⟨_, fun _ _ => rfl⟩
  have mD : Measurable (Function.uncurry D) := by
    have h3 : Measurable fun p : ℝ≥0 × Ω' => (D₀ p.2, p.1) := (mD₀.comp measurable_snd).prodMk measurable_fst
    have e : Function.uncurry D = (fun q : (ℝ≥0 → ℝ≥0) × ℝ≥0 => lc q.1 q.2) ∘ fun p : ℝ≥0 × Ω' => (D₀ p.2, p.1) := by
      funext p
      exact hDdef p.1 p.2
    rw [e]
    exact measurable_lc.comp h3
  have reg : ∀ᵐ ω ∂P', (∀ v, ContinuousWithinAt (subT (N ω)) (Ioi v) v) ∧ Monotone (subT (N ω)) ∧
      subT (N ω) 0 = 0 ∧ Tendsto (subT (N ω)) atTop atTop := by
    filter_upwards [(sub_stable hβ hN).cadlag, sub_strictMono hβ hN, (sub_stable hβ hN).zero] with ω h1 h2 h3
    refine ⟨fun v => ?_, h2.1.monotone, by exact_mod_cast h3, h2.2⟩
    have h4 := continuous_real_toNNReal.continuousAt.comp_continuousWithinAt (h1.1 v)
    simp only [Function.comp_def, path, Real.toNNReal_coe] at h4
    exact h4
  have good : ∀ᵐ ω ∂P', Good (subRange (N ω)) ∧ ∀ t, D t ω = next (subRange (N ω)) t := by
    filter_upwards [reg, hae] with ω ⟨hrc, hmono, h0, hinf⟩ he
    have hg : Good (subRange (N ω)) := by
      refine ⟨isClosed_closure, subset_closure ⟨0, h0⟩, fun ⟨b, hb⟩ => ?_⟩
      obtain ⟨v, hv⟩ := (hinf.eventually_gt_atTop b).exists
      exact (not_lt.2 (hb (subset_closure (mem_range_self v)))) hv
    have e : closure (range (a ω)) = subRange (N ω) := by
      have : a ω = fun n => subT (N ω) (lab_seq n) := funext he
      rw [this, closure_lab hrc, subRange]
    have hv : ∀ t, D₀ ω t = nx (subRange (N ω)) t := fun t => by
      rw [hD₀, e]; rfl
    exact ⟨hg, fun t => (hDdef t ω).trans ((lc_eq hg hv t).trans (hv t))⟩
  refine ⟨D, mD, ?_⟩
  filter_upwards [reg, good] with ω h1 h2
  exact ⟨⟨h1.1, h1.2.1⟩, h2⟩

attribute [local irreducible] lc rangeNext in
/-- The subordinator side: a renewal process which gives the next points of the closed range. -/
theorem exists_range (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P') :
    ∃ D : ℝ≥0 → Ω' → ℝ≥0, Renews P' D ∧ ∀ᵐ ω ∂P', ∀ t, D t ω = next (subRange (N ω)) t := by
  obtain ⟨D, mD, good0⟩ := exists_range_ver hβ hN
  have good : ∀ᵐ ω ∂P', Good (subRange (N ω)) ∧ ∀ t, D t ω = next (subRange (N ω)) t := good0.mono fun _ h => h.2
  have reg : ∀ᵐ ω ∂P', (∀ v, ContinuousWithinAt (subT (N ω)) (Ioi v) v) ∧ Monotone (subT (N ω)) :=
    good0.mono fun _ h => h.1
  have key : ∀ q : ℝ≥0, IdentDistrib (after D q) (fun ω t => D t ω) P' P' ∧
      ∀ (n : ℕ) (s : Fin n → ℝ≥0), (∀ i, s i ≤ q) →
        IndepFun (fun ω => (fun i => D (s i) ω, D q ω)) (after D q) P' := by
    intro q
    set V : Ω' → ℝ≥0 → ℝ≥0 := fun ω u => subT (N ω) (min u (invR (subT (N ω)) q)) with hVdef
    set W : Ω' → ℝ≥0 → ℝ≥0 :=
      fun ω u => subT (N ω) (invR (subT (N ω)) q + u) - subT (N ω) (invR (subT (N ω)) q) with hWdef
    obtain ⟨hind, hid⟩ := sub_restart hβ hN q
    have mafter : Measurable (after D q) := by
      have mq : Measurable (D q) := mD.comp measurable_prodMk_left
      refine Measurable.of_eval fun t => Measurable.sub ?_ mq
      exact mD.comp ((mq.add measurable_const).prodMk measurable_id)
    have facts : ∀ᵐ ω ∂P', after D q ω = rangeNext (W ω) ∧ (fun t => D t ω) = rangeNext (subT (N ω)) ∧
        D q ω = rangeNext (V ω) q ∧ ∀ s, s ≤ q → D s ω = rangeNext (V ω) s := by
      filter_upwards [good, reg, (sub_next hβ hN q).2] with ω ⟨hg, hv⟩ ⟨hrc, hmono⟩ ⟨h1, h2⟩
      set L := invR (subT (N ω)) q with hL
      have hqL : q ≤ subT (N ω) L := by
        rw [← h1]
        exact (nx_spec hg q).2
      have hrcW : ∀ v, ContinuousWithinAt (W ω) (Ioi v) v := by
        intro v
        have h3 : ContinuousWithinAt (fun u => subT (N ω) (L + u)) (Ioi v) v :=
          (hrc (L + v)).comp (continuous_const_add L).continuousWithinAt
            fun u hu => show L + v < L + u from add_lt_add_of_le_of_lt le_rfl hu
        exact h3.sub continuousWithinAt_const
      have hrcV : ∀ v, ContinuousWithinAt (V ω) (Ioi v) v := by
        intro v
        rcases lt_or_ge v L with h3 | h3
        · have h4 : V ω =ᶠ[𝓝 v] subT (N ω) := by
            filter_upwards [Iio_mem_nhds h3] with u hu
            show subT (N ω) (min u L) = _
            rw [min_eq_left hu.le]
          exact (hrc v).congr_of_eventuallyEq (h4.filter_mono nhdsWithin_le_nhds) h4.self_of_nhds
        · refine (continuousWithinAt_const (b := subT (N ω) L)).congr (fun u hu => ?_) ?_
          · show subT (N ω) (min u L) = _
            rw [min_eq_right (h3.trans (le_of_lt hu))]
          · show subT (N ω) (min v L) = _
            rw [min_eq_right h3]
      have hs : ∀ s, s ≤ q → D s ω = rangeNext (V ω) s := by
        intro s hs
        rw [hv s, rangeNext_eq hrcV]
        exact (next_stopped hmono (hs.trans hqL)).symm
      refine ⟨?_, ?_, hs q le_rfl, hs⟩
      · funext t
        have hSA : D q ω ∈ subRange (N ω) := by rw [hv q]; exact (nx_spec hg q).1
        have e : nx (subRange (N ω)) (D q ω + t) = D q ω + nx {x | D q ω + x ∈ subRange (N ω)} t :=
          nx_add hg (D q ω) t
        have e2 : {x | D q ω + x ∈ subRange (N ω)} = closure (range (W ω)) := by
          have : D q ω = subT (N ω) L := (hv q).trans h1
          rw [this]
          exact h2
        show D (D q ω + t) ω - D q ω = rangeNext (W ω) t
        rw [hv (D q ω + t), rangeNext_eq hrcW]
        show nx (subRange (N ω)) (D q ω + t) - D q ω = _
        rw [e, add_tsub_cancel_left, e2]
        rfl
      · funext t
        rw [hv t, rangeNext_eq hrc]
        rfl
    have mr := measurable_rangeNext
    refine ⟨?_, fun n s hsq => ?_⟩
    · have h1 : IdentDistrib (fun ω => rangeNext (W ω)) (fun ω => rangeNext (subT (N ω))) P' P' := hid.comp mr
      have e1 : after D q =ᵐ[P'] fun ω => rangeNext (W ω) := facts.mono fun ω h => h.1
      have e2 : (fun ω => rangeNext (subT (N ω))) =ᵐ[P'] fun ω t => D t ω := facts.mono fun ω h => h.2.1.symm
      exact (IdentDistrib.of_ae_eq mafter.aemeasurable e1).trans
        (h1.trans (IdentDistrib.of_ae_eq h1.aemeasurable_snd e2))
    · set H : (ℝ≥0 → ℝ≥0) → (Fin n → ℝ≥0) × ℝ≥0 := fun w => (fun i => rangeNext w (s i), rangeNext w q) with hH
      have mH : Measurable H :=
        (Measurable.of_eval fun i => (measurable_pi_apply (s i)).comp mr).prodMk ((measurable_pi_apply q).comp mr)
      have h1 : IndepFun (fun ω => H (V ω)) (fun ω => rangeNext (W ω)) P' :=
        hind.comp (mH.comp measurable_snd) mr
      refine h1.congr ?_ (facts.mono fun ω h => h.1.symm)
      filter_upwards [facts] with ω h
      refine Prod.ext (funext fun i => ?_) h.2.2.1.symm
      exact (h.2.2.2 (s i) (hsq i)).symm
  refine ⟨D, ⟨mD, ?_, fun q => (key q).1, fun n s q hsq => (key q).2 n s hsq⟩, good.mono fun ω h => h.2⟩
  filter_upwards [good] with ω h
  exact ⟨_, h.1, h.2⟩

end MoT.Pf.S02_B5

/-! ## The two theorems -/

namespace MoT.Pf.S02_B5

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

theorem regen_law {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E}
    (h : MoT.Lev.IsRegen 𝓕 F X P) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hidx : ∀ s lam : ℝ, 0 < s → 0 < lam →
      ∫ t, (∫ ω, Real.exp (-s * MoT.Lev.next (F ω) t.toNNReal) ∂P) ∂expMeasure lam = 1 - (s / (s + lam)) ^ β)
    {N : Ω' → Measure (ℝ≥0 × ℝ≥0)} (hN : IsPoisson N (stableInt β) P') :
    IdentDistrib (fun ω => MoT.Lev.next (F ω)) (fun ω => MoT.Lev.next (subRange (N ω))) P P' := by
  obtain ⟨D, hD⟩ := exists_ver h
  obtain ⟨D', hR', he'⟩ := exists_range hβ hN
  have hR := renews_regen h hD
  have e : (fun ω t => D t ω) =ᵐ[P] fun ω => MoT.Lev.next (F ω) := by
    filter_upwards [hD.ae] with ω hω
    funext t
    exact hω.2 t
  have e' : (fun ω t => D' t ω) =ᵐ[P'] fun ω => MoT.Lev.next (subRange (N ω)) := by
    filter_upwards [he'] with ω hω
    funext t
    exact hω t
  have heq : ∀ s lam : ℝ, 0 < s → 0 < lam → ∫ t, lapl P D s t ∂eps lam = ∫ t, lapl P' D' s t ∂eps lam := by
    intro s lam hs hl
    have h1 : ∫ t, lapl P D s t ∂eps lam = 1 - (s / (s + lam)) ^ β := by
      rw [← hidx s lam hs hl, next_int hD]
      rfl
    have h2 : ∫ t, lapl P' D' s t ∂eps lam = 1 - (s / (s + lam)) ^ β := by
      rw [← sub_next_exp hβ hN hs hl, eps,
        integral_map measurable_real_toNNReal.aemeasurable (meas_lapl hR'.meas s).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae ?_)
      filter_upwards [he'] with ω hω
      show Real.exp (-(s * D' t.toNNReal ω)) = Real.exp (-s * next (subRange (N ω)) t.toNNReal)
      rw [hω, neg_mul]
    rw [h1, h2]
  have hid := identDistrib_of_renews hR hR' (identDistrib_one hR hR' heq)
  exact (IdentDistrib.of_ae_eq hid.aemeasurable_fst e).symm.trans
    (hid.trans (IdentDistrib.of_ae_eq hid.aemeasurable_snd e'))

theorem regen_one {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0}
    {X : ℝ≥0 → Ω → E} (h : MoT.Lev.IsRegen 𝓕 F X P)
    (hidx : ∀ s lam : ℝ, 0 < s → 0 < lam →
      ∫ t, (∫ ω, Real.exp (-s * MoT.Lev.next (F ω) t.toNNReal) ∂P) ∂expMeasure lam = 1 - s / (s + lam)) :
    ∀ᵐ ω ∂P, F ω = univ := by
  obtain ⟨D, hD⟩ := exists_ver h
  have := isProb (lam := 1) one_pos
  have hge : ∀ᵐ ω ∂P, ∀ t, t ≤ D t ω := by
    filter_upwards [hD.ae] with ω hω t
    rw [hω.2]
    exact (nx_spec hω.1 t).2
  have hle : ∀ t : ℝ≥0, lapl P D 1 t ≤ Real.exp (-t) := by
    intro t
    have h1 : lapl P D 1 t ≤ ∫ _ω, Real.exp (-t) ∂P := by
      refine integral_mono_ae (integrable_le_one ?_ fun ω => exp_le zero_le_one _) (integrable_const _) ?_
      · exact (meas_e hD 1).comp measurable_prodMk_left
      · filter_upwards [hge] with ω hω
        have : (t : ℝ) ≤ D t ω := by exact_mod_cast hω t
        exact Real.exp_le_exp.2 (by linarith)
    simpa using h1
  have mg := meas_lapl (Q := P) hD.meas 1
  have me : Measurable fun t : ℝ≥0 => Real.exp (-t) := by fun_prop
  have ie : Integrable (fun t : ℝ≥0 => Real.exp (-t)) (eps 1) :=
    integrable_le_one me fun t => by simpa using exp_le (s := 1) zero_le_one t
  have ig : Integrable (lapl P D 1) (eps 1) := integrable_le_one mg (lapl_le zero_le_one)
  have e1 : ∫ t : ℝ≥0, Real.exp (-t) ∂eps 1 = 1 / 2 := by
    have h1 := tilt (a := 1) (mu := 1) zero_le_one one_pos (f := fun _ => (1 : ℝ)) measurable_const
    have := isProb (lam := 1 + 1) (by norm_num)
    simp only [mul_one, one_mul, integral_const, probReal_univ, one_smul] at h1
    rw [h1]; norm_num
  have e2 : ∫ t, lapl P D 1 t ∂eps 1 = 1 / 2 := by
    have h1 := hidx 1 1 one_pos one_pos
    rw [next_int hD] at h1
    have h2 : ∫ t, lapl P D 1 t ∂eps 1 = 1 - 1 / (1 + 1) := h1
    rw [h2]; norm_num
  have hae : ∀ᵐ t ∂eps 1, lapl P D 1 t = Real.exp (-t) :=
    (integral_eq_iff_of_ae_le ig ie (ae_of_all _ hle)).1 (by rw [e1, e2])
  have hpt : ∀ t : ℝ≥0, lapl P D 1 t = Real.exp (-t) → ∀ᵐ ω ∂P, t ∈ F ω := by
    intro t ht
    have i1 : Integrable (fun ω => Real.exp (-(1 * D t ω))) P :=
      integrable_le_one ((meas_e hD 1).comp measurable_prodMk_left) fun ω => exp_le zero_le_one _
    have h1 : ∀ᵐ ω ∂P, Real.exp (-(1 * D t ω)) = Real.exp (-t) := by
      refine (integral_eq_iff_of_ae_le i1 (integrable_const _) ?_).1 ?_
      · filter_upwards [hge] with ω hω
        have : (t : ℝ) ≤ D t ω := by exact_mod_cast hω t
        exact Real.exp_le_exp.2 (by linarith)
      · simpa [lapl] using ht
    filter_upwards [h1, hD.ae] with ω h2 hω
    have h3 : D t ω = t := by
      rw [Real.exp_eq_exp, one_mul, neg_inj] at h2
      exact_mod_cast h2
    have h4 := (nx_spec hω.1 t).1
    rwa [← hω.2 t, h3] at h4
  have hdense : ∀ n : ℕ × ℕ, ∃ y : ℝ≥0, y ∈ Ico (TopologicalSpace.denseSeq ℝ≥0 n.1)
      (TopologicalSpace.denseSeq ℝ≥0 n.1 + 1 / (n.2 + 1)) ∧ lapl P D 1 y = Real.exp (-y) := by
    intro n
    have hlt : TopologicalSpace.denseSeq ℝ≥0 n.1 < TopologicalSpace.denseSeq ℝ≥0 n.1 + 1 / ((n.2 : ℝ≥0) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    by_contra hc
    exact eps_Ico hlt (measure_mono_null (fun y hy hpy => hc ⟨y, hy, hpy⟩) (ae_iff.1 hae))
  choose y hy hye using hdense
  have hall : ∀ᵐ ω ∂P, ∀ n, y n ∈ F ω := ae_all_iff.2 fun n => hpt _ (hye n)
  filter_upwards [hall, h.closed] with ω h1 h2
  refine eq_univ_of_forall fun t => ?_
  rw [← h2.closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hδ)
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_dist_lt t (half_pos hδ)
  refine ⟨y (m, k), h1 _, ?_⟩
  have h3 := hy (m, k)
  have h4 : dist (TopologicalSpace.denseSeq ℝ≥0 m) (y (m, k)) ≤ 1 / (k + 1) := by
    rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h3.1))]
    have h5 : (y (m, k) : ℝ) < TopologicalSpace.denseSeq ℝ≥0 m + 1 / (k + 1) := by exact_mod_cast h3.2
    linarith
  calc dist t (y (m, k)) ≤ dist t (TopologicalSpace.denseSeq ℝ≥0 m)
        + dist (TopologicalSpace.denseSeq ℝ≥0 m) (y (m, k)) := dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add hm (h4.trans_lt hk)
    _ = δ := add_halves δ

end MoT.Pf.S02_B5
