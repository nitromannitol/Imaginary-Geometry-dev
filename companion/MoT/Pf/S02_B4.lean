import MoT.LevRegenDef
import MoT.Pf.S02_B4a

/-!
# 2.B4: the index of a scale invariant regenerative set

For a regenerative set `F` in the sense of `MoT.Lev.IsRegen` there is one `β ∈ (0,1]` with
`E e^{-s next(ξ)} = 1 - (s/(s+λ))^β` for `ξ` exponential of rate `λ`, and `β` fixes the law of `next F t`.

The proof uses one restart, at `next F m` with `m` exponential: the minimum of two exponential variables is exponential, so
`ψ = 1 - E e^{-s next(ξ_λ)}` satisfies `ψ(s, λ+μ) = ψ(s, λ) ψ(s+λ, μ)`; scale invariance makes `ψ` a function of `s/(s+λ)`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open MoT.Pf.S02_B4a

namespace MoT.Pf.S02_B4

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
variable {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E}

/-- A measurable version of `(t, ω) ↦ next (F ω) t`. -/
structure Ver (P : Measure Ω) (F : Ω → Set ℝ≥0) (D : ℝ≥0 → Ω → ℝ≥0) : Prop where
  meas : Measurable (Function.uncurry D)
  ae : ∀ᵐ ω ∂P, Good (F ω) ∧ ∀ t, D t ω = nx (F ω) t

theorem exists_ver (h : MoT.Lev.IsRegen 𝓕 F X P) : ∃ D, Ver P F D := by
  obtain ⟨Y, hY, hYae⟩ : AEMeasurable (fun ω => MoT.Lev.next (F ω)) P := (h.dilation 1 one_pos).aemeasurable_snd
  refine ⟨fun t ω => (limsup (fun n => (Y ω (dy n t) : ℝ≥0∞)) atTop).toNNReal, ?_, ?_⟩
  · refine Measurable.ennreal_toNNReal (Measurable.limsup fun n => Measurable.coe_nnreal_ennreal ?_)
    have h1 : Measurable fun p : ℕ × Ω => Y p.2 ((p.1 : ℝ≥0) / 2 ^ n) :=
      measurable_from_prod_countable_right fun k => (measurable_pi_apply ((k : ℝ≥0) / 2 ^ n)).comp hY
    have h2 : Measurable fun p : ℝ≥0 × Ω => (⌊p.1 * 2 ^ n⌋₊, p.2) :=
      (Nat.measurable_floor.comp (measurable_fst.mul_const _)).prodMk measurable_snd
    exact h1.comp h2
  · filter_upwards [hYae, h.closed, h.zero_mem, h.unbdd] with ω h1 h2 h3 h4
    have hg : Good (F ω) := ⟨h2, h3, h4⟩
    refine ⟨hg, fun t => ?_⟩
    have h5 : ∀ x, Y ω x = nx (F ω) x := fun x => (congrFun h1 x).symm
    have h6 : Tendsto (fun n => (Y ω (dy n t) : ℝ≥0∞)) atTop (𝓝 (nx (F ω) t : ℝ≥0∞)) := by
      simp only [h5]
      exact ENNReal.tendsto_coe.2 (tendsto_nx hg t)
    show (limsup (fun n => (Y ω (dy n t) : ℝ≥0∞)) atTop).toNNReal = nx (F ω) t
    rw [h6.limsup_eq, ENNReal.toNNReal_coe]

variable {D : ℝ≥0 → Ω → ℝ≥0}

theorem Ver.meas_t (hD : Ver P F D) (t : ℝ≥0) : Measurable (D t) := hD.meas.comp measurable_prodMk_left

theorem isStop (h : MoT.Lev.IsRegen 𝓕 F X P) (hD : Ver P F D) (m : ℝ≥0) :
    IsStoppingTime 𝓕 fun ω => (D m ω : WithTop ℝ≥0) := by
  intro t
  have hset : {ω | (D m ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = {ω | D m ω ≤ t} := by
    ext ω; exact WithTop.coe_le_coe
  show MeasurableSet[𝓕 t] {ω | (D m ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
  rw [hset]
  have hB : MeasurableSet {ω | D m ω ≤ t} := measurableSet_le (hD.meas_t m) measurable_const
  have key : ∀ A : Set Ω, MeasurableSet[𝓕 t] A → ({ω | D m ω ≤ t} : Set Ω) =ᵐ[P] A →
      MeasurableSet[𝓕 t] {ω | D m ω ≤ t} := by
    intro A hA he
    have hA' : MeasurableSet A := 𝓕.le t A hA
    obtain ⟨h1, h2⟩ := ae_eq_set.1 he
    have n1 := 𝓕.mono (zero_le : 0 ≤ t) _ (h.null _ (hB.diff hA') h1)
    have n2 := 𝓕.mono (zero_le : 0 ≤ t) _ (h.null _ (hA'.diff hB) h2)
    have e : {ω | D m ω ≤ t} = (A ∪ ({ω | D m ω ≤ t} \ A)) \ (A \ {ω | D m ω ≤ t}) := by
      ext ω
      by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ {ω | D m ω ≤ t} <;> simp [ha, hb]
    rw [e]
    exact (hA.union n1).diff n2
  rcases le_or_gt m t with hmt | htm
  · obtain ⟨A, hA, he⟩ := h.observed m t hmt
    refine key A hA (EventuallyEq.trans ?_ he)
    filter_upwards [hD.ae] with ω hω
    obtain ⟨hg, hv⟩ := hω
    refine propext ?_
    show D m ω ≤ t ↔ (F ω ∩ Icc m t).Nonempty
    rw [hv m]
    constructor
    · intro hle
      exact ⟨_, (nx_spec hg m).1, (nx_spec hg m).2, hle⟩
    · rintro ⟨x, hx, hmx, hxt⟩
      exact (nx_le hx hmx).trans hxt
  · refine key ∅ (@MeasurableSet.empty _ (𝓕 t)) ?_
    filter_upwards [hD.ae] with ω hω
    obtain ⟨hg, hv⟩ := hω
    refine propext ⟨fun hle => ?_, fun hf => hf.elim⟩
    have h1 : D m ω ≤ t := hle
    rw [hv m] at h1
    exact absurd ((nx_spec hg m).2.trans h1) (not_le.2 htm)

/-- One restart at `D m`: what comes after it is a copy of the set, independent of `D m`. -/
theorem restart_prod [IsProbabilityMeasure P] (h : MoT.Lev.IsRegen 𝓕 F X P) (hD : Ver P F D) (m u : ℝ≥0)
    {w v : ℝ≥0 → ℝ} (hw : Measurable w) (hv : Measurable v) :
    ∫ ω, w (D m ω) * v (D (D m ω + u) ω - D m ω) ∂P = (∫ ω, w (D m ω) ∂P) * ∫ ω, v (D u ω) ∂P := by
  have hS := isStop h hD m
  have hSF : ∀ᵐ ω ∂P, D m ω ∈ F ω := by
    filter_upwards [hD.ae] with ω hω
    rw [hω.2 m]
    exact (nx_spec hω.1 m).1
  obtain ⟨hid, hind⟩ := h.restart (D m) hS hSF
  set D' : Ω → ℝ≥0 := fun ω => MoT.Lev.next (MoT.Lev.shiftSet (F ω) (D m ω)) u with hD'
  have hpr : Measurable fun p : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) => p.1 u := (measurable_pi_apply u).comp measurable_fst
  have hlaw0 : IdentDistrib D' (fun ω => MoT.Lev.next (F ω) u) P P := hid.comp hpr
  have hlaw : IdentDistrib D' (D u) P P := by
    refine hlaw0.trans (IdentDistrib.of_ae_eq hlaw0.aemeasurable_snd ?_)
    filter_upwards [hD.ae] with ω hω
    exact (hω.2 u).symm
  have heq : ∀ᵐ ω ∂P, D (D m ω + u) ω - D m ω = D' ω := by
    filter_upwards [hD.ae] with ω hω
    obtain ⟨hg, hv'⟩ := hω
    have e : nx (F ω) (D m ω + u) = D m ω + D' ω := nx_add hg (D m ω) u
    rw [hv' (D m ω + u), e, add_tsub_cancel_left]
  have hSm : Measurable[hS.measurableSpace] (D m) := by
    have := (WithTop.measurable_untopD (0 : ℝ≥0)).comp hS.measurable
    exact this
  have hIF : IndepFun (D m) D' P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro C B hC hB
    exact hind (D m ⁻¹' C) (hSm hC) ((fun p : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → E) => p.1 u) ⁻¹' B) (hpr hB)
  have h1 : ∫ ω, w (D m ω) * v (D (D m ω + u) ω - D m ω) ∂P = ∫ ω, w (D m ω) * v (D' ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [heq] with ω hω
    rw [hω]
  have h2 : ∫ ω, w (D m ω) * v (D' ω) ∂P = (∫ ω, w (D m ω) ∂P) * ∫ ω, v (D' ω) ∂P :=
    (hIF.comp hw hv).integral_fun_mul_eq_mul_integral (hw.comp (hD.meas_t m)).aestronglyMeasurable
      (hv.comp_aemeasurable hlaw.aemeasurable_fst).aestronglyMeasurable
  have h3 : ∫ ω, v (D' ω) ∂P = ∫ ω, v (D u ω) ∂P := (hlaw.comp hv).integral_eq
  rw [h1, h2, h3]

/-! ## The two Laplace transforms -/

def g (P : Measure Ω) (D : ℝ≥0 → Ω → ℝ≥0) (s : ℝ) (t : ℝ≥0) : ℝ := ∫ ω, Real.exp (-(s * D t ω)) ∂P

def ph (P : Measure Ω) (D : ℝ≥0 → Ω → ℝ≥0) (s lam : ℝ) : ℝ := ∫ t, g P D s t ∂eps lam

theorem exp_le {s : ℝ} (hs : 0 ≤ s) (x : ℝ≥0) : ‖Real.exp (-(s * x))‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
  positivity

theorem meas_e (hD : Ver P F D) (s : ℝ) :
    Measurable (Function.uncurry fun (t : ℝ≥0) ω => Real.exp (-(s * D t ω))) :=
  Real.measurable_exp.comp ((measurable_const.mul (measurable_coe_nnreal_real.comp hD.meas)).neg)

theorem meas_g [SFinite P] (hD : Ver P F D) (s : ℝ) : Measurable (g P D s) :=
  ((meas_e hD s).stronglyMeasurable.integral_prod_right).measurable

theorem norm_g [IsProbabilityMeasure P] {s : ℝ} (hs : 0 ≤ s) (t : ℝ≥0) : ‖g P D s t‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω => exp_le hs (D t ω))).trans ?_
  simp

theorem next_int [SFinite P] (hD : Ver P F D) (s lam : ℝ) :
    ∫ t, (∫ ω, Real.exp (-s * MoT.Lev.next (F ω) t.toNNReal) ∂P) ∂expMeasure lam = ph P D s lam := by
  rw [ph, eps, integral_map measurable_real_toNNReal.aemeasurable (meas_g hD s).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae ?_)
  filter_upwards [hD.ae] with ω hω
  show Real.exp (-s * nx (F ω) t.toNNReal) = Real.exp (-(s * D t.toNNReal ω))
  rw [hω.2, neg_mul]

/-- The renewal identity: one restart at `D m`, with `m` exponential. -/
theorem key [IsProbabilityMeasure P] (h : MoT.Lev.IsRegen 𝓕 F X P) (hD : Ver P F D) {s lam mu : ℝ}
    (hs : 0 ≤ s) (hl : 0 < lam) (hm : 0 < mu) :
    1 - ph P D s (lam + mu) = (1 - ph P D s lam) * (1 - ph P D (s + lam) mu) := by
  have := isProb hl
  have := isProb hm
  have hsl : 0 ≤ s + lam := by linarith
  have inner : ∀ m : ℝ≥0, ∫ l, g P D s (min l m) ∂eps lam
      = ph P D s lam + g P D (s + lam) m - g P D (s + lam) m * ph P D s lam := by
    intro m
    set a : Ω → ℝ := fun ω => Real.exp (-((s + lam) * D m ω)) with ha
    set b : Ω → ℝ≥0 → ℝ := fun ω u => Real.exp (-(s * ((D (D m ω + u) ω - D m ω : ℝ≥0) : ℝ))) with hb
    have hbm : Measurable (Function.uncurry b) := by
      have h1 : Measurable fun p : Ω × ℝ≥0 => D (D m p.1 + p.2) p.1 :=
        hD.meas.comp ((((hD.meas_t m).comp measurable_fst).add measurable_snd).prodMk measurable_fst)
      have h2 : Measurable fun p : Ω × ℝ≥0 => D m p.1 := (hD.meas_t m).comp measurable_fst
      exact Real.measurable_exp.comp ((measurable_const.mul (measurable_coe_nnreal_real.comp (h1.sub h2))).neg)
    have ham : Measurable a :=
      Real.measurable_exp.comp ((measurable_const.mul (measurable_coe_nnreal_real.comp (hD.meas_t m))).neg)
    have habm : Measurable (Function.uncurry fun ω u => a ω * b ω u) := (ham.comp measurable_fst).mul hbm
    have habi : Integrable (Function.uncurry fun ω u => a ω * b ω u) (P.prod (eps lam)) := by
      refine integrable_le_one habm fun p => ?_
      show ‖a p.1 * b p.1 p.2‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_mul (exp_le hsl (D m p.1)) (exp_le hs (D (D m p.1 + p.2) p.1 - D m p.1)) (norm_nonneg _)
        zero_le_one).trans (one_mul (1 : ℝ)).le
    have hei : Integrable (Function.uncurry fun ω l => Real.exp (-(s * D l ω))) (P.prod (eps lam)) := by
      refine integrable_le_one ?_ fun p => exp_le hs _
      exact (meas_e hD s).comp measurable_swap
    have hei' : Integrable (Function.uncurry fun ω l => Real.exp (-(s * D (min l m) ω))) (P.prod (eps lam)) := by
      refine integrable_le_one ?_ fun p => exp_le hs _
      exact (meas_e hD s).comp (((measurable_snd.min measurable_const)).prodMk measurable_fst)
    have hai : Integrable a P := integrable_le_one ham fun ω => exp_le hsl _
    have pt : ∀ᵐ ω ∂P, ∫ l, Real.exp (-(s * D (min l m) ω)) ∂eps lam
        = (∫ l, Real.exp (-(s * D l ω)) ∂eps lam) + a ω - ∫ u, a ω * b ω u ∂eps lam := by
      filter_upwards [hD.ae] with ω hω
      obtain ⟨hg, hv⟩ := hω
      set c := D m ω with hc
      have hcm : m ≤ c := by rw [hc, hv m]; exact (nx_spec hg m).2
      set e : ℝ≥0 → ℝ := fun l => Real.exp (-(s * D l ω)) with he
      have hem : Measurable e :=
        Real.measurable_exp.comp ((measurable_const.mul (measurable_coe_nnreal_real.comp
          (hD.meas.comp measurable_prodMk_right))).neg)
      have hei0 : Integrable e (eps lam) := integrable_le_one hem fun l => exp_le hs _
      have split : ∀ l, Real.exp (-(s * D (min l m) ω))
          = e l + (Ioi c).indicator (fun _ => (1 : ℝ)) l * e m - (Ioi c).indicator e l := by
        intro l
        by_cases hcl : c < l
        · rw [indicator_of_mem (mem_Ioi.2 hcl), indicator_of_mem (mem_Ioi.2 hcl),
            min_eq_right (hcm.trans hcl.le), he]
          ring
        · have hlc : l ≤ nx (F ω) m := by rw [← hv m]; exact not_lt.1 hcl
          have e1 : D (min l m) ω = D l ω := by rw [hv, hv, nx_min hg hlc]
          rw [indicator_of_notMem (show l ∉ Ioi c from hcl), indicator_of_notMem (show l ∉ Ioi c from hcl), e1, he]
          ring
      have i1 : Integrable (fun l => (Ioi c).indicator (fun _ => (1 : ℝ)) l * e m) (eps lam) :=
        ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).mul_const _
      have i2 : Integrable (fun l => (Ioi c).indicator e l) (eps lam) := hei0.indicator measurableSet_Ioi
      have i3 : Integrable (fun l => e l + (Ioi c).indicator (fun _ => (1 : ℝ)) l * e m) (eps lam) := hei0.add i1
      simp only [split]
      rw [integral_sub i3 i2, integral_add hei0 i1, integral_mul_const, memoryless hl c measurable_const,
        memoryless hl c hem]
      have E1 : (∫ _u, (1 : ℝ) ∂eps lam) = 1 := by simp
      have E2 : Real.exp (-(lam * c)) * e m = a ω := by
        have : D m ω = c := hc.symm
        simp only [he, ha, this, ← Real.exp_add]
        congr 1; ring
      have E3 : Real.exp (-(lam * c)) * ∫ u, e (c + u) ∂eps lam = ∫ u, a ω * b ω u ∂eps lam := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        have hle : c ≤ D (c + u) ω := by rw [hv (c + u)]; exact le_self_add.trans (nx_spec hg (c + u)).2
        have : D m ω = c := hc.symm
        simp only [he, ha, hb, this, ← Real.exp_add, NNReal.coe_sub hle]
        congr 1; ring
      rw [E1, mul_one, E3]
      congr 2
    have swap1 : ∫ ω, ∫ l, Real.exp (-(s * D l ω)) ∂eps lam ∂P = ph P D s lam := by
      rw [integral_integral_swap hei]; rfl
    have swap2 : ∫ ω, ∫ l, Real.exp (-(s * D (min l m) ω)) ∂eps lam ∂P = ∫ l, g P D s (min l m) ∂eps lam := by
      rw [integral_integral_swap hei']; rfl
    have ind : ∫ ω, ∫ u, a ω * b ω u ∂eps lam ∂P = g P D (s + lam) m * ph P D s lam := by
      rw [integral_integral_swap habi, ph, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      exact restart_prod h hD m u (w := fun x => Real.exp (-((s + lam) * x)))
        (v := fun x => Real.exp (-(s * x))) (by fun_prop) (by fun_prop)
    have i1 : Integrable (fun ω => ∫ l, Real.exp (-(s * D l ω)) ∂eps lam) P := hei.integral_prod_left
    have i2 : Integrable (fun ω => (∫ l, Real.exp (-(s * D l ω)) ∂eps lam) + a ω) P := i1.add hai
    have i3 : Integrable (fun ω => ∫ u, a ω * b ω u ∂eps lam) P := habi.integral_prod_left
    rw [← swap2, integral_congr_ae pt, integral_sub i2 i3, integral_add i1 hai, swap1, ind]
    rfl
  have hmin : ∫ m, ∫ l, g P D s (min l m) ∂eps lam ∂eps mu = ph P D s (lam + mu) :=
    integral_min hl hm (meas_g hD s) (norm_g hs)
  have igs : Integrable (g P D (s + lam)) (eps mu) := integrable_le_one (meas_g hD _) (norm_g hsl)
  have i1 : Integrable (fun m => ph P D s lam + g P D (s + lam) m) (eps mu) := (integrable_const _).add igs
  have i2 : Integrable (fun m => g P D (s + lam) m * ph P D s lam) (eps mu) := igs.mul_const _
  simp only [inner] at hmin
  rw [integral_sub i1 i2, integral_add (integrable_const _) igs, integral_mul_const] at hmin
  simp only [integral_const, probReal_univ, one_smul] at hmin
  have e : ∫ m, g P D (s + lam) m ∂eps mu = ph P D (s + lam) mu := rfl
  rw [e] at hmin
  linear_combination hmin

/-! ## Scale invariance -/

theorem image_eq (hD : Ver P F D) {c : ℝ≥0} (hc : 0 < c) (t : ℝ≥0) :
    (fun ω => MoT.Lev.next ((fun x => c * x) '' F ω) t) =ᵐ[P] fun ω => c * D (t / c) ω := by
  filter_upwards [hD.ae] with ω hω
  show nx ((fun x => c * x) '' F ω) t = c * D (t / c) ω
  rw [nx_image hω.1 hc, hω.2]

theorem law_scale (h : MoT.Lev.IsRegen 𝓕 F X P) (hD : Ver P F D) {c : ℝ≥0} (hc : 0 < c) (t : ℝ≥0) :
    IdentDistrib (fun ω => c * D (t / c) ω) (D t) P P := by
  have h0 : IdentDistrib (fun ω => MoT.Lev.next ((fun x => c * x) '' F ω) t) (fun ω => MoT.Lev.next (F ω) t) P P :=
    (h.dilation c hc).comp (measurable_pi_apply t)
  have h1 := IdentDistrib.of_ae_eq h0.aemeasurable_fst (image_eq hD hc t)
  have h2 : (fun ω => MoT.Lev.next (F ω) t) =ᵐ[P] D t := by
    filter_upwards [hD.ae] with ω hω
    exact (hω.2 t).symm
  exact h1.symm.trans (h0.trans (IdentDistrib.of_ae_eq h0.aemeasurable_snd h2))

theorem g_scale (h : MoT.Lev.IsRegen 𝓕 F X P) (hD : Ver P F D) {c : ℝ≥0} (hc : 0 < c) (s : ℝ) (t : ℝ≥0) :
    g P D s t = g P D (s * c) (t / c) := by
  have hm : Measurable fun x : ℝ≥0 => Real.exp (-(s * x)) := by fun_prop
  have := ((law_scale h hD hc t).comp hm).integral_eq
  simp only [Function.comp_def] at this
  rw [g, g, ← this]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [NNReal.coe_mul, mul_assoc]

theorem ph_scale [SFinite P] (h : MoT.Lev.IsRegen 𝓕 F X P) (hD : Ver P F D) {c : ℝ≥0} (hc : 0 < c) (s : ℝ) {lam : ℝ}
    (hl : 0 < lam) : ph P D (c * s) (c * lam) = ph P D s lam := by
  rw [ph, ph, scale hl hc (meas_g hD _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show g P D (c * s) (x / c) = g P D s x
  rw [g_scale h hD hc s x, mul_comm s]

/-! ## The index -/

theorem ph_nonneg (s lam : ℝ) : 0 ≤ ph P D s lam :=
  integral_nonneg fun _ => integral_nonneg fun _ => (Real.exp_pos _).le

theorem ph_le [IsProbabilityMeasure P] (hD : Ver P F D) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ph P D q (1 - q) ≤ 1 - q := by
  have h1q : 0 < 1 - q := by linarith
  have := isProb h1q
  have hb : ∀ t : ℝ≥0, g P D q t ≤ Real.exp (-(q * t)) := by
    intro t
    have : ∫ ω, Real.exp (-(q * D t ω)) ∂P ≤ ∫ _ω, Real.exp (-(q * t)) ∂P := by
      refine integral_mono_ae (integrable_le_one ?_ fun ω => exp_le hq.le _) (integrable_const _) ?_
      · exact (meas_e hD q).comp measurable_prodMk_left
      · filter_upwards [hD.ae] with ω hω
        have : t ≤ D t ω := by rw [hω.2]; exact (nx_spec hω.1 t).2
        have : (t : ℝ) ≤ D t ω := by exact_mod_cast this
        exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left this hq.le))
    simpa [g] using this
  have h2 : ∫ x : ℝ≥0, Real.exp (-(q * x)) * (1 : ℝ) ∂eps (1 - q) = 1 - q := by
    rw [tilt hq.le h1q measurable_const, sub_add_cancel]
    have := isProb (lam := 1) one_pos
    simp
  simp only [mul_one] at h2
  calc ph P D q (1 - q) ≤ ∫ x : ℝ≥0, Real.exp (-(q * x)) ∂eps (1 - q) :=
        integral_mono (integrable_le_one (meas_g hD q) (norm_g hq.le))
          (integrable_le_one (by fun_prop) fun x => exp_le hq.le x) fun t => hb t
    _ = 1 - q := h2

theorem ph_pos [IsProbabilityMeasure P] (hD : Ver P F D) {s lam : ℝ} (hs : 0 ≤ s) (hl : 0 < lam) :
    0 < ph P D s lam := by
  have := isProb hl
  have hg : ∀ t, 0 < g P D s t := fun t =>
    integral_exp_pos (integrable_le_one ((meas_e hD s).comp measurable_prodMk_left) fun ω => exp_le hs _)
  rw [ph, integral_pos_iff_support_of_nonneg (fun t => (hg t).le) (integrable_le_one (meas_g hD s) (norm_g hs))]
  have : Function.support (g P D s) = univ := by
    ext t; simpa using (hg t).ne'
  rw [this, measure_univ]
  exact one_pos

/-- An additive function on `(0,∞)` with `0 ≤ h x ≤ x` is linear. -/
theorem additive {h : ℝ → ℝ} (hadd : ∀ x y, 0 < x → 0 < y → h (x + y) = h x + h y)
    (h0 : ∀ x, 0 < x → 0 ≤ h x ∧ h x ≤ x) {x : ℝ} (hx : 0 < x) : h x = x * h 1 := by
  set k : ℝ → ℝ := fun y => h y - y * h 1 with hk
  have kadd : ∀ x y, 0 < x → 0 < y → k (x + y) = k x + k y := by
    intro x y hx hy
    simp only [hk, hadd x y hx hy]
    ring
  have k1 : k 1 = 0 := by simp [hk]
  have knat : ∀ n : ℕ, 0 < n → ∀ y, 0 < y → k (n * y) = n * k y := by
    intro n hn y hy
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Nat.cast_succ, add_mul, one_mul, kadd _ _ (mul_pos hn' hy) hy, ih]
      ring
  have ksmall : ∀ y, 0 < y → y ≤ 1 → |k y| ≤ 1 := by
    intro y hy hy1
    obtain ⟨a, b⟩ := h0 y hy
    obtain ⟨c, d⟩ := h0 1 one_pos
    have e1 : 0 ≤ y * h 1 := mul_nonneg hy.le c
    have e2 : y * h 1 ≤ 1 := mul_le_one₀ hy1 c d
    rw [abs_le]
    simp only [hk]
    constructor <;> linarith
  have kper : ∀ m : ℕ, ∀ y, 0 < y → k (y + m) = k y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro y hy
      have : 0 < y + m := by positivity
      rw [Nat.cast_succ, ← add_assoc, kadd _ _ this one_pos, k1, add_zero, ih y hy]
  have kbdd : ∀ y, 0 < y → |k y| ≤ 1 := by
    intro y hy
    have hc : 0 < ⌈y⌉₊ := Nat.ceil_pos.2 hy
    set m := ⌈y⌉₊ - 1 with hm
    have hm1 : (m : ℝ) + 1 = ⌈y⌉₊ := by
      have : m + 1 = ⌈y⌉₊ := by omega
      exact_mod_cast this
    have hmy : (m : ℝ) < y := Nat.lt_ceil.1 (by omega)
    have hym : y - m ≤ 1 := by
      have := Nat.le_ceil y
      linarith
    have hpos : 0 < y - m := by linarith
    have := kper m _ hpos
    rw [sub_add_cancel] at this
    rw [this]
    exact ksmall _ hpos hym
  have : k x = 0 := by
    by_contra hne
    have habs : 0 < |k x| := abs_pos.2 hne
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |k x|)
    have hn0 : 0 < n := by
      have : (0 : ℝ) < n := lt_trans (by positivity) hn
      exact_mod_cast this
    have hb := kbdd (n * x) (mul_pos (by exact_mod_cast hn0) hx)
    rw [knat n hn0 x hx, abs_mul, Nat.abs_cast] at hb
    rw [div_lt_iff₀ habs] at hn
    linarith
  simp only [hk] at this
  linarith

theorem index_exists [IsProbabilityMeasure P] (h : MoT.Lev.IsRegen 𝓕 F X P) (hD : Ver P F D) :
    ∃ β : ℝ, β ∈ Ioc (0 : ℝ) 1 ∧ ∀ s lam : ℝ, 0 < s → 0 < lam → ph P D s lam = 1 - (s / (s + lam)) ^ β := by
  set G : ℝ → ℝ := fun q => 1 - ph P D q (1 - q) with hG
  have red : ∀ s lam : ℝ, 0 < s → 0 < lam → 1 - ph P D s lam = G (s / (s + lam)) := by
    intro s lam hs hl
    have hsl : 0 < s + lam := by linarith
    set c : ℝ≥0 := (s + lam).toNNReal with hc
    have hcr : (c : ℝ) = s + lam := Real.coe_toNNReal _ hsl.le
    have hc0 : 0 < c := Real.toNNReal_pos.2 hsl
    have hq : 1 - s / (s + lam) = lam / (s + lam) := by
      field_simp; ring
    have := ph_scale h hD hc0 (s / (s + lam)) (lam := lam / (s + lam)) (by positivity)
    rw [hcr, mul_div_cancel₀ _ hsl.ne', mul_div_cancel₀ _ hsl.ne'] at this
    simp only [hG, hq, this]
  have mult : ∀ q1 q2 : ℝ, 0 < q1 → q1 < 1 → 0 < q2 → q2 < 1 → G (q1 * q2) = G q1 * G q2 := by
    intro q1 q2 a1 b1 a2 b2
    have hl : 0 < q2 * (1 - q1) := mul_pos a2 (by linarith)
    have hm : 0 < 1 - q2 := by linarith
    have hs : 0 < q1 * q2 := mul_pos a1 a2
    have k := key h hD hs.le hl hm
    rw [red _ _ hs (add_pos hl hm), red _ _ hs hl, red _ _ (add_pos hs hl) hm] at k
    have e1 : q1 * q2 + (q2 * (1 - q1) + (1 - q2)) = 1 := by ring
    have e2 : q1 * q2 + q2 * (1 - q1) = q2 := by ring
    have e3 : q2 + (1 - q2) = 1 := by ring
    rw [e1, e2, e3, div_one, div_one, mul_div_cancel_right₀ q1 a2.ne'] at k
    exact k
  have low : ∀ q : ℝ, 0 < q → q < 1 → q ≤ G q ∧ G q ≤ 1 := by
    intro q a b
    have h1 := ph_le hD a b
    have h2 := ph_nonneg (P := P) (D := D) q (1 - q)
    simp only [hG]
    constructor <;> linarith
  set k : ℝ → ℝ := fun x => -Real.log (G (Real.exp (-x))) with hk
  have he : ∀ x : ℝ, 0 < x → 0 < Real.exp (-x) ∧ Real.exp (-x) < 1 := fun x hx =>
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
  have Gpos : ∀ x : ℝ, 0 < x → 0 < G (Real.exp (-x)) := fun x hx =>
    lt_of_lt_of_le (he x hx).1 (low _ (he x hx).1 (he x hx).2).1
  have kadd : ∀ x y, 0 < x → 0 < y → k (x + y) = k x + k y := by
    intro x y hx hy
    have e : Real.exp (-(x + y)) = Real.exp (-x) * Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hk, e, mult _ _ (he x hx).1 (he x hx).2 (he y hy).1 (he y hy).2,
      Real.log_mul (Gpos x hx).ne' (Gpos y hy).ne']
    ring
  have k0 : ∀ x, 0 < x → 0 ≤ k x ∧ k x ≤ x := by
    intro x hx
    obtain ⟨l1, l2⟩ := low _ (he x hx).1 (he x hx).2
    have a := Real.log_nonpos (Gpos x hx).le l2
    have b := Real.log_le_log (he x hx).1 l1
    rw [Real.log_exp] at b
    simp only [hk]
    constructor <;> linarith
  have Gpow : ∀ q : ℝ, 0 < q → q < 1 → G q = q ^ k 1 := by
    intro q a b
    have hx : 0 < -Real.log q := by
      have := Real.log_neg a b
      linarith
    have e : Real.exp (-(-Real.log q)) = q := by rw [neg_neg, Real.exp_log a]
    have h1 := additive kadd k0 hx
    have h2 : k (-Real.log q) = -Real.log (G q) := by simp only [hk, e]
    have hGq : 0 < G q := lt_of_lt_of_le a (low q a b).1
    rw [Real.rpow_def_of_pos a, ← Real.exp_log hGq]
    congr 1
    rw [h2] at h1
    linarith
  have hβ1 := k0 1 one_pos
  have hβ0 : 0 < k 1 := by
    refine lt_of_le_of_ne hβ1.1 fun h0 => ?_
    have h1 := Gpow (1 / 2) (by norm_num) (by norm_num)
    rw [← h0, Real.rpow_zero] at h1
    have h2 := ph_pos (P := P) hD (s := 1 / 2) (lam := 1 - 1 / 2) (by norm_num) (by norm_num)
    simp only [hG] at h1
    linarith
  refine ⟨k 1, ⟨hβ0, hβ1.2⟩, fun s lam hs hl => ?_⟩
  have hsl : 0 < s + lam := by linarith
  have h1 := red s lam hs hl
  rw [Gpow _ (div_pos hs hsl) ((div_lt_one hsl).2 (by linarith))] at h1
  linarith

theorem regen_index {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0}
    {X : ℝ≥0 → Ω → E} (h : MoT.Lev.IsRegen 𝓕 F X P) :
    ∃! β : ℝ, β ∈ Ioc (0 : ℝ) 1 ∧ ∀ s lam : ℝ, 0 < s → 0 < lam →
      ∫ t, (∫ ω, Real.exp (-s * MoT.Lev.next (F ω) t.toNNReal) ∂P) ∂expMeasure lam = 1 - (s / (s + lam)) ^ β := by
  obtain ⟨D, hD⟩ := exists_ver h
  obtain ⟨β, hβ, hf⟩ := index_exists h hD
  refine ⟨β, ⟨hβ, fun s lam hs hl => by rw [next_int hD]; exact hf s lam hs hl⟩, ?_⟩
  rintro β' ⟨_, hf'⟩
  have h1 := hf' 1 1 one_pos one_pos
  rw [next_int hD, hf 1 1 one_pos one_pos] at h1
  have h2 : ((1 : ℝ) / (1 + 1)) ^ β = ((1 : ℝ) / (1 + 1)) ^ β' := by linarith
  have h3 := congrArg Real.log h2
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at h3
  exact (mul_right_cancel₀ (Real.log_neg (by norm_num) (by norm_num)).ne h3).symm

/-! ## The index fixes the law of `next F t` -/

theorem continuousOn_lap {Ω'' : Type*} [MeasurableSpace Ω''] (Q : Measure Ω'') [IsProbabilityMeasure Q] {Y : Ω'' → ℝ≥0}
    (hY : Measurable Y) : ContinuousOn (fun t : ℝ => ∫ ω, Real.exp (-(t * Y ω)) ∂Q) (Ioi 0) := by
  refine continuousOn_of_dominated (bound := fun _ => (1 : ℝ)) (fun t _ => ?_)
    (fun t ht => ae_of_all _ fun ω => exp_le (le_of_lt ht) _) (integrable_const _) (ae_of_all _ fun ω => ?_)
  · exact (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_coe_nnreal_real.comp hY)).neg)).aestronglyMeasurable
  · exact Continuous.continuousOn (by fun_prop)

end MoT.Pf.S02_B4
