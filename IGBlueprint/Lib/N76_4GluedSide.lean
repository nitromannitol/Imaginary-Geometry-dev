import IGBlueprint.Lib.N76_4Loop
import IGBlueprint.Lib.N79_1RingUnique

/-!
Node 76.4: one side of the sewn sphere. For a welded wedge `(α, G)` of the beads `D`, a bead `m`
and a point of its two shores with the same clock value `u0`, the half disc of the bead over the
two preimages cuts off the start of the seam. This file proves what the gluing needs about that
side: the set is open, the walls of the beads lie on the two arcs of the seam, and a logarithm
along the seam takes equal values at the two clock values which the seam identifies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

open IGBlueprint.Lib.N76_4Rigid IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric

/-! ## Continuous logarithms -/

lemma const_of_exp_eq_one {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {d : X → ℂ}
    (hd : Continuous d) (h : ∀ x, Complex.exp (d x) = 1) (x y : X) : d x = d y := by
  have : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    have ha : ∀ᶠ b in 𝓝 a, ‖d b - d a‖ < 1 := by
      have : Tendsto (fun b => ‖d b - d a‖) (𝓝 a) (𝓝 ‖d a - d a‖) :=
        ((hd.tendsto a).sub_const _).norm
      rw [sub_self, norm_zero] at this
      exact this.eventually_lt_const one_pos
    filter_upwards [ha] with b hb
    have he : Complex.exp (d b - d a) = 1 := by rw [Complex.exp_sub, h, h, div_one]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 he
    have : n = 0 := by
      by_contra hn0
      have h1 : (1:ℝ) ≤ |(n:ℝ)| := by
        exact_mod_cast Int.one_le_abs hn0
      have h2 : ‖d b - d a‖ = |(n:ℝ)| * (2 * π) := by
        rw [hn]
        simp [abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    rw [this] at hn
    simpa [sub_eq_zero] using hn
  exact this.apply_eq_of_preconnectedSpace x y

lemma exists_log {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : C(A, ℂ)) (hf : ∀ a, f a ≠ 0) :
    ∃ F : C(A, ℂ), ∀ a, Complex.exp (F a) = f a := by
  obtain ⟨a₀⟩ : Nonempty A := PathConnectedSpace.nonempty
  have he : Complex.exp (Complex.log (f a₀)) = f a₀ := Complex.exp_log (hf a₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (f := f) he (fun a => by simpa using hf a)
  exact ⟨F, fun a => congrFun hF a⟩

/-! ## Finite atomless measures on the line with full support -/

structure Full (ν : Measure ℝ) : Prop where
  fin : IsFiniteMeasure ν
  atom : ∀ x, ν {x} = 0
  pos : ∀ B : Set ℝ, IsOpen B → B.Nonempty → 0 < ν B

def cum (ν : Measure ℝ) (x : ℝ) : ℝ := ν.real (Iic x)

lemma cum_mono {ν : Measure ℝ} (h : Full ν) : Monotone (cum ν) := by
  have := h.fin
  exact fun a b hab => measureReal_mono (Iic_subset_Iic.2 hab)

lemma cum_pos {ν : Measure ℝ} (h : Full ν) (x : ℝ) : 0 < cum ν x := by
  have := h.fin
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  exact (lt_of_lt_of_le (h.pos (Iio x) isOpen_Iio ⟨x-1, by simp⟩)
    (measure_mono Iio_subset_Iic_self)).ne'

lemma cum_lt {ν : Measure ℝ} (h : Full ν) (x : ℝ) : cum ν x < ν.real univ := by
  have := h.fin
  have h1 := measureReal_add_measureReal_compl (μ := ν) (measurableSet_Iic (a := x))
  have h2 : 0 < ν.real (Iic x)ᶜ := by
    rw [compl_Iic]
    exact ENNReal.toReal_pos (h.pos _ isOpen_Ioi ⟨x+1, by simp⟩).ne' (measure_ne_top _ _)
  unfold cum
  linarith

lemma cum_cont {ν : Measure ℝ} (h : Full ν) : Continuous (cum ν) := by
  have := h.fin
  have : NullSingletonClass ν := ⟨h.atom⟩
  have e : cum ν = fun b => cum ν 0 + ∫ _ in (0:ℝ)..b, (1:ℝ) ∂ν := by
    funext b
    have := intervalIntegral.integral_Iic_sub_Iic (μ := ν) (f := fun _ => (1:ℝ)) (a := 0) (b := b)
      (integrable_const _).integrableOn (integrable_const _).integrableOn
    simp only [MeasureTheory.integral_const, measureReal_restrict_apply_univ, smul_eq_mul,
      mul_one] at this
    unfold cum
    linarith
  rw [e]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun a b => intervalIntegrable_const) 0)

lemma cum_atBot {ν : Measure ℝ} (h : Full ν) : Tendsto (cum ν) atBot (𝓝 0) := by
  have := h.fin
  have h1 := tendsto_measure_iInter_atBot (μ := ν) (s := fun x : ℝ => Iic x)
    (fun _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ h => Iic_subset_Iic.2 h)
    ⟨0, measure_ne_top _ _⟩
  have e : (⋂ x : ℝ, Iic x) = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    have := mem_iInter.1 hy (y-1)
    simp only [mem_Iic] at this
    linarith
  rw [e, measure_empty] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  unfold cum
  simpa [Function.comp_def, Measure.real] using h2

lemma cum_atTop {ν : Measure ℝ} (h : Full ν) : Tendsto (cum ν) atTop (𝓝 (ν.real univ)) := by
  have := h.fin
  have h1 := tendsto_measure_Iic_atTop ν
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top ν univ)).comp h1
  unfold cum
  simpa [Function.comp_def, Measure.real] using h2

/-! ## Shore lengths of the beads -/

def lenR (γ : ℝ) (D : BeadSequence) (s : Side) (n : ℕ) : ℝ := ((D n).2.length γ s univ).toReal

/-- The shore measure of the bead `n`, in the coordinate which grows along the seam. -/
def shore (γ : ℝ) (D : BeadSequence) (s : Side) (n : ℕ) : Measure ℝ :=
  ((D n).2.length γ s).map (sgn s)

lemma shore_apply (γ : ℝ) (D : BeadSequence) (s : Side) (n : ℕ) {B : Set ℝ}
    (hB : MeasurableSet B) : shore γ D s n B = (D n).2.length γ s (sgn s ⁻¹' B) :=
  Measure.map_apply (sgn_continuous s).measurable hB

lemma shore_univ (γ : ℝ) (D : BeadSequence) (s : Side) (n : ℕ) :
    (shore γ D s n).real univ = lenR γ D s n := by
  rw [Measure.real, shore_apply _ _ _ _ MeasurableSet.univ, preimage_univ]; rfl

lemma full_shore {γ : ℝ} {D : BeadSequence} {n : ℕ} (hm : (D n).2.goodMark γ) (s : Side) :
    Full (shore γ D s n) := by
  have h := (hm.2.2.2.2.2 s).2.2
  change diffuseSupport univ ((D n).2.length γ s) ∧ (D n).2.length γ s univ ∈ Ioo 0 ⊤ at h
  obtain ⟨⟨ha, hp⟩, hu⟩ := h
  have hfin : IsFiniteMeasure ((D n).2.length γ s) := ⟨hu.2⟩
  refine ⟨?_, fun x => ?_, fun B hB hne => ?_⟩
  · unfold shore; infer_instance
  · rw [shore_apply _ _ _ _ (measurableSet_singleton x)]
    have : sgn s ⁻¹' {x} = {sgn s x} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h => by rw [← h, sgn_sgn], fun h => by rw [h, sgn_sgn]⟩
    rw [this]; exact ha _
  · rw [shore_apply _ _ _ _ hB.measurableSet]
    obtain ⟨y, hy⟩ := hne
    exact hp _ (subset_univ _) (hB.preimage (sgn_continuous s)) ⟨sgn s y, by simpa [sgn_sgn]⟩

lemma lenR_pos {γ : ℝ} {D : BeadSequence} {n : ℕ} (hm : (D n).2.goodMark γ) (s : Side) :
    0 < lenR γ D s n := by
  have h := full_shore hm s
  rw [← shore_univ]
  exact (cum_pos h 0).trans (cum_lt h 0)

lemma len_ne_top {γ : ℝ} {D : BeadSequence} {n : ℕ} (hm : (D n).2.goodMark γ) (s : Side) :
    (D n).2.length γ s univ ≠ ⊤ := by
  have h := (hm.2.2.2.2.2 s).2.2
  exact h.2.2.ne

/-! ## Totals up to a time -/

def befR (γ : ℝ) (D : BeadSequence) (s : Side) (t : ℝ) : ℝ := (sideMass γ D s (Ioo 0 t)).toReal
def uptR (γ : ℝ) (D : BeadSequence) (s : Side) (t : ℝ) : ℝ := (sideMass γ D s (Ioc 0 t)).toReal

lemma sideMass_mono (γ : ℝ) (D : BeadSequence) (s : Side) {A B : Set ℝ} (h : A ⊆ B) :
    sideMass γ D s A ≤ sideMass γ D s B := by
  refine ENNReal.tsum_le_tsum fun n => ?_
  by_cases hn : (D n).1 ∈ A
  · simp [hn, h hn]
  · simp [hn]

lemma befR_zero (γ : ℝ) (D : BeadSequence) (s : Side) : befR γ D s 0 = 0 := by
  simp [befR, sideMass]

lemma uptR_zero (γ : ℝ) (D : BeadSequence) (s : Side) : uptR γ D s 0 = 0 := by
  simp [uptR, sideMass]

lemma Ioc_fin {γ : ℝ} {D : BeadSequence} (hd : WedgeData γ D) (s : Side) (t : ℝ) :
    sideMass γ D s (Ioc 0 t) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (hd.finite (max t 0 + 1) (by positivity) s).ne ?_
  refine sideMass_mono γ D s fun y hy => ⟨hy.1, ?_⟩
  linarith [hy.2, le_max_left t 0]

lemma Ioo_fin {γ : ℝ} {D : BeadSequence} (hd : WedgeData γ D) (s : Side) (t : ℝ) :
    sideMass γ D s (Ioo 0 t) ≠ ⊤ :=
  ne_top_of_le_ne_top (Ioc_fin hd s t) (sideMass_mono γ D s Ioo_subset_Ioc_self)

lemma uptR_eq {γ : ℝ} {D : BeadSequence} (hd : WedgeData γ D) (s : Side) (n : ℕ) :
    uptR γ D s (D n).1 = befR γ D s (D n).1 + lenR γ D s n := by
  have e : sideMass γ D s (Ioc 0 (D n).1) =
      sideMass γ D s (Ioo 0 (D n).1) + (D n).2.length γ s univ := by
    unfold sideMass
    rw [← tsum_ite_eq n (fun _ => (D n).2.length γ s univ), ← ENNReal.tsum_add]
    refine tsum_congr fun k => ?_
    by_cases hk : k = n
    · subst hk
      simp [hd.pos k]
    · have hne : (D k).1 ≠ (D n).1 := fun h => hk (hd.times h)
      have : (D k).1 ∈ Ioc 0 (D n).1 ↔ (D k).1 ∈ Ioo 0 (D n).1 :=
        ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 hne⟩, fun h => Ioo_subset_Ioc_self h⟩
      simp [hk, this]
  unfold uptR befR
  rw [e, ENNReal.toReal_add (Ioo_fin hd s _) (len_ne_top (hd.marks n) s)]
  rfl

lemma uptR_le_befR {γ : ℝ} {D : BeadSequence} (hd : WedgeData γ D) (s : Side) {t u : ℝ}
    (h : t < u) : uptR γ D s t ≤ befR γ D s u :=
  ENNReal.toReal_mono (Ioo_fin hd s u)
    (sideMass_mono γ D s fun _ hy => ⟨hy.1, hy.2.trans_lt h⟩)

lemma befR_le_uptR {γ : ℝ} {D : BeadSequence} (hd : WedgeData γ D) (s : Side) (t : ℝ) :
    befR γ D s t ≤ uptR γ D s t :=
  ENNReal.toReal_mono (Ioc_fin hd s t) (sideMass_mono γ D s Ioo_subset_Ioc_self)

lemma massOn_eq (γ : ℝ) (D : BeadSequence) (J : Set ℝ) (m : ℕ) (s : Side) (x : ℝ)
    (hJ : J ∩ Iio (D m).1 = Ioo 0 (D m).1) (hm : (D m).1 ∈ J) :
    massOn γ D J m s x =
      sideMass γ D s (Ioo 0 (D m).1) + (D m).2.length γ s {y | sgn s y ≤ x} := by
  unfold massOn sideMass
  rw [← tsum_ite_eq m (fun _ => (D m).2.length γ s {y | sgn s y ≤ x}), ← ENNReal.tsum_add]
  refine tsum_congr fun k => ?_
  rw [← hJ]
  by_cases hk : k = m
  · subst hk
    simp [hm]
  · by_cases h1 : (D k).1 ∈ J
    · by_cases h2 : (D k).1 < (D m).1
      · simp [hk, h1, h2]
      · simp [hk, h1, h2]
    · simp [hk, h1]

lemma massOn_real {γ : ℝ} {D : BeadSequence} (hd : WedgeData γ D) (J : Set ℝ) (m : ℕ) (s : Side)
    (x : ℝ) (hJ : J ∩ Iio (D m).1 = Ioo 0 (D m).1) (hm : (D m).1 ∈ J) :
    (massOn γ D J m s x).toReal = befR γ D s (D m).1 + cum (shore γ D s m) x ∧
      massOn γ D J m s x ≠ ⊤ := by
  have hf := (full_shore (hd.marks m) s).fin
  have h1 : (D m).2.length γ s {y | sgn s y ≤ x} ≠ ⊤ :=
    ne_top_of_le_ne_top (len_ne_top (hd.marks m) s) (measure_mono (subset_univ _))
  rw [massOn_eq γ D J m s x hJ hm]
  refine ⟨?_, ENNReal.add_ne_top.2 ⟨Ioo_fin hd s _, h1⟩⟩
  rw [ENNReal.toReal_add (Ioo_fin hd s _) h1]
  unfold befR cum Measure.real
  rw [shore_apply _ _ _ _ measurableSet_Iic]
  rfl

lemma Ioi_inter (t : ℝ) : Ioi (0:ℝ) ∩ Iio t = Ioo 0 t := rfl

/-- The clock value of the point `x` of the shore `s` of the bead `m`. -/
def clk (γ : ℝ) (D : BeadSequence) (m : ℕ) (s : Side) (x : ℝ) : ℝ :=
  befR γ D s (D m).1 + cum (shore γ D s m) x

lemma clk_Ioi {γ : ℝ} {D : BeadSequence} (hd : WedgeData γ D) (m : ℕ) (s : Side) (x : ℝ) :
    (massOn γ D (Ioi 0) m s x).toReal = clk γ D m s x :=
  (massOn_real hd (Ioi 0) m s x (Ioi_inter _) (hd.pos m)).1

lemma clk_mono {γ : ℝ} {D : BeadSequence} (hd : WedgeData γ D) (m : ℕ) (s : Side) :
    Monotone (clk γ D m s) := fun _ _ h =>
  add_le_add le_rfl (cum_mono (full_shore (hd.marks m) s) h)

lemma clk_cont {γ : ℝ} {D : BeadSequence} (hd : WedgeData γ D) (m : ℕ) (s : Side) :
    Continuous (clk γ D m s) := continuous_const.add (cum_cont (full_shore (hd.marks m) s))

lemma clk_atBot {γ : ℝ} {D : BeadSequence} (hd : WedgeData γ D) (m : ℕ) (s : Side) :
    Tendsto (clk γ D m s) atBot (𝓝 (befR γ D s (D m).1)) := by
  have := (cum_atBot (full_shore (hd.marks m) s)).const_add (befR γ D s (D m).1)
  rwa [add_zero] at this

lemma clk_atTop {γ : ℝ} {D : BeadSequence} (hd : WedgeData γ D) (m : ℕ) (s : Side) :
    Tendsto (clk γ D m s) atTop (𝓝 (uptR γ D s (D m).1)) := by
  have := (cum_atTop (full_shore (hd.marks m) s)).const_add (befR γ D s (D m).1)
  rwa [shore_univ, ← uptR_eq hd] at this

lemma clk_between {γ : ℝ} {D : BeadSequence} (hd : WedgeData γ D) (m : ℕ) (s : Side) (x : ℝ) :
    befR γ D s (D m).1 < clk γ D m s x ∧ clk γ D m s x < uptR γ D s (D m).1 := by
  have h := full_shore (hd.marks m) s
  rw [uptR_eq hd, ← shore_univ]
  exact ⟨lt_add_of_pos_right _ (cum_pos h x), add_lt_add_right (cum_lt h x) _⟩

/-! ## Topology of the closed half plane and of the sphere -/

lemma isCompact_closure_half : IsCompact (closure half) := isClosed_closure.isCompact

lemma pt_real_mem (y : ℝ) : pt (y:ℂ) ∈ closure half := pt_closure_half (by simp)

lemma pt_real_notMem (y : ℝ) : pt (y:ℂ) ∉ half := by rw [pt_half]; simp

/-- Around every point of the sphere there are small open sets with connected complement. -/
lemma exists_coconnected (x : Sph) (r : ℝ) (hr : 0 < r) :
    ∃ N : Set Sph, IsOpen N ∧ x ∈ N ∧ N ⊆ Metric.ball x r ∧ IsPreconnected Nᶜ := by
  have hU : Metric.ball x r ∈ 𝓝 x := Metric.ball_mem_nhds x hr
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨K, ⟨_, hK⟩, hsub⟩ := (OnePoint.hasBasis_nhds_infty (X := ℂ)).mem_iff.1 hU
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have hc : IsClosed (pt '' Metric.closedBall (0:ℂ) R) :=
      ((isCompact_closedBall (0:ℂ) R).image pt_continuous).isClosed
    refine ⟨(pt '' Metric.closedBall (0:ℂ) R)ᶜ, hc.isOpen_compl, ?_, ?_, ?_⟩
    · rintro ⟨z, -, h⟩
      exact OnePoint.coe_ne_infty z h
    · intro y hy
      refine hsub ?_
      induction y using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe z => exact Or.inl ⟨z, fun hz => hy ⟨z, hR hz, rfl⟩, rfl⟩
    · rw [compl_compl]
      exact ((convex_closedBall (0:ℂ) R).isPreconnected).image _ pt_continuous.continuousOn
  | coe a =>
    have h1 : (fun z : ℂ => pt z) ⁻¹' Metric.ball (pt a) r ∈ 𝓝 a :=
      pt_continuous.continuousAt.preimage_mem_nhds hU
    obtain ⟨e, he, hsub⟩ := Metric.mem_nhds_iff.1 h1
    have ho : IsOpen (pt '' Metric.ball a e) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    refine ⟨pt '' Metric.ball a e, ho, mem_image_of_mem _ (Metric.mem_ball_self he), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact hsub hz
    have hext : IsPreconnected ((Metric.ball a e)ᶜ : Set ℂ) := by
      have : (Metric.ball a e)ᶜ = (fun p : ℝ × ℝ => a + p.1 * Complex.exp (p.2 * Complex.I)) ''
          (Ici e ×ˢ univ) := by
        ext z
        simp only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt, mem_image, mem_prod,
          mem_Ici, mem_univ, and_true, Prod.exists]
        constructor
        · intro hz
          refine ⟨‖z - a‖, Complex.arg (z - a), hz, ?_⟩
          rw [Complex.norm_mul_exp_arg_mul_I]; ring
        · rintro ⟨ρ, θ, hρ, rfl⟩
          rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (he.le.trans hρ)]
          exact hρ
      rw [this]
      exact (isPreconnected_Ici.prod isPreconnected_univ).image _ (by fun_prop)
    have h2 := hext.image _ pt_continuous.continuousOn
    have hcl : IsClosed (pt '' Metric.ball a e)ᶜ := ho.isClosed_compl
    have hs : pt '' (Metric.ball a e)ᶜ ⊆ (pt '' Metric.ball a e)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
      exact hz (pt_injective h ▸ hw)
    refine h2.subset_closure hs fun y hy => ?_
    induction y using OnePoint.rec with
    | infty =>
      have : Tendsto (fun z : ℂ => pt z) (cocompact ℂ) (𝓝 (OnePoint.infty : Sph)) := by
        rw [← Filter.coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty
      refine mem_closure_of_tendsto this ?_
      filter_upwards [(isCompact_closedBall a e).compl_mem_cocompact] with z hz
      exact mem_image_of_mem _ fun h => hz (Metric.ball_subset_closedBall h)
    | coe z =>
      exact subset_closure ⟨z, fun h => hy (mem_image_of_mem _ h), rfl⟩

/-- A point of the seam which misses the walls of a family of beads misses a neighbourhood of
all of them. -/
lemma far_beads {α : unitInterval → Sph} {J : Set ℕ} {G : ℕ → Sph → Sph} (hP : Pearls α J G)
    (I : Set ℕ) (hI : I ⊆ J) (K : Set Sph) (hK : IsCompact K)
    (hbd : ∀ k ∈ I, ∀ q ∈ closure half, q ∉ half → G k q ∈ K) (p : Sph) (hp : p ∉ K)
    (hpr : p ∈ range α) : p ∉ closure (⋃ k ∈ I, G k '' half) := by
  intro hcl
  have hbcl : ∀ k ∈ I, closure (G k '' half) ⊆ G k '' closure half := fun k hk =>
    closure_minimal (image_mono subset_closure)
      (isCompact_closure_half.image_of_continuousOn (hP.cont k (hI hk))).isClosed
  have hpk : ∀ k ∈ I, p ∉ closure (G k '' half) := by
    intro k hk h
    obtain ⟨q, hq, rfl⟩ := hbcl k hk h
    by_cases hqh : q ∈ half
    · exact hP.off k (hI hk) q hqh hpr
    · exact hp (hbd k hk q hq hqh)
  have h0 : pt 0 ∈ closure half ∧ pt 0 ∉ half := by
    simpa using And.intro (pt_real_mem 0) (pt_real_notMem 0)
  obtain ⟨ρ, hρ, hρK⟩ : ∃ ρ > 0, ∀ x ∈ K, ρ ≤ dist p x := by
    have : Kᶜ ∈ 𝓝 p := hK.isClosed.isOpen_compl.mem_nhds hp
    obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhds_iff.1 this
    refine ⟨ρ, hρ, fun x hx => le_of_not_gt fun hlt => h ?_ hx⟩
    rwa [Metric.mem_ball, dist_comm]
  have hN := fun x : K => exists_coconnected (x:Sph) (ρ/2) (by positivity)
  choose N hNo hxN hNb hNc using hN
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover N hNo fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, hxN _⟩
  have hcov : K ⊆ ⋃ i : t, N i.1 := by
    intro x hx
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, h⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK (fun i : t => hNo i.1) hcov
  have hsmall := hP.small δ hδ
  set F := {n ∈ J | ∃ q ∈ closure half \ half, ∃ q' ∈ closure half \ half,
    δ ≤ dist (G n q) (G n q')} with hF
  set R : t → Set ℕ := fun i => {k | k ∈ I ∧ k ∉ F ∧
    ∀ q ∈ closure half, q ∉ half → G k q ∈ N i.1}
  have hsplit : (⋃ k ∈ I, G k '' half) ⊆
      (⋃ k ∈ I ∩ F, G k '' half) ∪ ⋃ i : t, ⋃ k ∈ R i, G k '' half := by
    refine iUnion₂_subset fun k hk => ?_
    by_cases hkF : k ∈ F
    · exact subset_union_of_subset_left
        (subset_biUnion_of_mem (u := fun k => G k '' half) (mem_inter hk hkF)) _
    obtain ⟨i, hi⟩ := hleb (G k (pt 0)) (hbd k hk _ h0.1 h0.2)
    refine subset_union_of_subset_right (subset_iUnion_of_subset i
      (subset_biUnion_of_mem (u := fun k => G k '' half) ?_)) _
    refine ⟨hk, hkF, fun q hq hqh => hi ?_⟩
    rw [Metric.mem_ball]
    exact lt_of_not_ge fun h => hkF ⟨hI hk, q, ⟨hq, hqh⟩, pt 0, ⟨h0.1, h0.2⟩, h⟩
  have hfin : (I ∩ F).Finite := hsmall.subset inter_subset_right
  have h1 := closure_mono hsplit hcl
  rw [closure_union, hfin.closure_biUnion, closure_iUnion_of_finite] at h1
  rcases h1 with h1 | h1
  · obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h1
    exact hpk k hk.1 h
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  have hfar : p ∉ Metric.ball (i.1:Sph) (ρ/2) := by
    rw [Metric.mem_ball]
    have := hρK _ i.1.2
    linarith
  obtain ⟨y, hyb, hy⟩ := mem_closure_iff.1 hi (Metric.ball p (ρ/2)) Metric.isOpen_ball
    (Metric.mem_ball_self (by positivity))
  obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy
  have hyN : y ∉ N i.1 := by
    intro h
    have h2 := hNb i.1 h
    rw [Metric.mem_ball] at h2 hyb
    have h3 := hρK _ i.1.2
    have := dist_triangle p y (i.1:Sph)
    rw [dist_comm p y] at this
    linarith
  have hpN : p ∉ N i.1 := fun h => hfar (hNb i.1 h)
  have hsub : (N i.1)ᶜ ⊆ G k '' half := by
    refine (hNc i.1).subset_left_of_subset_union (hP.opn k (hI hk.1))
      (isClosed_closure (s := G k '' half)).isOpen_compl ?_ ?_ ⟨y, hyN, hyk⟩
    · exact disjoint_compl_right.mono_left subset_closure
    intro z hz
    by_cases h : z ∈ closure (G k '' half)
    · obtain ⟨q, hq, rfl⟩ := hbcl k hk.1 h
      by_cases hqh : q ∈ half
      · exact Or.inl (mem_image_of_mem _ hqh)
      · exact absurd (hk.2.2 q hq hqh) hz
    · exact Or.inr h
  obtain ⟨q, hq, hqp⟩ := hsub hpN
  exact hP.off k (hI hk.1) q hq (hqp ▸ hpr)

/-! ## A half disc of a bead -/

/-- Negative inside the circle which meets the real line at `a` and `b`. -/
def Qf (a b : ℝ) (z : ℂ) : ℝ := Complex.normSq z - (a+b) * z.re + a*b

lemma Qf_cont (a b : ℝ) : Continuous (Qf a b) := by
  unfold Qf
  exact (Complex.continuous_normSq.sub (continuous_const.mul Complex.continuous_re)).add
    continuous_const

lemma Qf_real (a b y : ℝ) : Qf a b y = (y - a) * (y - b) := by
  unfold Qf
  rw [Complex.normSq_ofReal, Complex.ofReal_re]; ring

lemma Qf_eq (a b : ℝ) (z : ℂ) :
    Qf a b z = ‖z - (((a+b)/2 : ℝ) : ℂ)‖^2 - ((b-a)/2)^2 := by
  rw [← Complex.normSq_eq_norm_sq]
  unfold Qf
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero]
  ring

lemma mem_semi {a b : ℝ} (h : a < b) (z : ℂ) : z ∈ semi a b ↔ 0 < z.im ∧ Qf a b z = 0 := by
  have hr : 0 ≤ (b-a)/2 := by linarith
  rw [Qf_eq, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) hr]; rfl

lemma mem_inner {a b : ℝ} (h : a < b) (z : ℂ) :
    z ∈ innerHalf a b ↔ 0 < z.im ∧ Qf a b z < 0 := by
  have hr : 0 ≤ (b-a)/2 := by linarith
  rw [Qf_eq, sub_neg, sq_lt_sq₀ (norm_nonneg _) hr]; rfl

lemma isOpen_inner (a b : ℝ) : IsOpen (innerHalf a b) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

lemma open_inner_image {α : unitInterval → Sph} {J : Set ℕ} {G : ℕ → Sph → Sph}
    (hP : Pearls α J G) {m : ℕ} (hm : m ∈ J)
    (hg : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g QuantumZipper.H ∧
      ∀ w ∈ QuantumZipper.H, G m (pt w) = pt (g w))
    {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H) : IsOpen (G m '' (pt '' U)) := by
  obtain ⟨g, hgd, hgG⟩ := hg
  have hH : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  have hHc : IsPreconnected QuantumZipper.H := (convex_halfSpace_im_gt 0).isPreconnected
  have hmem : ∀ w ∈ QuantumZipper.H, pt w ∈ half := fun w hw => pt_half.2 hw
  have hinj : InjOn g QuantumZipper.H := by
    intro a ha b hb hab
    refine pt_injective (hP.inj m hm (hmem a ha) (hmem b hb) ?_)
    rw [hgG a ha, hgG b hb, hab]
  have e : G m '' (pt '' U) = pt '' (g '' U) := by
    rw [image_image, image_image]
    exact image_congr fun w hw => hgG w (hUH hw)
  rw [e]
  refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
  rcases (hgd.analyticOnNhd hH).is_constant_or_isOpen hHc with ⟨w, hw⟩ | h
  · have h1 : Complex.I ∈ QuantumZipper.H := by change 0 < Complex.I.im; simp
    have h2 : 2 * Complex.I ∈ QuantumZipper.H := by change 0 < (2 * Complex.I).im; simp
    have := hinj h1 h2 (by rw [hw _ h1, hw _ h2])
    have := congrArg Complex.im this
    norm_num at this
  · exact h U hUH hU

/-- A continuous wall map which sends the real points of `Y` into a closed set sends the closure
there. -/
lemma wall_closure {F : Sph → Sph} (hF : ContinuousOn F (closure half)) {S : Set Sph}
    (hS : IsClosed S) (Y : Set ℝ) (h : ∀ y ∈ Y, F (pt y) ∈ S) {q : Sph}
    (hq : q ∈ closure ((fun y : ℝ => pt y) '' Y)) : F q ∈ S := by
  have hsub : (fun y : ℝ => pt y) '' Y ⊆ closure half := by
    rintro _ ⟨y, -, rfl⟩; exact pt_real_mem y
  have hqc : q ∈ closure half := closure_minimal hsub isClosed_closure hq
  have := ((hF q hqc).mono hsub).mem_closure_image hq
  refine closure_minimal ?_ hS this
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact h y hy

lemma pt_zero_mem (Y : Set ℝ) (h : (0:ℝ) ∈ closure Y) :
    pt 0 ∈ closure ((fun y : ℝ => pt y) '' Y) := by
  have hc : Continuous fun y : ℝ => pt y := pt_continuous.comp Complex.continuous_ofReal
  have := image_closure_subset_closure_image hc (mem_image_of_mem (fun y : ℝ => pt y) h)
  simpa using this

lemma pole_mem (Y : Set ℝ) (M : ℝ) (h : Ioi M ⊆ Y) :
    pole ∈ closure ((fun y : ℝ => pt y) '' Y) := by
  have h1 : Tendsto (fun y : ℝ => pt (y:ℂ)) atTop (𝓝 (OnePoint.infty : Sph)) := by
    have h2 : Tendsto (fun z : ℂ => pt z) (cocompact ℂ) (𝓝 (OnePoint.infty : Sph)) := by
      rw [← Filter.coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    refine h2.comp ?_
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_abs_atTop_atTop.congr fun y => (Complex.norm_real y).symm
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioi_mem_atTop M] with y hy using mem_image_of_mem _ (h hy)

/-! ## The seam of one chart -/

section Chart

variable {γ : ℝ} {D : BeadSequence} {α : unitInterval → Sph} {c : ℝ → ℝ} {G : ℕ → Sph → Sph}
  {m : ℕ} {u0 : ℝ} {v0 : unitInterval}

/-- The clock value `u0` is strictly inside both shores of the bead `m`. -/
def Mid (γ : ℝ) (D : BeadSequence) (m : ℕ) (u0 : ℝ) : Prop :=
  ∀ s, befR γ D s (D m).1 < u0 ∧ u0 < uptR γ D s (D m).1

lemma Mid.pos (h : Mid γ D m u0) : 0 < u0 :=
  lt_of_le_of_lt ENNReal.toReal_nonneg (h .left).1

lemma rel_split (hd : WedgeData γ D) (hm : Mid γ D m u0) :
    ∃ M1 M2 : ℝ, M1 < u0 ∧ u0 < M2 ∧ ∀ x y, seamRelation γ D (Ioi 0) x y →
      (x ≤ M1 ∧ y ≤ M1) ∨ (M2 ≤ x ∧ M2 ≤ y) := by
  refine ⟨max (befR γ D .left (D m).1) (befR γ D .right (D m).1),
    min (uptR γ D .left (D m).1) (uptR γ D .right (D m).1),
    max_lt (hm _).1 (hm _).1, lt_min (hm _).2 (hm _).2, fun x y h => ?_⟩
  set M1 := max (befR γ D .left (D m).1) (befR γ D .right (D m).1) with hM1
  set M2 := min (uptR γ D .left (D m).1) (uptR γ D .right (D m).1) with hM2
  have hcl : IsClosed {z : ℝ × ℝ | (z.1 ≤ M1 ∧ z.2 ≤ M1) ∨ (M2 ≤ z.1 ∧ M2 ≤ z.2)} :=
    ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_snd continuous_const)).union
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd))
  refine closure_minimal (s := {z : ℝ × ℝ | ∃ n, (D n).1 ∈ Ioi (0:ℝ) ∧
    (z = beadTotals γ D (Ioo 0 (D n).1) ∨ z = beadTotals γ D (Ioc 0 (D n).1))})
    (t := {z : ℝ × ℝ | (z.1 ≤ M1 ∧ z.2 ≤ M1) ∨ (M2 ≤ z.1 ∧ M2 ≤ z.2)}) ?_ hcl h
  rintro z ⟨n, -, hz⟩
  have hbe : ∀ s, befR γ D s (D n).1 ≤ uptR γ D s (D n).1 := fun s => befR_le_uptR hd s _
  rcases lt_trichotomy (D n).1 (D m).1 with hlt | heq | hgt
  · have h1 : ∀ s, uptR γ D s (D n).1 ≤ befR γ D s (D m).1 := fun s => uptR_le_befR hd s hlt
    left
    rcases hz with rfl | rfl
    · exact ⟨le_trans ((hbe .left).trans (h1 .left)) (le_max_left _ _),
        le_trans ((hbe .right).trans (h1 .right)) (le_max_right _ _)⟩
    · exact ⟨le_trans (h1 .left) (le_max_left _ _), le_trans (h1 .right) (le_max_right _ _)⟩
  · rcases hz with rfl | rfl
    · left
      rw [heq]
      exact ⟨le_max_left (befR γ D .left (D m).1) _, le_max_right _ (befR γ D .right (D m).1)⟩
    · right
      rw [heq]
      exact ⟨min_le_left (uptR γ D .left (D m).1) _, min_le_right _ (uptR γ D .right (D m).1)⟩
  · have h1 : ∀ s, uptR γ D s (D m).1 ≤ befR γ D s (D n).1 := fun s => uptR_le_befR hd s hgt
    right
    rcases hz with rfl | rfl
    · exact ⟨le_trans (min_le_left _ _) (h1 .left), le_trans (min_le_right _ _) (h1 .right)⟩
    · exact ⟨le_trans (min_le_left _ _) ((h1 .left).trans (hbe .left)),
        le_trans (min_le_right _ _) ((h1 .right).trans (hbe .right))⟩

/-- The identifications of the seam keep the two sides of `u0` apart. -/
lemma rel_side (hd : WedgeData γ D) (hm : Mid γ D m u0) {x y : ℝ}
    (h : Relation.EqvGen (seamRelation γ D (Ioi 0)) x y) :
    (x < u0 ↔ y < u0) ∧ (x ≤ u0 ↔ y ≤ u0) := by
  obtain ⟨M1, M2, h1, h2, hs⟩ := rel_split hd hm
  induction h with
  | rel x y h =>
    rcases hs x y h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have a1 : x < u0 := by linarith
      have a2 : y < u0 := by linarith
      exact ⟨iff_of_true a1 a2, iff_of_true a1.le a2.le⟩
    · have a1 : u0 < x := by linarith
      have a2 : u0 < y := by linarith
      exact ⟨iff_of_false a1.not_gt a2.not_gt, iff_of_false a1.not_ge a2.not_ge⟩
  | refl x => exact ⟨Iff.rfl, Iff.rfl⟩
  | symm x y _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans x y z _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩

/-- The data of one side. -/
structure Cut (γ : ℝ) (D : BeadSequence) (α : unitInterval → Sph) (c : ℝ → ℝ) (G : ℕ → Sph → Sph)
    (m : ℕ) (x : Side → ℝ) (u0 : ℝ) (v0 : unitInterval) : Prop where
  data : WedgeData γ D
  chart : WedgeChart γ D α c G
  lt_one : v0 < 1
  clock : c v0 = u0
  point : ∀ s, clk γ D m s (x s) = u0

variable {x : Side → ℝ}

namespace Cut

lemma mid (h : Cut γ D α c G m x u0 v0) : Mid γ D m u0 := fun s => by
  have := clk_between h.data m s (x s)
  rwa [h.point s] at this

lemma v_lt_one {v : unitInterval} (h : v ≤ v0) (h0 : Cut γ D α c G m x u0 v0) : (v:ℝ) < 1 :=
  lt_of_le_of_lt (show (v:ℝ) ≤ v0 from h) h0.lt_one

lemma mem01 {v : unitInterval} (h : (v:ℝ) < 1) : (v:ℝ) ∈ Ico (0:ℝ) 1 := ⟨v.2.1, h⟩

lemma clock_le (h : Cut γ D α c G m x u0 v0) {v : unitInterval} (hv : v < 1) :
    c v ≤ u0 ↔ v ≤ v0 := by
  rw [← h.clock]
  exact h.chart.clock_mono.le_iff_le (mem01 hv) (mem01 h.lt_one)

lemma clock_lt (h : Cut γ D α c G m x u0 v0) {v : unitInterval} (hv : v < 1) :
    c v < u0 ↔ v < v0 := by
  rw [← h.clock]
  exact h.chart.clock_mono.lt_iff_lt (mem01 hv) (mem01 h.lt_one)

lemma v0_pos (h : Cut γ D α c G m x u0 v0) : (0:unitInterval) < v0 := by
  have := (h.clock_lt (v := 0) (by exact zero_lt_one' ℝ)).1
  apply this
  change c (0:ℝ) < u0
  rw [h.chart.clock_zero]
  exact h.mid.pos

lemma ne_pole (h : Cut γ D α c G m x u0 v0) {v : unitInterval} (hv : v < 1) : α v ≠ pole :=
  fun e => hv.ne ((h.chart.finish v).1 e)

lemma side_of_eq (h : Cut γ D α c G m x u0 v0) {v w : unitInterval} (hv : v < 1) (hw : w < 1)
    (e : α v = α w) : (c v < u0 ↔ c w < u0) ∧ (c v ≤ u0 ↔ c w ≤ u0) :=
  rel_side h.data h.mid ((h.chart.quot v w hv hw).1 e)

/-- The first arc of the seam and the second. -/
lemma not_second (h : Cut γ D α c G m x u0 v0) {v : unitInterval} (hv : v < v0) :
    α v ∉ α '' {w | v0 ≤ w} := by
  rintro ⟨w, hw, e⟩
  have hv1 : v < 1 := hv.trans h.lt_one
  rcases eq_or_lt_of_le (show w ≤ 1 from w.2.2) with h1 | h1
  · exact h.ne_pole hv1 (e ▸ (h.chart.finish w).2 h1)
  · have := (h.side_of_eq hv1 h1 e.symm).1.1 ((h.clock_lt hv1).2 hv)
    exact absurd ((h.clock_lt h1).1 this) (not_lt.2 hw)

lemma cont (h : Cut γ D α c G m x u0 v0) (k : ℕ) : ContinuousOn (G k) (closure half) :=
  h.chart.pearls.cont k (h.data.pos k)

lemma compact_first (h : Cut γ D α c G m x u0 v0) : IsCompact (α '' {w | w ≤ v0}) :=
  ((isClosed_le continuous_id continuous_const).isCompact).image h.chart.pearls.curve

lemma compact_second (h : Cut γ D α c G m x u0 v0) : IsCompact (α '' {w | v0 ≤ w}) :=
  ((isClosed_le continuous_const continuous_id).isCompact).image h.chart.pearls.curve

lemma wall (h : Cut γ D α c G m x u0 v0) (k : ℕ) {y : ℝ} (hy : y ≠ 0) :
    ∃ v : unitInterval, v < 1 ∧ G k (pt y) = α v ∧
      c v = clk γ D k (if 0 < y then .right else .left) (Real.log |y|) := by
  set s : Side := if 0 < y then .right else .left with hs
  have e : edge s (Real.log |y|) = y := by
    unfold edge sgn
    rw [Real.exp_log (abs_pos.2 hy), hs]
    rcases lt_or_gt_of_ne hy with hy' | hy'
    · simp [not_lt.2 hy'.le, abs_of_neg hy']
    · simp [hy', abs_of_pos hy']
  obtain ⟨v, hv, h1, h2⟩ := h.chart.bdry k s (Real.log |y|)
  rw [e] at h1
  exact ⟨v, hv, h1, h2.trans (clk_Ioi h.data _ _ _)⟩

lemma a_neg (x : Side → ℝ) : edge .left (x .left) < 0 := by
  simp [edge, sgn, Real.exp_pos]

lemma b_pos (x : Side → ℝ) : 0 < edge .right (x .right) := by
  simp [edge, sgn, Real.exp_pos]

lemma at_end (h : Cut γ D α c G m x u0 v0) (s : Side) : G m (pt (edge s (x s))) = α v0 := by
  obtain ⟨v, hv, h1, h2⟩ := h.chart.bdry m s (x s)
  rw [clk_Ioi h.data, h.point s] at h2
  have : v = v0 := le_antisymm ((h.clock_le hv).1 h2.le) (not_lt.1 fun h' => by
    exact ((h.clock_lt hv).2 h').ne h2)
  rw [h1, this]

/-- The walls of the earlier beads lie on the first arc. -/
lemma early_wall (h : Cut γ D α c G m x u0 v0) {k : ℕ} (hk : (D k).1 < (D m).1) {q : Sph}
    (hq : q ∈ closure half) (hqh : q ∉ half) : G k q ∈ α '' {w | w ≤ v0} := by
  have hreal : ∀ y ∈ ({0}ᶜ : Set ℝ), G k (pt y) ∈ α '' {w | w ≤ v0} := by
    intro y hy
    obtain ⟨v, hv, h1, h2⟩ := h.wall k (y := y) hy
    refine ⟨v, (h.clock_le hv).1 ?_, h1.symm⟩
    rw [h2]
    exact ((clk_between h.data _ _ _).2.le.trans (uptR_le_befR h.data _ hk)).trans
      (h.mid _).1.le
  have hS := h.compact_first.isClosed
  rcases bdry_cases hq hqh with rfl | ⟨y, rfl⟩
  · exact wall_closure (h.cont k) hS _ hreal (pole_mem _ 0 fun y hy => ne_of_gt hy)
  · rcases eq_or_ne y 0 with rfl | hy
    · have : pt ((0:ℝ):ℂ) = pt 0 := by simp
      rw [this]
      exact wall_closure (h.cont k) hS _ hreal (pt_zero_mem _ (by
        rw [closure_compl_singleton]; trivial))
    · exact hreal y hy

lemma late_wall (h : Cut γ D α c G m x u0 v0) {k : ℕ} (hk : (D m).1 < (D k).1) {q : Sph}
    (hq : q ∈ closure half) (hqh : q ∉ half) : G k q ∈ α '' {w | v0 ≤ w} := by
  have hreal : ∀ y ∈ ({0}ᶜ : Set ℝ), G k (pt y) ∈ α '' {w | v0 ≤ w} := by
    intro y hy
    obtain ⟨v, hv, h1, h2⟩ := h.wall k (y := y) hy
    refine ⟨v, show v0 ≤ v from not_lt.1 fun h' => ?_, h1.symm⟩
    have h3 := (h.clock_lt hv).2 h'
    rw [h2] at h3
    exact h3.not_ge (((h.mid _).2.le.trans (uptR_le_befR h.data _ hk)).trans
      (clk_between h.data _ _ _).1.le)
  have hS := h.compact_second.isClosed
  rcases bdry_cases hq hqh with rfl | ⟨y, rfl⟩
  · exact wall_closure (h.cont k) hS _ hreal (pole_mem _ 0 fun y hy => ne_of_gt hy)
  · rcases eq_or_ne y 0 with rfl | hy
    · have : pt ((0:ℝ):ℂ) = pt 0 := by simp
      rw [this]
      exact wall_closure (h.cont k) hS _ hreal (pt_zero_mem _ (by
        rw [closure_compl_singleton]; trivial))
    · exact hreal y hy

/-- The wall of the bead `m` below the half circle lies on the first arc. -/
lemma inner_wall (h : Cut γ D α c G m x u0 v0) {y : ℝ}
    (hy : y ∈ Icc (edge .left (x .left)) (edge .right (x .right))) :
    G m (pt y) ∈ α '' {w | w ≤ v0} := by
  have hreal : ∀ y ∈ Icc (edge .left (x .left)) (edge .right (x .right)) \ {0},
      G m (pt y) ∈ α '' {w | w ≤ v0} := by
    rintro y ⟨hy, hy0⟩
    obtain ⟨v, hv, h1, h2⟩ := h.wall m (y := y) hy0
    refine ⟨v, (h.clock_le hv).1 ?_, h1.symm⟩
    rw [h2]
    rcases lt_or_gt_of_ne (show y ≠ 0 from hy0) with hn | hp
    · rw [if_neg (not_lt.2 hn.le), ← h.point .left]
      refine clk_mono h.data _ _ ?_
      have : -y ≤ Real.exp (x .left) := by
        have := hy.1
        simp [edge, sgn] at this
        linarith
      rw [abs_of_neg hn]
      exact (Real.log_le_iff_le_exp (neg_pos.2 hn)).2 this
    · rw [if_pos hp, ← h.point .right]
      refine clk_mono h.data _ _ ?_
      have : y ≤ Real.exp (x .right) := by
        have := hy.2
        simpa [edge, sgn] using this
      rw [abs_of_pos hp]
      exact (Real.log_le_iff_le_exp hp).2 this
  rcases eq_or_ne y 0 with rfl | hy0
  · have : pt ((0:ℝ):ℂ) = pt 0 := by simp
    rw [this]
    refine wall_closure (h.cont m) h.compact_first.isClosed _ hreal (pt_zero_mem _ ?_)
    refine mem_closure_of_tendsto (b := 𝓝[>] (0:ℝ)) (tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id) ?_
    filter_upwards [Ioo_mem_nhdsGT (b_pos x)] with z hz
    exact ⟨⟨(a_neg x).le.trans hz.1.le, hz.2.le⟩, hz.1.ne'⟩
  · exact hreal y ⟨hy, hy0⟩

lemma outer_wall (h : Cut γ D α c G m x u0 v0) {q : Sph} (hq : q = pole ∨
    ∃ y : ℝ, q = pt y ∧ (y ≤ edge .left (x .left) ∨ edge .right (x .right) ≤ y)) :
    G m q ∈ α '' {w | v0 ≤ w} := by
  have hreal : ∀ y ∈ Iic (edge .left (x .left)) ∪ Ici (edge .right (x .right)),
      G m (pt y) ∈ α '' {w | v0 ≤ w} := by
    intro y hy
    have hy0 : y ≠ 0 := by
      rcases hy with hy | hy
      · exact (lt_of_le_of_lt hy (a_neg x)).ne
      · exact (lt_of_lt_of_le (b_pos x) hy).ne'
    obtain ⟨v, hv, h1, h2⟩ := h.wall m (y := y) hy0
    refine ⟨v, show v0 ≤ v from not_lt.1 fun h' => ?_, h1.symm⟩
    have h3 := (h.clock_lt hv).2 h'
    rw [h2] at h3
    refine h3.not_ge ?_
    rcases hy with hy | hy
    · have hn : y < 0 := lt_of_le_of_lt hy (a_neg x)
      rw [if_neg (not_lt.2 hn.le), ← h.point .left]
      refine clk_mono h.data _ _ ?_
      have : Real.exp (x .left) ≤ -y := by
        have : y ≤ -Real.exp (x .left) := by simpa [edge, sgn] using hy
        linarith
      rw [abs_of_neg hn]
      exact (Real.le_log_iff_exp_le (neg_pos.2 hn)).2 this
    · have hp : 0 < y := lt_of_lt_of_le (b_pos x) hy
      rw [if_pos hp, ← h.point .right]
      refine clk_mono h.data _ _ ?_
      have : Real.exp (x .right) ≤ y := by simpa [edge, sgn] using hy
      rw [abs_of_pos hp]
      exact (Real.le_log_iff_exp_le hp).2 this
  rcases hq with rfl | ⟨y, rfl, hy⟩
  · exact wall_closure (h.cont m) h.compact_second.isClosed _ hreal
      (pole_mem _ (edge .right (x .right)) fun y hy => Or.inr (mem_Ici.2 (le_of_lt hy)))
  · exact hreal y hy

/-- The side of the loop which holds the start of the seam is open. -/
lemma isOpen_side (h : Cut γ D α c G m x u0 v0) :
    IsOpen (startSide D α G m v0 (edge .left (x .left)) (edge .right (x .right))) := by
  set a := edge .left (x .left) with ha
  set b := edge .right (x .right) with hb
  have hab : a < b := (a_neg x).trans (b_pos x)
  have hP := h.chart.pearls
  have hE : IsOpen (⋃ k ∈ {k | 0 < (D k).1 ∧ (D k).1 < (D m).1}, G k '' half) :=
    isOpen_biUnion fun k _ => hP.opn k (h.data.pos k)
  have hI : IsOpen (G m '' (pt '' innerHalf a b)) :=
    open_inner_image hP (h.data.pos m) (h.chart.holo m) (isOpen_inner a b) fun z hz => hz.1
  rw [isOpen_iff_mem_nhds]
  rintro z ((hz | ⟨v, hv, rfl⟩) | hz)
  · exact mem_of_superset (hE.mem_nhds hz) fun y hy => Or.inl (Or.inl hy)
  swap
  · exact mem_of_superset (hI.mem_nhds hz) fun y hy => Or.inr hy
  set Qo : Set Sph := pt '' {w : ℂ | Qf a b w < 0}
  have hQo : IsOpen Qo :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt (Qf_cont a b) continuous_const)
  set E := closure half \ Qo
  have hEc : IsCompact E := isCompact_closure_half.diff hQo
  have hGE : IsClosed (G m '' E) :=
    (hEc.image_of_continuousOn ((h.cont m).mono sdiff_subset)).isClosed
  have hv1 : v < 1 := lt_trans hv h.lt_one
  have h1 : α v ∉ α '' {w | v0 ≤ w} := h.not_second hv
  have h2 : α v ∉ G m '' E := by
    rintro ⟨q, ⟨hq, hqQ⟩, e⟩
    by_cases hqh : q ∈ half
    · exact hP.off m (h.data.pos m) q hqh ⟨v, e.symm⟩
    refine h1 (e ▸ h.outer_wall ?_)
    rcases bdry_cases hq hqh with rfl | ⟨y, rfl⟩
    · exact Or.inl rfl
    refine Or.inr ⟨y, rfl, ?_⟩
    have : ¬ (y - a) * (y - b) < 0 := fun hlt => hqQ ⟨y, by
      change Qf a b y < 0
      rwa [Qf_real], rfl⟩
    by_contra hc
    push_neg at hc
    exact this (mul_neg_of_pos_of_neg (sub_pos.2 hc.1) (sub_neg.2 hc.2))
  have h3 : α v ∉ closure (⋃ k ∈ {k | (D m).1 < (D k).1}, G k '' half) :=
    far_beads hP _ (fun k _ => h.data.pos k) _ h.compact_second
      (fun k hk q hq hqh => h.late_wall hk hq hqh) _ h1 (mem_range_self v)
  have hU : (α '' {w | v0 ≤ w} ∪ G m '' E ∪
      closure (⋃ k ∈ {k | (D m).1 < (D k).1}, G k '' half))ᶜ ∈ 𝓝 (α v) := by
    refine ((h.compact_second.isClosed.union hGE).union isClosed_closure).isOpen_compl.mem_nhds ?_
    exact fun hmem => hmem.elim (fun h' => h'.elim h1 h2) h3
  refine mem_of_superset hU fun y hy => ?_
  by_cases hyr : y ∈ range α
  · obtain ⟨w, rfl⟩ := hyr
    refine Or.inl (Or.inr ⟨w, ?_, rfl⟩)
    exact not_le.1 fun hw : v0 ≤ w => hy (Or.inl (Or.inl ⟨w, show w ∈ {w | v0 ≤ w} from hw, rfl⟩))
  obtain ⟨k, -, q, hq, e⟩ := hP.cov y hyr
  rcases lt_trichotomy (D k).1 (D m).1 with hlt | heq | hgt
  · exact Or.inl (Or.inl (mem_biUnion (x := k) ⟨h.data.pos k, hlt⟩ ⟨q, hq, e⟩))
  · have : k = m := h.data.times heq
    subst this
    refine Or.inr ⟨q, ?_, e⟩
    have hqE : q ∈ Qo := by
      by_contra hqQ
      exact hy (Or.inl (Or.inr ⟨q, ⟨subset_closure hq, hqQ⟩, e⟩))
    obtain ⟨w, hw, rfl⟩ := hqE
    exact ⟨w, (mem_inner hab w).2 ⟨pt_half.1 hq, hw⟩, rfl⟩
  · exact absurd (subset_closure (mem_biUnion (x := k) hgt (show y ∈ G k '' half from ⟨q, hq, e⟩))) fun h' => hy (Or.inr h')

/-! ### The clock as a parameter -/

/-- The first arc of the seam, parametrised by the clock. -/
lemma exists_param (h : Cut γ D α c G m x u0 v0) : ∃ w : ℝ → unitInterval,
    Continuous w ∧ (∀ y, w y ≤ v0) ∧ (∀ y ∈ Icc 0 u0, c (w y) = y) ∧
      ∀ v ≤ v0, w (c v) = v := by
  have hu : 0 < u0 := h.mid.pos
  have hsub : ∀ v ∈ {v : unitInterval | v ≤ v0}, (v:ℝ) ∈ Ico (0:ℝ) 1 :=
    fun v hv => mem01 (h.v_lt_one hv)
  have hmem : ∀ v : {v : unitInterval | v ≤ v0}, c (v:unitInterval) ∈ Icc 0 u0 := by
    rintro ⟨v, hv⟩
    refine ⟨?_, (h.clock_le (lt_of_le_of_lt hv h.lt_one)).2 hv⟩
    have := h.chart.clock_mono.monotoneOn (mem01 (v := 0) (zero_lt_one' ℝ)) (hsub v hv) v.2.1
    change c (0:ℝ) ≤ c (v:ℝ) at this
    rwa [h.chart.clock_zero] at this
  let f : {v : unitInterval | v ≤ v0} → Icc (0:ℝ) u0 := fun v => ⟨c (v:unitInterval), hmem v⟩
  have hfc : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact h.chart.clock_cont.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun v => hsub _ v.2
  have hfi : Function.Injective f := fun a b e => Subtype.ext <| Subtype.ext <|
    h.chart.clock_mono.injOn (hsub _ a.2) (hsub _ b.2) (congrArg Subtype.val e)
  have hfs : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have hcont : ContinuousOn c (Icc (0:ℝ) v0) := h.chart.clock_cont.mono fun t ht =>
      ⟨ht.1, lt_of_le_of_lt ht.2 h.lt_one⟩
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc v0.2.1 hcont
      (show y ∈ Icc (c 0) (c v0) by rw [h.chart.clock_zero, h.clock]; exact hy)
    exact ⟨⟨⟨t, ht.1, ht.2.trans v0.2.2⟩, ht.2⟩, Subtype.ext e⟩
  have : CompactSpace {v : unitInterval | v ≤ v0} :=
    isCompact_iff_compactSpace.1 ((isClosed_le continuous_id continuous_const).isCompact)
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩) hfc
  refine ⟨fun y => (e.symm (projIcc 0 u0 hu.le y)).1, ?_, fun y => (e.symm _).2, ?_, ?_⟩
  · exact continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc)
  · intro y hy
    have := congrArg Subtype.val (e.apply_symm_apply (projIcc 0 u0 hu.le y))
    rw [projIcc_of_mem hu.le hy] at this
    change c (e.symm (projIcc 0 u0 hu.le y)).1 = y
    rw [projIcc_of_mem hu.le hy]
    exact this
  · intro v hv
    have h1 : projIcc 0 u0 hu.le (c v) = e ⟨v, hv⟩ := projIcc_of_mem hu.le (hmem ⟨v, hv⟩)
    change (e.symm (projIcc 0 u0 hu.le (c v))).1 = v
    rw [h1, e.symm_apply_apply]

end Cut

end Chart

end IGBlueprint.Lib.N76_4
