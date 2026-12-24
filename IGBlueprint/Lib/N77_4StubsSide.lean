import IGBlueprint.Lib.N77_4StubsGeom
import IGBlueprint.Lib.N77_4StubsCut
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.CurveMeasCore

/-!
Stability of one end of a lifted curve: a curve close to a model, lifting between the same initial
pieces of walls, stays in the pocket up to its last visit of the entry and then runs into the sector.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair Above)

namespace IGBlueprint.Lib.N77_4StubsSide

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N77_4StubsGeom

attribute [local instance] sphMetric sph_secondCountable

/-! ### Coverings of the twice punctured sphere -/

structure Cover (Φ : ℂ → Sph) (p₀ p₁ : Sph) : Prop where
  cont : Continuous Φ
  opn : IsOpenMap Φ
  ne : ∀ w, Φ w ≠ p₀ ∧ Φ w ≠ p₁
  surj : ∀ x, x ≠ p₀ → x ≠ p₁ → ∃ w, Φ w = x
  fib : ∀ v w, Φ v = Φ w ↔ ∃ k : ℤ, w = v + step k
  far : ∀ R : ℝ, p₁ ∉ closure (Φ '' {w | w.re ≤ R})

theorem step_eq (k : ℤ) : step k = k * (2 * π * I) := by
  simp only [step]; push_cast; ring

theorem expCover : Cover (fun w => pt (Complex.exp w)) (pt 0) pole where
  cont := OnePoint.continuous_coe.comp Complex.continuous_exp
  opn := OnePoint.isOpenEmbedding_coe.isOpenMap.comp Complex.isOpenMap_exp
  ne w := ⟨fun h => Complex.exp_ne_zero w (OnePoint.coe_injective h), OnePoint.coe_ne_infty _⟩
  surj x h0 h1 := by
    induction x using OnePoint.rec with
    | infty => exact absurd rfl h1
    | coe z =>
      have hz : z ≠ 0 := fun h => h0 (by rw [h]; rfl)
      exact ⟨Complex.log z, by rw [Complex.exp_log hz]; rfl⟩
  fib v w := by
    constructor
    · intro h
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h).symm
      exact ⟨n, by rw [hn, step_eq]⟩
    · rintro ⟨k, rfl⟩
      exact congrArg pt (Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, by rw [step_eq]; push_cast; ring⟩)
  far R h := by
    have hC : IsClosed (pt '' closedBall (0 : ℂ) (Real.exp R)) :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    have hsub : (fun w => pt (Complex.exp w)) '' {w | w.re ≤ R} ⊆
        pt '' closedBall (0 : ℂ) (Real.exp R) := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨Complex.exp w, ?_, rfl⟩
      rw [mem_closedBall_zero_iff, Complex.norm_exp]
      exact Real.exp_le_exp.2 hw
    obtain ⟨z, -, hz⟩ := closure_minimal hsub hC h
    exact OnePoint.coe_ne_infty z hz

theorem negCover : Cover (fun w => pt (Complex.exp (-w))) pole (pt 0) where
  cont := expCover.cont.comp continuous_neg
  opn := expCover.opn.comp (Homeomorph.neg ℂ).isOpenMap
  ne w := ⟨(expCover.ne (-w)).2, (expCover.ne (-w)).1⟩
  surj x h0 h1 := by
    obtain ⟨w, hw⟩ := expCover.surj x h1 h0
    exact ⟨-w, by simpa using hw⟩
  fib v w := by
    refine (expCover.fib (-v) (-w)).trans ⟨?_, ?_⟩
    · rintro ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      rw [step_eq] at hk ⊢
      push_cast
      linear_combination -hk
    · rintro ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      rw [step_eq] at hk ⊢
      push_cast
      linear_combination -hk
  far R h := by
    have hop : IsOpen (pt '' ball (0 : ℂ) (Real.exp (-R))) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    obtain ⟨y, hy1, w, hw, rfl⟩ := mem_closure_iff.1 h _ hop
      ⟨0, mem_ball_self (Real.exp_pos _), rfl⟩
    obtain ⟨z, hz, e⟩ := hy1
    have e' := OnePoint.coe_injective e
    rw [e', mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_exp, neg_re] at hz
    have : w.re ≤ R := hw
    linarith

variable {Φ : ℂ → Sph} {p₀ p₁ : Sph}

theorem Cover.add (hΦ : Cover Φ p₀ p₁) (w : ℂ) (k : ℤ) : Φ (w + step k) = Φ w :=
  ((hΦ.fib w (w + step k)).2 ⟨k, rfl⟩).symm

theorem Cover.sub (hΦ : Cover Φ p₀ p₁) (w : ℂ) (k : ℤ) : Φ (w - step k) = Φ w :=
  (hΦ.fib (w - step k) w).2 ⟨k, by ring⟩

theorem step_sub (j k : ℤ) : step (j - k) = step j - step k := by
  simp only [step]; push_cast; ring

theorem norm_step (k : ℤ) : ‖step k‖ = 2 * π * |(k : ℝ)| := by
  rw [step, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

theorem step_small {k : ℤ} (h : ‖step k‖ < 2 * π) : k = 0 := by
  rw [norm_step] at h
  have h1 : |(k : ℝ)| < 1 := by
    by_contra hc
    exact absurd h (not_lt.2 (le_mul_of_one_le_right (by positivity) (not_lt.1 hc)))
  have h2 : |k| < 1 := by exact_mod_cast h1
  exact Int.abs_lt_one_iff.1 h2

/-- Closeness on the sphere gives closeness of logarithms, up to a deck translation. -/
theorem near_log (hΦ : Cover Φ p₀ p₁) {L : Set ℂ} (hL : IsCompact L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ w ∈ L, ∀ v, dist (Φ v) (Φ w) < r → ∃ k : ℤ, ‖v - (w + step k)‖ < δ := by
  obtain ⟨r, hr, h⟩ := lebesgue_number_lemma_of_metric (c := fun w : L => Φ '' ball (w : ℂ) (δ / 2))
    (hL.image hΦ.cont) (fun _ => hΦ.opn _ isOpen_ball)
    (by
      rintro _ ⟨w, hw, rfl⟩
      exact mem_iUnion.2 ⟨⟨w, hw⟩, w, mem_ball_self (half_pos hδ), rfl⟩)
  refine ⟨r, hr, fun w hw v hv => ?_⟩
  obtain ⟨i, hi⟩ := h _ (mem_image_of_mem Φ hw)
  obtain ⟨u, hu, e⟩ := hi (mem_ball_self hr)
  obtain ⟨u', hu', e'⟩ := hi (show Φ v ∈ ball (Φ w) r from hv)
  obtain ⟨k₀, h0⟩ := (hΦ.fib u w).1 e
  obtain ⟨k₁, h1⟩ := (hΦ.fib u' v).1 e'
  refine ⟨k₁ - k₀, ?_⟩
  have e2 : v - (w + step (k₁ - k₀)) = u' - u := by rw [step_sub, h0, h1]; ring
  rw [e2, ← dist_eq_norm]
  rw [mem_ball] at hu hu'
  have := dist_triangle u' (i : ℂ) u
  rw [dist_comm (i : ℂ) u] at this
  linarith

theorem offset_const {T : Set ℝ} (hT : IsPreconnected T) {g : ℝ → ℂ} (hg : ContinuousOn g T)
    {δ : ℝ} (hδ : δ ≤ 1) (h : ∀ s ∈ T, ∃ k : ℤ, ‖g s - step k‖ < δ) {s₀ : ℝ} (hs₀ : s₀ ∈ T) :
    ∃ k : ℤ, ∀ s ∈ T, ‖g s - step k‖ < δ := by
  obtain ⟨k₀, hk₀⟩ := h s₀ hs₀
  refine ⟨k₀, fun s hs => ?_⟩
  have hsub : g '' T ⊆ ball (step k₀) δ ∪ ⋃ k ∈ {k : ℤ | k ≠ k₀}, ball (step k) δ := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨k, hk⟩ := h t ht
    rcases eq_or_ne k k₀ with rfl | hne
    · exact Or.inl (by rwa [mem_ball, dist_eq_norm])
    · exact Or.inr (mem_biUnion hne (by rwa [mem_ball, dist_eq_norm]))
  have hdisj : Disjoint (ball (step k₀) δ) (⋃ k ∈ {k : ℤ | k ≠ k₀}, ball (step k) δ) := by
    refine Set.disjoint_left.2 fun p hp hq => ?_
    obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hq
    refine (show k ≠ k₀ from hk) (sub_eq_zero.1 (step_small ?_))
    rw [step_sub, ← dist_eq_norm]
    rw [mem_ball] at hp hpk
    have := dist_triangle (step k) p (step k₀)
    rw [dist_comm (step k) p] at this
    linarith [Real.pi_gt_three]
  have := (hT.image g hg).subset_left_of_subset_union isOpen_ball
    (isOpen_biUnion fun _ _ => isOpen_ball) hdisj hsub
    ⟨g s₀, mem_image_of_mem g hs₀, by rwa [mem_ball, dist_eq_norm]⟩
  have := this (mem_image_of_mem g hs)
  rwa [mem_ball, dist_eq_norm] at this

/-- A component of the preimage of the outside of `K` which lies over the component of `p₁`
reaches arbitrarily far to the right. -/
theorem lift_far (hΦ : Cover Φ p₀ p₁) {K : Set Sph} (hKc : IsClosed K) (h0 : p₀ ∈ K)
    (h1 : p₁ ∉ K) {x : ℂ} (hx : Φ x ∈ connectedComponentIn Kᶜ p₁) (R : ℝ) :
    ∃ w ∈ connectedComponentIn (Φ ⁻¹' Kᶜ) x, R < w.re := by
  by_contra hR
  push Not at hR
  set C := connectedComponentIn (Φ ⁻¹' Kᶜ) x with hC
  set Om := connectedComponentIn Kᶜ p₁ with hOm
  have hUo : IsOpen (Φ ⁻¹' Kᶜ) := hKc.isOpen_compl.preimage hΦ.cont
  have hxU : x ∈ Φ ⁻¹' Kᶜ := connectedComponentIn_subset Kᶜ p₁ hx
  have hxC : x ∈ C := mem_connectedComponentIn hxU
  have hSo : IsOpen (Φ '' C) := hΦ.opn _ hUo.connectedComponentIn
  have hSOm : Φ '' C ⊆ Om := by
    have := (isPreconnected_connectedComponentIn.image Φ
      hΦ.cont.continuousOn).subset_connectedComponentIn (mem_image_of_mem Φ hxC)
      (show Φ '' C ⊆ Kᶜ by
        rintro _ ⟨w, hw, rfl⟩
        exact connectedComponentIn_subset (Φ ⁻¹' Kᶜ) x hw)
    rwa [← connectedComponentIn_eq hx] at this
  have hcl : ∀ y ∈ closure (Φ '' C), y ∈ Om → y ∈ Φ '' C := by
    intro y hy hyO
    have hyK : y ∉ K := connectedComponentIn_subset Kᶜ p₁ hyO
    have hy1 : y ≠ p₁ := by
      rintro rfl
      exact hΦ.far R (closure_mono (image_mono (fun w hw => hR w hw)) hy)
    obtain ⟨v, rfl⟩ := hΦ.surj y (fun h => hyK (h ▸ h0)) hy1
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hUo v hyK
    obtain ⟨q, ⟨v₁, hv₁, rfl⟩, w₁, hw₁, e⟩ := mem_closure_iff.1 hy _
      (hΦ.opn _ isOpen_ball) (mem_image_of_mem Φ (mem_ball_self hρ))
    obtain ⟨k, hk⟩ := (hΦ.fib v₁ w₁).1 e.symm
    have hT : IsPreconnected ((fun z => z + step k) '' ball v ρ) :=
      (convex_ball v ρ).isPreconnected.image _ (continuous_add_const _).continuousOn
    have hTU : (fun z => z + step k) '' ball v ρ ⊆ Φ ⁻¹' Kᶜ := by
      rintro _ ⟨z, hz, rfl⟩
      show Φ (z + step k) ∈ Kᶜ
      rw [hΦ.add]
      exact hball hz
    have hsub := hT.subset_connectedComponentIn (x := w₁) ⟨v₁, hv₁, hk.symm⟩ hTU
    rw [← connectedComponentIn_eq hw₁] at hsub
    exact ⟨v + step k, hsub (mem_image_of_mem _ (mem_ball_self hρ)), hΦ.add v k⟩
  have hsub : Om ⊆ Φ '' C ∪ (closure (Φ '' C))ᶜ := by
    intro y hy
    by_cases h : y ∈ closure (Φ '' C)
    · exact Or.inl (hcl y h hy)
    · exact Or.inr h
  have hall : Om ⊆ Φ '' C := isPreconnected_connectedComponentIn.subset_left_of_subset_union hSo
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hsub
    ⟨Φ x, hx, mem_image_of_mem Φ hxC⟩
  obtain ⟨w, -, hw⟩ := hall (mem_connectedComponentIn (show p₁ ∈ Kᶜ from h1))
  exact (hΦ.ne w).2 hw

/-! ### The pocket -/

variable {a b : ℝ → ℂ}

theorem pocket (hΦ : Cover Φ p₀ p₁) {K : Set Sph} (hKc : IsClosed K) (h0 : p₀ ∈ K) (h1 : p₁ ∉ K)
    (s : Strand a b) {z : ℂ} {V W : Set ℂ} (c : Cut a z V W) {t₀ t₁ sb : ℝ} (hz0 : a t₀ = z)
    (hz1 : sh 1 a t₁ = z) (hb : b sb = z) (hw0 : ∀ u ≤ t₀, Φ (a u) ∈ K)
    (hw1 : ∀ u ≤ t₁, Φ (sh 1 a u) ∈ K) :
    ∀ u ≤ sb, Φ (b u) ∉ connectedComponentIn Kᶜ p₁ := by
  have hOo : IsOpen (connectedComponentIn Kᶜ p₁) := hKc.isOpen_compl.connectedComponentIn
  refine s.dense_before (C := (Φ ⁻¹' connectedComponentIn Kᶜ p₁)ᶜ)
    (hOo.preimage hΦ.cont).isClosed_compl fun u hu hg hmem => ?_
  have hV : b u ∈ V := (c.cross b s.inside.1 s.inside.2.1 s.inside.2.2 sb hb).1 u hu
  obtain ⟨R, hR⟩ := c.far
  obtain ⟨w, hw, hwR⟩ := lift_far hΦ hKc h0 h1 hmem R
  have hxU : b u ∈ Φ ⁻¹' Kᶜ := connectedComponentIn_subset Kᶜ p₁ hmem
  have hsub := c.trap s.pa s.ord hz0 hz1
    (K := connectedComponentIn (Φ ⁻¹' Kᶜ) (b u)) isPreconnected_connectedComponentIn
    (Set.disjoint_left.2 fun p hp ⟨v, hv, e⟩ =>
      connectedComponentIn_subset (Φ ⁻¹' Kᶜ) (b u) hp (e ▸ hw0 v hv))
    (Set.disjoint_left.2 fun p hp ⟨v, hv, e⟩ =>
      connectedComponentIn_subset (Φ ⁻¹' Kᶜ) (b u) hp (e ▸ hw1 v hv))
    ⟨b u, mem_connectedComponentIn hxU, hV, hg⟩
  exact Set.disjoint_left.1 c.disj (hsub hw).1 (hR w hwR)

/-! ### Carrying a component along the strand -/

theorem locFin (ha : ProperLine a) {α : Set ℂ} (h : α ⊆ range a) :
    LocallyFinite fun k : ℤ => (fun w => w - step k) ⁻¹' α := by
  intro p
  refine ⟨ball p 1, ball_mem_nhds _ one_pos, ?_⟩
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.1 (ha.lo.eventually_lt_atBot (p.re - 1))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (ha.hi.eventually_gt_atTop (p.re + 1))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := T₁) (b := T₂)).exists_bound_of_continuousOn
    ha.cont.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_ge (M + ‖p‖ + 1)
  refine (Set.finite_Icc (-(N : ℤ)) N).subset fun k hk => ?_
  obtain ⟨w, hw, hwp⟩ := hk
  obtain ⟨t, ht⟩ := h hw
  have hd : ‖w - p‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hwp
  have hre : (a t).re = w.re := by rw [ht]; simp [step_re]
  have h1 := (abs_le.1 (Complex.abs_re_le_norm (w - p)))
  rw [sub_re] at h1
  have htI : t ∈ Icc T₁ T₂ := by
    constructor
    · by_contra hc
      have := hT₁ t (not_le.1 hc).le
      simp only [Function.comp] at this
      linarith [h1.1]
    · by_contra hc
      have := hT₂ t (not_le.1 hc).le
      simp only [Function.comp] at this
      linarith [h1.2]
  have h2 : ‖step k‖ ≤ N := by
    have e : step k = w - a t := by rw [ht]; ring
    have h3 : ‖w‖ ≤ ‖p‖ + 1 := by
      have := norm_le_norm_add_norm_sub' w p
      linarith
    rw [e]
    linarith [norm_sub_le w (a t), hM t htI]
  have h4 : |(k : ℝ)| ≤ N := by
    refine le_trans ?_ h2
    rw [norm_step]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
  have h5 : |k| ≤ (N : ℤ) := by exact_mod_cast h4
  exact abs_le.1 h5

theorem isClosed_image_Iic (ha : ProperLine a) (s : ℝ) : IsClosed (a '' Iic s) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.1 (ha.lo.eventually_lt_atBot (p.re - 1))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (ha.hi.eventually_gt_atTop (p.re + 1))
  have hC : IsClosed (a '' (Iic s ∩ Icc T₁ T₂)) :=
    ((isCompact_Icc.inter_left isClosed_Iic).image ha.cont).isClosed
  refine image_mono inter_subset_left (hC.closure_subset (mem_closure_iff.2 fun U hU hpU => ?_))
  obtain ⟨q, ⟨hqU, hqB⟩, t, ht, rfl⟩ := mem_closure_iff.1 hp (U ∩ ball p 1)
    (hU.inter isOpen_ball) ⟨hpU, mem_ball_self one_pos⟩
  have h1 := abs_le.1 (Complex.abs_re_le_norm (a t - p))
  rw [sub_re] at h1
  rw [mem_ball, dist_eq_norm] at hqB
  refine ⟨a t, hqU, t, ⟨ht, ?_, ?_⟩, rfl⟩
  · by_contra hc
    have := hT₁ t (not_le.1 hc).le
    simp only [Function.comp] at this
    linarith [h1.1]
  · by_contra hc
    have := hT₂ t (not_le.1 hc).le
    simp only [Function.comp] at this
    linarith [h1.2]

theorem chain (s : Strand a b) (hΦ : Continuous Φ) {K : Set Sph} (hKc : IsClosed K) {α : Set ℂ}
    (hαc : IsClosed α) (hαa : α ⊆ range a) (hE : ∀ w, Φ w ∈ K ↔ ∃ k : ℤ, w - step k ∈ α)
    {O : Set Sph} (hO : IsOpen O) {J : Set ℝ} (hJ : IsPreconnected J) (hJO : ∀ t ∈ J, Φ (b t) ∈ O)
    (h4 : ∀ t ∈ J, ∀ j k : ℤ, j ≤ 0 → 1 ≤ k → b t - step j ∈ α → b t - step k ∈ α → False)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) {x : Sph}
    (hstart : ∃ N ∈ 𝓝 (b t₀), ∀ w ∈ N ∩ gap a, Φ w ∈ connectedComponentIn (O \ K) x) :
    ∀ t ∈ J, Φ (b t) ∈ closure (connectedComponentIn (O \ K) x) := by
  set P : Sph → ℝ → Prop := fun y t =>
    ∃ N ∈ 𝓝 (b t), ∀ w ∈ N ∩ gap a, Φ w ∈ connectedComponentIn (O \ K) y with hP
  have hOK : IsOpen (O \ K) := hO.sdiff hKc
  have meet : ∀ t : ℝ, ∀ N ∈ 𝓝 (b t), (N ∩ gap a).Nonempty := fun t N hN =>
    mem_closure_iff_nhds.1 (s.mem_closure_gap t) N hN
  have uniq : ∀ t y y', P y t → P y' t →
      connectedComponentIn (O \ K) y = connectedComponentIn (O \ K) y' := by
    rintro t y y' ⟨N, hN, h⟩ ⟨N', hN', h'⟩
    obtain ⟨w, ⟨hw, hw'⟩, hg⟩ := meet t (N ∩ N') (inter_mem hN hN')
    rw [connectedComponentIn_eq (h w ⟨hw, hg⟩), connectedComponentIn_eq (h' w ⟨hw', hg⟩)]
  have loc : ∀ y t, P y t → ∀ᶠ t' in 𝓝 t, P y t' := by
    rintro y t ⟨N, hN, h⟩
    have h1 : ∀ᶠ t' in 𝓝 t, b t' ∈ interior N :=
      s.pb.cont.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hN)
    filter_upwards [h1] with t' ht'
    exact ⟨interior N, isOpen_interior.mem_nhds ht', fun w hw => h w ⟨interior_subset hw.1, hw.2⟩⟩
  have ex : ∀ t ∈ J, ∃ y, P y t := by
    intro t ht
    by_cases hK : Φ (b t) ∈ K
    swap
    · have hmem : Φ (b t) ∈ O \ K := ⟨hJO t ht, hK⟩
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hOK.preimage hΦ) (b t) hmem
      refine ⟨Φ (b t), ball (b t) ρ, ball_mem_nhds _ hρ, fun w hw => ?_⟩
      exact ((convex_ball (b t) ρ).isPreconnected.image Φ
        hΦ.continuousOn).subset_connectedComponentIn (mem_image_of_mem Φ (mem_ball_self hρ))
        (image_subset_iff.2 hball) (mem_image_of_mem Φ hw.1)
    have hfin : {m : ℤ | b t - step m ∈ α}.Finite := (locFin s.pa hαa).point_finite (b t)
    have hne : {m : ℤ | b t - step m ∈ α}.Nonempty := (hE (b t)).1 hK
    have closedU : ∀ q : ℤ → Prop,
        IsClosed (⋃ j : {j : ℤ // q j}, (fun w => w - step (j : ℤ)) ⁻¹' α) := fun q =>
      ((locFin s.pa hαa).comp_injective Subtype.val_injective).isClosed_iUnion fun j =>
        hαc.preimage (continuous_sub_right _)
    -- the common end of both cases
    have finish : ∀ (m : ℤ) (S S' : Set ℂ) (τ : ℝ) (B : Set ℂ), SidePair (sh m a) S S' →
        sh m a τ = b t → B ∈ 𝓝 (b t) → gap a ⊆ S → (∀ w ∈ S ∩ B, Φ w ∈ O \ K) → ∃ y, P y t := by
      intro m S S' τ B hS hτ hB hgS hgood
      obtain ⟨M, hM, T, hT, hsub, hTS⟩ := N34_4.side_locally (proper_sh s.pa m) hS τ (hτ ▸ hB)
      rw [hτ] at hM
      obtain ⟨w₀, hw₀M, hw₀g⟩ := meet t M hM
      refine ⟨Φ w₀, M, hM, fun w hw => ?_⟩
      exact (hT.image Φ hΦ.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem Φ (hsub ⟨hgS hw₀g, hw₀M⟩))
        (image_subset_iff.2 fun q hq => hgood q (hTS hq))
        (mem_image_of_mem Φ (hsub ⟨hgS hw.2, hw.1⟩))
    have pointOn : ∀ m : ℤ, b t - step m ∈ α → ∃ τ, sh m a τ = b t := by
      intro m hm
      exact mem_range_sh.2 (hαa hm)
    by_cases hcase : ∃ m ∈ {m : ℤ | b t - step m ∈ α}, m ≤ 0
    · obtain ⟨m₀, hm₀, hm₀0⟩ := hcase
      obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ id hfin hne
      have hm0 : m ≤ 0 := by
        by_contra hc
        exact h4 t ht m₀ m hm₀0 (by omega) hm₀ hm
      obtain ⟨τ, hτ⟩ := pointOn m hm
      set F := ⋃ j : {j : ℤ // m < j}, (fun w => w - step (j : ℤ)) ⁻¹' α with hF
      have hbF : b t ∉ F := by
        rw [hF, mem_iUnion]
        rintro ⟨j, hj⟩
        exact absurd (hmax j.1 hj) (not_le.2 j.2)
      have hB : Φ ⁻¹' O ∩ Fᶜ ∈ 𝓝 (b t) :=
        inter_mem ((hO.preimage hΦ).mem_nhds (hJO t ht)) ((closedU _).isOpen_compl.mem_nhds hbF)
      refine finish m (upSet (sh m a)) (downSet (sh m a)) τ _ (Or.inl ⟨rfl, rfl⟩) hτ hB ?_ ?_
      · intro w hw
        have := up_mono s.pa s.ord hm0
        rw [sh_zero] at this
        exact this hw.1
      · rintro w ⟨hwS, hwO, hwF⟩
        refine ⟨hwO, fun hwK => ?_⟩
        obtain ⟨j, hj⟩ := (hE w).1 hwK
        rcases lt_or_ge m j with hmj | hmj
        · exact hwF (mem_iUnion.2 ⟨⟨j, hmj⟩, hj⟩)
        · exact Set.disjoint_left.1 (proper_sh s.pa m).disjoint_closure_down hwS
            (range_down s.pa s.ord hmj (mem_range_sh.2 (hαa hj)))
    · push Not at hcase
      obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ id hfin hne
      have hm1 : 1 ≤ m := by
        have := hcase m hm
        omega
      obtain ⟨τ, hτ⟩ := pointOn m hm
      set F := ⋃ j : {j : ℤ // j < m}, (fun w => w - step (j : ℤ)) ⁻¹' α with hF
      have hbF : b t ∉ F := by
        rw [hF, mem_iUnion]
        rintro ⟨j, hj⟩
        exact absurd (hmin j.1 hj) (not_le.2 j.2)
      have hB : Φ ⁻¹' O ∩ Fᶜ ∈ 𝓝 (b t) :=
        inter_mem ((hO.preimage hΦ).mem_nhds (hJO t ht)) ((closedU _).isOpen_compl.mem_nhds hbF)
      refine finish m (downSet (sh m a)) (upSet (sh m a)) τ _ (Or.inr ⟨rfl, rfl⟩) hτ hB ?_ ?_
      · intro w hw
        exact down_mono s.pa s.ord hm1 hw.2
      · rintro w ⟨hwS, hwO, hwF⟩
        refine ⟨hwO, fun hwK => ?_⟩
        obtain ⟨j, hj⟩ := (hE w).1 hwK
        rcases lt_or_ge j m with hmj | hmj
        · exact hwF (mem_iUnion.2 ⟨⟨j, hmj⟩, hj⟩)
        · exact Set.disjoint_left.1 (proper_sh s.pa m).disjoint_closure_up hwS
            (range_up s.pa s.ord hmj (mem_range_sh.2 (hαa hj)))
  have hA : IsOpen {t | P x t} := isOpen_iff_mem_nhds.2 fun t ht => loc x t ht
  have hB : IsOpen {t | ∃ y, P y t ∧
      connectedComponentIn (O \ K) y ≠ connectedComponentIn (O \ K) x} := by
    refine isOpen_iff_mem_nhds.2 fun t ⟨y, hy, hne⟩ => ?_
    filter_upwards [loc y t hy] with t' ht' using ⟨y, ht', hne⟩
  have hall : J ⊆ {t | P x t} := by
    refine hJ.subset_left_of_subset_union hA hB ?_ ?_ ⟨t₀, ht₀, hstart⟩
    · exact Set.disjoint_left.2 fun t ht ⟨y, hy, hne⟩ => hne (uniq t y x hy ht)
    · intro t ht
      obtain ⟨y, hy⟩ := ex t ht
      by_cases h : connectedComponentIn (O \ K) y = connectedComponentIn (O \ K) x
      · obtain ⟨N, hN, h'⟩ := hy
        exact Or.inl ⟨N, hN, fun w hw => h ▸ h' w hw⟩
      · exact Or.inr ⟨y, hy, h⟩
  intro t ht
  obtain ⟨N, hN, h⟩ := hall ht
  have hcl : b t ∈ closure (interior N ∩ gap a) :=
    isOpen_interior.inter_closure ⟨mem_interior_iff_mem_nhds.2 hN, s.mem_closure_gap t⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hΦ (mem_image_of_mem Φ hcl))
  rintro _ ⟨w, hw, rfl⟩
  exact h w ⟨interior_subset hw.1, hw.2⟩

/-! ### The end of a curve -/

structure Lift (Φ : ℂ → Sph) (p₀ p₁ : Sph) (a : ℝ → ℂ) (run : ℝ → Sph) (ν : ℝ → ℝ) : Prop where
  mono : StrictMono ν
  cont : Continuous ν
  mem : ∀ s, ν s ∈ Ioo (0 : ℝ) 1
  surj : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ s, ν s = u
  eq : ∀ s, run (ν s) = Φ (a s)
  zero : run 0 = p₀
  one : run 1 = p₁
  contOn : ContinuousOn run (Icc 0 1)

theorem exists_cut (ha : ProperLine a) (h : Above a (sh 1 a)) {z : ℂ} (hz0 : z ∈ range a)
    (hz1 : z ∈ range (sh 1 a)) : ∃ V W, Cut a z V W := by
  have h1 := proper_sh ha 1
  let p : Passage := ⟨univ, a, fun _ _ => 0, 0⟩
  let q : Passage := ⟨univ, sh 1 a, fun _ _ => 0, 0⟩
  have hp : p.line := ⟨rfl, ha.cont, ha.inj, ha.lo, ha.hi⟩
  have hq : q.line := ⟨rfl, h1.cont, h1.inj, h1.lo, h1.hi⟩
  obtain ⟨V, W, hV, hW, hd, hc, hf, hx⟩ :=
    N77_4StubsCut.pin_cut_far (a := p) (c := q) hp hq h hz0 hz1
  exact ⟨V, W, hV, hW, hd, hc, hf, hx⟩

/-- A point of the closed gap on neither wall, or on one wall only, has a neighbourhood whose part
in the gap lies in one connected part of the gap; at a common point of the walls this may fail. -/
theorem gap_local (s : Strand a b) (t : ℝ) (h : ¬(b t ∈ range a ∧ b t ∈ range (sh 1 a))) :
    ∃ N ∈ 𝓝 (b t), ∃ T : Set ℂ, IsPreconnected T ∧ N ∩ gap a ⊆ T ∧ T ⊆ gap a := by
  have p1 := proper_sh s.pa 1
  have hup : b t ∉ range a → b t ∈ upSet a := fun h0 => by
    have hc : b t ∈ upSet a ∪ downSet a := by rw [s.pa.sides.2.2.2.1]; exact h0
    exact hc.resolve_right fun hd => Set.disjoint_left.1 s.pa.disjoint_closure_up hd (s.up t)
  have hdn : b t ∉ range (sh 1 a) → b t ∈ downSet (sh 1 a) := fun h1 => by
    have hc : b t ∈ upSet (sh 1 a) ∪ downSet (sh 1 a) := by rw [p1.sides.2.2.2.1]; exact h1
    exact hc.resolve_left fun hu => Set.disjoint_left.1 p1.disjoint_closure_down hu (s.down t)
  by_cases h0 : b t ∈ range a
  · have h1 : b t ∉ range (sh 1 a) := fun h1 => h ⟨h0, h1⟩
    obtain ⟨τ, hτ⟩ := h0
    have hB : downSet (sh 1 a) ∈ 𝓝 (a τ) := hτ ▸ p1.sides.2.1.mem_nhds (hdn h1)
    obtain ⟨M, hM, T, hT, hsub, hTS⟩ := N34_4.side_locally (S := upSet a) (S' := downSet a) s.pa
      (Or.inl ⟨rfl, rfl⟩) τ hB
    exact ⟨M, hτ ▸ hM, T, hT, fun w hw => hsub ⟨hw.2.1, hw.1⟩, hTS⟩
  by_cases h1 : b t ∈ range (sh 1 a)
  · obtain ⟨τ, hτ⟩ := h1
    have hB : upSet a ∈ 𝓝 (sh 1 a τ) := hτ ▸ s.pa.sides.1.mem_nhds (hup h0)
    obtain ⟨M, hM, T, hT, hsub, hTS⟩ := N34_4.side_locally (S := downSet (sh 1 a))
      (S' := upSet (sh 1 a)) p1 (Or.inr ⟨rfl, rfl⟩) τ hB
    exact ⟨M, hτ ▸ hM, T, hT, fun w hw => hsub ⟨hw.2.2, hw.1⟩,
      fun w hw => ⟨(hTS hw).2, (hTS hw).1⟩⟩
  have hg : b t ∈ gap a := ⟨hup h0, hdn h1⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (isOpen_gap s.pa) _ hg
  exact ⟨ball (b t) ρ, ball_mem_nhds _ hρ, _, (convex_ball (b t) ρ).isPreconnected,
    inter_subset_left, hball⟩

/-- **Stability of one end.** -/
theorem side (hΦ : Cover Φ p₀ p₁) {K D I E : Set Sph} (hKc : IsClosed K) (hDc : IsClosed D)
    (h0K : p₀ ∈ K) (h1K : p₁ ∉ K) (hKD : Disjoint K D) (hcl : ∀ q ∈ closure I, q ∈ K ∪ D → q ∈ E)
    {a' b' : ℝ → ℂ} {M : ℝ → Sph} {ν' : ℝ → ℝ} {sA' : ℝ} (sM : Strand a' b')
    (lb : Lift Φ p₀ p₁ b' M ν') (hwall : ∀ s, Φ (a' s) ∈ K ↔ s ≤ sA')
    (hE' : ∀ w, Φ w ∈ K ↔ ∃ k : ℤ, w - step k ∈ a' '' Iic sA')
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ico (0 : ℝ) 1) (heK : M u₀ ∈ K)
    (hpre : ∀ u ∈ Ico 0 u₀, M u ∉ connectedComponentIn Kᶜ p₁)
    (hpost : ∀ u ∈ Ioc u₀ 1, M u ∉ K)
    (hnear : ∀ᶠ v in 𝓝[>] u₀, M v ∈ connectedComponentIn Kᶜ p₁ ∧ M v ∈ I)
    {ε : ℝ} (hε : 0 < ε)
    (hsec : ∀ᶠ v in 𝓝[>] u₀, connectedComponentIn (sBall (M u₀) ε \ (K ∪ D)) (M v) ⊆ I)
    {vmax : ℝ} (hvmax : u₀ < vmax) :
    ∃ r > 0, ∃ vm ∈ Ioo u₀ 1, vm < vmax ∧ M vm ∈ I ∧
      ∀ (a b : ℝ → ℂ), Strand a b → ∀ (run : ℝ → Sph) (ν : ℝ → ℝ), Lift Φ p₀ p₁ b run ν →
      ∀ (g : ℝ → ℝ) (sA : ℝ), StrictMonoOn g (Iic sA') → g '' Iic sA' = Iic sA →
      (∀ s ≤ sA', a (g s) = a' s) →
      ∀ h : ℝ → ℝ, StrictMonoOn h (Icc 0 1) → ContinuousOn h (Icc 0 1) → h 0 = 0 → h 1 = 1 →
      (∀ v ∈ Icc (0 : ℝ) 1, dist (run (h v)) (M v) < r) →
      ∃ u₁ ∈ Ico (0 : ℝ) 1, u₁ < h vm ∧ run u₁ = M u₀ ∧ (∀ u ∈ Ioc u₁ 1, run u ≠ M u₀) ∧
        (∀ u ∈ Icc 0 u₁, run u ∉ connectedComponentIn Kᶜ p₁) ∧
        ∀ u ∈ Ioc u₁ (h vm), run u ∈ I ∨ run u ∈ E := by
  set e := M u₀ with he
  set Om := connectedComponentIn Kᶜ p₁ with hOm
  have h01 : p₁ ≠ p₀ := fun h => h1K (h ▸ h0K)
  have heD : e ∉ D := Set.disjoint_left.1 hKD heK
  have he1 : e ≠ p₁ := fun h => h1K (h ▸ heK)
  obtain ⟨ρ0, hρ0, hρD, hρε⟩ : ∃ ρ > 0, ball e ρ ⊆ Dᶜ ∧ ρ ≤ ε / 2 := by
    obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 hDc.isOpen_compl e heD
    exact ⟨min ρ (ε / 2), lt_min hρ (half_pos hε), (ball_subset_ball (min_le_left _ _)).trans h,
      min_le_right _ _⟩
  set O := ball e ρ0 with hOdef
  have hOo : IsOpen O := isOpen_ball
  have hOK : IsOpen (O \ K) := hOo.sdiff hKc
  have hOsec : O \ K ⊆ sBall e ε \ (K ∪ D) := by
    rintro q ⟨hq, hqK⟩
    refine ⟨?_, fun h => h.elim hqK (hρD hq)⟩
    show sdist e q < ε
    rw [hOdef, mem_ball, dist_comm] at hq
    have h1 := sdist_le_dist e q
    nlinarith [Real.pi_le_four, dist_nonneg (x := e) (y := q), Real.pi_pos]
  have conclude : ∀ x q : Sph, connectedComponentIn (O \ K) x ⊆ I → q ∈ O →
      q ∈ closure (connectedComponentIn (O \ K) x) → q ∈ I ∨ q ∈ E := by
    intro x q hsub hqO hq
    by_cases hqR : q ∈ K ∪ D
    · exact Or.inr (hcl q (closure_mono hsub hq) hqR)
    refine Or.inl (hsub ?_)
    have hqOK : q ∈ O \ K := ⟨hqO, fun h => hqR (Or.inl h)⟩
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hq _ hOK.connectedComponentIn
      (mem_connectedComponentIn hqOK)
    rw [connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
    exact mem_connectedComponentIn hqOK
  have hMI : ∀ u ∈ Icc (0 : ℝ) 1, ∀ U ∈ 𝓝 (M u), ∃ β > 0, ∀ v ∈ Icc (0 : ℝ) 1,
      |v - u| < β → M v ∈ U := by
    intro u hu U hU
    have h := lb.contOn u hu hU
    obtain ⟨β, hβ, h'⟩ := Metric.mem_nhdsWithin_iff.1 h
    exact ⟨β, hβ, fun v hv hvu => h' ⟨by rwa [mem_ball, Real.dist_eq], hv⟩⟩
  have pre_param : ∀ h : ℝ → ℝ, StrictMonoOn h (Icc 0 1) → ContinuousOn h (Icc 0 1) → h 0 = 0 →
      h 1 = 1 → ∀ (b : ℝ → ℂ) (run : ℝ → Sph) (ν : ℝ → ℝ), Lift Φ p₀ p₁ b run ν →
      ∃ σ : ℝ → ℝ, StrictMono σ ∧ Continuous σ ∧ Function.Surjective σ ∧
        ∀ τ, ν (σ τ) = h (ν' τ) := by
    intro h hm hc h0 h1 b run ν lbY
    have hIoo : ∀ v ∈ Ioo (0 : ℝ) 1, h v ∈ Ioo (0 : ℝ) 1 := by
      intro v hv
      have hvI : v ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hv
      exact ⟨h0 ▸ hm (left_mem_Icc.2 zero_le_one) hvI hv.1,
        h1 ▸ hm hvI (right_mem_Icc.2 zero_le_one) hv.2⟩
    choose σ hσ using fun τ => lbY.surj _ (hIoo _ (lb.mem τ))
    have hσm : StrictMono σ := by
      intro x y hxy
      refine lbY.mono.lt_iff_lt.1 ?_
      rw [hσ, hσ]
      exact hm (Ioo_subset_Icc_self (lb.mem x)) (Ioo_subset_Icc_self (lb.mem y)) (lb.mono hxy)
    have hσs : Function.Surjective σ := by
      intro t
      have ht := lbY.mem t
      have hsub := intermediate_value_Icc zero_le_one hc
      rw [h0, h1] at hsub
      obtain ⟨v, hv, hve⟩ := hsub (Ioo_subset_Icc_self ht)
      have hvo : v ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hv.1 fun e0 => ?_, lt_of_le_of_ne hv.2 fun e1 => ?_⟩
        · rw [← e0, h0] at hve; linarith [ht.1]
        · rw [e1, h1] at hve; linarith [ht.2]
      obtain ⟨τ, hτ⟩ := lb.surj v hvo
      exact ⟨τ, lbY.mono.injective (by rw [hσ, hτ, hve])⟩
    exact ⟨σ, hσm, hσm.monotone.continuous_of_surjective hσs, hσs, hσ⟩
  have evIoo : ∀ᶠ v in 𝓝[>] u₀, v ∈ Ioo u₀ 1 := Ioo_mem_nhdsGT hu₀.2
  have hMe : ∀ᶠ v in 𝓝[>] u₀, M v ∈ O := by
    have h := lb.contOn u₀ ⟨hu₀.1, hu₀.2.le⟩ (ball_mem_nhds _ hρ0)
    have h2 : 𝓝[>] u₀ ≤ 𝓝[Icc 0 1] u₀ := by
      refine nhdsWithin_le_iff.2 ?_
      refine mem_of_superset (Ioo_mem_nhdsGT hu₀.2) fun v hv => ?_
      exact ⟨hu₀.1.trans hv.1.le, hv.2.le⟩
    exact h2 h
  rcases eq_or_lt_of_le hu₀.1 with hz | hpos
  · -- the entry is the starting point
    have hep : e = p₀ := by rw [he, ← hz, lb.zero]
    obtain ⟨β, hβ, hβM⟩ := hMI 0 (left_mem_Icc.2 zero_le_one) (ball p₀ (ρ0 / 2))
      (by rw [lb.zero]; exact ball_mem_nhds _ (half_pos hρ0))
    have evβ : ∀ᶠ v in 𝓝[>] u₀, v < β := by
      refine nhdsWithin_le_nhds (Iio_mem_nhds ?_)
      rw [← hz]; exact hβ
    obtain ⟨vm, hvm, hvn, hvs, hvO, hvβ, hvx⟩ := (evIoo.and (hnear.and (hsec.and
      (hMe.and (evβ.and (nhdsWithin_le_nhds (Iio_mem_nhds hvmax))))))).exists
    have hvm0 : vm ∈ Ioo (0 : ℝ) 1 := ⟨by rw [hz]; exact hvm.1, hvm.2⟩
    obtain ⟨sm, hsm⟩ := lb.surj vm hvm0
    have hxOK : Φ (b' sm) ∈ O \ K := by
      rw [← lb.eq, hsm]
      exact ⟨hvO, hpost _ ⟨hvm.1, hvm.2.le⟩⟩
    obtain ⟨ρm, hρm, hdisc⟩ := Metric.isOpen_iff.1 (hOK.preimage hΦ.cont) (b' sm) hxOK
    set δ := min 1 (ρm / 2) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (half_pos hρm)
    obtain ⟨r1, hr1, hnl⟩ := near_log hΦ (isCompact_singleton (x := b' sm)) hδ0
    refine ⟨min r1 (ρ0 / 2), lt_min hr1 (half_pos hρ0), vm, hvm, hvx, hvn.2, ?_⟩
    intro a b s run ν lbY g sA hgm hgi hga h hm hc h0 h1 hclose
    obtain ⟨σ, hσm, hσc, hσs, hσ⟩ := pre_param h hm hc h0 h1 b run ν lbY
    have hΦc : ∀ τ, dist (Φ (b (σ τ))) (Φ (b' τ)) < min r1 (ρ0 / 2) := by
      intro τ
      rw [← lbY.eq, ← lb.eq, hσ]
      exact hclose _ (Ioo_subset_Icc_self (lb.mem τ))
    have hα : a '' Iic sA = a' '' Iic sA' := by
      rw [← hgi, image_image]
      exact image_congr fun x hx => hga x hx
    have hE : ∀ w, Φ w ∈ K ↔ ∃ k : ℤ, w - step k ∈ a '' Iic sA := by
      rw [hα]; exact hE'
    have hhvm : h vm = ν (σ sm) := by rw [hσ, hsm]
    refine ⟨0, left_mem_Ico.2 one_pos, by rw [hhvm]; exact (lbY.mem _).1, by rw [lbY.zero, hep],
      ?_, ?_, ?_⟩
    · intro u hu
      rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · rw [lbY.one, hep]; exact h01
      obtain ⟨t, rfl⟩ := lbY.surj u ⟨hu.1, hu1⟩
      rw [lbY.eq, hep]
      exact (hΦ.ne _).1
    · intro u hu
      have : u = 0 := le_antisymm hu.2 hu.1
      rw [this, lbY.zero]
      exact fun hc => connectedComponentIn_subset Kᶜ p₁ hc h0K
    have hJO : ∀ t ∈ Iic (σ sm), Φ (b t) ∈ O := by
      intro t ht
      obtain ⟨τ, rfl⟩ := hσs t
      have hτ : τ ≤ sm := hσm.le_iff_le.1 ht
      have hντ : ν' τ ≤ vm := hsm ▸ lb.mono.monotone hτ
      have h2 : dist (Φ (b' τ)) p₀ < ρ0 / 2 := by
        rw [← lb.eq]
        refine hβM _ (Ioo_subset_Icc_self (lb.mem τ)) ?_
        rw [sub_zero, abs_of_pos (lb.mem τ).1]
        exact lt_of_le_of_lt hντ hvβ
      have h3 := lt_of_lt_of_le (hΦc τ) (min_le_right _ _)
      rw [hOdef, hep, mem_ball]
      linarith [dist_triangle (Φ (b (σ τ))) (Φ (b' τ)) p₀]
    have h4 : ∀ t ∈ Iic (σ sm), ∀ j k : ℤ, j ≤ 0 → 1 ≤ k → b t - step j ∈ a '' Iic sA →
        b t - step k ∈ a '' Iic sA → False := by
      intro t ht j k hj hk hbj hbk
      have hK : Φ (b t) ∈ K := (hE _).2 ⟨j, hbj⟩
      rw [hα] at hbj hbk
      have mj : b t ∈ range (sh j a') := mem_range_sh.2 (image_subset_range _ _ hbj)
      have mk : b t ∈ range (sh k a') := mem_range_sh.2 (image_subset_range _ _ hbk)
      have m0 : b t ∈ range a' := by
        have := range_between sM.pa sM.ord (i := 0) hj (by omega) mj mk
        rwa [sh_zero] at this
      have m1 : b t ∈ range (sh 1 a') :=
        range_between sM.pa sM.ord (by omega) hk mj mk
      obtain ⟨τ, hτ⟩ := sM.pinch_mem m0 m1
      refine hpost (ν' τ) ⟨by rw [← hz]; exact (lb.mem τ).1, (lb.mem τ).2.le⟩ ?_
      rw [lb.eq, hτ]; exact hK
    have hstart : ∃ N ∈ 𝓝 (b (σ sm)), ∀ w ∈ N ∩ gap a,
        Φ w ∈ connectedComponentIn (O \ K) (Φ (b' sm)) := by
      obtain ⟨k, hk⟩ := hnl (b' sm) rfl (b (σ sm)) (lt_of_lt_of_le (hΦc sm) (min_le_left _ _))
      have hk' : dist (b (σ sm) - step k) (b' sm) < ρm / 2 := by
        rw [dist_eq_norm, show b (σ sm) - step k - b' sm = b (σ sm) - (b' sm + step k) by ring]
        exact lt_of_lt_of_le hk (min_le_right _ _)
      refine ⟨ball (b (σ sm)) (ρm / 2), ball_mem_nhds _ (half_pos hρm), fun w hw => ?_⟩
      have hwD : w - step k ∈ ball (b (σ sm) - step k) (ρm / 2) := by
        rw [mem_ball, dist_sub_right]; exact hw.1
      have hsub : ball (b (σ sm) - step k) (ρm / 2) ⊆ ball (b' sm) ρm :=
        ball_subset_ball' (by linarith)
      rw [← hΦ.sub w k]
      exact ((convex_ball _ _).isPreconnected.image Φ
        hΦ.cont.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem Φ (show b' sm ∈ ball (b (σ sm) - step k) (ρm / 2) by
          rw [mem_ball, dist_comm]; exact hk'))
        (image_subset_iff.2 (hsub.trans hdisc)) (mem_image_of_mem Φ hwD)
    have hch := chain s hΦ.cont hKc (α := a '' Iic sA) (isClosed_image_Iic s.pa sA)
      (image_subset_range _ _) hE hOo isPreconnected_Iic hJO h4 (self_mem_Iic (a := σ sm)) hstart
    intro u hu
    have hu1 : u < 1 := lt_of_le_of_lt hu.2 (hhvm ▸ (lbY.mem _).2)
    obtain ⟨t, rfl⟩ := lbY.surj u ⟨hu.1, hu1⟩
    have ht : t ∈ Iic (σ sm) := lbY.mono.le_iff_le.1 (hhvm ▸ hu.2)
    rw [lbY.eq]
    have hx : connectedComponentIn (O \ K) (Φ (b' sm)) ⊆ I := by
      have : Φ (b' sm) = M vm := by rw [← lb.eq, hsm]
      rw [this]
      exact (connectedComponentIn_mono _ hOsec).trans hvs
    exact conclude _ _ hx (hJO t ht) (hch t ht)
  · -- the entry is a later point
    obtain ⟨s0, hs0⟩ := lb.surj u₀ ⟨hpos, hu₀.2⟩
    set z := b' s0 with hzdef
    have hΦz : Φ z = e := by rw [hzdef, ← lb.eq, hs0]
    have p1' := proper_sh sM.pa 1
    have gapK : ∀ w ∈ gap a', Φ w ∉ K := by
      intro w hw hK
      obtain ⟨k, hk⟩ := (hE' w).1 hK
      exact gap_notMem sM.pa sM.ord hw k (mem_range_sh.2 (image_subset_range _ _ hk))
    -- the entry is a common point of the walls of the model
    have hpinch : z ∈ range a' ∧ z ∈ range (sh 1 a') := by
      by_contra hcon
      obtain ⟨N, hN, T, hT, hNT, hTg⟩ := gap_local sM s0 hcon
      obtain ⟨η, hη, hηN⟩ := Metric.mem_nhds_iff.1 (sM.pb.cont.continuousAt.preimage_mem_nhds hN)
      have hev : ∀ᶠ t in 𝓝[>] s0, M (ν' t) ∈ Om ∧ M (ν' t) ∈ I := by
        have h2 : Tendsto ν' (𝓝[>] s0) (𝓝[>] u₀) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · rw [← hs0]; exact lb.cont.continuousAt.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            exact hs0 ▸ lb.mono ht
        exact h2.eventually hnear
      obtain ⟨c, hc, hcs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
      obtain ⟨y, hy, hy1, hy2⟩ := sM.off (s0 - η) s0 (by linarith)
      obtain ⟨x, hx, hx1, hx2⟩ := sM.off s0 (min c (s0 + η)) (lt_min hc (by linarith))
      have hinN : ∀ t, |t - s0| < η → b' t ∈ N := fun t ht => hηN (by rwa [mem_ball, Real.dist_eq])
      have hyT : b' y ∈ T := hNT ⟨hinN y (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩),
        sM.mem_gap hy1 hy2⟩
      have hxT : b' x ∈ T := hNT ⟨hinN x (abs_lt.2 ⟨by linarith [hx.1],
        by linarith [hx.2.trans_le (min_le_right c (s0 + η))]⟩), sM.mem_gap hx1 hx2⟩
      have hxO : Φ (b' x) ∈ Om := by
        rw [← lb.eq]
        exact (hcs ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩).1
      have hsub := (hT.image Φ hΦ.cont.continuousOn).subset_connectedComponentIn (F := Kᶜ)
        (mem_image_of_mem Φ hxT) (image_subset_iff.2 fun w hw => gapK w (hTg hw))
      rw [← connectedComponentIn_eq hxO] at hsub
      refine hpre (ν' y) ⟨(lb.mem y).1.le, hs0 ▸ lb.mono hy.2⟩ ?_
      rw [lb.eq]
      exact hsub (mem_image_of_mem Φ hyT)
    obtain ⟨⟨s00, hs00⟩, ⟨s01, hs01⟩⟩ := hpinch
    have hs00A : s00 ≤ sA' := (hwall s00).1 (by rw [hs00, hΦz]; exact heK)
    have hs01A : s01 ≤ sA' := by
      refine (hwall s01).1 ?_
      have : a' s01 = z - step 1 := by rw [← hs01]; simp [sh]
      rw [this, hΦ.sub, hΦz]; exact heK
    obtain ⟨V', W', c'⟩ := exists_cut sM.pa sM.ord ⟨s00, hs00⟩ ⟨s01, hs01⟩
    obtain ⟨t1, ht1, ht1a, ht1b⟩ := sM.off (s0 - 1) s0 (by linarith)
    set w' := b' t1 with hw'def
    have hw'g : w' ∈ gap a' := sM.mem_gap ht1a ht1b
    have hw'V : w' ∈ V' :=
      (c'.cross b' sM.inside.1 sM.inside.2.1 sM.inside.2.2 s0 rfl).1 t1 ht1.2
    obtain ⟨ρw, hρw, hballw⟩ := Metric.isOpen_iff.1 ((isOpen_gap sM.pa).connectedComponentIn
      (x := w')) w' (mem_connectedComponentIn hw'g)
    obtain ⟨δ0, hδ0, hδ01, hδ0O⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ w, ‖w - z‖ < 2 * δ → Φ w ∈ O := by
      obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 (hOo.preimage hΦ.cont) z
        (by rw [mem_preimage, hΦz]; exact mem_ball_self hρ0)
      refine ⟨min (ρ / 2) 1, lt_min (half_pos hρ) one_pos, min_le_right _ _, fun w hw => ?_⟩
      refine h ?_
      rw [mem_ball, dist_eq_norm]
      linarith [min_le_left (ρ / 2) 1]
    obtain ⟨η, hη, hηt, hηz⟩ : ∃ η > 0, t1 < s0 - η ∧ ∀ t, |t - s0| ≤ η → ‖b' t - z‖ < δ0 := by
      obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 (sM.pb.cont.continuousAt (x := s0)) δ0 hδ0
      have ht := ht1.2
      refine ⟨min (η / 2) ((s0 - t1) / 2), lt_min (half_pos hη) (by linarith), ?_, fun t htt => ?_⟩
      · linarith [min_le_right (η / 2) ((s0 - t1) / 2)]
      · rw [← dist_eq_norm]
        refine h ?_
        rw [Real.dist_eq]
        linarith [min_le_left (η / 2) ((s0 - t1) / 2)]
    have evη : ∀ᶠ v in 𝓝[>] u₀, v < ν' (s0 + η) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (hs0 ▸ lb.mono (by linarith)))
    obtain ⟨vm, hvm, hvn, hvs, hvO, hvη, hvx⟩ := (evIoo.and (hnear.and (hsec.and
      (hMe.and (evη.and (nhdsWithin_le_nhds (Iio_mem_nhds hvmax))))))).exists
    obtain ⟨sm, hsm⟩ := lb.surj vm ⟨hpos.trans hvm.1, hvm.2⟩
    have hs0m : s0 < sm := lb.mono.lt_iff_lt.1 (by rw [hs0, hsm]; exact hvm.1)
    have hsmη : sm < s0 + η := lb.mono.lt_iff_lt.1 (by rw [hsm]; exact hvη)
    -- the ends of the model are far from the entry
    have hep0 : e ≠ p₀ := by rw [← hΦz]; exact (hΦ.ne z).1
    set d := min (dist e p₀) (dist e p₁) with hd
    have hd0 : 0 < d := lt_min (dist_pos.2 hep0) (dist_pos.2 he1)
    obtain ⟨β0, hβ0, hβ0M⟩ := hMI 0 (left_mem_Icc.2 zero_le_one) (ball p₀ (d / 2))
      (by rw [lb.zero]; exact ball_mem_nhds _ (half_pos hd0))
    obtain ⟨β1, hβ1, hβ1M⟩ := hMI 1 (right_mem_Icc.2 zero_le_one) (ball p₁ (d / 2))
      (by rw [lb.one]; exact ball_mem_nhds _ (half_pos hd0))
    set β := min (min β0 β1) (1 / 2) with hβ
    have hβpos : 0 < β := lt_min (lt_min hβ0 hβ1) one_half_pos
    have hβh : β ≤ 1 / 2 := min_le_right _ _
    obtain ⟨c0, hc0⟩ := lb.surj (β / 2) ⟨half_pos hβpos, by linarith⟩
    obtain ⟨c1, hc1⟩ := lb.surj (1 - β / 2) ⟨by linarith, by linarith⟩
    set T1 := min t1 c0 with hT1
    set T2 := max (s0 + η) c1 with hT2
    have hfar : ∀ τ, τ < T1 ∨ T2 < τ → d / 2 ≤ dist (Φ (b' τ)) e := by
      intro τ hτ
      rw [← lb.eq, dist_comm]
      have hm := Ioo_subset_Icc_self (lb.mem τ)
      rcases hτ with hτ | hτ
      · have h1 : ν' τ < β / 2 := hc0 ▸ lb.mono (hτ.trans_le (min_le_right _ _))
        have h2 : dist (M (ν' τ)) p₀ < d / 2 := by
          refine hβ0M _ hm ?_
          rw [sub_zero, abs_of_pos (lb.mem τ).1]
          linarith [min_le_left (min β0 β1) (1 / 2 : ℝ), min_le_left β0 β1]
        linarith [dist_triangle e (M (ν' τ)) p₀, min_le_left (dist e p₀) (dist e p₁)]
      · have h1 : 1 - β / 2 < ν' τ := hc1 ▸ lb.mono ((le_max_right _ _).trans_lt hτ)
        have h2 : dist (M (ν' τ)) p₁ < d / 2 := by
          refine hβ1M _ hm ?_
          rw [abs_sub_comm, abs_of_pos (by linarith [(lb.mem τ).2] : (0 : ℝ) < 1 - ν' τ)]
          linarith [min_le_left (min β0 β1) (1 / 2 : ℝ), min_le_right β0 β1]
        linarith [dist_triangle e (M (ν' τ)) p₁, min_le_right (dist e p₀) (dist e p₁)]
    have hxOK : Φ (b' sm) ∈ O \ K := by
      rw [← lb.eq, hsm]
      exact ⟨hvO, hpost _ ⟨hvm.1, hvm.2.le⟩⟩
    obtain ⟨ρm, hρm, hdisc⟩ := Metric.isOpen_iff.1 (hOK.preimage hΦ.cont) (b' sm) hxOK
    obtain ⟨δ1, hδ1, hsep⟩ : ∃ δ > 0, ∀ τ ∈ Icc T1 T2 \ Ioo (s0 - η) sm, δ ≤ ‖b' τ - z‖ := by
      have hC : IsCompact (Icc T1 T2 \ Ioo (s0 - η) sm) := isCompact_Icc.diff isOpen_Ioo
      obtain ⟨δ, hδ, h⟩ := hC.exists_forall_le' (f := fun τ => ‖b' τ - z‖) (a := 0)
        (sM.pb.cont.sub continuous_const).norm.continuousOn (fun τ hτ => by
          refine norm_pos_iff.2 (sub_ne_zero.2 fun h => hτ.2 ?_)
          rw [sM.pb.inj h]
          exact ⟨by linarith, hs0m⟩)
      exact ⟨δ, hδ, h⟩
    set δ := min δ0 (min (δ1 / 2) (min (ρm / 2) ρw)) with hδ
    have hδpos : 0 < δ := lt_min hδ0 (lt_min (half_pos hδ1) (lt_min (half_pos hρm) hρw))
    have hδa : δ ≤ δ0 := min_le_left _ _
    have hδb : δ ≤ δ1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδc : δ ≤ ρm / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδd : δ ≤ ρw := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hcomp : IsCompact (M '' Icc vm 1) := isCompact_Icc.image_of_continuousOn
      (lb.contOn.mono (Icc_subset_Icc (hu₀.1.trans hvm.1.le) le_rfl))
    obtain ⟨ρ2, hρ2, hρ2M⟩ := hcomp.exists_forall_le' (f := fun q => dist q e) (a := 0)
      (continuous_id.dist continuous_const).continuousOn (by
        rintro q ⟨v, hv, rfl⟩
        refine dist_pos.2 fun h => hpost v ⟨hvm.1.trans_le hv.1, hv.2⟩ ?_
        rw [h]; exact heK)
    obtain ⟨r1, hr1, hnl⟩ := near_log hΦ
      ((isCompact_Icc (a := T1) (b := T2)).image sM.pb.cont) hδpos
    set r := min r1 (min (d / 2) ρ2) with hr
    have hr0 : 0 < r := lt_min hr1 (lt_min (half_pos hd0) hρ2)
    have hra : r ≤ r1 := min_le_left _ _
    have hrb : r ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hrc : r ≤ ρ2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨r, hr0, vm, hvm, hvx, hvn.2, ?_⟩
    intro a b s run ν lbY g sA hgm hgi hga h hm hc h0 h1 hclose
    obtain ⟨σ, hσm, hσc, hσs, hσ⟩ := pre_param h hm hc h0 h1 b run ν lbY
    have hΦc : ∀ τ, dist (Φ (b (σ τ))) (Φ (b' τ)) < r := by
      intro τ
      rw [← lbY.eq, ← lb.eq, hσ]
      exact hclose _ (Ioo_subset_Icc_self (lb.mem τ))
    have hα : a '' Iic sA = a' '' Iic sA' := by
      rw [← hgi, image_image]
      exact image_congr fun x hx => hga x hx
    have hE : ∀ w, Φ w ∈ K ↔ ∃ k : ℤ, w - step k ∈ a '' Iic sA := by
      rw [hα]; exact hE'
    have hgle : ∀ x ≤ sA', g x ≤ sA := fun x hx => by
      have : g x ∈ Iic sA := hgi ▸ mem_image_of_mem g hx
      exact this
    have hgimg : ∀ x ≤ sA', g '' Iic x = Iic (g x) := by
      intro x hx
      apply subset_antisymm
      · rintro _ ⟨y, hy, rfl⟩
        exact (hgm.le_iff_le (le_trans hy hx) hx).2 hy
      · intro y hy
        have : y ∈ g '' Iic sA' := by rw [hgi]; exact le_trans hy (hgle x hx)
        obtain ⟨q, hq, rfl⟩ := this
        exact ⟨q, (hgm.le_iff_le hq hx).1 hy, rfl⟩
    have haimg : ∀ x ≤ sA', a '' Iic (g x) = a' '' Iic x := by
      intro x hx
      rw [← hgimg x hx, image_image]
      exact image_congr fun y hy => hga y (le_trans hy hx)
    set t00 := g s00 with ht00
    set t01 := g s01 with ht01
    have hz0 : a t00 = z := by rw [ht00, hga s00 hs00A, hs00]
    have hz1 : sh 1 a t01 = z := by
      rw [← hs01]; simp only [sh, ht01, hga s01 hs01A]
    obtain ⟨V, W, cc⟩ := exists_cut s.pa s.ord ⟨t00, hz0⟩ ⟨t01, hz1⟩
    obtain ⟨sb, hsb⟩ := s.pinch_mem ⟨t00, hz0⟩ ⟨t01, hz1⟩
    have hQ : connectedComponentIn (gap a') w' ⊆ gap a := by
      refine gap_transfer s.pa s.ord cc sM.pa sM.ord c' hz0 hz1 hs00 hs01 (haimg s00 hs00A)
        ?_ hw'g hw'V
      have := haimg s01 hs01A
      have e : ∀ f : ℝ → ℂ, ∀ S : Set ℝ, sh 1 f '' S = (fun q => q + step 1) '' (f '' S) :=
        fun f S => by rw [image_image]; rfl
      rw [e, e, ht01, this]
    -- the logarithms are close on the compact range, with no deck shift
    have hk : ∀ τ ∈ Icc T1 T2, ∃ k : ℤ, ‖b (σ τ) - b' τ - step k‖ < δ := by
      intro τ hτ
      obtain ⟨k, hk⟩ := hnl (b' τ) (mem_image_of_mem _ hτ) (b (σ τ))
        (lt_of_lt_of_le (hΦc τ) hra)
      exact ⟨k, by rwa [sub_sub]⟩
    have ht1I : t1 ∈ Icc T1 T2 := ⟨min_le_left _ _,
      le_trans (by linarith [ht1.2]) (le_max_left (s0 + η) c1)⟩
    obtain ⟨k, hkk⟩ := offset_const isPreconnected_Icc
      ((s.pb.cont.comp hσc).sub sM.pb.cont).continuousOn (le_trans hδa hδ01) hk ht1I
    have hk0 : k = 0 := by
      refine gap_offset (w := w') (ε := ρw) s.pa s.ord (hballw.trans hQ)
        (s.mem_closure_gap (σ t1)) ?_
      have := hkk t1 ht1I
      rw [Pi.sub_apply, Function.comp, sub_sub, ← hw'def] at this
      exact lt_of_lt_of_le this hδd
    have hnear' : ∀ τ ∈ Icc T1 T2, ‖b (σ τ) - b' τ‖ < δ := by
      intro τ hτ
      have := hkk τ hτ
      rwa [hk0, step_zero, sub_zero] at this
    -- the last visit of the entry
    obtain ⟨τb, hτb⟩ := hσs sb
    have hΦsb : Φ (b sb) = e := by rw [hsb, hΦz]
    have hτbI : τb ∈ Icc T1 T2 := by
      have h2 : dist (Φ (b' τb)) e < d / 2 := by
        rw [← hΦsb, ← hτb, dist_comm]
        exact lt_of_lt_of_le (hΦc τb) hrb
      constructor
      · by_contra hc
        exact absurd (hfar τb (Or.inl (not_le.1 hc))) (not_le.2 h2)
      · by_contra hc
        exact absurd (hfar τb (Or.inr (not_le.1 hc))) (not_le.2 h2)
    have hτbη : τb ∈ Ioo (s0 - η) sm := by
      by_contra hc
      have h2 := hsep τb ⟨hτbI, hc⟩
      have h3 := hnear' τb hτbI
      rw [hτb, hsb, norm_sub_rev] at h3
      linarith
    have hsbm : sb < σ sm := hτb ▸ hσm hτbη.2
    have hhvm : h vm = ν (σ sm) := by rw [hσ, hsm]
    have hmid : ∀ τ, τb ≤ τ → τ ≤ sm → τ ∈ Icc T1 T2 ∧ ‖b (σ τ) - b' τ‖ < δ ∧
        ‖b' τ - z‖ < δ0 := by
      intro τ h1 h2
      have hτI : τ ∈ Icc T1 T2 := ⟨hτbI.1.trans h1,
        le_trans (h2.trans hsmη.le) (le_max_left _ _)⟩
      refine ⟨hτI, hnear' τ hτI, hηz τ (abs_le.2 ⟨by linarith [hτbη.1], by linarith⟩)⟩
    refine ⟨ν sb, ⟨(lbY.mem _).1.le, (lbY.mem _).2⟩, hhvm ▸ lbY.mono hsbm,
      by rw [lbY.eq, hΦsb], ?_, ?_, ?_⟩
    · intro u hu
      rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · rw [lbY.one]; exact fun h => he1 h.symm
      obtain ⟨t, rfl⟩ := lbY.surj u ⟨(lbY.mem sb).1.trans hu.1, hu1⟩
      have ht : sb < t := lbY.mono.lt_iff_lt.1 hu.1
      obtain ⟨τ, rfl⟩ := hσs t
      have hτ : τb < τ := hσm.lt_iff_lt.1 (hτb ▸ ht)
      intro hvis
      rcases le_or_gt sm τ with hsmτ | hsmτ
      · have hv : ν' τ ∈ Icc vm 1 := ⟨hsm ▸ lb.mono.monotone hsmτ, (lb.mem τ).2.le⟩
        have h2 := hρ2M _ (mem_image_of_mem M hv)
        have h3 := hclose _ (Ioo_subset_Icc_self (lb.mem τ))
        rw [← hσ, hvis, dist_comm] at h3
        linarith
      · obtain ⟨-, h2, h3⟩ := hmid τ hτ.le hsmτ.le
        rw [lbY.eq, ← hΦz] at hvis
        obtain ⟨m, hm⟩ := (hΦ.fib z (b (σ τ))).1 hvis.symm
        have hm0 : m = 0 := by
          refine step_small ?_
          have e1 : step m = (b (σ τ) - b' τ) + (b' τ - z) := by rw [hm]; ring
          rw [e1]
          refine lt_of_le_of_lt (norm_add_le _ _) ?_
          linarith [Real.pi_gt_three]
        rw [hm0, step_zero, add_zero, ← hsb] at hm
        exact absurd (s.pb.inj hm) ht.ne'
    · intro u hu
      rcases eq_or_lt_of_le hu.1 with h | hu0'
      · rw [← h, lbY.zero]
        exact fun hc => connectedComponentIn_subset Kᶜ p₁ hc h0K
      obtain ⟨t, rfl⟩ := lbY.surj u ⟨hu0', hu.2.trans_lt (lbY.mem _).2⟩
      have ht : t ≤ sb := lbY.mono.le_iff_le.1 hu.2
      rw [lbY.eq]
      refine pocket hΦ hKc h0K h1K s cc hz0 hz1 hsb (fun q hq => ?_) (fun q hq => ?_) t ht
      · refine (hE _).2 ⟨0, ?_⟩
        rw [step_zero, sub_zero]
        exact ⟨q, hq.trans (hgle s00 hs00A), rfl⟩
      · refine (hE _).2 ⟨1, ?_⟩
        rw [show sh 1 a q - step 1 = a q by simp [sh]]
        exact ⟨q, hq.trans (hgle s01 hs01A), rfl⟩
    have hJτ : ∀ t ∈ Ioc sb (σ sm), ∃ τ, σ τ = t ∧ τb < τ ∧ τ ≤ sm := by
      intro t ht
      obtain ⟨τ, rfl⟩ := hσs t
      exact ⟨τ, rfl, hσm.lt_iff_lt.1 (hτb ▸ ht.1), hσm.le_iff_le.1 ht.2⟩
    have hJO : ∀ t ∈ Ioc sb (σ sm), Φ (b t) ∈ O := by
      intro t ht
      obtain ⟨τ, rfl, h1, h2⟩ := hJτ t ht
      obtain ⟨-, h3, h4⟩ := hmid τ h1.le h2
      refine hδ0O _ ?_
      have := norm_sub_le_norm_sub_add_norm_sub (b (σ τ)) (b' τ) z
      linarith
    have h4 : ∀ t ∈ Ioc sb (σ sm), ∀ j k : ℤ, j ≤ 0 → 1 ≤ k → b t - step j ∈ a '' Iic sA →
        b t - step k ∈ a '' Iic sA → False := by
      intro t ht j k hj hk hbj hbk
      have hK : Φ (b t) ∈ K := (hE _).2 ⟨j, hbj⟩
      rw [hα] at hbj hbk
      have mj : b t ∈ range (sh j a') := mem_range_sh.2 (image_subset_range _ _ hbj)
      have mk : b t ∈ range (sh k a') := mem_range_sh.2 (image_subset_range _ _ hbk)
      have m0 : b t ∈ range a' := by
        have := range_between sM.pa sM.ord (i := 0) hj (by omega) mj mk
        rwa [sh_zero] at this
      have m1 : b t ∈ range (sh 1 a') :=
        range_between sM.pa sM.ord (by omega) hk mj mk
      obtain ⟨s1, hs1⟩ := m0
      have hs1A : s1 ≤ sA' := (hwall s1).1 (by rw [hs1]; exact hK)
      have h2 : b t = a (g s1) := by rw [hga s1 hs1A, hs1]
      have h3 : t00 < g s1 := cc.after s.inside (inside_lower s.pa s.ord) hsb hz0 h2 ht.1
      have h5 : s00 < s1 := (hgm.lt_iff_lt hs00A hs1A).1 h3
      obtain ⟨τ, hτ⟩ := sM.pinch_mem ⟨s1, hs1⟩ m1
      have h6 : s0 < τ := c'.after (inside_lower sM.pa sM.ord) sM.inside hs00 rfl
        (hs1.trans hτ.symm) h5
      refine hpost (ν' τ) ⟨hs0 ▸ lb.mono h6, (lb.mem τ).2.le⟩ ?_
      rw [lb.eq, hτ]; exact hK
    have hstart : ∃ N ∈ 𝓝 (b (σ sm)), ∀ w ∈ N ∩ gap a,
        Φ w ∈ connectedComponentIn (O \ K) (Φ (b' sm)) := by
      have hk' : dist (b (σ sm)) (b' sm) < ρm / 2 := by
        rw [dist_eq_norm]
        exact lt_of_lt_of_le (hmid sm hτbη.2.le le_rfl).2.1 hδc
      refine ⟨ball (b (σ sm)) (ρm / 2), ball_mem_nhds _ (half_pos hρm), fun w hw => ?_⟩
      have hsub : ball (b (σ sm)) (ρm / 2) ⊆ ball (b' sm) ρm := ball_subset_ball' (by linarith)
      exact ((convex_ball _ _).isPreconnected.image Φ
        hΦ.cont.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem Φ (show b' sm ∈ ball (b (σ sm)) (ρm / 2) by
          rw [mem_ball, dist_comm]; exact hk'))
        (image_subset_iff.2 (hsub.trans hdisc)) (mem_image_of_mem Φ hw.1)
    have hch := chain s hΦ.cont hKc (α := a '' Iic sA) (isClosed_image_Iic s.pa sA)
      (image_subset_range _ _) hE hOo isPreconnected_Ioc hJO h4
      (right_mem_Ioc.2 hsbm) hstart
    intro u hu
    have hu1 : u < 1 := lt_of_le_of_lt hu.2 (hhvm ▸ (lbY.mem _).2)
    obtain ⟨t, rfl⟩ := lbY.surj u ⟨(lbY.mem sb).1.trans hu.1, hu1⟩
    have ht : t ∈ Ioc sb (σ sm) := ⟨lbY.mono.lt_iff_lt.1 hu.1, lbY.mono.le_iff_le.1 (hhvm ▸ hu.2)⟩
    rw [lbY.eq]
    have hx : connectedComponentIn (O \ K) (Φ (b' sm)) ⊆ I := by
      have : Φ (b' sm) = M vm := by rw [← lb.eq, hsm]
      rw [this]
      exact (connectedComponentIn_mono _ hOsec).trans hvs
    exact conclude _ _ hx (hJO t ht) (hch t ht)

end IGBlueprint.Lib.N77_4StubsSide
