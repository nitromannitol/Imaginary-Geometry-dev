import IGBlueprint.Lib.N28_4FinSel
import IGBlueprint.Lib.N27_3FinRule

/-!
# Node 28.4: a base point whose closest point on the stopped path is isolated

`exists_base`: near an isolated point there is a rational base point for which the closest point of
the stopped path is attained first at an isolated time. `sel_spec`: the chosen seeds approach that
point. `one_side`: they stay on one side of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

variable {x : ℝ → ℂ} {z : ℂ} {T s₀ : ℝ}

/-- What is used of the closest point. -/
structure Based (x : ℝ → ℂ) (z : ℂ) (T : ℝ) (a : ℂ) : Prop where
  lt : ft a T x < T
  iso : Iso x T (ft a T x)
  ne : x (ft a T x) ≠ z
  dist_eq : dist (x (ft a T x)) a = ds a T x
  pos : 0 < ds a T x
  le : ∀ t ≤ T, ds a T x ≤ dist (x t) a

theorem exists_flat {s : ℝ} (h : LocArc x s) : ∃ f : Flattening, f.straight (pass x) s := by
  obtain ⟨d, hd, hc, hi⟩ := h
  let w : ℝ → ℝ := fun r => s - d + 2 * d * r
  have hw : MapsTo w (Icc 0 1) (Icc (s - d) (s + d)) := fun r hr => by
    constructor <;> simp only [w] <;> nlinarith [hr.1, hr.2]
  have hwi : Function.Injective w := fun x y h => by
    simp only [w] at h
    have : 2 * d * (x - y) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1 <;> linarith
  obtain ⟨f, hf, h0, N, hN, hmono, hreal⟩ := N30_1Fin.exists_flattening_arc (w := x ∘ w)
    (hc.comp (by fun_prop) hw) (hi.comp hwi.injOn hw) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  let r : ℝ → ℝ := fun u => (u - s + d) / (2 * d)
  have hr : ∀ u, w (r u) = u := fun u => by simp only [w, r]; field_simp; ring
  have hrs : r s = 1 / 2 := by simp only [r]; field_simp; ring
  have hrc : Continuous r := by fun_prop
  have hrm : StrictMono r := fun x y h => by
    simp only [r]; exact div_lt_div_of_pos_right (by linarith) (by linarith)
  refine ⟨f, hf, ?_, r ⁻¹' N, hrc.continuousAt (by rw [hrs]; exact hN), ?_, ?_⟩
  · have := h0
    simp only [Function.comp] at this
    rw [← hrs, hr] at this
    exact this
  · intro a ha b hb hab
    have := hmono ha hb (hrm hab)
    simp only [Function.comp, hr] at this
    exact this
  · intro u hu
    have := hreal (r u) hu
    simp only [Function.comp, hr] at this
    exact this

theorem exists_base (hx : Ridge x z) {q : ℕ → ℂ} (hq : DenseRange q) (h0 : s₀ < T)
    (hiso : Iso x T s₀) : ∃ m, Based x z T (q m) := by
  classical
  -- a flattening at the isolated point
  obtain ⟨f, hf⟩ := exists_flat (hx.arc s₀)
  obtain ⟨-, hf0, N, hN, -, hreal⟩ := hf
  obtain ⟨d₁, hd₁, hc₁, hi₁⟩ := hx.arc s₀
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨d, hd, hdT, hdd, hdε⟩ : ∃ d > 0, s₀ + d < T ∧ d ≤ d₁ ∧ d < ε := by
    have h1 : 0 < T - s₀ := by linarith
    have h2 := min_le_left (min ((T - s₀) / 2) d₁) (ε / 2)
    have h3 := min_le_right (min ((T - s₀) / 2) d₁) (ε / 2)
    have h4 := min_le_left ((T - s₀) / 2) d₁
    have h5 := min_le_right ((T - s₀) / 2) d₁
    exact ⟨min (min ((T - s₀) / 2) d₁) (ε / 2), by positivity, by linarith, by linarith,
      by linarith⟩
  have hinj : InjOn x (Icc (s₀ - d) (s₀ + d)) :=
    hi₁.mono (Icc_subset_Icc (by linarith) (by linarith))
  have harc : ∀ r ∈ Icc (s₀ - d) (s₀ + d), (f.F (x r)).im = 0 := fun r hr => hreal r (hεN (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]))
  -- the remainder of the stopped path is far away
  set K := closure (x '' (Iic T \ Ioo (s₀ - d) (s₀ + d))) with hK
  have hK0 : x s₀ ∉ K := hiso _ (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨ρ, hρ, hρK⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl (x s₀) hK0
  have hKfar : ∀ w ∈ K, ρ ≤ dist w (x s₀) := fun w hw => by
    by_contra hcon
    exact hρK (Metric.mem_ball.2 (not_le.1 hcon)) hw
  have hzK : z ∈ K := by
    refine mem_closure_of_tendsto hx.bot ?_
    filter_upwards [eventually_le_atBot (s₀ - d)] with r hr
    exact ⟨r, ⟨mem_Iic.2 (by linarith), fun h => by linarith [h.1]⟩, rfl⟩
  -- a rational base point off the path
  obtain ⟨m, hm1, hm2⟩ : ∃ m, dist (q m) (x s₀) < ρ / 2 ∧ (f.F (q m)).im ≠ 0 := by
    have hG : IsOpen (Metric.ball (x s₀) (ρ / 2) ∩ f.F ⁻¹' {w | 0 < w.im}) :=
      Metric.isOpen_ball.inter ((isOpen_lt continuous_const Complex.continuous_im).preimage
        f.F.continuous)
    have hne : (Metric.ball (x s₀) (ρ / 2) ∩ f.F ⁻¹' {w | 0 < w.im}).Nonempty := by
      have h1 : Tendsto (fun t : ℝ => f.F.symm (t * Complex.I)) (𝓝[>] 0) (𝓝 (x s₀)) := by
        have h2 : Continuous fun t : ℝ => f.F.symm (t * Complex.I) :=
          f.F.symm.continuous.comp (by fun_prop)
        have h3 := h2.tendsto 0
        rw [Complex.ofReal_zero, zero_mul, ← hf0, f.F.symm_apply_apply] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      obtain ⟨t, h4, h5⟩ := ((h1.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ρ / 2))).and
        self_mem_nhdsWithin).exists
      refine ⟨_, h4, ?_⟩
      show 0 < (f.F (f.F.symm (t * Complex.I))).im
      rw [f.F.apply_symm_apply]; simpa using h5
    obtain ⟨m, hw1, hw2⟩ := hq.exists_mem_open hG hne
    exact ⟨m, hw1, ne_of_gt hw2⟩
  set a := q m with ha
  have hfar : ∀ r ≤ T, r ∉ Ioo (s₀ - d) (s₀ + d) → ρ / 2 < dist (x r) a := fun r hr hr' => by
    have h1 := hKfar (x r) (subset_closure ⟨r, ⟨hr, hr'⟩, rfl⟩)
    have h2 := dist_triangle (x r) a (x s₀)
    linarith
  -- the closest point
  have hφ : Continuous fun r => dist (x r) a := hx.cont.dist continuous_const
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (show s₀ - d ≤ s₀ + d by linarith)) hφ.continuousOn
  set D := dist (x t₀) a with hD
  have hD1 : D < ρ / 2 := by
    refine lt_of_le_of_lt (hmin ⟨by linarith, by linarith⟩ : D ≤ dist (x s₀) a) ?_
    exact (dist_comm _ _).trans_lt hm1
  have hD0 : 0 < D := dist_pos.2 fun he => hm2 (by rw [← he]; exact harc t₀ ht₀)
  have hle : ∀ t ≤ T, D ≤ dist (x t) a := fun t ht => by
    by_cases h1 : t ∈ Ioo (s₀ - d) (s₀ + d)
    · exact hmin (Ioo_subset_Icc_self h1)
    · exact (hD1.trans (hfar t ht h1)).le
  set M := {t ∈ Icc (s₀ - d) (s₀ + d) | dist (x t) a = D} with hM
  have hMc : IsCompact M := isCompact_Icc.inter_right (isClosed_eq hφ continuous_const)
  obtain ⟨s₁, hs₁, hs₁l⟩ := hMc.exists_isLeast ⟨t₀, ht₀, rfl⟩
  have hs₁I : s₁ ∈ Ioo (s₀ - d) (s₀ + d) := by
    by_contra h1
    have h2 := hfar s₁ (by linarith [hs₁.1.2]) h1
    rw [hs₁.2] at h2; linarith
  have hds : ds a T x = D := by
    have hbdd : BddBelow (range fun r : {r : ℚ // (r : ℝ) < T} => dist (x r) a) :=
      ⟨0, by rintro _ ⟨r, rfl⟩; exact dist_nonneg⟩
    have hneT : Nonempty {r : ℚ // (r : ℝ) < T} := by
      obtain ⟨r, hr⟩ := exists_rat_lt T; exact ⟨⟨r, hr⟩⟩
    refine le_antisymm (le_of_forall_pos_lt_add fun e he => ?_)
      (le_ciInf fun r => hle r r.2.le)
    have h1 : ∀ᶠ r in 𝓝 s₁, dist (x r) a < D + e ∧ r < T :=
      ((hφ.tendsto s₁).eventually (gt_mem_nhds (by rw [hs₁.2]; linarith))).and
        (gt_mem_nhds (by linarith [hs₁I.2]))
    obtain ⟨A, hA, hAo, hsA⟩ := mem_nhds_iff.1 h1
    obtain ⟨r, hr⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hAo ⟨s₁, hsA⟩
    obtain ⟨h2, h3⟩ := hA hr
    exact lt_of_le_of_lt (ciInf_le hbdd ⟨r, h3⟩) h2
  have hft : ft a T x = s₁ := by
    -- the infimum is reached exactly from `s₁` on
    have h1 : ∀ r : ℚ, attn a T x r → s₁ ≤ r := fun r hr => by
      by_contra hcon
      push Not at hcon
      -- on the past of `r` the distance is bounded away from the infimum
      have h2 : ∃ e > 0, ∀ t ≤ (r : ℝ), D + e ≤ dist (x t) a := by
        by_cases h3 : s₀ - d ≤ r
        · obtain ⟨t₁, ht₁, hmin₁⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h3)
            hφ.continuousOn
          have h4 : D < dist (x t₁) a := by
            refine lt_of_le_of_ne (hle t₁ (by linarith [ht₁.2, hs₁I.2])) fun he => ?_
            have := hs₁l ⟨⟨ht₁.1, by linarith [ht₁.2, hs₁I.2]⟩, he.symm⟩
            linarith [ht₁.2]
          refine ⟨min (dist (x t₁) a - D) (ρ / 2 - D), lt_min (by linarith) (by linarith),
            fun t ht => ?_⟩
          rcases le_total (s₀ - d) t with h5 | h5
          · have : dist (x t₁) a ≤ dist (x t) a := hmin₁ ⟨h5, ht⟩
            linarith [min_le_left (dist (x t₁) a - D) (ρ / 2 - D)]
          · have := hfar t (by linarith) fun h6 => by linarith [h6.1]
            linarith [min_le_right (dist (x t₁) a - D) (ρ / 2 - D)]
        · push Not at h3
          refine ⟨ρ / 2 - D, by linarith, fun t ht => ?_⟩
          have := hfar t (by linarith) fun h6 => by linarith [h6.1]
          linarith
      obtain ⟨e, he, h3⟩ := h2
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
      obtain ⟨u, hu, hu'⟩ := hr.2 n
      have := h3 u (by exact_mod_cast hu)
      rw [hds] at hu'; linarith
    have h2 : ∀ r : ℚ, s₁ < r → (r : ℝ) < T → attn a T x r := fun r hr hrT => by
      refine ⟨hrT, fun n => ?_⟩
      have h3 : ∀ᶠ u in 𝓝 s₁, dist (x u) a < D + 1 / ((n : ℝ) + 1) ∧ u < r :=
        ((hφ.tendsto s₁).eventually (gt_mem_nhds (by
          rw [hs₁.2]; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith))).and (gt_mem_nhds hr)
      obtain ⟨A, hA, hAo, hsA⟩ := mem_nhds_iff.1 h3
      obtain ⟨u, hu⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hAo ⟨s₁, hsA⟩
      obtain ⟨h4, h5⟩ := hA hu
      exact ⟨u, by exact_mod_cast h5.le, by rw [hds]; exact h4⟩
    have hs₁T : s₁ < T := by linarith [hs₁I.2]
    have hlb : ∀ r : ℚ, s₁ ≤ if attn a T x r then (r : ℝ) else T := fun r => by
      split_ifs with h3
      · exact h1 r h3
      · exact hs₁T.le
    refine le_antisymm (le_of_forall_pos_lt_add fun e he => ?_) (le_ciInf hlb)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show s₁ < min T (s₁ + e) from
      lt_min hs₁T (by linarith))
    refine lt_of_le_of_lt (ciInf_le ⟨s₁, by rintro _ ⟨r, rfl⟩; exact hlb r⟩ r) ?_
    rw [ite_eq_left (h2 r hr1 (hr2.trans_le (min_le_left _ _)))]
    exact hr2.trans_le (min_le_right _ _)
  refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← ha]
  · rw [hft]; linarith [hs₁I.2]
  · rw [hft]
    intro V hV hcl
    obtain ⟨W, hWV, hWo, hsW⟩ := mem_nhds_iff.1 hV
    have hsub : x '' (Iic T \ V) ⊆ K ∪ x '' (Icc (s₀ - d) (s₀ + d) \ W) := by
      rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
      by_cases h1 : r ∈ Ioo (s₀ - d) (s₀ + d)
      · exact Or.inr ⟨r, ⟨Ioo_subset_Icc_self h1, fun h2 => hr2 (hWV h2)⟩, rfl⟩
      · exact Or.inl (subset_closure ⟨r, ⟨hr1, h1⟩, rfl⟩)
    have hcl' : IsClosed (K ∪ x '' (Icc (s₀ - d) (s₀ + d) \ W)) :=
      isClosed_closure.union ((isCompact_Icc.diff hWo).image hx.cont).isClosed
    rcases closure_minimal hsub hcl' hcl with h1 | ⟨r, ⟨hr1, hr2⟩, hr3⟩
    · have h2 := hKfar _ h1
      have h3 := dist_triangle (x s₁) a (x s₀)
      rw [hs₁.2] at h3; linarith
    · exact hr2 (hinj hr1 (Ioo_subset_Icc_self hs₁I) hr3 ▸ hsW)
  · rw [hft]
    intro h1
    have h2 := hKfar z hzK
    have h3 := dist_triangle (x s₁) a (x s₀)
    rw [hs₁.2, h1] at h3; linarith
  · rw [hft, hds]; exact hs₁.2
  · rw [hds]; exact hD0
  · rw [hds]; exact hle

/-! ### The chosen seeds -/

variable {a : ℂ} {q c : ℕ → ℂ}

theorem exists_cand (hx : Ridge x z) (hq : DenseRange q) (hc : ∀ n, c (n + 1) = q n)
    (h : Based x z T a) (n M : ℕ) : ∃ j, M < j ∧ cand a T c x n j := by
  set s := ft a T x
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  set G := Metric.ball a (ds a T x) ∩ Metric.ball (x s) (1 / ((n : ℝ) + 1) / 2)
  have hG : IsOpen G := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hGn : G.Nonempty := by
    have h1 : x s ∈ closure (Metric.ball a (ds a T x)) := by
      rw [closure_ball a h.pos.ne', Metric.mem_closedBall]; exact h.dist_eq.le
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 h1 _ Metric.isOpen_ball
      (Metric.mem_ball_self (half_pos hn))
    exact ⟨w, hw2, hw1⟩
  have hfin : (q '' Iic M).Finite := (finite_Iic M).image q
  have hG' : (G \ q '' Iic M).Nonempty := by
    obtain ⟨w, hw⟩ := hGn
    exact ((infinite_of_mem_nhds w (hG.mem_nhds hw)).sdiff hfin).nonempty
  obtain ⟨m, ⟨hm1, hm2⟩, hm3⟩ := hq.exists_mem_open (hG.sdiff hfin.isClosed) hG'
  have hmM : M < m := by
    by_contra hcon
    exact hm3 ⟨m, not_lt.1 hcon, rfl⟩
  obtain ⟨A, hA, hAo, hsA⟩ := mem_nhds_iff.1 (((hx.cont.tendsto s).eventually
    (Metric.ball_mem_nhds _ (half_pos hn))).and ((gt_mem_nhds h.lt).and (Metric.ball_mem_nhds s hn)))
  obtain ⟨r, hr⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hAo ⟨s, hsA⟩
  obtain ⟨h1, h2, h3⟩ := hA hr
  refine ⟨m + 1, by omega, by omega, by rw [hc]; exact hm1, r, h2, ?_, ?_⟩
  · rw [← Real.dist_eq]; exact h3
  · rw [hc]
    have h4 := dist_triangle_right (q m) (x r) (x s)
    have h5 : dist (x r) (x s) < 1 / ((n : ℝ) + 1) / 2 := h1
    have h6 : dist (q m) (x s) < 1 / ((n : ℝ) + 1) / 2 := hm2
    linarith

theorem sel_cand (hx : Ridge x z) (hq : DenseRange q) (hc : ∀ n, c (n + 1) = q n)
    (h : Based x z T a) (n : ℕ) :
    cand a T c x n (sel a T c x n) ∧ sel a T c x n < sel a T c x (n + 1) := by
  have h1 : ∀ n, sel a T c x n < sel a T c x (n + 1) ∧
      cand a T c x (n + 1) (sel a T c x (n + 1)) := fun n => by
    obtain ⟨j, hj, hj'⟩ := exists_cand hx hq hc h (n + 1) (sel a T c x n)
    exact Nat.sInf_mem (s := {j | sel a T c x n < j ∧ cand a T c x (n + 1) j}) ⟨j, hj, hj'⟩
  refine ⟨?_, (h1 n).1⟩
  cases n with
  | zero =>
    obtain ⟨j, -, hj'⟩ := exists_cand hx hq hc h 0 0
    exact Nat.sInf_mem (s := {j | cand a T c x 0 j}) ⟨j, hj'⟩
  | succ n => exact (h1 n).2

theorem sel_strictMono (hx : Ridge x z) (hq : DenseRange q) (hc : ∀ n, c (n + 1) = q n)
    (h : Based x z T a) : StrictMono (sel a T c x) :=
  strictMono_nat_of_lt_succ fun n => (sel_cand hx hq hc h n).2

theorem sel_tendsto (hx : Ridge x z) (hq : DenseRange q) (hc : ∀ n, c (n + 1) = q n)
    (h : Based x z T a) : Tendsto (c ∘ sel a T c x) atTop (𝓝 (x (ft a T x))) := by
  choose r hr1 hr2 hr3 using fun n => (sel_cand hx hq hc h n).1.2.2
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 (ft a T x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact (hr2 n).le) h0
  refine tendsto_of_tendsto_of_dist ((hx.cont.tendsto _).comp h1) ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0
  rw [dist_comm]; exact (hr3 n).le

/-- The chosen seeds stay on one side of the path. -/
theorem one_side (hx : Ridge x z) (hq : DenseRange q) (hc : ∀ n, c (n + 1) = q n)
    (h : Based x z T a) {f : Flattening} (hf : f.straight (pass x) (ft a T x)) :
    ∃ e : Side, ∀ᶠ n in atTop, e.sign * (f.F (c (sel a T c x n))).im < 0 := by
  set s := ft a T x with hs
  obtain ⟨-, hf0, N, hN, hmono, hreal⟩ := hf
  obtain ⟨d₁, hd₁, hN₁⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hN (Iic_mem_nhds h.lt))
  rw [Real.closedBall_eq_Icc] at hN₁
  have hst : N27_3Fin.Straight f.F x s d₁ :=
    ⟨hd₁, hf0, fun u hu v hv huv => hmono (hN₁ hu).1 (hN₁ hv).1 huv, fun u hu => hreal u (hN₁ hu).1⟩
  have harc := hst.on_arc hx.cont.continuousOn
  obtain ⟨ρ, hρ, hρa⟩ := Metric.mem_nhds_iff.1 harc
  -- the part of the disc near the closest point is connected and off the path
  set B := Metric.ball a (ds a T x) ∩ Metric.ball (x s) ρ
  have hB : IsPreconnected B := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hne : ∀ w ∈ B, (f.F w).im ≠ 0 := fun w hw h0 => by
    obtain ⟨u, hu, rfl⟩ := hρa hw.2 h0
    have := h.le u (hN₁ hu).2
    exact absurd hw.1 (not_lt.2 this)
  have hev : ∀ᶠ n in atTop, c (sel a T c x n) ∈ B := by
    filter_upwards [(sel_tendsto hx hq hc h).eventually (Metric.ball_mem_nhds _ hρ)] with n hn
    exact ⟨(sel_cand hx hq hc h n).1.2.1, hn⟩
  have him : IsPreconnected ((fun w => (f.F w).im) '' B) :=
    hB.image _ (Complex.continuous_im.comp f.F.continuous).continuousOn
  by_cases hpos : ∃ w ∈ B, 0 < (f.F w).im
  · obtain ⟨w, hw, hw0⟩ := hpos
    refine ⟨.left, hev.mono fun n hn => ?_⟩
    have : 0 < (f.F (c (sel a T c x n))).im := by
      by_contra hcon
      have h1 : (0 : ℝ) ∈ (fun w => (f.F w).im) '' B :=
        him.Icc_subset ⟨_, hn, rfl⟩ ⟨w, hw, rfl⟩ ⟨not_lt.1 hcon, hw0.le⟩
      obtain ⟨v, hv, hv0⟩ := h1
      exact hne v hv hv0
    show (-1 : ℝ) * _ < 0
    linarith
  · push Not at hpos
    refine ⟨.right, hev.mono fun n hn => ?_⟩
    show (1 : ℝ) * _ < 0
    have := lt_of_le_of_ne (hpos _ hn) (hne _ hn)
    linarith

end IGBlueprint.Lib.N28_4Fin
