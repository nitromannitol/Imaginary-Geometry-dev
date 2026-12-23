import IGBlueprint.Lib.N28_4FinGerm
import IGBlueprint.Lib.N72_8FinRidMap

/-!
# Node 72.8, `ChartRay`: a path runs along another one, in terms of rational times

`Near y p q w`: the point `w` is on the piece of `y` between the rational times `p`, `q`. `Injq x a b`: the piece of `x` is simple. `Runq`: near the time `τ` the image of `x` runs along `y`,
written with countably many conditions on the positions at rational times. `runq_of_germ`, `germ_of_runq`: this is the same as a common germ.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N72_8Fin.Wry

open IGBlueprint.Lib.N28_2Fin (LocArc)
open IGBlueprint.Lib.N28_4Fin (Germ)

/-- `w` is a limit of positions of `y` at rational times between `p` and `q`. -/
def Near (y : ℝ → ℂ) (p q : ℚ) (w : ℂ) : Prop := ∀ n : ℕ, ∃ s : ℚ, p ≤ s ∧ s ≤ q ∧ dist (y s) w < 1 / ((n : ℝ) + 1)

/-- The piece of `x` between `a` and `b` is simple, at rational times. -/
def Injq (x : ℝ → ℂ) (a b : ℚ) : Prop := ∀ n : ℕ, ∃ m : ℕ, ∀ s t : ℚ, a ≤ s → s ≤ b → a ≤ t → t ≤ b → 1 / ((n : ℝ) + 1) ≤ |(s : ℝ) - t| →
  1 / ((m : ℝ) + 1) ≤ dist (x s) (x t)

/-- **The image of `x` runs along `y` near the time `τ`.** -/
def Runq (F : ℂ → ℂ) (K : Set ℂ) (x : ℝ → ℂ) (I : Set ℝ) (y : ℝ → ℂ) (J : Set ℝ) (τ : ℝ) : Prop :=
  ∃ a b p m q : ℚ, (a : ℝ) < τ ∧ τ < b ∧ (b : ℝ) ∈ I ∧ (q : ℝ) ∈ J ∧ p < m ∧ m < q ∧ Injq x a b ∧ Injq y p q ∧
    (∀ t : ℚ, a ≤ t → t ≤ b → x t ∈ K ∧ Near y p q (F (x t))) ∧ Near y p m (F (x a)) ∧ Near y m q (F (x b))

variable {F : ℂ → ℂ} {K : Set ℂ} {x y : ℝ → ℂ} {I J : Set ℝ} {τ σ : ℝ}

/-- A rational time in an interval, close to a given one. -/
theorem exists_rat {p q : ℚ} (hpq : p < q) {s : ℝ} (hs : s ∈ Icc (p : ℝ) q) {δ : ℝ} (hδ : 0 < δ) : ∃ t : ℚ, p ≤ t ∧ t ≤ q ∧ |(t : ℝ) - s| < δ := by
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  rcases hs.2.lt_or_eq with h | h
  · obtain ⟨t, h1, h2⟩ := exists_rat_btwn (show s < min (q : ℝ) (s + δ) from lt_min h (by linarith))
    have h3 := h2.trans_le (min_le_left _ _)
    have h4 := h2.trans_le (min_le_right _ _)
    exact ⟨t, by exact_mod_cast hs.1.trans h1.le, by exact_mod_cast h3.le, by rw [abs_lt]; constructor <;> linarith⟩
  · exact ⟨q, hpq.le, le_rfl, by rw [h]; simpa using hδ⟩

theorem near_iff {p q : ℚ} (hpq : p < q) (hy : ContinuousOn y (Icc (p : ℝ) q)) {w : ℂ} : Near y p q w ↔ w ∈ y '' Icc (p : ℝ) q := by
  constructor
  · intro h
    have hc : IsClosed (y '' Icc (p : ℝ) q) := (isCompact_Icc.image_of_continuousOn hy).isClosed
    rw [← hc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨s, h1, h2, h3⟩ := h n
    exact ⟨y s, ⟨s, ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, rfl⟩, by rw [dist_comm]; exact h3.trans hn⟩
  · rintro ⟨s, hs, rfl⟩ n
    obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.1 hy s hs _ (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
    obtain ⟨t, h1, h2, h3⟩ := exists_rat hpq hs hδ
    exact ⟨t, h1, h2, h t ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩ (by rw [Real.dist_eq]; exact h3)⟩

theorem injq_iff {a b : ℚ} (hab : a < b) (hx : ContinuousOn x (Icc (a : ℝ) b)) : Injq x a b ↔ InjOn x (Icc (a : ℝ) b) := by
  constructor
  · intro h s hs t ht e
    by_contra hne
    have hd : 0 < |s - t| / 2 := by have := abs_pos.2 (sub_ne_zero.2 hne); positivity
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
    obtain ⟨m, hm⟩ := h n
    have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨δ₁, h1, k1⟩ := Metric.continuousOn_iff.1 hx s hs _ (half_pos hm0)
    obtain ⟨δ₂, h2, k2⟩ := Metric.continuousOn_iff.1 hx t ht _ (half_pos hm0)
    obtain ⟨s', s1, s2, s3⟩ := exists_rat hab hs (lt_min h1 (half_pos hd))
    obtain ⟨t', t1, t2, t3⟩ := exists_rat hab ht (lt_min h2 (half_pos hd))
    have e1 := k1 s' ⟨by exact_mod_cast s1, by exact_mod_cast s2⟩ (by rw [Real.dist_eq]; exact s3.trans_le (min_le_left _ _))
    have e2 := k2 t' ⟨by exact_mod_cast t1, by exact_mod_cast t2⟩ (by rw [Real.dist_eq]; exact t3.trans_le (min_le_left _ _))
    have s4 := s3.trans_le (min_le_right _ _)
    have t4 := t3.trans_le (min_le_right _ _)
    have e3 := hm s' t' s1 s2 t1 t2 (by
      have a1 : |s - t| ≤ |s - s'| + |(s' : ℝ) - t'| + |(t' : ℝ) - t| := by
        have := abs_add_three (s - s') ((s' : ℝ) - t') ((t' : ℝ) - t)
        rwa [show s - s' + ((s' : ℝ) - t') + ((t' : ℝ) - t) = s - t by ring] at this
      rw [abs_sub_comm s (s' : ℝ)] at a1
      linarith)
    have e4 := dist_triangle4 (x s') (x s) (x t) (x t')
    rw [e, dist_self] at e4
    rw [e] at e1
    rw [dist_comm] at e2
    linarith
  · intro h n
    set Q : Set (ℝ × ℝ) := (Icc (a : ℝ) b ×ˢ Icc (a : ℝ) b) ∩ {p | 1 / ((n : ℝ) + 1) ≤ |p.1 - p.2|} with hQ
    have hc : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const (by fun_prop))
    have f1 : ContinuousOn (fun p : ℝ × ℝ => x p.1) Q := hx.comp continuousOn_fst fun p hp => hp.1.1
    have f2 : ContinuousOn (fun p : ℝ × ℝ => x p.2) Q := hx.comp continuousOn_snd fun p hp => hp.1.2
    have hf : ContinuousOn (fun p : ℝ × ℝ => dist (x p.1) (x p.2)) Q := continuous_dist.comp_continuousOn (f1.prodMk f2)
    have hm : ∀ s t : ℚ, a ≤ s → s ≤ b → a ≤ t → t ≤ b → 1 / ((n : ℝ) + 1) ≤ |(s : ℝ) - t| → ((s : ℝ), (t : ℝ)) ∈ Q := fun s t s1 s2 t1 t2 hst =>
      ⟨⟨⟨Rat.cast_le.2 s1, Rat.cast_le.2 s2⟩, ⟨Rat.cast_le.2 t1, Rat.cast_le.2 t2⟩⟩, hst⟩
    rcases Q.eq_empty_or_nonempty with h0 | h0
    · exact ⟨0, fun s t s1 s2 t1 t2 hst => absurd (hm s t s1 s2 t1 t2 hst) (by rw [h0]; exact notMem_empty _)⟩
    · obtain ⟨⟨s₀, t₀⟩, h1, h2⟩ := hc.exists_isMinOn h0 hf
      have hpos : 0 < dist (x s₀) (x t₀) := by
        refine dist_pos.2 fun e => ?_
        have e1 : s₀ = t₀ := h h1.1.1 h1.1.2 e
        have e2 : 1 / ((n : ℝ) + 1) ≤ |s₀ - t₀| := h1.2
        rw [e1, sub_self, abs_zero] at e2
        exact absurd (Nat.one_div_pos_of_nat (n := n) (α := ℝ)) (not_lt.2 e2)
      obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hpos
      exact ⟨m, fun s t s1 s2 t1 t2 hst => hm'.le.trans (h2 (hm s t s1 s2 t1 t2 hst))⟩

/-- **From the rational times to a germ.** -/
theorem germ_of_runq (hK : IsClosed K) (hF : ContinuousOn F K) (hFi : InjOn F K) (hI : ∀ t ∈ I, ∀ s ≤ t, s ∈ I) (hJ : ∀ t ∈ J, ∀ s ≤ t, s ∈ J)
    (hx : ContinuousOn x I) (hy : ContinuousOn y J) (h : Runq F K x I y J τ) : ∃ σ ∈ J, Germ (fun t => F (x t)) y τ σ := by
  obtain ⟨a, b, p, m, q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have hab' : (a : ℝ) < b := h1.trans h2
  have hab : a < b := by exact_mod_cast hab'
  have hpq : p < q := h5.trans h6
  have hpm' : (p : ℝ) < m := by exact_mod_cast h5
  have hmq' : (m : ℝ) < q := by exact_mod_cast h6
  have cx : ContinuousOn x (Icc (a : ℝ) b) := hx.mono fun t ht => hI _ h3 _ ht.2
  have cy : ContinuousOn y (Icc (p : ℝ) q) := hy.mono fun t ht => hJ _ h4 _ ht.2
  have ix := (injq_iff hab cx).1 h7
  have iy := (injq_iff hpq cy).1 h8
  have hd : Icc (a : ℝ) b ⊆ closure (Icc (a : ℝ) b ∩ range ((↑) : ℚ → ℝ)) := fun t ht => Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨s, s1, s2, s3⟩ := exists_rat hab ht hε
    exact ⟨s, ⟨⟨by exact_mod_cast s1, by exact_mod_cast s2⟩, s, rfl⟩, by rw [dist_comm, Real.dist_eq]; exact s3⟩
  have xK : MapsTo x (Icc (a : ℝ) b) K := fun t ht => by
    have := (cx t ht).mono (inter_subset_left (t := range ((↑) : ℚ → ℝ)))
    refine hK.closure_subset_iff.2 (?_ : x '' (Icc (a : ℝ) b ∩ range ((↑) : ℚ → ℝ)) ⊆ K) (this.mem_closure_image (hd ht))
    rintro _ ⟨_, ⟨hs, s, rfl⟩, rfl⟩
    exact (h9 s (by exact_mod_cast hs.1) (by exact_mod_cast hs.2)).1
  have cFx : ContinuousOn (fun t => F (x t)) (Icc (a : ℝ) b) := hF.comp cx xK
  have iFx : InjOn (fun t => F (x t)) (Icc (a : ℝ) b) := fun s hs t ht e => ix hs ht (hFi (xK hs) (xK ht) e)
  have hcy : IsClosed (y '' Icc (p : ℝ) q) := (isCompact_Icc.image_of_continuousOn cy).isClosed
  have hm : ∀ t ∈ Icc (a : ℝ) b, F (x t) ∈ y '' Icc (p : ℝ) q := fun t ht => by
    have := (cFx t ht).mono (inter_subset_left (t := range ((↑) : ℚ → ℝ)))
    refine hcy.closure_subset_iff.2 (?_ : (fun t => F (x t)) '' (Icc (a : ℝ) b ∩ range ((↑) : ℚ → ℝ)) ⊆ _) (this.mem_closure_image (hd ht))
    rintro _ ⟨_, ⟨hs, s, rfl⟩, rfl⟩
    exact (near_iff hpq cy).1 (h9 s (by exact_mod_cast hs.1) (by exact_mod_cast hs.2)).2
  -- the clock
  set κ : ℝ → ℝ := fun s => Function.invFunOn y (Icc (p : ℝ) q) (F (x s)) with hκ
  have k1 : ∀ s ∈ Icc (a : ℝ) b, κ s ∈ Icc (p : ℝ) q ∧ y (κ s) = F (x s) := fun s hs => ⟨Function.invFunOn_mem (hm s hs), Function.invFunOn_eq (hm s hs)⟩
  have k2 : ContinuousOn κ (Icc (a : ℝ) b) := (N66_1Fin.cont_inv isCompact_Icc cy iy).comp cFx hm
  have k4 : InjOn κ (Icc (a : ℝ) b) := fun s hs s' hs' e => iFx hs hs' (by show F (x s) = F (x s'); rw [← (k1 s hs).2, ← (k1 s' hs').2, e])
  have ma : (a : ℝ) ∈ Icc (a : ℝ) b := ⟨le_rfl, hab'.le⟩
  have mb : (b : ℝ) ∈ Icc (a : ℝ) b := ⟨hab'.le, le_rfl⟩
  have ka : κ a ≤ m := by
    obtain ⟨s, hs, e⟩ := (near_iff h5 (cy.mono (Icc_subset_Icc le_rfl hmq'.le))).1 h10
    rw [iy (k1 a ma).1 ⟨hs.1, hs.2.trans hmq'.le⟩ ((k1 a ma).2.trans e.symm)]; exact hs.2
  have kb : (m : ℝ) ≤ κ b := by
    obtain ⟨s, hs, e⟩ := (near_iff h6 (cy.mono (Icc_subset_Icc hpm'.le le_rfl))).1 h11
    rw [iy (k1 b mb).1 ⟨hpm'.le.trans hs.1, hs.2⟩ ((k1 b mb).2.trans e.symm)]; exact hs.1
  have k3 : StrictMonoOn κ (Icc (a : ℝ) b) := by
    rcases k2.strictMonoOn_of_injOn_Icc' hab'.le k4 with h | h
    · exact h
    · exact absurd (h ma mb hab') (not_lt.2 (ka.trans kb))
  have mt : τ ∈ Icc (a : ℝ) b := ⟨h1.le, h2.le⟩
  have hε : 0 < min (τ - a) (b - τ) := lt_min (by linarith) (by linarith)
  have hs : Icc (τ - min (τ - a) (b - τ)) (τ + min (τ - a) (b - τ)) ⊆ Icc (a : ℝ) b :=
    Icc_subset_Icc (by linarith [min_le_left (τ - a) (b - τ)]) (by linarith [min_le_right (τ - a) (b - τ)])
  exact ⟨κ τ, hJ _ h4 _ (k1 τ mt).1.2, _, hε, κ, rfl, k2.mono hs, k3.mono hs, fun r hr => (k1 r (hs hr)).2⟩

/-- **From a germ to the rational times.** -/
theorem runq_of_germ (hI : IsOpen I) (hId : ∀ t ∈ I, ∀ s ≤ t, s ∈ I) (hJ : IsOpen J) (hx : LocArc x τ) (hy : LocArc y σ) (hxI : ContinuousOn x I) (hτ : τ ∈ I) (hσ : σ ∈ J)
    {O : Set ℂ} (hO : IsOpen O) (hOK : O ⊆ K) (hτO : x τ ∈ O) (h : Germ (fun t => F (x t)) y τ σ) : Runq F K x I y J τ := by
  obtain ⟨ε, hε, κ, rfl, k1, k2, k3⟩ := h
  obtain ⟨d, hd, dc, di⟩ := hx
  obtain ⟨d', hd', dc', di'⟩ := hy
  have m0 : τ ∈ Icc (τ - ε) (τ + ε) := ⟨by linarith, by linarith⟩
  -- the piece of the second path
  obtain ⟨p, p1, p2⟩ := exists_rat_btwn (show κ τ - d' < κ τ by linarith)
  have hq : ∀ᶠ u in 𝓝[>] (κ τ), u ∈ J ∧ u < κ τ + d' :=
    nhdsWithin_le_nhds (Filter.inter_mem (hJ.mem_nhds hσ) (Iio_mem_nhds (by linarith)))
  obtain ⟨u, u1, u2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 hq)
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show κ τ < u from u1)
  have qJ := u2 ⟨q1, q2⟩
  have hpq' : (p : ℝ) < q := p2.trans q1
  have hpq : p < q := by exact_mod_cast hpq'
  have sy : Icc (p : ℝ) q ⊆ Icc (κ τ - d') (κ τ + d') := Icc_subset_Icc p1.le qJ.2.le
  -- the piece of the first path
  have hκ : ContinuousAt κ τ := k1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hev : ∀ᶠ t in 𝓝 τ, κ t ∈ Ioo (p : ℝ) q ∧ x t ∈ O ∧ t ∈ I ∧ t ∈ Ioo (τ - d) (τ + d) ∧ t ∈ Ioo (τ - ε) (τ + ε) :=
    (hκ.eventually (Ioo_mem_nhds p2 q1)).and (((hxI.continuousAt (hI.mem_nhds hτ)).eventually (hO.mem_nhds hτO)).and
      (Filter.inter_mem (hI.mem_nhds hτ) (Filter.inter_mem (Ioo_mem_nhds (by linarith) (by linarith)) (Ioo_mem_nhds (by linarith) (by linarith)))))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨a, a1, a2⟩ := exists_rat_btwn (show τ - δ < τ by linarith)
  obtain ⟨b, b1, b2⟩ := exists_rat_btwn (show τ < τ + δ by linarith)
  have hin : ∀ t ∈ Icc (a : ℝ) b, _ := fun t (ht : t ∈ Icc (a : ℝ) b) => hball (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hab' : (a : ℝ) < b := a2.trans b1
  have hab : a < b := by exact_mod_cast hab'
  have ma : (a : ℝ) ∈ Icc (a : ℝ) b := ⟨le_rfl, hab'.le⟩
  have mb : (b : ℝ) ∈ Icc (a : ℝ) b := ⟨hab'.le, le_rfl⟩
  have me : ∀ t ∈ Icc (a : ℝ) b, t ∈ Icc (τ - ε) (τ + ε) := fun t ht => Ioo_subset_Icc_self (hin t ht).2.2.2.2
  have sx : Icc (a : ℝ) b ⊆ Icc (τ - d) (τ + d) := fun t ht => Ioo_subset_Icc_self (hin t ht).2.2.2.1
  obtain ⟨m, m1, m2⟩ := exists_rat_btwn (k2 (me a ma) (me b mb) hab')
  have pm : (p : ℝ) < m := (hin a ma).1.1.trans m1
  have mq : (m : ℝ) < q := m2.trans (hin b mb).1.2
  have pm' : p < m := by exact_mod_cast pm
  have mq' : m < q := by exact_mod_cast mq
  have cy := dc'.mono sy
  refine ⟨a, b, p, m, q, a2, b1, (hin b mb).2.2.1, qJ.1, pm', mq', (injq_iff hab (dc.mono sx)).2 (di.mono sx), (injq_iff hpq cy).2 (di'.mono sy), fun t t1 t2 => ?_,
    (near_iff pm' (cy.mono (Icc_subset_Icc le_rfl mq.le))).2 ⟨κ a, ⟨(hin a ma).1.1.le, m1.le⟩, k3 _ (me a ma)⟩,
    (near_iff mq' (cy.mono (Icc_subset_Icc pm.le le_rfl))).2 ⟨κ b, ⟨m2.le, (hin b mb).1.2.le⟩, k3 _ (me b mb)⟩⟩
  have ht : (t : ℝ) ∈ Icc (a : ℝ) b := ⟨by exact_mod_cast t1, by exact_mod_cast t2⟩
  exact ⟨hOK (hin t ht).2.1, (near_iff hpq cy).2 ⟨κ t, Ioo_subset_Icc_self (hin t ht).1, k3 _ (me t ht)⟩⟩

end IGBlueprint.Lib.N72_8Fin.Wry
