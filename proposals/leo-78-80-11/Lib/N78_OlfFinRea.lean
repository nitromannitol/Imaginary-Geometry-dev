import IGBlueprint.Lib.N78_OlfFinMap
import IGBlueprint.Lib.N78_OlfFinCmp
import IGBlueprint.Lib.N78_OlfFinGlu
import IGBlueprint.Lib.N78_CrossPath

/-!
# Order of lifts (78.1): the lift in the strip read by the lift of the cut map

`read_of_lifted`: a lifted crossing piece `β` of `X` is sent by `Λ` to ONE translate of the lifted line of `X`, with the sides.
The turn is constant in time also over the times at which `β` is on an edge, since `Λ` has limits there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_OlfFin

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N77_4 IGBlueprint.Lib.N78_CrossPath
open IGBlueprint.Lib.N79_1PosSta (E map_facts)

/-- The clock of a curve on the time of its lifted line. -/
structure Clock (c : ℝ → ℂ) (X : Curve) (T : ℝ → ℝ) : Prop where
  mono : StrictMono T
  cont : Continuous T
  mem : ∀ y, T y ∈ Ioo (0 : ℝ) 1
  surj : ∀ v ∈ Ioo (0 : ℝ) 1, ∃ y, T y = v
  run : ∀ y, X.run (T y) = pt (Complex.exp (c y))

variable {I : AnnularCut} {Λ : ℂ → ℂ} {c : ℝ → ℂ} {X : Curve} {T : ℝ → ℝ} {s : Bool} {t₁ t₂ : ℝ} {β : ℝ → ℂ}

theorem Clock.embedding (h : Clock c X T) : IsEmbedding T := by
  have hr : range T = Ioo 0 1 := Subset.antisymm (range_subset_iff.2 h.mem) h.surj
  exact h.mono.isEmbedding_of_ordConnected (hr ▸ ordConnected_Ioo)

theorem deck_inj_int {m n : ℤ} {z : ℂ} (h : ‖deck m z - deck n z‖ ≤ 2) : m = n := by
  have e : deck m z - deck n z = ((m - n : ℤ) : ℂ) * (2 * π * Complex.I) := by unfold deck fullTurn; push_cast; ring
  rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat] at h
  have h1 : |((m - n : ℤ) : ℝ)| < 1 := by nlinarith [abs_nonneg ((m - n : ℤ) : ℝ), Real.pi_gt_three]
  have := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  omega

/-- **One turn for the whole piece.** -/
theorem one_turn (hI : I.marked) (hd : DifferentiableOn ℂ Λ I.openStrip) (he : ∀ w ∈ I.openStrip, Complex.exp (Λ w) = E I w) (hcc : Continuous c)
    (hβ : ContinuousOn β (Ioo 0 1)) (hcl : ∀ u ∈ Ioo (0 : ℝ) 1, (β u).re ∈ Icc 0 I.modulus) {Y : ℝ → ℝ} (hY : ContinuousOn Y (Ioo 0 1))
    (hr : ∀ u ∈ Ioo (0 : ℝ) 1, I.logPoint (β u) = pt (Complex.exp (c (Y u)))) :
    ∃ n : ℤ, ∀ u ∈ Ioo (0 : ℝ) 1, β u ∈ I.openStrip → Λ (β u) = deck n (c (Y u)) := by
  have hm := hI.2.2.2.1
  set Q : ℝ → ℤ → Prop := fun u n => Tendsto Λ (𝓝[I.openStrip] (β u)) (𝓝 (deck n (c (Y u)))) with hQ
  have nb : ∀ u ∈ Ioo (0:ℝ) 1, NeBot (𝓝[I.openStrip] (β u)) := fun u hu => mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_strip hm (hcl u hu))
  have ex : ∀ u ∈ Ioo (0:ℝ) 1, ∃ n, Q u n := fun u hu => edge_limit hI hd he (hcl u hu) (hr u hu)
  have uq : ∀ u ∈ Ioo (0:ℝ) 1, ∀ n n', Q u n → Q u n' → n = n' := fun u hu n n' h h' => by
    have := nb u hu
    exact deck_inj_int (z := c (Y u)) (by rw [tendsto_nhds_unique h h', sub_self, norm_zero]; norm_num)
  have lc : ∀ u ∈ Ioo (0:ℝ) 1, ∀ n, Q u n → ∀ᶠ t in 𝓝 u, t ∈ Ioo (0:ℝ) 1 ∧ Q t n := fun u hu n h => by
    have hN : Ioo (0:ℝ) 1 ∈ 𝓝 u := isOpen_Ioo.mem_nhds hu
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 (h (ball_mem_nhds _ one_pos))
    have c1 := (hβ.continuousAt hN).eventually (ball_mem_nhds _ hε)
    have c2 := (hcc.continuousAt.comp (hY.continuousAt hN)).eventually (ball_mem_nhds _ one_pos)
    filter_upwards [hN, c1, c2] with t ht h1 h2
    refine ⟨ht, ?_⟩
    obtain ⟨n', hn'⟩ := ex t ht
    have := nb t ht
    have h3 : deck n' (c (Y t)) ∈ closedBall (deck n (c (Y u))) 1 := by
      refine isClosed_closedBall.mem_of_tendsto hn' ?_
      filter_upwards [inter_mem_nhdsWithin I.openStrip (isOpen_ball.mem_nhds h1)] with w hw
      exact ball_subset_closedBall (hb ⟨hw.2, hw.1⟩)
    have h4 : ‖c (Y t) - c (Y u)‖ < 1 := mem_ball_iff_norm.1 h2
    have h5 : n' = n := deck_inj_int (z := c (Y t)) (by
      have h6 := mem_closedBall_iff_norm.1 h3
      calc ‖deck n' (c (Y t)) - deck n (c (Y t))‖ = ‖(deck n' (c (Y t)) - deck n (c (Y u))) - (c (Y t) - c (Y u))‖ := by unfold deck; ring_nf
        _ ≤ _ := norm_sub_le _ _
        _ ≤ 2 := by linarith)
    exact h5 ▸ hn'
  have half : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨n, hn⟩ := ex _ half
  refine ⟨n, fun u hu hS => ?_⟩
  have oA : IsOpen {t | t ∈ Ioo (0:ℝ) 1 ∧ Q t n} := isOpen_iff_mem_nhds.2 fun t ht => lc t ht.1 n ht.2
  have oB : IsOpen {t | t ∈ Ioo (0:ℝ) 1 ∧ ∃ n', n' ≠ n ∧ Q t n'} := isOpen_iff_mem_nhds.2 fun t ⟨ht, n', h1, h2⟩ =>
    (lc t ht n' h2).mono fun r hr => ⟨hr.1, n', h1, hr.2⟩
  have hsub := (isPreconnected_Ioo (a := (0:ℝ)) (b := 1)).subset_left_of_subset_union oA oB
    (disjoint_left.2 fun t h1 ⟨h2, n', h3, h4⟩ => h3 (uq t h2 _ _ h4 h1.2)) (fun t ht => by
      obtain ⟨n', h⟩ := ex t ht
      by_cases e : n' = n
      · exact Or.inl ⟨ht, e ▸ h⟩
      · exact Or.inr ⟨ht, n', e, h⟩) ⟨_, half, half, hn⟩
  have h1 := (hsub hu).2
  have := nb u hu
  exact tendsto_nhds_unique (hd.continuousOn _ hS) h1

theorem deck_nat (hdk : ∀ w ∈ I.openStrip, Λ (deck 1 w) = deck 1 (Λ w)) (j : ℕ) {w : ℂ} (hw : w ∈ I.openStrip) : Λ (deck j w) = deck j (Λ w) := by
  induction j with
  | zero => simp [deck]
  | succ j ih =>
    have e : ∀ z : ℂ, deck ((j + 1 : ℕ) : ℤ) z = deck 1 (deck (j : ℤ) z) := fun z => by unfold deck; push_cast; ring
    rw [e, e, hdk _ (I.deck_mem_openStrip _ hw), ih]

theorem high_deck {f : ℝ → ℂ} (hf : ProperLine f) (z : ℂ) : ∀ᶠ j : ℕ in atTop, deck j z ∈ upSet f := by
  obtain ⟨H, hH⟩ := hf.exists_im_bound z.re z.re
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (|H| + |z.im|)] with j hj
  refine hf.mem_upSet_of_ray fun t ht ⟨r, hr⟩ => ?_
  have h1 := hH r (by rw [hr]; simp [deck])
  have h2 : (f r).im = z.im + 2 * π * j + t := by rw [hr]; simp [deck, fullTurn]
  rw [h2] at h1
  have h3 := (abs_lt.1 h1).2
  have h4 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith [neg_abs_le z.im, le_abs_self H, Real.pi_gt_three]

/-- **The reading of a lifted piece.** -/
theorem read_of_lifted (hI : I.marked) (hd : DifferentiableOn ℂ Λ I.openStrip) (he : ∀ w ∈ I.openStrip, Complex.exp (Λ w) = E I w)
    (hdk : ∀ w ∈ I.openStrip, Λ (deck 1 w) = deck 1 (Λ w)) (hi : InjOn Λ I.openStrip) (edge : ∀ z : ℂ, z.re = 0 → I.logPoint z ∉ I.region)
    (pc : ProperLine c) (cl : Clock c X T) (l : Lifted I s X t₁ t₂ β) (h12 : t₁ < t₂) (hT : ∀ y, pt (Complex.exp (c y)) ∈ I.region → T y ∈ Ioo t₁ t₂)
    (free : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ q ∈ Ioo a b, β q ∈ I.openStrip) :
    ∃ n : ℤ, Read Λ I.modulus (mark I s) β (deck n ∘ c) := by
  have hm := hI.2.2.2.1
  have hdiv : 0 < t₂ - t₁ := sub_pos.2 h12
  have C : Cross I.modulus (mark I s) β := ⟨l.cont, l.inj, l.start, l.closed, l.finish⟩
  have hf := C.properLine hm
  set v : ℝ → ℝ := fun u => t₁ + (t₂ - t₁) * u with hv
  have vm : StrictMono v := fun a b h => by simp only [hv]; nlinarith
  have v01 : ∀ u ∈ Ioo (0:ℝ) 1, v u ∈ Ioo (0:ℝ) 1 := fun u hu => by
    have h1 := mul_pos hdiv hu.1
    have h2 := mul_lt_mul_of_pos_left hu.2 hdiv
    simp only [hv]; exact ⟨by linarith [l.times.1], by linarith [l.times.2.2]⟩
  choose! Y hY using fun u (hu : u ∈ Ioo (0:ℝ) 1) => cl.surj _ (v01 u hu)
  have Ym : StrictMonoOn Y (Ioo 0 1) := fun a ha b hb hab => cl.mono.lt_iff_lt.1 (by rw [hY a ha, hY b hb]; exact vm hab)
  have Yc : ContinuousOn Y (Ioo 0 1) := by
    rw [cl.embedding.continuousOn_iff]
    exact (show Continuous v by fun_prop).continuousOn.congr fun u hu => hY u hu
  have hr : ∀ u ∈ Ioo (0:ℝ) 1, I.logPoint (β u) = pt (Complex.exp (c (Y u))) := fun u hu => by
    rw [l.reads u (Ioo_subset_Icc_self hu), ← cl.run, hY u hu]
  -- the time of the piece at a time of the line
  have back : ∀ y, T y ∈ Ioo t₁ t₂ → ∃ u ∈ Ioo (0:ℝ) 1, Y u = y ∧ v u = T y := fun y hy => by
    have hu : (T y - t₁) / (t₂ - t₁) ∈ Ioo (0:ℝ) 1 := ⟨div_pos (by linarith [hy.1]) hdiv, (div_lt_one hdiv).2 (by linarith [hy.2])⟩
    have e : v ((T y - t₁) / (t₂ - t₁)) = T y := by simp only [hv]; field_simp; ring
    exact ⟨_, hu, cl.mono.injective (by rw [hY _ hu, e]), e⟩
  obtain ⟨n, hn⟩ := one_turn hI hd he pc.cont (l.cont.mono Ioo_subset_Icc_self) (fun u hu => l.closed u (Ioo_subset_Icc_self hu)) Yc hr
  have pg : ProperLine (deck n ∘ c) := N77_2Fin.proper_deck pc n
  -- the points of the extended line in the strip
  have ins : ∀ t, extPath β t ∈ I.openStrip → t ∈ Ioo (0:ℝ) 1 := fun t ht => by
    by_contra hn
    rcases le_or_gt t 0 with h0 | h0
    · have := ht.1; rw [C.re_left h0] at this; linarith
    · have h1 : 1 ≤ t := by by_contra h; exact hn ⟨h0, not_le.1 h⟩
      have := ht.2; rw [C.re_right h1] at this; linarith
  have on : ∀ w ∈ I.openStrip, w ∈ range (extPath β) → Λ w ∈ range (deck n ∘ c) := by
    rintro _ hw ⟨t, rfl⟩
    have ht := ins t hw
    rw [extPath_mid β (Ioo_subset_Icc_self ht)] at hw ⊢
    exact ⟨Y t, (hn t ht hw).symm⟩
  have off : ∀ w ∈ I.openStrip, w ∉ range (extPath β) → Λ w ∉ range (deck n ∘ c) := by
    rintro w hw hwf ⟨y, hy⟩
    have e1 : pt (Complex.exp (c y)) = I.logPoint w := by
      rw [← N29_5Fin.exp_deck n (c y), show deck n (c y) = Λ w from hy, he w hw]
      exact (I.logPoint_read hI).1 w hw
    have hreg : I.logPoint w ∈ I.region := by
      have h1 : E I w ∈ pt ⁻¹' I.region := (map_facts hI).2.2 ▸ mem_image_of_mem _ hw
      rw [← (I.logPoint_read hI).1 w hw]; exact h1
    obtain ⟨u, hu, hYu, -⟩ := back y (hT y (e1 ▸ hreg))
    have e2 : I.logPoint (β u) = I.logPoint w := by rw [hr u hu, hYu, e1]
    have hS : β u ∈ I.openStrip := by
      have h1 := l.closed u (Ioo_subset_Icc_self hu)
      refine ⟨lt_of_le_of_ne h1.1 fun h => edge _ h.symm (e2 ▸ hreg), lt_of_le_of_ne h1.2 (l.before u ⟨hu.1.le, hu.2⟩)⟩
    have e3 : Λ (β u) = Λ w := by rw [hn u hu hS, hYu]; exact hy
    refine hwf ⟨u, ?_⟩
    rw [extPath_mid β (Ioo_subset_Icc_self hu), hi hS hw e3]
  refine ⟨n, C, fun t h1 h0 => lt_of_le_of_ne (l.closed t ⟨h0, h1.le⟩).2 (l.before t ⟨h0, h1⟩), pg, ?_, off, on, fun a b h0 hab h1 => ?_⟩
  · -- the sides
    have loc : ∀ t, extPath β t ∈ I.openStrip → Same Λ (extPath β) (deck n ∘ c) t := fun t ht => by
      have h1 := ins t ht
      have h2 : ∀ᶠ r in 𝓝 t, r ∈ Ioo (0:ℝ) 1 ∧ extPath β r ∈ I.openStrip :=
        (show ∀ᶠ r in 𝓝 t, r ∈ Ioo (0:ℝ) 1 from isOpen_Ioo.mem_nhds h1).and (hf.cont.continuousAt.eventually ((N78_Member.isOpen_openStrip I).mem_nhds ht))
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h2
      have hin : ∀ r ∈ Icc (t - ε/2) (t + ε/2), r ∈ Ioo (0:ℝ) 1 ∧ extPath β r ∈ I.openStrip := fun r hr => hb r (by
        rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      have hsub : Icc (t - ε/2) (t + ε/2) ⊆ Ioo (0:ℝ) 1 := fun r hr => (hin r hr).1
      obtain ⟨φ, hφ, -⟩ := exists_iso_ext (by linarith : t - ε/2 < t + ε/2) (Yc.mono hsub) (Ym.mono hsub)
      refine ⟨φ, ?_⟩
      filter_upwards [Icc_mem_nhds (by linarith : t - ε/2 < t) (by linarith : t < t + ε/2)] with r hr
      obtain ⟨h3, h4⟩ := hin r hr
      rw [extPath_mid β (Ioo_subset_Icc_self h3)] at h4 ⊢
      rw [hn r h3 h4, hφ hr]; rfl
    have hw : ((I.modulus / 2 : ℝ) : ℂ) ∈ I.openStrip := by
      show Complex.re _ ∈ Ioo 0 I.modulus
      rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
    obtain ⟨j, j1, j2⟩ := ((high_deck hf ((I.modulus / 2 : ℝ) : ℂ)).and (high_deck pg (Λ ((I.modulus / 2 : ℝ) : ℂ)))).exists
    rw [← deck_nat hdk j hw] at j2
    exact fun w hw' hwf => compare (N78_Member.isOpen_openStrip I) (N78_Member.convex_openStrip I).isPreconnected hd hi hf pg off loc
      (I.deck_mem_openStrip _ hw) (not_range_up hf j1) (iff_of_true j1 j2) hw' hwf
  · obtain ⟨q, hq, hqS⟩ := free a b h0 hab h1
    have hq1 : q ∈ Ioo (0:ℝ) 1 := ⟨h0.trans_lt hq.1, hq.2.trans_le h1⟩
    have h2 : ∀ᶠ r in 𝓝 q, r ∈ Ioo a b ∧ β r ∈ I.openStrip := (show ∀ᶠ r in 𝓝 q, r ∈ Ioo a b from isOpen_Ioo.mem_nhds hq).and
      ((l.cont.continuousAt (Icc_mem_nhds hq1.1 hq1.2)).eventually ((N78_Member.isOpen_openStrip I).mem_nhds hqS))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h2
    have hin : ∀ r ∈ Icc (q - ε/2) (q + ε/2), r ∈ Ioo a b ∧ β r ∈ I.openStrip := fun r hr => hb r (by
      rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    have h01 : ∀ r ∈ Icc (q - ε/2) (q + ε/2), r ∈ Ioo (0:ℝ) 1 := fun r hr => ⟨h0.trans_lt (hin r hr).1.1, (hin r hr).1.2.trans_le h1⟩
    have m1 : q - ε/2 ∈ Icc (q - ε/2) (q + ε/2) := ⟨le_rfl, by linarith⟩
    have m2 : q + ε/2 ∈ Icc (q - ε/2) (q + ε/2) := ⟨by linarith, le_rfl⟩
    refine ⟨Y (q - ε/2), Y (q + ε/2), Ym (h01 _ m1) (h01 _ m2) (by linarith), fun r hr => ?_⟩
    have a1 : v (q - ε/2) ≤ T r := by rw [← hY _ (h01 _ m1)]; exact cl.mono.monotone hr.1
    have a2 : T r ≤ v (q + ε/2) := by rw [← hY _ (h01 _ m2)]; exact cl.mono.monotone hr.2
    have b1 := vm (h01 _ m1).1
    have b2 := vm (h01 _ m2).2
    have b3 : v 0 = t₁ := by simp [hv]
    have b4 : v 1 = t₂ := by simp [hv]
    obtain ⟨u, hu, e1, e2⟩ := back r ⟨by linarith, by linarith⟩
    have hu' : u ∈ Icc (q - ε/2) (q + ε/2) := ⟨vm.le_iff_le.1 (by rw [e2]; exact a1), vm.le_iff_le.1 (by rw [e2]; exact a2)⟩
    exact ⟨u, Ioo_subset_Icc_self (hin u hu').1, (hin u hu').2, by rw [hn u hu (hin u hu').2, e1]; rfl⟩

end IGBlueprint.Lib.N78_OlfFin
