import IGBlueprint.Lib.N40_1FinFirst

/-!
# Node 40.1: decreasing the first time

The tip of `u ++ (θ,T) :: l`, `l` a list of constant times, is a limit of tips of `u ++ (θ,Tₙ) :: l`, if
`T ≤ Tₙ → T` almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin

variable {k : ℝ} {c : SwitchState} {θ : ℝ} {T : OwnTest} {Tn : ℕ → OwnTest}

/-- Later cuts close to an interior tip are at interior tips. -/
theorem ev_avail (ha : c.available k (θ, T)) (hc : Continuous (c.strand k θ).η)
    (hle : ∀ n r a, T r a ≤ Tn n r a)
    (hl : Tendsto (fun n => Tn n c.record (c.strand k θ)) atTop (𝓝 (T c.record (c.strand k θ)))) :
    ∀ᶠ n in atTop, c.available k (θ, Tn n) := by
  have h1 : T c.record (c.strand k θ) < (c.strand k θ).life := ha.2.2.1
  have h2 : Tendsto (fun n => (c.strand k θ).η (Tn n c.record (c.strand k θ)).toNNReal) atTop
      (𝓝 ((c.strand k θ).η (T c.record (c.strand k θ)).toNNReal)) :=
    (hc.tendsto _).comp ((ENNReal.tendsto_toNNReal h1.ne_top).comp hl)
  filter_upwards [hl.eventually (gt_mem_nhds h1), h2.eventually (isOpen_H.mem_nhds ha.2.2.2)] with n h3 h4
  exact ⟨ha.1, ha.2.1.trans_le (hle n _ _), h3, h4⟩

theorem tm_tendsto (ha : c.available k (θ, T))
    (hl : Tendsto (fun n => Tn n c.record (c.strand k θ)) atTop (𝓝 (T c.record (c.strand k θ)))) :
    Tendsto (fun n => tm c k (θ, Tn n)) atTop (𝓝 (tm c k (θ, T))) :=
  (ENNReal.tendsto_toNNReal (ne_top_of_lt ha.2.2.1)).comp hl

/-- The marks, the map and the additive term after the cuts. -/
theorem cut_conv (ha : c.available k (θ, T)) (hg : Reg (c.turn k θ) (c.strand k θ))
    (hp : 0 < (c.strand k θ).life) (hle : ∀ n r a, T r a ≤ Tn n r a)
    (hl : Tendsto (fun n => Tn n c.record (c.strand k θ)) atTop (𝓝 (T c.record (c.strand k θ))))
    {G : ℂ → ℂ} {A : ℂ → ℝ} (hG : ContinuousOn G IGBlueprint.H) (hA : ContinuousOn A IGBlueprint.H) :
    (∀ s i, Tendsto (fun n => cx k c (θ, Tn n) s i) atTop (𝓝 (cx k c (θ, T) s i))) ∧
      CV IGBlueprint.H (fun n => cG k c (θ, Tn n) G) (cG k c (θ, T) G) ∧
      CV IGBlueprint.H (fun n => cA k c (θ, Tn n) A) (cA k c (θ, T) A) := by
  set a := c.strand k θ with haa
  have ht := tm_tendsto ha hl
  have hav := ev_avail ha hg.cont hle hl
  have hcc : Cont a := cont_of_reg hg hp
  constructor
  · intro s i
    cases s
    · by_cases hi : i < (c.turn k θ).left.length
      · have e : ∀ T', cx k c (θ, T') .left i = a.toDrive.left (c.turn k θ) ⟨i, hi⟩ (tm c k (θ, T')) -
            a.W (tm c k (θ, T')) := fun T' => ps_left a _ _ ⟨i, hi⟩
        simp only [e]
        have h1 : Continuous fun t => a.toDrive.left (c.turn k θ) ⟨i, hi⟩ t - a.W t := by
          have h2 := hcc.1.2 .left i
          have h3 : (fun t => a.toDrive.left (c.turn k θ) ⟨i, hi⟩ t) = a.V .left i := by funext t; rfl
          exact (h3 ▸ h2).sub hcc.1.1
        exact (h1.tendsto _).comp ht
      · have e : ∀ T', cx k c (θ, T') .left i = 0 := fun T' =>
          ps_out _ _ (by rw [length_left]; exact not_lt.1 hi)
        simp only [e]; exact tendsto_const_nhds
    · by_cases hi : i < (c.turn k θ).right.length
      · have e : ∀ T', cx k c (θ, T') .right i = a.toDrive.right (c.turn k θ) ⟨i, hi⟩ (tm c k (θ, T')) -
            a.W (tm c k (θ, T')) := fun T' => ps_right a _ _ ⟨i, hi⟩
        simp only [e]
        have h1 : Continuous fun t => a.toDrive.right (c.turn k θ) ⟨i, hi⟩ t - a.W t := by
          have h2 := hcc.1.2 .right i
          have h3 : (fun t => a.toDrive.right (c.turn k θ) ⟨i, hi⟩ t) = a.V .right i := by funext t; rfl
          exact (h3 ▸ h2).sub hcc.1.1
        exact (h1.tendsto _).comp ht
      · have e : ∀ T', cx k c (θ, T') .right i = 0 := fun T' =>
          ps_out _ _ (by rw [length_right]; exact not_lt.1 hi)
        simp only [e]; exact tendsto_const_nhds
  · -- later times, corrected where the cut is not at an interior tip
    obtain ⟨N, hN⟩ := eventually_atTop.1 hav
    have hle' : ∀ n, (tm c k (θ, T) : ℝ) ≤ (tm c k (θ, Tn (n + N)) : ℝ) := fun n => by
      have h1 := hN (n + N) (Nat.le_add_left _ _)
      have h2 : ((tm c k (θ, T) : ℝ≥0) : ℝ≥0∞) ≤ tm c k (θ, Tn (n + N)) := by
        rw [tm_coe ha, tm_coe h1]; exact hle _ _ _
      exact_mod_cast h2
    have ht' : Tendsto (fun n => ((tm c k (θ, Tn (n + N)) : ℝ≥0) : ℝ)) atTop (𝓝 (tm c k (θ, T) : ℝ)) :=
      (NNReal.continuous_coe.tendsto _).comp (ht.comp (tendsto_add_atTop_nat N))
    obtain ⟨u1, u2⟩ := unz_times hg.drv hg.drv0 (tm c k (θ, T)).coe_nonneg hle' ht'
    have hm := (conf_unzip hg (tm_lt ha).le).maps
    have hcv : ∀ {E : Type} [TopologicalSpace E] {f : ℂ → E}, ContinuousOn f IGBlueprint.H →
        CV IGBlueprint.H (fun _ : ℕ => f) f := fun hf z hz =>
      (hf.continuousAt (isOpen_H.mem_nhds hz)).tendsto.comp tendsto_snd
    have back : ∀ {E : Type} [TopologicalSpace E] {fn : ℕ → ℂ → E} {f : ℂ → E},
        CV IGBlueprint.H (fun n => fn (n + N)) f → CV IGBlueprint.H fn f := fun {E} _ {fn} {f} h z hz => by
      intro S hS
      obtain ⟨X, hX, Y, hY, hXY⟩ := Filter.mem_prod_iff.1 (h z hz hS)
      obtain ⟨M, hM⟩ := mem_atTop_sets.1 hX
      refine Filter.mem_prod_iff.2 ⟨Ici (M + N), Ici_mem_atTop _, Y, hY, fun p hp => ?_⟩
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hp.1 : M + N ≤ p.1)
      have h1 := hXY (mk_mem_prod (hM (M + m) (Nat.le_add_right _ _)) hp.2)
      have h2 : fn (M + m + N) p.2 ∈ S := h1
      show fn p.1 p.2 ∈ S
      rwa [hm, show M + N + m = M + m + N by ring]
    constructor
    · exact back ((hcv hG).comp_cv u1 hm)
    · exact back ((((hcv hA).comp_cv u1 hm).prod u2).comp (Φ := fun p : ℝ × ℝ => p.1 + chi k * p.2)
        (by fun_prop))

variable {b : Steps} {x₀ : ℝ} {u : List Switch} {ρ : Side → List ℝ} {ℓ : ℝ}
  {R : HField → Obs} {G : HField → ℂ → ℂ} {A : HField → ℂ → ℝ}

/-- The states after the later cuts converge. -/
theorem Pre.fs_sq (h : Pre k b x₀ u ρ ℓ R G A) (hk : flowing k) (hb : b.valid) (hT : T.valid)
    (hTn : ∀ n, (Tn n).valid) (hle : ∀ n r a, T r a ≤ Tn n r a)
    (hl : ∀ᵐ ω ∂b.law, ω ∈ AV k b x₀ u → (ct k b x₀ u ω).available k (θ, T) →
      Tendsto (fun n => Tn n (ct k b x₀ u ω).record ((ct k b x₀ u ω).strand k θ)) atTop
        (𝓝 (T (ct k b x₀ u ω).record ((ct k b x₀ u ω).strand k θ)))) (θ' : ℝ) :
    Sq b.law id k (dn k θ θ') (sh (dn k ℓ θ) ρ) θ' (fs k b x₀ u G A θ T θ' T)
      fun n => fs k b x₀ u G A θ T θ' (Tn n) := by
  have key : ∀ᵐ ω ∂b.law, ω ∈ Bo k b x₀ u θ T T → (∀ᶠ n in atTop, ω ∈ Bo k b x₀ u θ T (Tn n)) ∧
      (∀ s i, Tendsto (fun n => cx k (ct k b x₀ u ω) (θ, Tn n) s i) atTop
        (𝓝 (cx k (ct k b x₀ u ω) (θ, T) s i))) ∧
      CV IGBlueprint.H (fun n => cG k (ct k b x₀ u ω) (θ, Tn n) (G ω)) (cG k (ct k b x₀ u ω) (θ, T) (G ω)) ∧
      CV IGBlueprint.H (fun n => cA k (ct k b x₀ u ω) (θ, Tn n) (A ω))
        (cA k (ct k b x₀ u ω) (θ, T) (A ω)) := by
    filter_upwards [h.rep, h.key hk hb (θ, T), hl] with ω h1 h2 h3 hω
    obtain ⟨h4, h5⟩ := mem_snoc.1 hω.1
    obtain ⟨a1, a2, -⟩ := (h2 h4).2 h5
    have h6 := (h1 h4).1
    refine ⟨?_, cut_conv h5 a1 a2 hle (h3 h4 h5) h6.conf.hol.continuousOn h6.cont⟩
    filter_upwards [ev_avail h5 a1.cont hle (h3 h4 h5)] with n hn
    exact ⟨mem_snoc.2 ⟨h4, hn⟩, hω.1⟩
  refine ⟨h.fs_ok hk hb hT hT (fun _ _ => le_rfl) θ θ', fun n => h.fs_ok hk hb hT (hTn n) (hle n) θ θ',
    ?_, ?_, ?_⟩
  · filter_upwards [key] with ω h1
    by_cases hω : ω ∈ Bo k b x₀ u θ T T
    · rw [fs_κ hω]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(h1 hω).1] with n hn
      rw [fs_κ hn]
    · have h2 : ∀ T' : OwnTest, (fs k b x₀ u G A θ T θ' T').κ ω = 0 := fun T' =>
        indicator_of_notMem (s := Bo k b x₀ u θ T T') (fun h3 => hω ⟨h3.2, h3.2⟩) fun _ => (1 : ℝ)
      simp only [h2]
      exact tendsto_const_nhds
  · filter_upwards [key] with ω h1 hpos s i
    have hω := fs_pos.1 hpos
    rw [fs_x hω]
    refine ((h1 hω).2.1 s i).congr' ?_
    filter_upwards [(h1 hω).1] with n hn
    rw [fs_x hn]
  · filter_upwards [key] with ω h1 hpos
    exact (h1 (fs_pos.1 hpos)).2.2

/-! ### Tails of constant times -/

theorem Rg.drop {v : List Switch} : ∀ {u : List Switch} {c : SwitchState}, Rg k c (u ++ v) → Al k c u →
    Rg k (c.run k u) v := by
  intro u
  induction u with
  | nil => exact fun h _ => h
  | cons i u ih =>
    intro c h hu
    rw [run_cons, step_cut hu.1]
    exact ih (Rg.tail h hu.1) hu.2

theorem mem_mid {i : Switch} {v : List Switch} {ω : HField} : ω ∈ AV k b x₀ (u ++ i :: v) ↔
    ω ∈ AV k b x₀ (u ++ [i]) ∧ Al k (cut (ct k b x₀ u ω) k i) v := by
  rw [mem_snoc]
  exact al_append.trans and_assoc.symm

theorem ct_mid {i : Switch} {v : List Switch} {ω : HField} (ha : (ct k b x₀ u ω).available k i) :
    ct k b x₀ (u ++ i :: v) ω = (cut (ct k b x₀ u ω) k i).run k v := by
  unfold ct
  rw [run_append, run_cons]
  exact congrArg (fun d : SwitchState => d.run k v) (step_cut ha)

theorem valid_cs (l : List (ℝ × ℝ≥0)) : ∀ i ∈ cs l, OwnTest.valid i.2 := by
  intro i hi
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hi
  exact ⟨measurable_const, fun _ _ _ _ _ => Iff.rfl⟩

/-- The constant times after the first cut, in terms of the state. -/
theorem Pre.tail (h : Pre k b x₀ u ρ ℓ R G A) (hk : flowing k) (hb : b.valid)
    (hu : ∀ i ∈ u, OwnTest.valid i.2) (hT : T.valid) {θ' : ℝ} {q' : ℝ≥0} {l : List (ℝ × ℝ≥0)}
    (hs : sm k θ ((θ', q') :: l)) :
    ∀ᵐ ω ∂b.law, ω ∈ AV k b x₀ (u ++ [(θ, T)]) →
      (ω ∈ AV k b x₀ (u ++ (θ, T) :: cs ((θ', q') :: l)) ↔ av k (dn k θ θ') (sh (dn k ℓ θ) ρ) θ' q' l
        (cx k (ct k b x₀ u ω) (θ, T), shift (cut (ct k b x₀ u ω) k (θ, T)).h (θ' * chi k))) ∧
      (ω ∈ AV k b x₀ (u ++ (θ, T) :: cs ((θ', q') :: l)) →
        tip (ct k b x₀ (u ++ (θ, T) :: cs ((θ', q') :: l)) ω) =
          pt (tp k (dn k θ θ') (sh (dn k ℓ θ) ρ) θ' q' l (cx k (ct k b x₀ u ω) (θ, T),
            shift (cut (ct k b x₀ u ω) k (θ, T)).h (θ' * chi k)) (cG k (ct k b x₀ u ω) (θ, T) (G ω)))) := by
  have hp : ∀ i ∈ u ++ (θ, T) :: cs ((θ', q') :: l), OwnTest.valid i.2 := by
    intro i hi
    rcases List.mem_append.1 hi with h1 | h1
    · exact hu i h1
    · rcases List.mem_cons.1 h1 with rfl | h2
      · exact hT
      · exact valid_cs _ i h2
  filter_upwards [h.key hk hb (θ, T), ae_rg hk hb x₀ _ hp] with ω h1 h2 hω
  obtain ⟨h3, h4⟩ := mem_snoc.1 hω
  obtain ⟨-, -, -, -, -, a6, -, -, a9⟩ := (h1 h3).2 h4
  have h5 := Rg.tail (h2.drop h3) h4
  have h6 := const_run l θ' q' _ _ _ _ _ a6 a9.1 a9.2 hs.1 hs.2 h5
  constructor
  · rw [mem_mid]
    exact (and_iff_right hω).trans h6.1
  · intro h7
    rw [ct_mid h4]
    exact h6.2 (mem_mid.1 h7).2

/-- **Decreasing the first time.** -/
theorem limit_first (hk : flowing k) (hb : b.valid) (hu : ∀ i ∈ u, OwnTest.valid i.2) (hT : T.valid)
    (hTn : ∀ n, (Tn n).valid) (hle : ∀ n r a, T r a ≤ Tn n r a)
    (hl : ∀ᵐ ω ∂b.law, ω ∈ AV k b x₀ u → (ct k b x₀ u ω).available k (θ, T) →
      Tendsto (fun n => Tn n (ct k b x₀ u ω).record ((ct k b x₀ u ω).strand k θ)) atTop
        (𝓝 (T (ct k b x₀ u ω).record ((ct k b x₀ u ω).strand k θ)))) (l : List (ℝ × ℝ≥0))
    (hs : sm k θ l) :
    ∀ᵐ ω ∂b.law, ω ∈ AV k b x₀ (u ++ (θ, T) :: cs l) →
      tip (ct k b x₀ (u ++ (θ, T) :: cs l) ω) ∈
        closure {z | ∃ n, ω ∈ AV k b x₀ (u ++ (θ, Tn n) :: cs l) ∧
          z = tip (ct k b x₀ (u ++ (θ, Tn n) :: cs l) ω)} := by
  have := prob_b hk.1 hb
  obtain ⟨ρ, ℓ, R, G, A, h⟩ := exists_pre hk hb x₀ u hu
  have hpt : Continuous pt := OnePoint.continuous_coe
  cases l with
  | nil =>
    filter_upwards [h.rep, h.key hk hb (θ, T), hl] with ω h1 h2 h3 hω
    obtain ⟨h4, h5⟩ := mem_snoc.1 hω
    obtain ⟨a1, a2, -⟩ := (h2 h4).2 h5
    have h6 := (h1 h4).1
    have hav := ev_avail h5 a1.cont hle (h3 h4 h5)
    have hG := h6.conf.hol.continuousOn.continuousAt (isOpen_H.mem_nhds (im_tm h5))
    have h7 : Tendsto (fun n => pt (G ω (((ct k b x₀ u ω).strand k θ).η (tm (ct k b x₀ u ω) k (θ, Tn n)))))
        atTop (𝓝 (pt (G ω (((ct k b x₀ u ω).strand k θ).η (tm (ct k b x₀ u ω) k (θ, T)))))) :=
      (hpt.tendsto _).comp (hG.tendsto.comp ((a1.cont.tendsto _).comp (tm_tendsto h5 (h3 h4 h5))))
    show tip (ct k b x₀ (u ++ [(θ, T)]) ω) ∈ _
    rw [ct_snoc h5, h6.tip_cut h5 a1]
    refine mem_closure_of_tendsto h7 ?_
    filter_upwards [hav] with n hn
    refine ⟨n, mem_snoc.2 ⟨h4, hn⟩, ?_⟩
    show _ = tip (ct k b x₀ (u ++ [(θ, Tn n)]) ω)
    rw [ct_snoc hn, h6.tip_cut hn a1]
  | cons j l =>
    obtain ⟨θ', q'⟩ := j
    have h7 := approx hk l q' _ _ θ' _ _ hs.1 hs.2 (h.fs_sq hk hb hT hTn hle hl θ')
    filter_upwards [h7, h.tail hk hb hu hT hs, ae_all_iff.2 fun n => h.tail hk hb hu (hTn n) hs]
      with ω h8 h9 h10 hω
    have h11 := (mem_mid.1 hω).1
    have hB : ω ∈ Bo k b x₀ u θ T T := ⟨h11, h11⟩
    rw [fs_x hB, fs_g hB] at h8
    have h12 := h8 (fs_pos.2 hB) ((h9 h11).1.1 hω)
    rw [(h9 h11).2 hω]
    refine closure_mono ?_ (image_closure_subset_closure_image hpt (mem_image_of_mem pt
      ((Metric.mem_closure_iff (s := {z | ∃ n, ω ∈ AV k b x₀ (u ++ (θ, Tn n) :: cs ((θ', q') :: l)) ∧
        pt z = tip (ct k b x₀ (u ++ (θ, Tn n) :: cs ((θ', q') :: l)) ω)})).2 fun ε hε => ?_)))
    · rintro _ ⟨z, ⟨n, hn1, hn2⟩, rfl⟩
      exact ⟨n, hn1, hn2⟩
    · obtain ⟨n, hn1, hn2, hn3⟩ := h12 ε hε
      have hBn := fs_pos.1 hn1
      rw [fs_x hBn, fs_g hBn] at hn2 hn3
      have h13 := (h10 n hBn.1).1.2 hn2
      refine ⟨_, ⟨n, h13, ((h10 n hBn.1).2 h13).symm⟩, ?_⟩
      rw [dist_comm]
      exact hn3

end IGBlueprint.Lib.N40_1Fin
