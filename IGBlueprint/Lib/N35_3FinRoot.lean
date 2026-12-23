import IGBlueprint.Lib.N35_3FinDefs

/-!
# Node 35.3: `DiskDisk35` and `ChordDisk35` from the pieces of `N35_3FinDefs`
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib IGBlueprint.Lib.N20_2

theorem ratTime35 (τ : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ℚ≥0, (q:ℝ≥0) ≤ τ ∧ (τ:ℝ)-δ ≤ ((q:ℝ≥0):ℝ) := by
  by_cases h : (τ:ℝ) ≤ δ
  · exact ⟨0, by simp, by simp [h]⟩
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (τ:ℝ)-δ < τ by linarith)
  have hq : 0 ≤ q := by
    have : (0:ℝ) ≤ (q:ℝ) := by linarith
    exact_mod_cast this
  have e : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = (q:ℝ) := by
    have : ((q.toNNRat : ℚ≥0) : ℚ) = q := Rat.coe_toNNRat q hq
    change ((q.toNNRat : ℚ≥0) : ℝ) = (q:ℝ)
    rw [← Rat.cast_nnratCast, this]
  refine ⟨q.toNNRat, ?_, by rw [e]; exact h1.le⟩
  rw [← NNReal.coe_le_coe, e]
  exact h2.le

/-- `hullSmall35`, uniformly up to a time. -/
theorem hullUnif35 (W : Angle) (hW : Continuous W) (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ q1 q2 : ℝ≥0, q1 ≤ q2 → q2 ≤ T → (q2:ℝ) - q1 ≤ d →
      ∀ y ∈ radialDomain W q1, y ∉ radialDomain W q2 → ‖radialMap W q1 y - cis (W q1)‖ < ε := by
  choose δ hδ H using fun t : ℝ≥0 => hullSmall35 W hW t ε hε
  obtain ⟨e, he, hb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc (a := (0:ℝ≥0)) (b := T)) (c := fun t : ℝ≥0 => Metric.ball t (δ t))
    (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hδ x)⟩)
  refine ⟨e/2, half_pos he, fun q1 q2 h12 h2T hd => ?_⟩
  obtain ⟨t, ht⟩ := hb q1 ⟨bot_le, h12.trans h2T⟩
  have h12r : (q1:ℝ) ≤ q2 := NNReal.coe_le_coe.2 h12
  have m1 := ht (Metric.mem_ball_self he)
  have m2 : q2 ∈ Metric.ball q1 e := by
    rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have m2' := ht m2
  rw [Metric.mem_ball, NNReal.dist_eq, abs_lt] at m1 m2'
  exact H t q1 q2 h12 (by linarith [m1.1]) (by linarith [m2'.2])

/-- The cap piece, from the order of the cuts and one short step. -/
theorem capFollow35_of (hCO : CutOrder35) (hST : Step35) (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (v u : ℂ) (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v)
    (hiv : interiorGraph K w v) (hiu : interiorGraph K w u)
    (q : ℝ≥0) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᵐ h ∂w.field K, let r := radialTarget K w v h
      (u-v)/(u-star v) ∈ r.dom q → ρ < ‖r.g q ((u-v)/(u-star v)) - cis (r.W q)‖ →
      ∀ τ q' : ℝ≥0, q ≤ τ → τ ≤ q' →
        (∀ z ∈ r.dom q, z ∉ r.dom q' → ‖r.g q z - cis (r.W q)‖ < ρ) →
        ∀ s ∈ unitInterval, (interiorTarget K w u h).part 0 s = radialCut35 r v τ →
          ∃ s' ∈ unitInterval, s ≤ s' ∧
            (interiorTarget K w u h).part 0 s' = radialCut35 r v q' := by
  have hstep := ae_all_iff.2 fun p : ℚ≥0 => hST K w hK hw v u hv hu hne hiv hiu p
  filter_upwards [hstep, driver35 K w hK v hv hiv, hiv.2.2.2.2.2] with h hs hd hr
  intro r hzq hfar τ q' hqτ hτq' hsmall s hsI he
  have hz' : (u-v)/(u-star v) ∈ radialDomain r.W q' := by
    by_contra hn
    exact lt_asymm hfar (hsmall _ hzq hn)
  obtain ⟨Y, hY⟩ := hz'
  have hg : ∀ t ≤ q', r.g t ((u-v)/(u-star v)) = Y t := fun t ht =>
    radialMap_eq (diskSol_restrict ht hY)
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 q'.coe_nonneg⟩
    (continuousOn_const.sub (diskSol_continuousOn hY).norm :
      ContinuousOn (fun t => 1 - ‖Y t‖) (Icc 0 (q':ℝ)))
  obtain ⟨m, hme⟩ : ∃ m : ℝ, m = 1 - ‖Y x‖ := ⟨_, rfl⟩
  have hm : 0 < m := by
    have : ‖Y x‖ < 1 := mem_ball_zero_iff.1 (show Y x ∈ Metric.ball (0:ℂ) 1 from hY.2.1 hx)
    linarith
  obtain ⟨d, hd0, hunif⟩ := hullUnif35 r.W hd.1 q' (m/100) (by linarith)
  obtain ⟨e, hee⟩ : ∃ e : ℝ≥0, e = (d/2).toNNReal := ⟨_, rfl⟩
  have her : (e:ℝ) = d/2 := by rw [hee, Real.coe_toNNReal _ (half_pos hd0).le]
  have walk : ∀ n : ℕ, ∃ sn ∈ unitInterval, s ≤ sn ∧
      (interiorTarget K w u h).part 0 sn = radialCut35 r v (min q' (τ + n * e)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨s, hsI, le_rfl, ?_⟩
      rw [Nat.cast_zero, zero_mul, add_zero, min_eq_right hτq']
      exact he
    | succ n ih =>
      obtain ⟨sn, hsn, hssn, hpart⟩ := ih
      obtain ⟨t, hte⟩ : ∃ t : ℝ≥0, t = min q' (τ + n * e) := ⟨_, rfl⟩
      obtain ⟨t', ht'e⟩ : ∃ t' : ℝ≥0, t' = min q' (τ + (n+1 : ℕ) * e) := ⟨_, rfl⟩
      rw [← hte] at hpart
      rw [← ht'e]
      have hn1 : τ + ((n+1 : ℕ) : ℝ≥0) * e = (τ + n * e) + e := by
        push_cast; ring
      have htt' : t ≤ t' := by
        rw [hte, ht'e, hn1]; exact min_le_min le_rfl le_self_add
      have ht'q : t' ≤ q' := ht'e ▸ min_le_left _ _
      have ht'e2 : t' ≤ t + e := by
        rw [hte, ht'e, hn1, ← min_add_add_right]
        exact min_le_min le_self_add le_rfl
      obtain ⟨p, hpt, hpd⟩ := ratTime35 t (d/4) (by linarith)
      have hpq : (p:ℝ≥0) ≤ q' := hpt.trans (htt'.trans ht'q)
      have ord := hCO r hr v hv _ t sn hsn hpart
      obtain ⟨s0, hs0, hp0⟩ := ord.1 p hpt
      have hs0I : s0 ∈ unitInterval := ⟨hs0.1, hs0.2.trans hsn.2⟩
      have hzp : (u-v)/(u-star v) ∈ r.dom p :=
        radialDomain_anti hpq (show (u-v)/(u-star v) ∈ radialDomain r.W q' from ⟨Y, hY⟩)
      have hcap : ∀ y ∈ r.dom p, y ∉ r.dom t' →
          ‖r.g p y - cis (r.W p)‖ < (1 - ‖r.g p ((u-v)/(u-star v))‖)/100 := by
        intro y hy hy'
        have h1 : ((t':ℝ≥0):ℝ) - ((p:ℝ≥0):ℝ) ≤ d := by
          have := NNReal.coe_le_coe.2 ht'e2
          rw [NNReal.coe_add, her] at this
          linarith
        have h2 := hunif p t' (hpt.trans htt') ht'q h1 y hy hy'
        have h3 : m ≤ 1 - ‖Y ((p:ℝ≥0):ℝ)‖ :=
          hme ▸ hmin ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 hpq⟩
        rw [hg p hpq]
        exact h2.trans_le (by linarith)
      obtain ⟨s1, hs1, _, hp1⟩ := hs p hzp s0 hs0I hp0 t' (hpt.trans htt') hcap
      obtain ⟨s2, hs2, hp2⟩ := ord.2 t' s1 htt' hs1 hp1
      exact ⟨s2, ⟨hsn.1.trans hs2.1, hs2.2⟩, hssn.trans hs2.1, hp2⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (((q':ℝ) - τ) / (d/2))
  obtain ⟨sn, hsn, hssn, hpart⟩ := walk n
  have hfin : min q' (τ + n * e) = q' := by
    apply min_eq_left
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, her]
    rw [div_le_iff₀ (half_pos hd0)] at hn
    linarith
  rw [hfin] at hpart
  exact ⟨sn, hsn, hssn, hpart⟩

/-- Two branches to interior targets. -/
theorem diskDisk35_of (hCF : CapFollow35) : DiskDisk35 := by
  intro K w hK hw v u hv hu hne hiv hiu
  have hcap : ∀ᵐ h ∂w.field K, ∀ (q : ℚ≥0) (ρ : ℚ), (0:ℝ) < ρ → (ρ:ℝ) < 1 →
      let r := radialTarget K w v h
      (u-v)/(u-star v) ∈ r.dom q → (ρ:ℝ) < ‖r.g q ((u-v)/(u-star v)) - cis (r.W q)‖ →
      ∀ τ q' : ℝ≥0, (q:ℝ≥0) ≤ τ → τ ≤ q' →
        (∀ z ∈ r.dom q, z ∉ r.dom q' → ‖r.g q z - cis (r.W q)‖ < ρ) →
        ∀ s ∈ unitInterval, (interiorTarget K w u h).part 0 s = radialCut35 r v τ →
          ∃ s' ∈ unitInterval, s ≤ s' ∧
            (interiorTarget K w u h).part 0 s' = radialCut35 r v q' := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun ρ => ?_
    by_cases hρ : (0:ℝ) < ρ ∧ (ρ:ℝ) < 1
    · filter_upwards [hCF K w hK hw v u hv hu hne hiv hiu q ρ hρ.1 hρ.2] with h hh
      exact fun _ _ => hh
    · exact ae_of_all _ fun h h1 h2 => (hρ ⟨h1, h2⟩).elim
  filter_upwards [hcap, driver35 K w hK v hv hiv, driver35 K w hK u hu hiu,
    hiv.2.2.2.2.2, hiu.2.2.2.2.2] with h hc hdv hdu hrv hru
  have ha : (interiorTarget K w v h).start = pt 0 := start35 K w v hv _ hrv hdv.2
  have hb : (interiorTarget K w u h).start = pt 0 := start35 K w u hu _ hru hdu.2
  refine ⟨ha.trans hb.symm, fun t ht s hs he hav => ?_⟩
  obtain ⟨τ, hτ, hζ⟩ := cutParam35 _ hrv v u hv hu hne t ht hav
  obtain ⟨c, hc0, δ₁, hδ₁, H1⟩ := clearance35 _ hdv.1 τ _ hζ
  have hc' : 0 < min c 1 := lt_min hc0 one_pos
  obtain ⟨δ₂, hδ₂, H2⟩ := hullSmall35 _ hdv.1 τ (min c 1/2) (by linarith)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have m1 := min_le_left δ₁ δ₂
  have m2 := min_le_right δ₁ δ₂
  obtain ⟨q, hqτ, hqδ⟩ := ratTime35 τ _ hδ
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show min c 1/2 < min c 1 by linarith)
  set q' : ℝ≥0 := τ + (min δ₁ δ₂).toNNReal with hq'
  have hττ : τ < q' := lt_add_of_pos_right τ (Real.toNNReal_pos.2 hδ)
  have hq'v : (q':ℝ) = τ + min δ₁ δ₂ := by
    rw [hq', NNReal.coe_add, Real.coe_toNNReal _ hδ.le]
  have hqτ' : (((q:ℝ≥0)):ℝ) ≤ τ := NNReal.coe_le_coe.2 hqτ
  have H1q := H1 q (by linarith)
  have hcl : (ρ:ℝ) < ‖radialMap (radialTarget K w v h).W q ((u-v)/(u-star v))
      - cis ((radialTarget K w v h).W q)‖ :=
    hρ2.trans_le ((min_le_left c 1).trans H1q.2)
  have hsmall := fun z hz hz' => (H2 q q' (hqτ.trans hττ.le) (by linarith) (by linarith) z hz hz').trans
    hρ1
  obtain ⟨s', hs', hss, hbq⟩ := hc q ρ (by linarith) (hρ2.trans_le (min_le_right c 1))
    H1q.1 hcl τ q' hqτ hττ.le hsmall s hs (he.symm.trans hτ)
  obtain ⟨hnecut, t', ht', haq⟩ := cutExtend35 _ hrv v hv τ q' hττ t ht hτ
  refine ⟨t', ht', s', ⟨lt_of_le_of_ne hss ?_, hs'.2⟩, haq.trans hbq.symm⟩
  intro hsame
  subst hsame
  exact hnecut (hbq.symm.trans (he.symm.trans hτ))

/-- The chordal branch and a branch to an interior target. -/
theorem chordDisk35_of (hCP : CutParamPole35) (hCL : ClearancePole35) (hCF : ChordCapFollow35) : ChordDisk35 := by
  intro K w hK hw hg u hu hi
  have hcap : ∀ᵐ h ∂w.field K, ∀ (q : ℚ≥0) (ρ η : ℚ), (0:ℝ) < ρ → (ρ:ℝ) < 1 → (0:ℝ) < η →
      let r := radialTarget K w u h
      (∀ z ∈ Metric.ball (1:ℂ) η ∩ D, z ∈ r.dom q ∧ (ρ:ℝ) < ‖r.g q z - cis (r.W q)‖) →
      ∀ τ q' : ℝ≥0, (q:ℝ≥0) ≤ τ → τ ≤ q' →
        (∀ z ∈ r.dom q, z ∉ r.dom q' → ‖r.g q z - cis (r.W q)‖ < ρ) →
        ∀ t ∈ unitInterval, (graphPath K w h).part 0 t = radialCut35 r u τ →
          ∃ t' ∈ unitInterval, t ≤ t' ∧
            (graphPath K w h).part 0 t' = radialCut35 r u q' := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun ρ => ae_all_iff.2 fun η => ?_
    by_cases hc : (0:ℝ) < ρ ∧ (ρ:ℝ) < 1 ∧ (0:ℝ) < η
    · filter_upwards [hCF K w hK hw hg u hu hi q ρ η hc.1 hc.2.1 hc.2.2] with h hh
      exact fun _ _ _ => hh
    · exact ae_of_all _ fun h h1 h2 h3 => (hc ⟨h1, h2, h3⟩).elim
  have hstart : ∀ᵐ h ∂w.field K, (graphPath K w h).start = pt 0 := by
    have hp : ∀ᵐ p ∂paired K w, (graphPath K w p.2).start = pt 0 := by
      filter_upwards [hg.2, IGBlueprint.Lib.N37_3.ae_paired_geom (show 0 < K by linarith) hw.1]
        with p h1 h2
      rw [h1]; exact h2.1
    rw [← IGBlueprint.Lib.N37_3.paired_snd (show 0 < K by linarith) hw.1]
    exact (ae_map_iff measurable_snd.aemeasurable
      ((IGBlueprint.Lib.N4_3Start.measurableSet_start (pt 0)).preimage hg.1)).2 hp
  have hseed : cis (w.circular K u).w ≠ 1 := by
    have hu' : 0 < u.im := hu
    have e : (w.circular K u).w = 2*u.arg := by
      change 2*(u-(0:ℝ)).arg = 2*u.arg
      simp
    have h0 : 0 ≤ u.arg := Complex.arg_nonneg_iff.2 hu'.le
    have h1 : u.arg ≠ 0 := fun h => hu'.ne' (Complex.arg_eq_zero_iff.1 h).2
    have h2 : u.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr hu'.ne')
    have h3 : 0 < u.arg := lt_of_le_of_ne h0 h1.symm
    rw [e, cis, Ne, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    have hr := congrArg Complex.im hn
    simp at hr
    have hn0 : (0:ℝ) < n := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (show (0:ℝ) ≤ 2*π by positivity)
      linarith
    have hn1 : (n:ℝ) < 1 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.1 hc) (show (0:ℝ) ≤ 2*π by positivity)
      linarith
    have a : (0:ℤ) < n := by exact_mod_cast hn0
    have b : n < (1:ℤ) := by exact_mod_cast hn1
    omega
  filter_upwards [hcap, hstart, driver35 K w hK u hu hi, hi.2.2.2.2.2] with h hc ha hd hr
  have hb : (interiorTarget K w u h).start = pt 0 := start35 K w u hu _ hr hd.2
  refine ⟨ha.trans hb.symm, fun t ht s hs he hav => ?_⟩
  have hav' : availableTogether half pole (pt u) (interiorTarget K w u h) s := by
    unfold availableTogether at hav ⊢
    rw [← he]
    exact hav
  obtain ⟨τ, hτ, η, hη, hdom⟩ := hCP _ hr u hu s hs hav'
  obtain ⟨c, hc0, η', hη', δ₁, hδ₁, H1⟩ :=
    hCL _ hd.1 (by rw [hd.2]; exact hseed) τ η hη hdom
  have hc' : 0 < min c 1 := lt_min hc0 one_pos
  obtain ⟨δ₂, hδ₂, H2⟩ := hullSmall35 _ hd.1 τ (min c 1/2) (by linarith)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have m1 := min_le_left δ₁ δ₂
  have m2 := min_le_right δ₁ δ₂
  obtain ⟨q, hqτ, hqδ⟩ := ratTime35 τ _ hδ
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show min c 1/2 < min c 1 by linarith)
  obtain ⟨η₀, hη₀, hη₁⟩ := exists_rat_btwn hη'
  set q' : ℝ≥0 := τ + (min δ₁ δ₂).toNNReal with hq'
  have hττ : τ < q' := lt_add_of_pos_right τ (Real.toNNReal_pos.2 hδ)
  have hq'v : (q':ℝ) = τ + min δ₁ δ₂ := by
    rw [hq', NNReal.coe_add, Real.coe_toNNReal _ hδ.le]
  have hqτ' : (((q:ℝ≥0)):ℝ) ≤ τ := NNReal.coe_le_coe.2 hqτ
  have hcl : ∀ z ∈ Metric.ball (1:ℂ) η₀ ∩ D, z ∈ (radialTarget K w u h).dom q ∧
      (ρ:ℝ) < ‖(radialTarget K w u h).g q z - cis ((radialTarget K w u h).W q)‖ := by
    intro z hz
    have H := H1 q (by linarith) z ⟨Metric.ball_subset_ball hη₁.le hz.1, hz.2⟩
    exact ⟨H.1, hρ2.trans_le ((min_le_left c 1).trans H.2)⟩
  have hsmall := fun z hz hz' => (H2 q q' (hqτ.trans hττ.le) (by linarith) (by linarith) z hz hz').trans
    hρ1
  obtain ⟨hnecut, s', hs', hbq⟩ := cutExtend35 _ hr u hu τ q' hττ s hs hτ
  obtain ⟨t', ht', htt, haq⟩ := hc q ρ η₀ (by linarith) (hρ2.trans_le (min_le_right c 1)) hη₀
    hcl τ q' hqτ hττ.le hsmall t ht (he.trans hτ)
  refine ⟨t', ⟨lt_of_le_of_ne htt ?_, ht'.2⟩, s', hs', haq.trans hbq.symm⟩
  intro hsame
  subst hsame
  exact hnecut (haq.symm.trans (he.trans hτ))

end IGBlueprint.Lib.N35_3
