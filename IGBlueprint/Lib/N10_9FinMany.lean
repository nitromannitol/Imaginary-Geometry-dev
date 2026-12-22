import IGBlueprint.Lib.N10_9FinProd

/-!
# Node 10.9: the product over the sites

`prod_step`: one more site costs one factor. `prod_bound`: joint badness of all sites.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6PrefixStop
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N10_8Fin (Full Wc tr ae_full hit_spec high_mono low_mono high_not_low τ τ_ES τ_lt same_cut
  measurable_τ step_bound lo up lo_gt up_nonneg low_mem open_low zp_zp)
open IGBlueprint.Lib.N4_6ClosedHit (closedHit closedHit_valid)

variable {k l r : ℝ} {w : Word}

/-- The returns that a crosscut at the levels of the window excludes. -/
def NC (h A₁ g : ℝ) : Set Tr := Rt (h + A₁) g ∪ Rt (h - A₁) g

theorem isOpen_NC (h A₁ g : ℝ) : IsOpen (NC h A₁ g) := (isOpen_Rt _ _).union (isOpen_Rt _ _)

/-- **One more site.** -/
theorem prod_step (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ {P : Side → Prop} {w : Word}, Wcl k l r P w → ∀ {Φ : SphereMap} {N : ℕ} {γ : ℕ → Fin 3 → ℝ → Sph}
      {b : ℕ → Fin 3 → Side → ℝ} {h : ℕ → ℝ} {A₁ A₂ g β : ℝ} {O : ℕ → Set Tr} {θ : ℝ≥0∞},
      Tri Φ N γ b h A₁ A₂ g → 0 < A₁ → A₁ + g ≤ A₂ → 0 ≤ β → β + 3 / 2 ≤ g → (∀ i, IsOpen (O i)) →
      (∀ i < N, ∀ κ, ∀ᵐ a ∂stageLaw k w, FreeRoute Φ (a.path.through (tr (γ i κ)))
        {z | high (h i + lv A₁ A₂ κ - β - 1/2) z}) →
      (∀ i < N, Win k l r P Φ (h i - A₂ + g) (O i) (NC (h i) A₁ g) θ) →
      ∀ m < N, stageLaw k w {a | a ∈ Gd ∧ ∀ i < m + 1, Bad Φ (γ i) (h i) A₁ A₂ g (O i) a} ≤
        (θ + 2 * ENNReal.ofReal (K * Real.exp (-c * (g - β - 1/2)))) *
          stageLaw k w {a | a ∈ Gd ∧ ∀ i < m, Bad Φ (γ i) (h i) A₁ A₂ g (O i) a} := by
  obtain ⟨K, c, hK, hc, hstep⟩ := step_bound hk (lo_gt hl hr) (up_nonneg (l := l) (r := r))
  refine ⟨K, c, hK, hc, fun {P w} hw {Φ N γ b h A₁ A₂ g β O θ} hT hA₁ hA₂ hβ hg hO hrt hwin m hm => ?_⟩
  have hok := single_ok hk.1 hl hr hw.1
  have hleg := hok.legal
  have hg0 : 0 < g := by linarith
  have hcl : ∀ i < N, ∀ κ, IsClosed (tr (γ i κ)) := fun i hi κ => (hT.wc i hi κ).closed
  have hz : ∀ i < N, ∀ κ, pt 0 ∉ tr (γ i κ) := fun i hi κ => (hT.wc i hi κ).ne_zero
  have hmc : ∀ i < m, ∀ κ, IsClosed (tr (γ i κ)) := fun i hi κ => hcl i (hi.trans hm) κ
  have hmz : ∀ i < m, ∀ κ, pt 0 ∉ tr (γ i κ) := fun i hi κ => hz i (hi.trans hm) κ
  have hlvl : ∀ κ, -A₂ ≤ lv A₁ A₂ κ := by
    intro κ; fin_cases κ <;> simp [lv] <;> linarith
  set μ := stageLaw k w with hμ
  set B : ℕ → Set Stage := fun m => {a | a ∈ Gd ∧ ∀ i < m, Bad Φ (γ i) (h i) A₁ A₂ g (O i) a} with hB
  set η : ℝ≥0∞ := ENNReal.ofReal (K * Real.exp (-c * (g - β - 1/2))) with hη
  -- the earlier sites are read off each cut of the new site
  set E : Fin 3 → Set Stage := fun κ => Ev Φ γ h A₁ A₂ g O m (τ (tr (γ m κ))) with hE
  have hEm : ∀ κ, MeasurableSet (E κ) := fun κ => measurableSet_ev hmc (measurable_τ (hcl m hm κ))
  have hEB : ∀ κ, E κ ⊆ B m := fun κ a ha => ⟨ha.1, fun i hi => (ha.2 i hi).1⟩
  have hEQ : ∀ κ, ∀ᵐ a ∂μ, a ∈ ES (closedHit (tr (γ m κ))) → (a ∈ E κ ↔
      ∃ a', Full w a' ∧ a' ∈ ES (closedHit (tr (γ m κ))) ∧
        cutM (closedHit (tr (γ m κ))) a' = cutM (closedHit (tr (γ m κ))) a ∧ a' ∈ E κ) := fun κ => by
    filter_upwards [ae_full hk hleg] with a ha haE
    refine ⟨fun h => ⟨a, ha, haE, rfl, h⟩, ?_⟩
    rintro ⟨a', ha', haE', hcc, h⟩
    exact ev_cut hmc hmz (hcl m hm κ) ha' ha haE' haE hcc h
  -- the levels at the cuts of the new site
  have hpast : ∀ a, Full w a → a ∈ B m → ∀ κ, a ∈ ES (closedHit (tr (γ m κ))) → a ∈ E κ := by
    intro a ha hab κ hES
    obtain ⟨hT0, -, hTm⟩ := hit_spec (hcl m hm κ) (hz m hm κ) hES
    refine ⟨ha.gd, fun i hi => ⟨hab.2 i hi, ?_⟩⟩
    rw [τ_ES (hcl m hm κ) hES]
    have h1 := hT.inc i m hi hm
    have h2 := hlvl κ
    have h3 : lv A₁ A₂ 2 = A₁ := rfl
    exact after_of_high hT.zp (hmc i hi 2) (hmz i hi 2) (hT.lev i (hi.trans hm) 2) (by linarith) ha
      ((hab.2 i hi).1 2).2 hT0 (N10_8Fin.not_low_high (ℓ' := h m + lv A₁ A₂ κ) (by rw [h3]; linarith)
        (hT.lev m hm κ _ hTm).2)
  -- late returns
  have hlate : ∀ κ, μ {a | a ∈ ES (closedHit (tr (γ m κ))) ∧ a ∈ E κ ∧ ∃ t : ℝ≥0,
      Tm (closedHit (tr (γ m κ))) a < t ∧ low (h m + lv A₁ A₂ κ - g) (Φ (pt (a.η t)))} ≤ η * μ (B m) := fun κ => by
    obtain ⟨Ol, hOl, hOl'⟩ := open_low hT.zp.cont (h m + lv A₁ A₂ κ - g)
    have h1 := hstep hleg hok.low hok.abs hT.zp (hT.wc m hm κ) (h := h m + lv A₁ A₂ κ - β - 1/2)
      (L := g - β - 1/2) (by linarith) (hrt m hm κ) hOl
      (fun p hp hpO => by
        rw [show h m + lv A₁ A₂ κ - β - 1/2 - (g - β - 1/2) = h m + lv A₁ A₂ κ - g by ring]
        exact low_mem ((hOl' p hp).1 hpO)) (hEm κ) (Q := fun x => ∃ a', Full w a' ∧
          a' ∈ ES (closedHit (tr (γ m κ))) ∧ cutM (closedHit (tr (γ m κ))) a' = x ∧ a' ∈ E κ) (hEQ κ)
    refine (measure_mono_ae ?_).trans (h1.trans (mul_le_mul' le_rfl
      (measure_mono (inter_subset_right.trans (hEB κ)))))
    filter_upwards [ae_full hk hleg] with a ha
    rintro ⟨h2, h3, t, h4, h5⟩
    exact ⟨h2, h3, t, h4, ha.lt t, (hOl' _ (eta_mem ha t)).2 h5⟩
  -- the window
  set ℓ := h m - A₂ + g with hℓ
  set E' := E 0 ∩ (Gd \ {a | a ∈ Gd ∧ Oc 0 (τ (tr (γ m 0)) a) (pl Φ (hi (h m + lv A₁ A₂ 0 + g))) a}) with hE'
  have hEm' : MeasurableSet E' := (hEm 0).inter (measurableSet_Gd.diff
    (measurableSet_oc measurable_const (measurable_τ (hcl m hm 0)) (isOpen_pl _ _)))
  have hwind : μ {a | a ∈ ES (closedHit (tr (γ m 0))) ∧ a ∈ E' ∧ Oc (Tm (closedHit (tr (γ m 0))) a) ⊤ (pl Φ (O m)) a ∧
      ¬ Oc (Tm (closedHit (tr (γ m 0))) a) ⊤ (pl Φ (NC (h m) A₁ g)) a} ≤ θ * μ (B m) := by
    refine (restart_pat hk hleg (hT.wc m hm 0) (isOpen_pl _ _) (isOpen_pl _ _) hEm' (Q := fun x =>
      ∃ a', Full w a' ∧ a' ∈ ES (closedHit (tr (γ m 0))) ∧ cutM (closedHit (tr (γ m 0))) a' = x ∧ a' ∈ E') ?_
      (e := θ) ?_).trans (mul_le_mul' le_rfl (measure_mono (inter_subset_right.trans
        (inter_subset_left.trans (hEB 0)))))
    · filter_upwards [ae_full hk hleg] with a ha haE
      refine ⟨fun h => ⟨a, ha, haE, rfl, h⟩, ?_⟩
      rintro ⟨a', ha', haE', hcc, h1, h2⟩
      refine ⟨ev_cut hmc hmz (hcl m hm 0) ha' ha haE' haE hcc h1, ha.gd, fun hn => h2.2 ⟨ha'.gd, ?_⟩⟩
      obtain ⟨e1, e2⟩ := same_cut (hcl m hm 0) ha' ha haE' haE hcc
      have h3 := hn.2
      rw [← e1] at h3
      exact oc_congr (fun s hs => (e2 s hs).symm) h3
    · have hfree : ∀ s, P s → ∀ᵐ a ∂μ, ∀ x : ℝ, 0 < x → realPt (s.sign * x) ∉ a.path.trace := fun s hs =>
        ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hleg.1) (free_ray hk hl hr hw.1 (hw.2 s hs))
      have hfree' : ∀ᵐ a ∂μ, ∀ s, P s → ∀ x : ℝ, 0 < x → realPt (s.sign * x) ∉ a.path.trace := by
        have h1 : ∀ s, ∀ᵐ a ∂μ, P s → ∀ x : ℝ, 0 < x → realPt (s.sign * x) ∉ a.path.trace := fun s => by
          by_cases hs : P s
          · exact (hfree s hs).mono fun a h _ => h
          · exact .of_forall fun a h => absurd h hs
        filter_upwards [h1 .left, h1 .right] with a h1 h2
        rintro (_ | _); exacts [h1, h2]
      filter_upwards [ae_full hk hleg, hfree'] with a ha hfr haE haE'
      obtain ⟨hT0, hlt, hTm⟩ := hit_spec (hcl m hm 0) (hz m hm 0) haE
      set T := Tm (closedHit (tr (γ m 0))) a with hTd
      have hlow : ∀ s ≤ T, ¬ high ℓ (Φ (pt (a.η s))) := by
        intro s hs hh
        rcases eq_or_ne s 0 with rfl | hs0
        · have h1 : a.η 0 = 0 := ha.facts.gen.1.1
          rw [h1] at hh
          exact high_not_low (high_mono (by linarith) hh) (hT.zero m hm)
        · have h1 := after_of_high hT.zp (hcl m hm 0) (hz m hm 0) (hT.lev m hm 0) (ℓ' := h m + lv A₁ A₂ 0 + g)
            (by linarith) ha (fun hn => haE'.2.2 ⟨ha.gd, hn⟩) (pos_iff_ne_zero.2 hs0) hh
          rw [τ_ES (hcl m hm 0) haE] at h1
          exact absurd (ENNReal.coe_lt_coe.1 h1) (not_lt.2 hs)
      obtain ⟨hZ, -⟩ := zp_stage (Gd.gst haE.1) hT0 (ha.lt _)
      have hΨ : Zp (Φ ∘ a.zipChart T) := zp_zp hT.zp hZ
      have hbnk : Bnk Φ (Φ ∘ a.zipChart T) P ℓ := ⟨hΨ, fun s q hq hh => bank_sub ha hT0 hlow s hq hh,
        fun s hs q hq hh => bank_sup ha hT0 hlow (hfr s hs) hq hh⟩
      have hword : Wcl k l r P (a.reword w T) := by
        rw [N8_2Fin.reword_lt ha.facts (ha.lt _)]
        exact hw.cut hk ⟨contRD (Gd.gst haE.1), zeroRD (Gd.gst haE.1), by exact_mod_cast hT0⟩
      refine le_trans (measure_mono ?_) (hwin m hm _ hword _ hbnk)
      rintro c ⟨hc, h1, h2⟩
      have key : ∀ {O : Set Tr}, IsOpen O →
          (Occ (a.zipChart T ∘ c.rep) (pl Φ O) ↔ Occ ((Φ ∘ a.zipChart T) ∘ c.rep) O) := fun hO =>
        exists_congr fun s => exists_congr fun u => exists_congr fun t => and_congr_right fun _ =>
          and_congr_right fun _ => mem_pl hT.zp.cont hO (hZ.maps (rep_mem hc s)) (hZ.maps (rep_mem hc u))
            (hZ.maps (rep_mem hc t))
      exact ⟨hc, (key (hO m)).1 h1, fun h3 => h2 ((key (isOpen_NC _ _ _)).2 h3)⟩
  -- the cover
  have hcov : ∀ᵐ a ∂μ, a ∈ B (m + 1) → a ∈ {a | a ∈ ES (closedHit (tr (γ m 0))) ∧ a ∈ E' ∧
      Oc (Tm (closedHit (tr (γ m 0))) a) ⊤ (pl Φ (O m)) a ∧
        ¬ Oc (Tm (closedHit (tr (γ m 0))) a) ⊤ (pl Φ (NC (h m) A₁ g)) a} ∪
      ({a | a ∈ ES (closedHit (tr (γ m 1))) ∧ a ∈ E 1 ∧ ∃ t : ℝ≥0,
        Tm (closedHit (tr (γ m 1))) a < t ∧ low (h m + lv A₁ A₂ 1 - g) (Φ (pt (a.η t)))} ∪
      {a | a ∈ ES (closedHit (tr (γ m 2))) ∧ a ∈ E 2 ∧ ∃ t : ℝ≥0,
        Tm (closedHit (tr (γ m 2))) a < t ∧ low (h m + lv A₁ A₂ 2 - g) (Φ (pt (a.η t)))}) := by
    filter_upwards [ae_full hk hleg] with a ha hab
    have hab' : a ∈ B m := ⟨hab.1, fun i hi => hab.2 i (by omega)⟩
    obtain ⟨h1, h2⟩ := hab.2 m (by omega)
    obtain ⟨s, u, t, hs, hsu, hut, htT, hpat⟩ := h2
    have hE0 : a ∈ ES (closedHit (tr (γ m 0))) := ES_of_lt_top ha.gd (hs.trans ENNReal.coe_lt_top)
    have hτ0 := τ_ES (hcl m hm 0) hE0
    have late : ∀ κ, ∀ s t : ℝ≥0, 0 < s → s ≤ t → high (h m + lv A₁ A₂ κ + g) (Φ (pt (a.η s))) →
        low (h m + lv A₁ A₂ κ - g) (Φ (pt (a.η t))) → a ∈ ES (closedHit (tr (γ m κ))) ∧ a ∈ E κ ∧
          ∃ t : ℝ≥0, Tm (closedHit (tr (γ m κ))) a < t ∧ low (h m + lv A₁ A₂ κ - g) (Φ (pt (a.η t))) := by
      intro κ s t hs0 hst hh hlo
      have h3 := after_of_high hT.zp (hcl m hm κ) (hz m hm κ) (hT.lev m hm κ) (by linarith) ha (h1 κ).2 hs0 hh
      have h4 : a ∈ ES (closedHit (tr (γ m κ))) := ES_of_lt_top ha.gd (h3.trans ENNReal.coe_lt_top)
      rw [τ_ES (hcl m hm κ) h4] at h3
      exact ⟨h4, hpast a ha hab' κ h4, t, (ENNReal.coe_lt_coe.1 h3).trans_le hst, hlo⟩
    by_cases hnc : Oc (Tm (closedHit (tr (γ m 0))) a) ⊤ (pl Φ (NC (h m) A₁ g)) a
    · right
      obtain ⟨s', u', t', hs', hsu', hut', -, hpat'⟩ := hnc
      have hs0 : 0 < s' := lt_of_le_of_lt zero_le (ENNReal.coe_lt_coe.1 hs')
      rcases (mem_pl hT.zp.cont (isOpen_NC _ _ _) (eta_mem ha _) (eta_mem ha _) (eta_mem ha _)).1 hpat' with h3 | h3
      · exact Or.inr (late 2 s' t' hs0 (hsu'.trans hut') h3.1 h3.2)
      · refine Or.inl (late 1 s' t' hs0 (hsu'.trans hut') ?_ ?_)
        · have := h3.1; rwa [sub_eq_add_neg] at this
        · have := h3.2; rwa [sub_eq_add_neg (h m) A₁] at this
    · refine Or.inl ⟨hE0, ⟨hpast a ha hab' 0 hE0, ha.gd, fun hn => (h1 0).2 hn.2⟩, ?_, hnc⟩
      exact ⟨s, u, t, by rw [← hτ0]; exact hs, hsu, hut, ENNReal.coe_lt_top, hpat⟩
  calc μ (B (m + 1)) ≤ θ * μ (B m) + (η * μ (B m) + η * μ (B m)) :=
        (measure_mono_ae hcov).trans ((measure_union_le _ _).trans (add_le_add hwind
          ((measure_union_le _ _).trans (add_le_add (hlate 1) (hlate 2)))))
    _ = (θ + 2 * η) * μ (B m) := by ring

/-- **All sites are bad.** -/
theorem prod_bound (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ {P : Side → Prop} {w : Word}, Wcl k l r P w → ∀ {Φ : SphereMap} {N : ℕ} {γ : ℕ → Fin 3 → ℝ → Sph}
      {b : ℕ → Fin 3 → Side → ℝ} {h : ℕ → ℝ} {A₁ A₂ g β : ℝ} {O : ℕ → Set Tr} {θ : ℝ≥0∞},
      Tri Φ N γ b h A₁ A₂ g → 0 < A₁ → A₁ + g ≤ A₂ → 0 ≤ β → β + 3 / 2 ≤ g → (∀ i, IsOpen (O i)) →
      (∀ i < N, ∀ κ, ∀ᵐ a ∂stageLaw k w, FreeRoute Φ (a.path.through (tr (γ i κ)))
        {z | high (h i + lv A₁ A₂ κ - β - 1/2) z}) →
      (∀ i < N, Win k l r P Φ (h i - A₂ + g) (O i) (NC (h i) A₁ g) θ) →
      stageLaw k w {a | a ∈ Gd ∧ ∀ i < N, Bad Φ (γ i) (h i) A₁ A₂ g (O i) a} ≤
        (θ + 2 * ENNReal.ofReal (K * Real.exp (-c * (g - β - 1/2)))) ^ N := by
  obtain ⟨K, c, hK, hc, H⟩ := prod_step hk hl hr
  refine ⟨K, c, hK, hc, fun {P w} hw {Φ N γ b h A₁ A₂ g β O θ} hT hA₁ hA₂ hβ hg hO hrt hwin => ?_⟩
  have := isProbabilityMeasure_stageLaw' hk.1 hw.1.1
  have key : ∀ m ≤ N, stageLaw k w {a | a ∈ Gd ∧ ∀ i < m, Bad Φ (γ i) (h i) A₁ A₂ g (O i) a} ≤
      (θ + 2 * ENNReal.ofReal (K * Real.exp (-c * (g - β - 1/2)))) ^ m := by
    intro m
    induction m with
    | zero => intro _; rw [pow_zero]; exact prob_le_one
    | succ m ih =>
      intro hm
      refine (H hw hT hA₁ hA₂ hβ hg hO hrt hwin m (by omega)).trans ?_
      rw [pow_succ, mul_comm]
      exact mul_le_mul' (ih (by omega)) le_rfl
  exact key N le_rfl

end IGBlueprint.Lib.N10_9Fin
