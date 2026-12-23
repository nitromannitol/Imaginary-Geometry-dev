import IGBlueprint.Lib.N52_1FinBoxA

/-!
# Node 56.8: small gate pairs at all fresh contacts

`GBox` is `N52_1Fin.Box` without a side: the pair is only valid, its height is in the range of the rule and is the difference of the
offsets up to periods. `fresh_gboxes`: at a fresh contact without a common past there are such boxes of every size, also at crossings.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N56_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N36_1Fin
open IGBlueprint.Lib.N52_1Fin (Rail lead_rail rail_track)

variable {k : ℝ} {T : GatePair → Set HField} {O : Window} {h : Fld O} {B : Set ℂ} {c c' : ℕ → Passage}
  {a b a' b' : Passage} {s t s₀ s₁ t₀ t₁ : ℝ}

/-- A gate pair in the box of size `δ` around the contact `(s, t)`. -/
def GBox (k : ℝ) (T : GatePair → Set HField) (a b : Passage) (s t δ : ℝ) : Prop :=
  ∃ (e : Side) (g : GatePair) (H' : HField) (C : GateChart) (O : Window) (s₀ s₁ t₀ t₁ : ℝ) (τ σ : ℝ → ℝ) (j : ℤ),
    g.valid k ∧ 0 < e.sign * (g.y - g.x) ∧ H' ∈ T g ∧ C.good O ∧ s - δ < s₀ ∧ s₀ < s ∧ s < s₁ ∧ s₁ < s + δ ∧
      t - δ < t₀ ∧ t₀ < t ∧ t < t₁ ∧ t₁ < t + δ ∧ Rail C a (g.first k H') τ s₀ s₁ ∧ Rail C b (g.second k H') σ t₀ t₁ ∧
      e.sign * g.height k ∈ Ioo (-Real.pi * chi k) (2 * lam k - Real.pi * chi k) ∧
      b.offset - a.offset + j * period k = g.height k

theorem GBox.mono {T T' : GatePair → Set HField} (hT : ∀ g, T g ⊆ T' g) {δ : ℝ} (h : GBox k T a b s t δ) :
    GBox k T' a b s t δ := by
  obtain ⟨e, g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, j, h1, h2, h3, h4⟩ := h
  exact ⟨e, g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, j, h1, h2, hT g h3, h4⟩

/-- Small gate pairs at a contact without a common past. -/
def GBoxRule (k : ℝ) (T : GatePair → Set HField) (a b : Passage) (s t : ℝ) : Prop :=
  ¬ a.sameIn b s t → ∀ δ > 0, GBox k T a b s t δ

/-- **The first hit of a receiver**, as in `N36_1Fin.gate_at`. -/
theorem first_hit (ca : ContinuousOn a.pos (Icc s₀ s₁)) (cb : ContinuousOn b.pos (Icc t₀ t₁))
    (ia : InjOn a.pos (Icc s₀ s₁)) (ib : InjOn b.pos (Icc t₀ t₁))
    (sep : ∀ u ∈ Icc s₀ s₁, a.pos u ≠ b.pos t₀) (sep' : ∀ u ∈ Icc t₀ t₁, a.pos s₀ ≠ b.pos u)
    (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) (hst : a.pos s = b.pos t) (hnr : ¬ Co a.pos (neg b.pos) s (-t)) :
    ∃ S ∈ Ioo s s₁, ∃ s' ∈ Ioo s₀ S, ∃ t' ∈ Ioc t₀ t,
      a.pos s' = b.pos t' ∧ ∀ r ∈ Ico t₀ t', ∀ u ∈ Icc s₀ S, a.pos u ≠ b.pos r := by
  -- first hits of longer and longer receivers, as in `rule_or_cross`
  have first : ∀ S ∈ Ioo s s₁, ∃ s' ∈ Ioc s₀ S, ∃ t' ∈ Ioc t₀ t, a.pos s' = b.pos t' ∧
      ∀ r ∈ Ico t₀ t', ∀ u ∈ Icc s₀ S, a.pos u ≠ b.pos r := by
    intro S hS
    have hS1 : Icc s₀ S ⊆ Icc s₀ s₁ := Icc_subset_Icc le_rfl hS.2.le
    have ht1 : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc le_rfl ht.2.le
    set Z : Set ℝ := {r | r ∈ Icc t₀ t ∧ b.pos r ∈ a.pos '' Icc s₀ S} with hZ
    have hZc : IsCompact Z := by
      have h1 : IsClosed (a.pos '' Icc s₀ S) := (isCompact_Icc.image_of_continuousOn (ca.mono hS1)).isClosed
      exact isCompact_Icc.of_isClosed_subset ((cb.mono ht1).preimage_isClosed_of_isClosed isClosed_Icc h1)
        inter_subset_left
    have htZ : t ∈ Z := ⟨⟨ht.1.le, le_rfl⟩, s, ⟨hs.1.le, hS.1.le⟩, hst⟩
    obtain ⟨⟨h1, s', h2, h3⟩, h4⟩ := (⟨hZc.sInf_mem ⟨t, htZ⟩, fun r hr => csInf_le hZc.bddBelow hr⟩ :
      sInf Z ∈ Z ∧ ∀ r ∈ Z, sInf Z ≤ r)
    refine ⟨s', ⟨lt_of_le_of_ne h2.1 ?_, h2.2⟩, sInf Z, ⟨lt_of_le_of_ne h1.1 ?_, h1.2⟩, h3, fun r hr u hu he => ?_⟩
    · rintro rfl; exact sep' _ (ht1 h1) h3
    · intro h5; rw [← h5] at h3; exact sep _ (hS1 h2) h3
    · exact absurd (h4 r ⟨⟨hr.1, hr.2.le.trans h1.2⟩, u, hu, he⟩) (not_le.2 hr.2)
  · by_contra! hcon
    refine hnr ?_
    set S₀ := (s + s₁) / 2 with hS₀
    have h1 : s < S₀ := by linarith [hs.2]
    have h2 : S₀ < s₁ := by linarith [hs.2]
    have hsub : Icc s S₀ ⊆ Icc s₀ s₁ := Icc_subset_Icc hs.1.le h2.le
    have hsub' : ∀ r ∈ Icc (-t) (-t₀), -r ∈ Icc t₀ t₁ := fun r hr =>
      ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩
    obtain ⟨ρ, h3, h4, h5, -, h6⟩ := follow_of_subset (α := a.pos) (β := neg b.pos) h1
      (show -t ≤ -t₀ by linarith [ht.1]) (ca.mono hsub) (cb.comp (by fun_prop) hsub') (ia.mono hsub)
      (fun r hr r' hr' h => neg_injective (ib (hsub' r hr) (hsub' r' hr') h))
      (by show a.pos s = b.pos (- -t); rw [neg_neg]; exact hst) (fun r hr => by
        rcases hr.1.eq_or_lt with rfl | hr1
        · exact ⟨-t, ⟨le_rfl, by linarith [ht.1]⟩, by show b.pos (- -t) = _; rw [neg_neg]; exact hst.symm⟩
        · have hr2 : r ∈ Ioo s s₁ := ⟨hr1, hr.2.trans_lt h2⟩
          obtain ⟨s', h7, t', h8, h9, h10⟩ := first r hr2
          have h11 : s' = r := by
            by_contra h12
            obtain ⟨p, hp, u, hu, h13⟩ := hcon r hr2 s' ⟨h7.1, lt_of_le_of_ne h7.2 h12⟩ t' h8 h9
            exact h10 p hp u hu h13
          exact ⟨-t', ⟨by linarith [h8.2], by linarith [h8.1]⟩, by
            show b.pos (- -t') = _; rw [neg_neg, ← h9, h11]⟩)
    exact ⟨S₀, h1, ρ, h5, h3, h4, h6⟩

/-- **Small gate pairs from two families of helpers.** -/
theorem gbox_of_pairs (W : Pairs k T h B c c') (hk : 0 < chi k)
    (hT : ∀ g, ∀ H' ∈ T g, GateFacts k g H') (hB : IsOpen B) (hBb : Bornology.IsBounded B)
    {α β α' β' : ℝ} (ha : Help a c k α β) (hb : Help b c' k α' β') (hα : α < s) (hβ : s < β) (hα' : α' < t)
    (hβ' : t < β') (pa : IsPath a) (pb : IsPath b) (hst : a.freshAt b s t) (hsB : a.pos s ∈ B)
    (hnot : ¬ a.sameIn b s t) {δ : ℝ} (hδ : 0 < δ) : GBox k T a b s t δ := by
  obtain ⟨hs, ht, he⟩ := hst
  have hnr := no_reversal W hT hB hBb ha hb hα hβ hα' hβ' pa pb hs ht hsB
  obtain ⟨x, x', x1, x2, x3, x4, x5₀⟩ := exists_box (Ioo_mem_nhds (sub_lt_self s (half_pos hδ))
    (lt_add_of_pos_right s (half_pos hδ))) hα hβ
  obtain ⟨y, y', y1, y2, y3, y4, y5₀⟩ := exists_box (Ioo_mem_nhds (sub_lt_self t (half_pos hδ))
    (lt_add_of_pos_right t (half_pos hδ))) hα' hβ'
  obtain ⟨i, j, N, N', p₀, p, S, q₀, q, V, σ, τ, w1, w2, w3, w4, C⟩ := cut_of_not_sameIn W hB hBb (ha.mono x1 x4)
    (hb.mono y1 y4) pa pb hs ht he hsB hnot x2 y2 x3 y3
  set a' := c i
  set b' := c' j
  have pa' : IsPath a' := W.path i
  have pb' : IsPath b' := W.path' j
  have hA := C.tail
  have hB := C.tail'
  have i1 : ∀ {y}, y ∈ Ioo p S → y ∈ Ioo p₀ S := fun hy => ⟨hA.lt₀.trans hy.1, hy.2⟩
  have i2 : ∀ {y}, y ∈ Ioo q V → y ∈ Ioo q₀ V := fun hy => ⟨hB.lt₀.trans hy.1, hy.2⟩
  have j1 : ∀ {y}, y ∈ Ioo p S → σ y ∈ Ioo (σ p) (σ S) := fun hy =>
    ⟨hA.track.mono hA.mp (Ioo_subset_Icc_self (i1 hy)) hy.1,
      hA.track.mono (Ioo_subset_Icc_self (i1 hy)) hA.mS hy.2⟩
  have j2 : ∀ {y}, y ∈ Ioo q V → τ y ∈ Ioo (τ q) (τ V) := fun hy =>
    ⟨hB.track.mono hB.mp (Ioo_subset_Icc_self (i2 hy)) hy.1,
      hB.track.mono (Ioo_subset_Icc_self (i2 hy)) hB.mS hy.2⟩
  have twA : N28_2Fin.Twin a a' s (σ s) := hA.twin hk.ne' pa pa' (i1 C.hs)
  have twB : N28_2Fin.Twin b b' t (τ t) := hB.twin hk.ne' pb pb' (i2 C.ht)
  have sub1 : Icc (σ p) (σ S) ⊆ Icc (σ p₀) (σ S) := Icc_subset_Icc (hA.track.maps hA.mp).1 le_rfl
  have sub2 : Icc (τ q) (τ V) ⊆ Icc (τ q₀) (τ V) := Icc_subset_Icc (hB.track.maps hB.mp).1 le_rfl
  have mI1 := sub1.trans hA.fr'.2.1
  have mI2 := sub2.trans hB.fr'.2.1
  have ne1 : σ p ≤ σ S := (hA.track.mono hA.mp hA.mS hA.lt).le
  have ne2 : τ q ≤ τ V := (hB.track.mono hB.mp hB.mS hB.lt).le
  have ia' := (injOn_fresh hA.fr').mono sub1
  have hst' : a'.pos (σ s) = b'.pos (τ t) := by rw [twA.pos, twB.pos, he]
  have hs1 := j1 C.hs
  have ht1 := j2 C.ht
  obtain ⟨S', hS', s', hs', t', ht', he', hmiss⟩ := first_hit (pa'.contIcc (mI1 ⟨le_rfl, ne1⟩) (mI1 ⟨ne1, le_rfl⟩))
    (pb'.contIcc (mI2 ⟨le_rfl, ne2⟩) (mI2 ⟨ne2, le_rfl⟩)) ia' ((injOn_fresh hB.fr').mono sub2) C.sep C.sep' hs1 ht1 hst'
    (fun hh => hnr ((twA.co.trans hh).trans twB.symm.co_neg))
  have ht'1 : t' ∈ Ioo (τ q) (τ V) := ⟨ht'.1, ht'.2.trans_lt ht1.2⟩
  obtain ⟨e, g, H', G, r, w, m, n, h1, h2, h3, h4, -, -, la, lb, -, hrange, -⟩ := first_gate' hT C.cut ia' hS'.2.le hs' ht'1 he' hmiss
    (C.first S' ⟨hs1.1.trans hS'.1, hS'.2.le⟩ s' hs' t' ht'1 he' hmiss)
  have l1 := x5₀ ⟨w1.trans hA.lt₀, hA.lt.trans w2⟩
  have l2 := x5₀ ⟨w1.trans (hA.lt₀.trans hA.lt), w2⟩
  have l3 := y5₀ ⟨w3.trans hB.lt₀, hB.lt.trans w4⟩
  have l4 := y5₀ ⟨w3.trans (hB.lt₀.trans hB.lt), w4⟩
  refine ⟨e, g, H', G, O, p, S, q, V, r ∘ σ, w ∘ τ, n - m, h1, h2, h3, h4, by linarith [l1.1], C.hs.1, C.hs.2, by linarith [l2.2],
    by linarith [l3.1], C.ht.1, C.ht.2, by linarith [l4.2], rail_track hA.track hA.lt₀.le hA.lt le_rfl (lead_rail la),
    rail_track hB.track hB.lt₀.le hB.lt le_rfl (lead_rail lb), hrange, ?_⟩
  rw [gate_offset g k H', ← la.off, ← lb.off, hA.off, hB.off]; push_cast; ring

/-- **Small gate pairs at fresh contacts.** -/
theorem fresh_gboxes {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (O : Window) (b c : Background)
    (p q : Seed) (l j : Sheet) (θ φ : ℝ) (h : Ω → Fld b.U) (g : Ω → Fld c.U) (γ δ : Ω → Ray) (hP : IsProbabilityMeasure P)
    (ha : OnSheet P k b p θ h γ O l) (hb : OnSheet P k c q φ g δ O j) (T : GatePair → Set HField) (hT : Typical k T) :
    ∀ᵐ x ∂P, l.field O p (h x) = j.field O q (g x) → ∀ (m n : ℤ) (s t : ℝ),
      let A := Passage.fromRay b.U l.z (γ x) p θ m
      let B := Passage.fromRay c.U j.z (δ x) q φ n
      A.freshAt B s t → A.pos s ∈ points O → l.marked b.U (γ x) s m → j.marked c.U (δ x) t n →
        GBoxRule k T A B s t := by
  have hS : ∀ k, flowing k → ShrinkingTrials k := fun _ hk => N27_5Closed.shrinkingTrials hk
  have h273 : Frozen27_3 := N27_3Final.n27_3_of hS
  have hcut : ∀ k, flowing k → ∀ T : GatePair → Set HField, Typical k T → PairCuts k T :=
    fun k hk T hT => N27_3K13.pairCuts_of_cuts hk (N27_3Fin.bddCuts hk hT)
  have hcon : ∀ k, flowing k → ConicHelp k := fun k hk =>
    conicHelp_of (N27_5FinHR.heightRead hk) (conicPath_of (N27_5Closed.conicPathG hk))
  have hchi : 0 < chi k := chi_pos hk
  set T' : GatePair → Set HField := fun g => T g ∩ {h | GateFacts k g h} with hT'd
  have hT' : Typical k T' := typical_facts hk hT
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
  have hk4 : p.q < 4 := a2 ▸ hk.2
  have hk4' : q.q < 4 := b2 ▸ hk.2
  have fa := ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 a1 hk4 a3 a5
  have fb := ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 b1 hk4' b3 b5
  have key : ∀ᵐ x ∂P, ∀ (m n : ℤ) (c₀ : ℚ × ℚ) (ρ : ℚ), 0 < (ρ : ℝ) → ball (ratC c₀) ρ ⊆ points O →
      l.field O p (h x) = j.field O q (g x) → ∀ s t : ℝ,
        let A := Passage.fromRay b.U l.z (γ x) p θ m
        let B := Passage.fromRay c.U j.z (δ x) q φ n
        A.freshAt B s t → A.pos s ∈ ball (ratC c₀) (ρ / 2) →
        l.marked b.U (γ x) s m → j.marked c.U (δ x) t n →
          GBoxRule k T A B s t := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun n => ae_all_iff.2 fun c₀ => ae_all_iff.2 fun ρ => ?_
    by_cases hc : 0 < (ρ : ℝ) ∧ ball (ratC c₀) ρ ⊆ points O
    swap
    · exact ae_of_all _ fun x h1 h2 => absurd ⟨h1, h2⟩ hc
    obtain ⟨hρ, hball⟩ := hc
    set V := ballWin (ratC c₀) ρ with hVd
    set O₁ := ballWin (ratC c₀) (ρ / 2) with hOd
    obtain ⟨g1, g2, g3⟩ := disc_facts (q := ratC c₀) hρ
    have hVO : V ≤ O := by show points V ⊆ points O; rw [hVd, points_ball]; exact hball
    have hOV : insideCompactly O₁ V := inside_disc (by linarith)
    have hOV' : O₁ ≤ V := fun w hw => hOV.2 (subset_closure hw)
    have hOne : (points O₁).Nonempty := (disc_facts (q := ratC c₀) (half_pos hρ)).1.1
    obtain ⟨zz, hzz⟩ := exists_dense_seeds V g1.1
    set z : ℕ → ℂ := fun i => zz (i / 2) with hz
    set φA := (θ * p.σ + m * p.r) / chi k with hφA
    set φB := (φ * q.σ + n * q.r) / chi k with hφB
    set ψ : ℕ → ℝ := fun i => if i % 2 = 0 then φA else φB with hψ
    have e0 : ∀ i, ψ (2 * i) = φA := fun i => by simp [hψ]
    have e1 : ∀ i, ψ (2 * i + 1) = φB := fun i => by simp [hψ, Nat.add_mod]
    have d0 : denseList V (z ∘ fun i => 2 * i) := by
      have : (z ∘ fun i => 2 * i) = zz := funext fun i => by simp [hz]
      rw [this]; exact hzz
    have d1 : denseList V (z ∘ fun i => 2 * i + 1) := by
      have : (z ∘ fun i => 2 * i + 1) = zz := funext fun i => by
        show zz ((2 * i + 1) / 2) = zz i
        congr 1; omega
      rw [this]; exact hzz
    have hSA : OnSheet P k b p θ h γ V l := ⟨a1, a2, a3, a4, a5, hVO.trans a6, over_mono hVO a7⟩
    have hSB : OnSheet P k c q φ g δ V j := ⟨b1, b2, b3, b4, b5, hVO.trans b6, over_mono hVO b7⟩
    have hFA : AEMeasurable (fun x => l.field O₁ p (h x)) P :=
      ((N25_2.measurable_add_fld _).comp
        (N25_2.measurable_restrictField (hOV'.trans (hVO.trans a6)))).comp_aemeasurable a4.1
    have hFB : AEMeasurable (fun x => j.field O₁ q (g x)) P :=
      ((N25_2.measurable_add_fld _).comp
        (N25_2.measurable_restrictField (hOV'.trans (hVO.trans b6)))).comp_aemeasurable b4.1
    have acA := field_ac a1 a3 a4 g1 (hVO.trans a6) hOne hOV.1 hOV.2 (over_mono hVO a7)
    have acB := field_ac b1 b3 b4 g1 (hVO.trans b6) hOne hOV.1 hOV.2 (over_mono hVO b7)
    obtain ⟨Λ, J, hΛ, hJ, j1, j2, j3, -, κ, hκ, F', hF', k1, k2, k3⟩ :=
      exists_cast hk g1 g2 g3 hOV' (z := z) (fun i => hzz.1 (mem_range_self _)) ψ hFA acA
    have hPΛ : IsProbabilityMeasure Λ := hΛ.2.2.1
    have hlawF : Λ.map Prod.fst = gffLaw V 0 := hΛ.2.2.2.1.2.trans (ite_eq_right g2)
    have hR : Measurable fun e : Std V => restrictField O₁ e.1 :=
      (N25_2.measurable_restrictField hOV').comp measurable_fst
    have eR : Λ.map (fun e : Std V => restrictField O₁ e.1) = (gffLaw V 0).map (restrictField O₁) := by
      rw [← hlawF, Measure.map_map (N25_2.measurable_restrictField hOV') measurable_fst]; rfl
    have hread : ∀ᵐ x ∂P, ∀ᵐ e ∂κ (l.field O₁ p (h x)), restrictField O₁ e.1 = l.field O₁ p (h x) := by
      have h1 : ∀ᵐ e ∂P ⊗ₘ κ.comap F' hF', restrictField O₁ e.2.1 = l.field O₁ p (h e.1) := by
        rw [← k3]; exact j3
      filter_upwards [Measure.ae_ae_of_ae_compProd h1, k2] with x hx hx'
      rw [Kernel.comap_apply, ← hx'] at hx
      exact hx
    have hall := ((ae_fine_all hΛ).and ((ae_help h273 hΛ _ even_inj e0 d0).and
      ((ae_help h273 hΛ _ odd_inj e1 d1).and ((regions_cuts (hcut k hk T' hT') hρ hΛ).and
        (ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun i' : ℕ =>
          ae_pair h273 hΛ (i := 2 * i) (j := 2 * i' + 1) (by omega))))))
    have hallA := ae_fiber hFA hR (by rw [eR]; exact acA) k1 hall
    have cA := hcon k hk P b p θ h γ l (ratC c₀) ρ Λ z ψ κ hP hρ hSA hΛ hκ k1 (fun i => 2 * i) φA m
      even_inj e0 d0 (by rw [hφA]; exact angle_eq hchi.ne' _ _ _)
    have cB := hcon k hk P c q φ g δ j (ratC c₀) ρ Λ z ψ κ hP hρ hSB hΛ hκ k1 (fun i => 2 * i + 1) φB n
      odd_inj e1 d1 (by rw [hφB]; exact angle_eq hchi.ne' _ _ _)
    filter_upwards [hread, hallA, cA, cB, fa, fb] with x x1 x2 x3 x4 x5 x6
    intro _ _ hE s t A B hst hsq hms hmt hnot ε hε
    have hEO : l.field O₁ p (h x) = j.field O₁ q (g x) := by
      have h1 := congrArg (restrictField O₁) hE
      rwa [restrict_field (hOV'.trans hVO) a6 a7, restrict_field (hOV'.trans hVO) b6 b7] at h1
    rw [← hEO] at x4
    obtain ⟨e, y1, ⟨y2, y3, y4, y5, y6⟩, y7, y8⟩ := (x1.and (x2.and (x3.and x4))).exists
    have pA : IsPath A := x5.isPath
    have pB : IsPath B := x6.isPath
    have hsq' : B.pos t ∈ ball (ratC c₀) (ρ / 2) := hst.2.2 ▸ hsq
    obtain ⟨α, β, hα, hβ, i1, i2⟩ := exists_stay hst.1 isOpen_ball hsq
    obtain ⟨α', β', hα', hβ', i1', i2'⟩ := exists_stay hst.2.1 isOpen_ball hsq'
    have hmA : ∀ s' ∈ Icc α β, l.marked b.U (γ x) s' m := fun s' hs' =>
      x5.marked_persist (p := p) (θ := θ) (over_mono (hOV'.trans hVO) a7) isPreconnected_Icc i1
        (fun r hr => by rw [hOd, points_ball]; exact i2 ⟨r, hr, rfl⟩) ⟨hα.le, hβ.le⟩ hs' hms
    have hmB : ∀ s' ∈ Icc α' β', j.marked c.U (δ x) s' n := fun s' hs' =>
      x6.marked_persist (p := q) (θ := φ) (over_mono (hOV'.trans hVO) b7) isPreconnected_Icc i1'
        (fun r hr => by rw [hOd, points_ball]; exact i2' ⟨r, hr, rfl⟩) ⟨hα'.le, hβ'.le⟩ hs' hmt
    have HA := y7 α β (hα.trans hβ) i1 i2 hmA
    have HB := y8 α' β' (hα'.trans hβ') i1' i2' hmB
    have W : Pairs k T' (restrictField O₁ e.1) (ball (ratC c₀) (ρ / 2))
        (fun i => psg V z ψ k (raysOf e) (2 * i)) (fun i => psg V z ψ k (raysOf e) (2 * i + 1)) :=
      ⟨fun i => (y2 _).isPath, fun i => (y2 _).isPath, fun i α β => y4 i α β, fun i i' => (y6 i i').1,
        fun i i' => (y6 i i').2, fun i i' D hD hDB => y5 _ _ (by omega) D hD hDB⟩
    exact GBox.mono (fun g => inter_subset_left) (gbox_of_pairs W hchi (fun g H' hH' => hH'.2) isOpen_ball isBounded_ball
      HA HB hα hβ hα' hβ' pA pB hst hsq hnot hε)
  filter_upwards [key] with x hx hE m n s t A B hst hsO hms hmt
  obtain ⟨c₀, ρ, h1, h2, h3⟩ := exists_ratball2 O.isOpen hsO
  exact hx m n c₀ ρ h1 h2 hE s t hst h3 hms hmt

end IGBlueprint.Lib.N56_8Fin
