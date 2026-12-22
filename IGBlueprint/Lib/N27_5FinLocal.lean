import IGBlueprint.Lib.N27_5FinLead
import IGBlueprint.Lib.N28_2FinRuleB

/-!
# Node 27.5: the rule at a contact from realized cuts

`Cut k T h a b e s₀ s₁ t₀ t₁`: the pieces of `a` on `(s₀, s₁]` and of `b` on `(t₀, t₁]` are led by the two
lines of one valid gate pair through one chart, on a field of the test set, with the second root on the
side `e` of the first. `rule_or_cross`: with the rule at first contacts, a contact without a common incoming
piece obeys the rule, or the two pieces have crossed before and never cross again.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N28_2Fin (IsPath Co Fol neg LocArc locArc_of sameOut_iff sameIn_iff against_iff
  follow_of_subset)

/-- Two pieces led by the lines of one gate pair. -/
def Cut (k : ℝ) (T : GatePair → Set HField) {O : Window} (h : Fld O) (a b : Passage) (e : Side)
    (s₀ s₁ t₀ t₁ : ℝ) : Prop :=
  ∃ (g : GatePair) (H' : HField) (C : GateChart) (τ σ : ℝ → ℝ) (m n : ℤ),
    g.valid k ∧ 0 < e.sign * (g.y - g.x) ∧ H' ∈ T g ∧ C.good O ∧ IsChart C.map C.turn ∧
    coordField C.cap C.map C.arg (chi k) h = restrictField C.cap H' ∧
    Lead k C a (g.first k H') τ s₀ s₁ m ∧ Lead k C b (g.second k H') σ t₀ t₁ n

theorem GoodLine.isPath {v : Passage} {x : ℝ} (h : GoodLine v x) : IsPath v := by
  constructor
  · rw [h.I]; exact ordConnected_Ioo
  · intro s hs; rw [h.I] at hs; exact h.localArc hs

/-! ### Common pieces on both levels -/

theorem co_chart {φ : ℂ → ℂ} {S : Set ℂ} (hφ : InjOn φ S) {a b α β : ℝ → ℂ} {p q ε : ℝ} (hε : 0 < ε)
    (hα : ∀ r ∈ Icc p (p + ε), a r = φ (α r) ∧ α r ∈ S)
    (hβ : ∀ r ∈ Icc q (q + ε), b r = φ (β r) ∧ β r ∈ S) : Co a b p q ↔ Co α β p q := by
  constructor
  · rintro ⟨u, hu, σ, hσ, hF⟩
    obtain ⟨u', hu', h1, h2⟩ := hF.short hu hε
    have hF' := hF.mono' le_rfl hu'.2
    refine ⟨u', hu'.1, σ, hσ, hF'.cont, hF'.mono, fun r hr => ?_⟩
    have h3 := hF'.maps hr
    rw [hσ] at h3 h2
    have h4 := hβ (σ r) ⟨h3.1, h3.2.trans h2⟩
    have h5 := hα r ⟨hr.1, hr.2.trans h1⟩
    refine hφ h4.2 h5.2 ?_
    rw [← h4.1, ← h5.1]; exact hF'.pos r hr
  · rintro ⟨u, hu, σ, hσ, hF⟩
    obtain ⟨u', hu', h1, h2⟩ := hF.short hu hε
    have hF' := hF.mono' le_rfl hu'.2
    refine ⟨u', hu'.1, σ, hσ, hF'.cont, hF'.mono, fun r hr => ?_⟩
    have h3 := hF'.maps hr
    rw [hσ] at h3 h2
    rw [(hβ (σ r) ⟨h3.1, h3.2.trans h2⟩).1, (hα r ⟨hr.1, hr.2.trans h1⟩).1, hF'.pos r hr]

variable {k : ℝ} {C : GateChart} {a b v w : Passage} {τ σ : ℝ → ℝ} {s₀ s₁ t₀ t₁ s t x y : ℝ} {m n : ℤ}

theorem Lead.co_fwd (h : Lead k C a v τ s₀ s₁ n) (hs : s ∈ Ioo s₀ s₁) :
    Co (v.pos ∘ τ) v.pos s (τ s) := by
  have hsub : Icc s s₁ ⊆ Icc s₀ s₁ := Icc_subset_Icc hs.1.le le_rfl
  exact ⟨s₁, hs.2, τ, rfl, h.cont.mono hsub, h.mono.mono hsub, fun r _ => rfl⟩

theorem Lead.co_back (h : Lead k C a v τ s₀ s₁ n) (hs : s ∈ Ioo s₀ s₁) :
    Co (neg (v.pos ∘ τ)) (neg v.pos) (-s) (-τ s) := by
  have hsub : ∀ r ∈ Icc (-s) (-s₀), -r ∈ Icc s₀ s₁ := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1, hs.2]⟩
  refine ⟨-s₀, by linarith [hs.1], fun r => -τ (-r), by simp, ?_, fun r hr r' hr' hrr => ?_, fun r _ => ?_⟩
  · exact (h.cont.comp (by fun_prop) hsub).neg
  · exact neg_lt_neg (h.mono (hsub r' hr') (hsub r hr) (by linarith))
  · show v.pos (- -τ (-r)) = v.pos (τ (-r)); rw [neg_neg]

section Pair

variable (hφ : IsChart C.map C.turn) (ha : Lead k C a v τ s₀ s₁ m) (hb : Lead k C b w σ t₀ t₁ n)
  (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁)
include hφ ha hb hs ht

theorem co_iff : Co a.pos b.pos s t ↔ Co v.pos w.pos (τ s) (σ t) := by
  have hε : 0 < min (s₁ - s) (t₁ - t) := lt_min (by linarith [hs.2]) (by linarith [ht.2])
  have h1 : Co a.pos b.pos s t ↔ Co (v.pos ∘ τ) (w.pos ∘ σ) s t := by
    refine co_chart hφ.inj hε (fun r hr => ?_) fun r hr => ?_
    · have hr' : r ∈ Ioc s₀ s₁ := ⟨hs.1.trans_le hr.1, by linarith [hr.2, min_le_left (s₁ - s) (t₁ - t)]⟩
      exact ⟨(ha.pos r hr').symm, ha.up hr'⟩
    · have hr' : r ∈ Ioc t₀ t₁ := ⟨ht.1.trans_le hr.1, by linarith [hr.2, min_le_right (s₁ - s) (t₁ - t)]⟩
      exact ⟨(hb.pos r hr').symm, hb.up hr'⟩
  rw [h1]
  exact ⟨fun h => ((ha.co_fwd hs).symm.trans h).trans (hb.co_fwd ht),
    fun h => ((ha.co_fwd hs).trans h).trans (hb.co_fwd ht).symm⟩

theorem co_neg_iff : Co (neg a.pos) (neg b.pos) (-s) (-t) ↔
    Co (neg v.pos) (neg w.pos) (-τ s) (-σ t) := by
  have hε : 0 < min (s - s₀) (t - t₀) / 2 := half_pos (lt_min (by linarith [hs.1]) (by linarith [ht.1]))
  have l1 := min_le_left (s - s₀) (t - t₀)
  have l2 := min_le_right (s - s₀) (t - t₀)
  have h1 : Co (neg a.pos) (neg b.pos) (-s) (-t) ↔ Co (neg (v.pos ∘ τ)) (neg (w.pos ∘ σ)) (-s) (-t) := by
    refine co_chart hφ.inj hε (fun r hr => ?_) fun r hr => ?_
    · have hr' : -r ∈ Ioc s₀ s₁ := ⟨by linarith [hr.2], by linarith [hr.1, hs.2]⟩
      exact ⟨(ha.pos _ hr').symm, ha.up hr'⟩
    · have hr' : -r ∈ Ioc t₀ t₁ := ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩
      exact ⟨(hb.pos _ hr').symm, hb.up hr'⟩
  rw [h1]
  exact ⟨fun h => ((ha.co_back hs).symm.trans h).trans (hb.co_back ht),
    fun h => ((ha.co_back hs).trans h).trans (hb.co_back ht).symm⟩

theorem carry_noCommon (hv : IsPath v) (hw : IsPath w) (pa : IsPath a) (pb : IsPath b)
    (hvI : v.I = Ioo 0 1) (hwI : w.I = Ioo 0 1) (h : v.noCommonNear w (τ s) (σ t)) :
    a.noCommonNear b s t := by
  obtain ⟨N, hN, V, hV, h⟩ := h
  refine ⟨τ ⁻¹' N ∩ Ioo s₀ s₁, inter_mem (ha.tendsto hs hN) (Ioo_mem_nhds hs.1 hs.2), σ ⁻¹' V ∩ Ioo t₀ t₁,
    inter_mem (hb.tendsto ht hV) (Ioo_mem_nhds ht.1 ht.2), fun p hp q hq hc => ?_⟩
  have hp' := Ioo_subset_Ioc_self hp.2
  have hq' := Ioo_subset_Ioc_self hq.2
  have h1 := (co_iff hφ ha hb hp.2 hq.2).1 ((sameOut_iff pa pb (ha.sub hp') (hb.sub hq')).1 hc)
  exact h _ hp.1 _ hq.1 ((sameOut_iff hv hw (hvI ▸ ha.mem hp') (hwI ▸ hb.mem hq')).2 h1)

end Pair

/-- **The gate pair of a first contact.** At a contact which is the first one with a longer receiver, the
signed height is the height of the gate pair on the side of arrival, and this gate pair has one order. -/
theorem first_gate {T : GatePair → Set HField} {O : Window} {h : Fld O}
    (hT : ∀ g, ∀ H' ∈ T g, GateFacts k g H') (W : ∀ e, Cut k T h a b e s₀ s₁ t₀ t₁)
    (ia : InjOn a.pos (Icc s₀ s₁)) {S s' t' : ℝ} (hS : S ≤ s₁) (hs' : s' ∈ Ioo s₀ S) (ht'1 : t' ∈ Ioo t₀ t₁)
    (he : a.pos s' = b.pos t') (hmiss : ∀ r ∈ Ico t₀ t', ∀ u ∈ Icc s₀ S, a.pos u ≠ b.pos r)
    (hrule : a.rule b k s' t') :
    ∃ (e : Side) (g : GatePair) (H' : HField) (C : GateChart) (τ σ : ℝ → ℝ) (m n : ℤ), g.valid k ∧
      0 < e.sign * (g.y - g.x) ∧ GateFacts k g H' ∧ IsChart C.map C.turn ∧
      Lead k C a (g.first k H') τ s₀ s₁ m ∧ Lead k C b (g.second k H') σ t₀ t₁ n ∧
      a.signed b k s' t' e (g.height k) ∧
      e.sign * g.height k ∈ Ioo (-π * chi k) (2 * lam k - π * chi k) ∧
      OneOrder (g.first k H') (g.second k H') := by
  have hs'1 : s' ∈ Ioo s₀ s₁ := ⟨hs'.1, hs'.2.trans_le hS⟩
  obtain ⟨e, d, hsg⟩ := hrule.1
  obtain ⟨hrange, -⟩ := hrule.2.1 e d hsg
  obtain ⟨g, H', C, τ, σ, m, n, hg, hside, hH', hC, hφ, -, la, lb⟩ := W e
  have hF := hT g H' hH'
  have hva := la.view hF.line₁
  have hvb := lb.view hF.line₂
  have hoff : b.offset - a.offset + ((n - m : ℤ) : ℝ) * period k = g.height k := by
    rw [gate_offset g k H', ← la.off, ← lb.off]; push_cast; ring
  have hA : Arrive ((g.first k H').pos ∘ τ) ((g.second k H').pos ∘ σ) s₀ s' t₀ t' e := by
    have h1 : Icc s₀ s' ⊆ Icc s₀ s₁ := Icc_subset_Icc le_rfl hs'1.2.le
    have h2 : Icc t₀ t' ⊆ Icc t₀ t₁ := Icc_subset_Icc le_rfl ht'1.2.le
    have hα0 : (g.first k H').pos (τ s₀) = g.x := by rw [la.zero]; exact hF.line₁.2.1
    have hβ0 : (g.second k H').pos (σ t₀) = g.y := by rw [lb.zero]; exact hF.line₂.2.1
    refine ⟨hs'.1, ht'1.1, hva.cont.mono h1, hvb.cont.mono h2, (contact_iff hφ la lb hs'1 ht'1).1 he,
      fun u hu r hr h => ?_, fun u hu => hF.line₁.2.2 _ (la.maps' (h1 hu)),
      fun u hu => hF.line₂.2.2 _ (lb.maps' (h2 hu)), hva.real, hvb.real, ?_⟩
    · change (g.first k H').pos (τ u) = (g.second k H').pos (σ r) at h
      rcases hu.1.eq_or_lt with rfl | hu1
      · rw [hα0] at h
        rcases hr.1.eq_or_lt with rfl | hr1
        · rw [hβ0] at h
          exact absurd (Complex.ofReal_injective h) hg.2.1
        · have := lb.up ⟨hr1, (h2 hr).2⟩
          rw [← h] at this
          exact absurd this (by show ¬ 0 < ((g.x : ℝ) : ℂ).im; simp)
      · rcases hr.1.eq_or_lt with rfl | hr1
        · rw [hβ0] at h
          have := la.up ⟨hu1, (h1 hu).2⟩
          rw [h] at this
          exact absurd this (by show ¬ 0 < ((g.y : ℝ) : ℂ).im; simp)
        · have h3 : a.pos u = b.pos r := by
            rw [← la.pos u ⟨hu1, (h1 hu).2⟩, ← lb.pos r ⟨hr1, (h2 hr).2⟩, h]
          have h4 : r = t' := by
            by_contra h5
            exact hmiss r ⟨hr.1, lt_of_le_of_ne hr.2 h5⟩ u ⟨hu.1, hu.2.trans hs'.2.le⟩ h3
          subst h4
          exact ⟨ia (h1 hu) (Ioo_subset_Icc_self hs'1) (h3.trans he.symm), rfl⟩
    · show 0 < e.sign * (((g.second k H').pos (σ t₀)).re - ((g.first k H').pos (τ s₀)).re)
      rw [hα0, hβ0]; simpa using hside
  have hd : d = g.height k := by
    obtain ⟨-, f, hf, hfs, hgap⟩ := hsg
    rw [← hoff]
    have h1 : f.gap e (model a (g.first k H') τ C m) (model b (g.second k H') σ C n) k s' t' d :=
      (gap_near (a := a) (a' := model a (g.first k H') τ C m) (b := b) (b' := model b (g.second k H') σ C n)
        rfl rfl rfl rfl (la.near hs'1) (lb.near ht'1) f e k d).2 hgap
    exact (hva.gap_iff hφ hvb hs'1 ht'1 hA hf hfs d).1 h1
  subst hd
  exact ⟨e, g, H', C, τ, σ, m, n, hg, hside, hF, hφ, la, lb, hsg, hrange, hF.order e hside hrange.1⟩

/-- Contacts in the window of a first contact have one order. -/
theorem first_order {T : GatePair → Set HField} {O : Window} {h : Fld O}
    (hT : ∀ g, ∀ H' ∈ T g, GateFacts k g H') (W : ∀ e, Cut k T h a b e s₀ s₁ t₀ t₁)
    (ia : InjOn a.pos (Icc s₀ s₁)) {S s' t' : ℝ} (hS : S ≤ s₁) (hs' : s' ∈ Ioo s₀ S) (ht'1 : t' ∈ Ioo t₀ t₁)
    (he : a.pos s' = b.pos t') (hmiss : ∀ r ∈ Ico t₀ t', ∀ u ∈ Icc s₀ S, a.pos u ≠ b.pos r)
    (hrule : a.rule b k s' t') {p q p' q' : ℝ} (hp : p ∈ Ioo s₀ s₁) (hq : q ∈ Ioo t₀ t₁)
    (hpq : a.pos p = b.pos q) (hp' : p' ∈ Ioo s₀ s₁) (hq' : q' ∈ Ioo t₀ t₁) (hpq' : a.pos p' = b.pos q') :
    p ≤ p' ↔ q ≤ q' := by
  obtain ⟨e, g, H', C, τ, σ, m, n, -, -, hF, hφ, la, lb, -, -, hord⟩ :=
    first_gate hT W ia hS hs' ht'1 he hmiss hrule
  have h1 := hord _ (gate_contact hφ la lb hp hq hpq) _ (gate_contact hφ la lb hp' hq' hpq')
  rw [la.mono.le_iff_le (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self hp'),
    lb.mono.le_iff_le (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self hq')] at h1
  exact h1

/-- **The rule at a contact, or an earlier crossing after which there is none.** -/
theorem rule_or_cross {T : GatePair → Set HField} {O : Window} {h : Fld O} (hk : 0 < chi k)
    (hT : ∀ g, ∀ H' ∈ T g, GateFacts k g H') (pa : IsPath a) (pb : IsPath b)
    (W : ∀ e, Cut k T h a b e s₀ s₁ t₀ t₁)
    (ca : ContinuousOn a.pos (Icc s₀ s₁)) (cb : ContinuousOn b.pos (Icc t₀ t₁))
    (ia : InjOn a.pos (Icc s₀ s₁)) (ib : InjOn b.pos (Icc t₀ t₁))
    (sep : ∀ u ∈ Icc s₀ s₁, a.pos u ≠ b.pos t₀) (sep' : ∀ u ∈ Icc t₀ t₁, a.pos s₀ ≠ b.pos u)
    (FR : ∀ S ∈ Ioc s₀ s₁, ∀ s' ∈ Ioo s₀ S, ∀ t' ∈ Ioo t₀ t₁, a.pos s' = b.pos t' →
      (∀ r ∈ Ico t₀ t', ∀ u ∈ Icc s₀ S, a.pos u ≠ b.pos r) → a.rule b k s' t')
    (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) (hst : a.pos s = b.pos t) (hnot : ¬ a.sameIn b s t)
    (hnr : ¬ Co a.pos (neg b.pos) s (-t)) :
    a.rule b k s t ∨ ∃ s' ∈ Ioo s₀ s, ∃ t' ∈ Ioo t₀ t, a.pos s' = b.pos t' ∧
      (∃ e, a.crossesAt b s' t' e) ∧ ∀ s'' ∈ Ioo s' s₁, ∀ t'' ∈ Ioo t₀ t₁, a.pos s'' = b.pos t'' →
        ∀ e, ¬ a.crossesAt b s'' t'' e := by
  -- first hits of longer and longer receivers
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
  -- some first hit is not at the tip
  obtain ⟨S, hS, s', hs', t', ht', he, hmiss⟩ : ∃ S ∈ Ioo s s₁, ∃ s' ∈ Ioo s₀ S, ∃ t' ∈ Ioc t₀ t,
      a.pos s' = b.pos t' ∧ ∀ r ∈ Ico t₀ t', ∀ u ∈ Icc s₀ S, a.pos u ≠ b.pos r := by
    by_contra! hcon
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
  have ht'1 : t' ∈ Ioo t₀ t₁ := ⟨ht'.1, ht'.2.trans_lt ht.2⟩
  have hs'1 : s' ∈ Ioo s₀ s₁ := ⟨hs'.1, hs'.2.trans hS.2⟩
  have hrule := FR S ⟨hs.1.trans hS.1, hS.2.le⟩ s' hs' t' ht'1 he hmiss
  obtain ⟨e, g, H', C, τ, σ, m, n, hg, hside, hF, hφ, la, lb, hsg, hrange, hord⟩ :=
    first_gate hT W ia hS.2.le hs' ht'1 he hmiss hrule
  obtain ⟨-, -, hcr, -, -⟩ := hrule.2.1 e _ hsg
  have hp := gate_contact hφ la lb hs'1 ht'1 he
  have hq := gate_contact hφ la lb hs ht hst
  -- the other contact is the same or later
  have hcase : (s = s' ∧ t = t') ∨ (s' < s ∧ t' < t ∧ τ s' < τ s) := by
    rcases ht'.2.eq_or_lt with h1 | h1
    · left
      subst h1
      exact ⟨ia (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs'1) (hst.trans he.symm), rfl⟩
    · right
      have h2 := lb.mono (Ioo_subset_Icc_self ht'1) (Ioo_subset_Icc_self ht) h1
      have h3 : τ s' < τ s := by
        by_contra! h4
        exact absurd ((hord _ hq _ hp).1 h4) (not_le.2 h2)
      exact ⟨(la.mono.lt_iff_lt (Ioo_subset_Icc_self hs'1) (Ioo_subset_Icc_self hs)).1 h3, h1, h3⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl hrule
  rcases lt_trichotomy (e.sign * g.height k) 0 with h4 | h4 | h4
  · refine Or.inr ⟨s', ⟨hs'.1, h1⟩, t', ⟨ht'.1, h2⟩, he, ⟨e, hcr.1 h4⟩, fun s'' hs'' t'' ht'' h5 e' h6 => ?_⟩
    have hs3 : s'' ∈ Ioo s₀ s₁ := ⟨hs'.1.trans hs''.1, hs''.2⟩
    exact hF.neg e hside hrange.1 h4 _ hp _ (gate_contact hφ la lb hs3 ht'' h5)
      (la.mono (Ioo_subset_Icc_self hs'1) (Ioo_subset_Icc_self hs3) hs''.1) e'
      ((crosses_iff hφ la lb hF.line₁ hF.line₂ hs3 ht'' h5 e').2 h6)
  · have h5 := (mul_eq_zero.1 h4).resolve_left (sign_ne e)
    have h6 := hF.zero h5 _ hp _ hq h3
    have hs3 := Ioo_subset_Ioc_self hs
    have ht3 := Ioo_subset_Ioc_self ht
    refine absurd ((sameIn_iff pa pb (la.sub hs3) (lb.sub ht3)).2 ((co_neg_iff hφ la lb hs ht).2 ?_)) hnot
    exact (sameIn_iff hF.line₁.isPath hF.line₂.isPath (hF.line₁.I ▸ la.mem hs3) (hF.line₂.I ▸ lb.mem ht3)).1 h6
  · obtain ⟨h5, h6, h7⟩ := hF.pos e ⟨hg, hside, h4⟩ _ hq
    exact Or.inl (rule_of_bounce (carry_onSide hφ la lb hF.line₁ hF.line₂ hs ht hst h5)
      (carry_signed hφ la lb hF.line₁ hF.line₂ hs ht hst h6)
      (carry_noCommon hφ la lb hs ht hF.line₁.isPath hF.line₂.isPath pa pb hF.line₁.I hF.line₂.I h7)
      h4 hrange.2 hk)

end IGBlueprint.Lib.N27_5Fin
