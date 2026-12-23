import IGBlueprint.Lib.N27_5FinRev

/-!
# Node 27.5: common incoming pieces are matched

`matchedOut_of_rule`: under the rule a common outgoing piece has equal heights. `track_along`: heights which are equal
at one end of a common arc are equal along it. `matched_in`: two passages with a common incoming piece are matched on
it. A helper of the second passage which merges inside the piece first meets the first passage there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

variable {k : ℝ} {T : GatePair → Set HField} {O : Window} {h : Fld O} {B D : Set ℂ} {c c' : ℕ → Passage}
  {a b a' b' : Passage} {s t u : ℝ} {ρ : ℝ → ℝ}

/-- Under the rule a common outgoing piece is matched. -/
theorem matchedOut_of_rule (pa : IsPath a) (pb : IsPath b) (hs : s ∈ a.I) (ht : t ∈ b.I)
    (hr : a.rule b k s t) (h : Co a.pos b.pos s t) : a.matchedOut b k s t := by
  obtain ⟨e, d, hsg⟩ := hr.1
  obtain ⟨-, -, h1, h2, h3⟩ := hr.2.1 e d hsg
  rcases lt_trichotomy (e.sign * d) 0 with h4 | h4 | h4
  · exfalso
    obtain ⟨-, f, hf, -, hsw⟩ := h1.1 h4
    obtain ⟨-, -, M, hM, -, hz⟩ := hf
    obtain ⟨u, hu, ρ, hρ, hF⟩ := h
    obtain ⟨u', hu', hu'M⟩ : ∃ u' ∈ Ioc s u, Icc s u' ⊆ M := by
      obtain ⟨ε, hε, h5⟩ := Metric.mem_nhds_iff.1 hM
      refine ⟨min u (s + ε / 2), ⟨lt_min hu (by linarith), min_le_left _ _⟩, fun y hy => h5 ?_⟩
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
      linarith [hy.2.trans (min_le_right u (s + ε / 2))]
    have hF' := hF.mono' le_rfl hu'.2
    have h6 : ∀ᶠ v in 𝓝[>] t, ¬ 0 < f.height e.opp b v := by
      have h7 : t < ρ u' := by
        rw [← hρ]; exact hF'.mono ⟨le_rfl, hu'.1.le⟩ ⟨hu'.1.le, le_rfl⟩ hu'.1
      filter_upwards [Ioo_mem_nhdsGT h7] with v hv
      rw [← hρ] at hv
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hu'.1.le hF'.cont (Ioo_subset_Icc_self hv)
      unfold Flattening.height
      rw [hF'.pos y hy, hz y (hu'M hy)]
      simp
    exact hsw h6
  · exact h2.1 h4
  · exfalso
    obtain ⟨-, M, hM, V, hV, h5⟩ := h3.1 h4
    exact h5 s (mem_of_mem_nhds hM) t (mem_of_mem_nhds hV) ((sameOut_iff pa pb hs ht).2 h)

/-- **Heights along a common arc.** -/
theorem track_along (pa : IsPath a) (pb : IsPath b) (hsu : s < u) (hI : Icc s u ⊆ a.I)
    (hI' : MapsTo ρ (Icc s u) b.I) (hF : Fol a.pos b.pos s u ρ) {v : ℝ} (hv : v ∈ Ioc s u)
    (h0 : Track a b k s v ρ) : Track a b k s u ρ := by
  refine ⟨hF.cont, hF.mono, hF.pos, ?_⟩
  -- the set of times with equal heights
  set P : ℝ → Prop := fun x => ∀ᶠ z in 𝓝 (x, x), z.1 ∈ Icc s u → z.2 ∈ Icc s u → z.1 < z.2 →
    hgt a k z.1 z.2 = hgt b k (ρ z.1) (ρ z.2) with hP
  -- near every time the difference of heights is one constant
  have rigid : ∀ x ∈ Icc s u, ∃ δ > 0, ∀ y ∈ Icc s u, |y - x| < δ → (P x ↔ P y) := by
    intro x hx
    obtain ⟨δ, hδ, h1⟩ := arg_rigid (pa.arc x (hI hx)) (pb.arc _ (hI' hx)) hF.cont hF.mono hF.pos hx
    have key : ∀ y ∈ Icc s u, |y - x| < δ → P y → ∀ p ∈ secantDomain (Icc s u ∩ Icc (x - δ) (x + δ)),
        hgt a k p.1 p.2 = hgt b k (ρ p.1) (ρ p.2) := by
      intro y hy hyx hPy p hp
      obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 hPy
      obtain ⟨hy1, hy2⟩ := abs_lt.1 hyx
      -- a short secant near `y`
      obtain ⟨p', hp', h3, h4⟩ : ∃ p' ∈ secantDomain (Icc s u ∩ Icc (x - δ) (x + δ)),
          |p'.1 - y| < ε ∧ |p'.2 - y| < ε := by
        rcases hy.2.lt_or_eq with h5 | h5
        · set w := min (ε / 2) (min (u - y) ((x + δ - y) / 2)) with hw
          have w0 : 0 < w := lt_min (by linarith) (lt_min (by linarith) (by linarith))
          have w1 : w ≤ ε / 2 := min_le_left _ _
          have w2 : w ≤ u - y := (min_le_right _ _).trans (min_le_left _ _)
          have w3 : w ≤ (x + δ - y) / 2 := (min_le_right _ _).trans (min_le_right _ _)
          refine ⟨(y, y + w), ⟨⟨hy, by linarith, by linarith⟩,
            ⟨⟨by linarith [hy.1], by linarith⟩, by linarith, by linarith⟩, by show y < y + w; linarith⟩,
            by simpa using hε, ?_⟩
          show |y + w - y| < ε
          rw [add_sub_cancel_left, abs_of_pos w0]; linarith
        · set w := min (ε / 2) (min (y - s) ((y - (x - δ)) / 2)) with hw
          have w0 : 0 < w := lt_min (by linarith) (lt_min (by linarith) (by linarith))
          have w1 : w ≤ ε / 2 := min_le_left _ _
          have w2 : w ≤ y - s := (min_le_right _ _).trans (min_le_left _ _)
          have w3 : w ≤ (y - (x - δ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
          refine ⟨(y - w, y), ⟨⟨⟨by linarith, by linarith [hy.2]⟩, by linarith, by linarith⟩,
            ⟨hy, by linarith, by linarith⟩, by show y - w < y; linarith⟩, ?_, by simpa using hε⟩
          show |y - w - y| < ε
          rw [show y - w - y = -w by ring, abs_neg, abs_of_pos w0]; linarith
      have h5 := h2 (y := p') (by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]; exact ⟨h3, h4⟩) hp'.1.1 hp'.2.1.1 hp'.2.2
      have h6 := h1 p hp p' hp'
      unfold hgt at h5 ⊢
      linear_combination h5 + chi k * h6
    have back : ∀ y ∈ Icc s u, |y - x| < δ → (∀ p ∈ secantDomain (Icc s u ∩ Icc (x - δ) (x + δ)),
        hgt a k p.1 p.2 = hgt b k (ρ p.1) (ρ p.2)) → P y := by
      intro y hy hyx hall
      have h2 : Icc (x - δ) (x + δ) ∈ 𝓝 y := Icc_mem_nhds (by linarith [(abs_lt.1 hyx).1])
        (by linarith [(abs_lt.1 hyx).2])
      filter_upwards [prod_mem_nhds h2 h2] with z hz h3 h4 h5
      exact hall z ⟨⟨h3, hz.1⟩, ⟨h4, hz.2⟩, h5⟩
    exact ⟨δ, hδ, fun y hy hyx => ⟨fun h => back y hy hyx (key x hx (by simpa using hδ) h),
      fun h => back x hx (by simpa using hδ) (key y hy hyx h)⟩⟩
  have hs0 : s ∈ Icc s u := ⟨le_rfl, hsu.le⟩
  have hPs : P s := by
    filter_upwards [h0.hgt s ⟨le_rfl, hv.1.le⟩, prod_mem_nhds (Iio_mem_nhds hv.1) (Iio_mem_nhds hv.1)]
      with z hz h1 h2 h3 h4
    exact hz ⟨h2.1, le_of_lt h1.1⟩ ⟨h3.1, le_of_lt h1.2⟩ h4
  -- connectedness
  have hop : ∀ Q : ℝ → Prop, (∀ x ∈ Icc s u, ∃ δ > 0, ∀ y ∈ Icc s u, |y - x| < δ → (Q x → Q y)) →
      ∃ U : Set ℝ, IsOpen U ∧ ∀ x ∈ Icc s u, (x ∈ U ↔ Q x) := by
    intro Q hQ
    choose! δ hδ h1 using hQ
    refine ⟨⋃ x ∈ {x | x ∈ Icc s u ∧ Q x}, ball x (δ x), isOpen_biUnion fun _ _ => isOpen_ball,
      fun y hy => ⟨fun h => ?_, fun h => mem_iUnion₂.2 ⟨y, ⟨hy, h⟩, mem_ball_self (hδ y hy)⟩⟩⟩
    obtain ⟨x, ⟨hx, hQx⟩, hyx⟩ := mem_iUnion₂.1 h
    exact h1 x hx y hy hyx hQx
  obtain ⟨U, hU, hU'⟩ := hop P fun x hx => by
    obtain ⟨δ, hδ, h1⟩ := rigid x hx; exact ⟨δ, hδ, fun y hy h => (h1 y hy h).1⟩
  obtain ⟨V, hV, hV'⟩ := hop (fun x => ¬ P x) fun x hx => by
    obtain ⟨δ, hδ, h1⟩ := rigid x hx; exact ⟨δ, hδ, fun y hy h => (not_congr (h1 y hy h)).1⟩
  intro x hx
  by_contra hPx
  obtain ⟨y, hy, hyU, hyV⟩ := isPreconnected_Icc U V hU hV
    (fun y hy => (em (P y)).imp (hU' y hy).2 (hV' y hy).2) ⟨s, hs0, (hU' s hs0).2 hPs⟩
    ⟨x, hx, (hV' x hx).2 hPx⟩
  exact (hV' y hy).1 hyV ((hU' y hy).1 hyU)

/-- A common incoming piece as an increasing change of time. -/
theorem fol_in (pa : IsPath a) (pb : IsPath b) (hs : s ∈ a.I) (ht : t ∈ b.I) (h : a.sameIn b s t) :
    ∃ u < s, ∃ ρ, ρ s = t ∧ Fol a.pos b.pos u s ρ := by
  obtain ⟨u, hu, σ, hσ, hF⟩ := (sameIn_iff pa pb hs ht).1 h
  refine ⟨-u, by linarith, fun r => -σ (-r), by show -σ (-s) = t; rw [hσ, neg_neg], ?_⟩
  exact fol_of_neg (by rw [neg_neg]; exact hF)

/-- **Common incoming pieces are matched.** -/
theorem matched_in (W : Pairs k T h B c c') {α β α' β' : ℝ} (ha : Help a c k α β) (hb : Help b c' k α' β')
    (hα : α < s) (hβ : s < β) (hα' : α' < t) (hβ' : t < β') (hk : chi k ≠ 0)
    (pa : IsPath a) (pb : IsPath b) (hs : a.fresh s) (ht : b.fresh t) (hin : a.sameIn b s t) :
    a.matchedIn b k s t := by
  have hsI := fresh_mem hs
  have htI := fresh_mem ht
  obtain ⟨u₀, hu₀, ρ, hρ, hF⟩ := fol_in pa pb hsI htI hin
  obtain ⟨p', S₀, k1', k2, k3, k4, fa⟩ := exists_freshInterval pa hs (max_lt hu₀ hα) hβ
  have k1 : u₀ < p' := (le_max_left _ _).trans_lt k1'
  have k1a : α < p' := (le_max_right _ _).trans_lt k1'
  obtain ⟨q', T₀, l1, l2, l3, l4, fb⟩ := exists_freshInterval pb ht hα' hβ'
  obtain ⟨u₁, hu₁, hu₁'⟩ : ∃ u₁ ∈ Ioo p' s, ρ u₁ > q' := by
    have h1 : ContinuousWithinAt ρ (Icc u₀ s) s := hF.cont s ⟨hu₀.le, le_rfl⟩
    have h2 : ∀ᶠ y in 𝓝[<] s, ρ y > q' := by
      have h3 : 𝓝[<] s ≤ 𝓝[Icc u₀ s] s := by
        rw [← nhdsWithin_Ico_eq_nhdsLT hu₀]; exact nhdsWithin_mono _ Ico_subset_Icc_self
      refine (h1.mono_left h3).eventually (lt_mem_nhds ?_)
      rw [hρ]; exact l2
    obtain ⟨y, h3, h4⟩ := (h2.and (Ioo_mem_nhdsLT k2)).exists
    exact ⟨y, h4, h3⟩
  have hF₁ : Fol a.pos b.pos u₁ s ρ := hF.mono' (k1.trans hu₁.1).le le_rfl
  have cρ := hF₁.cont
  have mρ := hF₁.mono
  have rρ : ∀ y ∈ Icc u₁ s, ρ y ∈ Icc q' t := fun y hy =>
    ⟨hu₁'.le.trans (mρ.monotoneOn ⟨le_rfl, hu₁.2.le⟩ hy hy.1), by
      rw [← hρ]; exact mρ.monotoneOn hy ⟨hu₁.2.le, le_rfl⟩ hy.2⟩
  set e₀ := u₁ + (s - u₁) / 5 with he₀
  set e₁ := u₁ + 2 * (s - u₁) / 5 with he₁
  set e₂ := u₁ + 3 * (s - u₁) / 5 with he₂
  set e₃ := u₁ + 4 * (s - u₁) / 5 with he₃
  have hsu := hu₁.2
  have m0 : e₀ ∈ Icc u₁ s := ⟨by linarith, by linarith⟩
  have m1 : e₁ ∈ Icc u₁ s := ⟨by linarith, by linarith⟩
  have m2 : e₂ ∈ Icc u₁ s := ⟨by linarith, by linarith⟩
  have m3 : e₃ ∈ Icc u₁ s := ⟨by linarith, by linarith⟩
  have r1 : ρ e₁ < ρ e₂ := mρ m1 m2 (by linarith)
  have r2 : ρ e₂ < ρ e₃ := mρ m2 m3 (by linarith)
  have em : ∀ {y}, y ∈ Icc u₁ s → y ∈ Icc p' S₀ := fun hy => ⟨hu₁.1.le.trans hy.1, hy.2.trans k3.le⟩
  have em' : ∀ {y}, y ∈ Icc u₁ s → ρ y ∈ Icc q' T₀ := fun hy =>
    ⟨(rρ _ hy).1, (rρ _ hy).2.trans l3.le⟩
  have ia := injOn_fresh fa
  have hne : a.pos e₀ ≠ a.pos e₁ := fun he => by
    have := ia (em m0) (em m1) he; linarith
  obtain ⟨N, N', hN, hN', hx, hx', hNN⟩ := t2_separation hne
  -- the helper of `b` merges inside the piece
  obtain ⟨j, t₂, ht₂, τ, g1, g2, g3, g4, g5⟩ := hb (ρ e₁) (ρ e₂) (ρ e₃)
    (l1.trans_le (em' m1).1) ((em' m3).2.trans_lt l4) r1 r2
    (fresh_sub fb (em' m1).1 (r1.trans r2) (em' m3).2) N' (hN'.mem_nhds (by rw [hF₁.pos _ m1]; exact hx'))
  have t2v : t₂ < ρ e₃ := ht₂.2.trans r2
  obtain ⟨s₂, hs₂, hs₂t⟩ : ∃ s₂ ∈ Ioo e₁ e₂, ρ s₂ = t₂ := by
    obtain ⟨y, hy, h1⟩ := intermediate_value_Icc (show e₁ ≤ e₂ by linarith)
      (cρ.mono (Icc_subset_Icc m1.1 m2.2)) ⟨ht₂.1.le, ht₂.2.le⟩
    refine ⟨y, ⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩, h1⟩
    · rintro rfl; linarith [ht₂.1]
    · rintro rfl; linarith [ht₂.2]
  have ms₂ : s₂ ∈ Icc u₁ s := ⟨m1.1.trans hs₂.1.le, hs₂.2.le.trans m2.2⟩
  have w0 : t₂ ∈ Icc t₂ (ρ e₃) := ⟨le_rfl, t2v.le⟩
  have hcon : a.pos s₂ = (c' j).pos (τ t₂) := by rw [g1.pos t₂ w0, ← hs₂t, hF₁.pos s₂ ms₂]
  -- the helper of `a`
  obtain ⟨i, p, -, S, hS, σ, A, hps, hsS, -⟩ := exists_tail ha (k1a.trans hu₁.1).le
    ((em m3).2.trans_lt k4) pa W.path hN (show u₁ < e₀ by linarith)
    (show e₀ < s₂ by linarith [hs₂.1]) (show s₂ < e₃ by linarith [hs₂.2])
    (fresh_sub fa hu₁.1.le (by linarith) (em m3).2) hx (show e₀ < s₂ by linarith [hs₂.1])
  have is : s₂ ∈ Icc e₀ S := ⟨A.lt₀.le.trans hps.le, hsS.le⟩
  have hfirst : (c i).firstAt (c' j) (σ S) (σ s₂) (τ t₂) := by
    refine ⟨A.fr'.2.1 (A.track.maps A.mS), A.track.mono is A.mS hsS,
      isolated_of_fresh (W.path i) A.fr' (A.track.maps is), g4.2.2 _ (g1.maps w0), ?_, disjoint_left.2 ?_⟩
    · rw [A.track.pos _ is, hcon]
    · rintro _ ⟨z, ⟨hzI, hz⟩, rfl⟩ ⟨y, ⟨hyI, hy⟩, he⟩
      rcases A.past_sub ⟨A.lt.le, le_rfl⟩ hyI hy with h1 | ⟨w, hw, rfl⟩
      · exact disjoint_left.1 hNN h1 (he ▸ g3 (mem_earlier hzI (le_of_lt hz)))
      · have hw' : w ∈ Icc u₁ s := ⟨m0.1.trans (A.lt₀.le.trans hw.1), hw.2.trans (hS.le.trans m3.2)⟩
        rw [A.track.pos w ⟨A.lt₀.le.trans hw.1, hw.2⟩, ← hF₁.pos w hw'] at he
        exact disjoint_left.1 g5 ⟨z, ⟨hzI, hz⟩, rfl⟩ (he ▸ mem_earlier (fb.2.1 (em' hw'))
          (mρ.monotoneOn hw' m3 (hw.2.trans hS.le)))
  have hrule := W.first i j _ _ _ hfirst
  have ta := A.twin hk pa (W.path i) (x := s₂) ⟨by linarith [hs₂.1], hsS⟩
  have c1 : Co (c i).pos a.pos (σ s₂) s₂ := ta.symm.co
  have c2 : Co a.pos b.pos s₂ t₂ :=
    ⟨s, by linarith [hs₂.2, m2.2], ρ, hs₂t, hF₁.mono' ms₂.1 le_rfl⟩
  have c3 : Co b.pos (c' j).pos t₂ (τ t₂) := ⟨ρ e₃, t2v, τ, rfl, g1.cont, g1.mono, g1.pos⟩
  have jI : τ t₂ ∈ (c' j).I := g4.2.1 (g1.maps w0)
  have o1 : OutT (c i) (c' j) k (σ s₂) (τ t₂) := (matchedOut_iff (W.path i) (W.path' j)
    (A.fr'.2.1 (A.track.maps is)) jI).1 (matchedOut_of_rule (W.path i) (W.path' j)
      (A.fr'.2.1 (A.track.maps is)) jI hrule ((c1.trans c2).trans c3))
  have o2 : OutT b (c' j) k t₂ (τ t₂) := ⟨ρ e₃, t2v, τ, rfl, g1⟩
  obtain ⟨v, hv, ρ', hρ', tr⟩ := (ta.outT (k := k)).trans (o1.trans o2.symm)
  -- the two clocks agree on a short piece
  have hs₂s : s₂ < s := by linarith [hs₂.2, m2.2]
  have t2T : t₂ < T₀ := by rw [← hs₂t]; exact (rρ _ ms₂).2.trans_lt l3
  obtain ⟨v', hv1, hv2, hv3, hv4⟩ : ∃ v' > s₂, v' ≤ v ∧ v' ≤ s ∧ ρ' v' < T₀ := by
    have h1 : ContinuousWithinAt ρ' (Icc s₂ v) s₂ := tr.cont s₂ ⟨le_rfl, hv.le⟩
    have h2 : 𝓝[>] s₂ ≤ 𝓝[Icc s₂ v] s₂ := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT hv]; exact nhdsWithin_mono _ Ioc_subset_Icc_self
    obtain ⟨y, h3, h4⟩ := (((h1.mono_left h2).eventually (gt_mem_nhds (hρ' ▸ t2T))).and
      (Ioo_mem_nhdsGT (lt_min hv hs₂s))).exists
    exact ⟨y, h4.1, h4.2.le.trans (min_le_left _ _), h4.2.le.trans (min_le_right _ _), h3⟩
  have hgood : Track a b k s₂ v' ρ := by
    have tr' := tr.mono' le_rfl hv2
    refine tr'.congr fun y hy => ?_
    have hy' : y ∈ Icc u₁ s := ⟨ms₂.1.trans hy.1, hy.2.trans hv3⟩
    have h1 := tr'.maps hy
    rw [hρ'] at h1
    refine injOn_fresh fb (em' hy') ⟨?_, h1.2.trans hv4.le⟩ ?_
    · refine le_trans ?_ h1.1
      rw [← hs₂t]; exact (rρ _ ms₂).1
    · rw [hF₁.pos y hy', tr'.pos y hy]
  have hfin := track_along (k := k) pa pb hs₂s
    ((Icc_subset_Icc ms₂.1 le_rfl).trans fun y hy => fa.2.1 (em hy))
    (fun y hy => fb.2.1 (em' ⟨ms₂.1.trans hy.1, hy.2⟩)) (hF₁.mono' ms₂.1 le_rfl) ⟨hv1, hv3⟩ hgood
  exact (matchedIn_iff pa pb hsI htI).2 ⟨s₂, hs₂s, ρ, hρ, hfin⟩

end IGBlueprint.Lib.N27_5Fin
