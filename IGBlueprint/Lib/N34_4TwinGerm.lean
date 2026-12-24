import IGBlueprint.Lib.N34_4RuleTwin
import IGBlueprint.Lib.N27_5Germ

/-! Node 34.4: two tame passages which run through the same points near a time are twins. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_4

/-- A change of clock given near a time extends to a change of clock of the whole line. -/
theorem exists_iso_extension {σ : ℝ → ℝ} {l u : ℝ} (hlu : l ≤ u)
    (hc : ContinuousOn σ (Icc l u)) (hm : StrictMonoOn σ (Icc l u)) :
    ∃ τ : ℝ ≃o ℝ, EqOn τ σ (Icc l u) := by
  set cl : ℝ → ℝ := fun r => max l (min r u) with hcl
  have hmem : ∀ r, cl r ∈ Icc l u := fun r =>
    ⟨le_max_left _ _, max_le hlu (min_le_right _ _)⟩
  have hmono : Monotone cl := fun x y h => max_le_max le_rfl (min_le_min h le_rfl)
  have hrest : Monotone fun r => r - cl r := by
    intro x y h
    have h1 : min y u ≤ min x u + (y - x) := by
      rcases le_total x u with hx | hx
      · rw [min_eq_left hx]; linarith [min_le_left y u]
      · rw [min_eq_right hx]; linarith [min_le_right y u]
    have h2 : cl y ≤ cl x + (y - x) := by
      refine max_le ?_ ?_
      · linarith [show l ≤ cl x from le_max_left _ _]
      · linarith [show min x u ≤ cl x from le_max_right _ _]
    show x - cl x ≤ y - cl y
    linarith
  set f : ℝ → ℝ := fun r => σ (cl r) + (r - cl r) with hf
  have hstrict : StrictMono f := by
    intro x y h
    have h1 := hmono h.le
    have h2 := hrest h.le
    simp only at h2
    rcases h1.lt_or_eq with h3 | h3
    · have := hm (hmem x) (hmem y) h3
      simp only [hf]; linarith
    · simp only [hf, h3]; linarith
  have hclc : Continuous cl := by fun_prop
  have hfc : Continuous f :=
    (hc.comp_continuous hclc hmem).add (continuous_id.sub hclc)
  have htop : Tendsto f atTop atTop := by
    refine Tendsto.congr' (f₁ := fun r => r + (σ u - u)) ?_
      (tendsto_atTop_add_const_right _ _ tendsto_id)
    filter_upwards [eventually_ge_atTop u] with r hr
    have : cl r = u := by simp only [hcl, min_eq_right hr, max_eq_right hlu]
    simp only [hf, this]; ring
  have hbot : Tendsto f atBot atBot := by
    refine Tendsto.congr' (f₁ := fun r => r + (σ l - l)) ?_
      (tendsto_atBot_add_const_right _ _ tendsto_id)
    filter_upwards [eventually_le_atBot l] with r hr
    have : cl r = l := by
      simp only [hcl, min_eq_left (hr.trans hlu), max_eq_left hr]
    simp only [hf, this]; ring
  refine ⟨hstrict.orderIsoOfSurjective f (hfc.surjective htop hbot), fun r hr => ?_⟩
  have : cl r = r := by simp only [hcl, min_eq_left hr.2, max_eq_right hr.1]
  show f r = σ r
  simp only [hf, this, sub_self, add_zero]

/-- **Twins from a germ of positions.** -/
theorem twin_of_germ {a a' : Passage} (ha : Tame a) (ha' : Tame a') {s ε : ℝ} (hε : 0 < ε)
    {σ : ℝ → ℝ} (hc : ContinuousOn σ (Icc (s - ε) (s + ε)))
    (hm : StrictMonoOn σ (Icc (s - ε) (s + ε)))
    (heq : ∀ r ∈ Icc (s - ε) (s + ε), a'.pos (σ r) = a.pos r) :
    ∃ (τ : ℝ ≃o ℝ) (c : ℤ), τ s = σ s ∧ Twin a a' s c τ := by
  obtain ⟨τ, hτ⟩ := exists_iso_extension (by linarith : s - ε ≤ s + ε) hc hm
  have hsI : s ∈ Icc (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
  have hτs : τ s = σ s := hτ hsI
  have hτc : Continuous τ := τ.toHomeomorph.continuous
  obtain ⟨d, hd, -, -, -, hA⟩ := ha.arcs s
  obtain ⟨d', hd', -, -, -, hB⟩ := ha'.arcs (τ s)
  obtain ⟨e, he, h1⟩ := Metric.tendsto_nhds_nhds.1 (hτc.tendsto s) d' hd'
  set η := min (min e d) ε with hη
  have hη0 : 0 < η := lt_min (lt_min he hd) hε
  have hηe : η ≤ e := (min_le_left _ _).trans (min_le_left _ _)
  have hηd : η ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have hηε : η ≤ ε := min_le_right _ _
  set D : Set (ℝ × ℝ) := (Ioo (s - η) (s + η) ×ˢ Ioo (s - η) (s + η)) ∩ {p | p.1 < p.2} with hD
  have h12 : Convex ℝ {p : ℝ × ℝ | p.1 < p.2} := by
    have := convex_halfSpace_lt (𝕜 := ℝ)
      (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear 0
    simpa [sub_neg] using this
  have hDc : IsPreconnected D :=
    (((convex_Ioo _ _).prod (convex_Ioo _ _)).inter h12).isPreconnected
  have hε' : ∀ x ∈ Ioo (s - η) (s + η), x ∈ Icc (s - ε) (s + ε) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd'' : ∀ x ∈ Ioo (s - η) (s + η), x ∈ Icc (s - d) (s + d) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have himg : ∀ x ∈ Ioo (s - η) (s + η), τ x ∈ Icc (τ s - d') (τ s + d') := by
    intro x hx
    have h2 : dist x s < e := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h3 := h1 h2
    rw [Real.dist_eq, abs_lt] at h3
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hsec : ∀ p ∈ D, p ∈ secantDomain (Icc (s - d) (s + d)) ∧
      (τ p.1, τ p.2) ∈ secantDomain (Icc (τ s - d') (τ s + d')) := fun p hp =>
    ⟨⟨hd'' _ hp.1.1, hd'' _ hp.1.2, hp.2⟩, himg _ hp.1.1, himg _ hp.1.2, τ.strictMono hp.2⟩
  set g : ℝ × ℝ → ℝ := fun p => a.arg p.1 p.2 - a'.arg (τ p.1) (τ p.2) with hg
  have hgc : ContinuousOn g D := by
    refine (hA.1.mono fun p hp => (hsec p hp).1).sub ?_
    refine hB.1.comp (f := fun p : ℝ × ℝ => (τ p.1, τ p.2)) ?_ fun p hp => (hsec p hp).2
    exact ((hτc.comp continuous_fst).prodMk (hτc.comp continuous_snd)).continuousOn
  have hint : ∀ p ∈ D, ∃ n : ℤ, g p = n * fullTurn := by
    intro p hp
    have h2 := hA.2 p (hsec p hp).1
    have h3 := hB.2 _ (hsec p hp).2
    dsimp only at h3
    rw [hτ (hε' _ hp.1.1), hτ (hε' _ hp.1.2), heq _ (hε' _ hp.1.1),
      heq _ (hε' _ hp.1.2)] at h3
    obtain ⟨n, hn⟩ := N27_5.argOf_sub h2 h3
    refine ⟨n, ?_⟩
    simp only [hg]
    rw [hτ (hε' _ hp.1.1), hτ (hε' _ hp.1.2), hn]; ring
  have hp₀ : ((s - η / 2, s + η / 2) : ℝ × ℝ) ∈ D :=
    ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      show s - η / 2 < s + η / 2 by linarith⟩
  obtain ⟨c, hcg⟩ := hint _ hp₀
  have hft : (0 : ℝ) < fullTurn := Real.two_pi_pos
  have hconst : ∀ p ∈ D, g p = c * fullTurn := by
    intro p hp
    obtain ⟨n, hn⟩ := hint p hp
    rcases lt_trichotomy n c with h | h | h
    · have h2 : (n : ℝ) + 1 ≤ c := by exact_mod_cast h
      have h3 : ((n : ℝ) + 1 / 2) * fullTurn ∈ Icc (g p) (g (s - η / 2, s + η / 2)) := by
        rw [hn, hcg]
        exact ⟨by nlinarith, by nlinarith⟩
      obtain ⟨q, hq, hq'⟩ := hDc.intermediate_value hp hp₀ hgc h3
      obtain ⟨m, hm'⟩ := hint q hq
      have h4 : (m : ℝ) = n + 1 / 2 := mul_right_cancel₀ hft.ne' (hm'.symm.trans hq')
      have h5 : (2 * m : ℤ) = 2 * n + 1 := by
        exact_mod_cast (show (2 * m : ℝ) = 2 * n + 1 by linarith)
      omega
    · rw [hn, h]
    · have h2 : (c : ℝ) + 1 ≤ n := by exact_mod_cast h
      have h3 : ((c : ℝ) + 1 / 2) * fullTurn ∈ Icc (g (s - η / 2, s + η / 2)) (g p) := by
        rw [hn, hcg]
        exact ⟨by nlinarith, by nlinarith⟩
      obtain ⟨q, hq, hq'⟩ := hDc.intermediate_value hp₀ hp hgc h3
      obtain ⟨m, hm'⟩ := hint q hq
      have h4 : (m : ℝ) = c + 1 / 2 := mul_right_cancel₀ hft.ne' (hm'.symm.trans hq')
      have h5 : (2 * m : ℤ) = 2 * c + 1 := by
        exact_mod_cast (show (2 * m : ℝ) = 2 * c + 1 by linarith)
      omega
  refine ⟨τ, c, hτs, ?_, ?_⟩
  · filter_upwards [Icc_mem_nhds (show s - ε < s by linarith) (show s < s + ε by linarith)]
      with r hr
    rw [hτ hr, heq r hr]
  · have hN : Ioo (s - η) (s + η) ×ˢ Ioo (s - η) (s + η) ∈ 𝓝 (s, s) := by
      have : Ioo (s - η) (s + η) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
      exact prod_mem_nhds this this
    filter_upwards [hN] with p hp hlt
    have := hconst p ⟨hp, hlt⟩
    simp only [hg] at this
    rw [mul_comm]; linarith

/-- **The meeting rule from passages with the same germs.** The body of `MeetRuleAt` holds at a
meeting of `a` and `b` if the alternative holds for two passages which run through the same points
near the meeting and have the offset difference of `a` and `b` up to whole periods. -/
theorem meet_of_germ {k : ℝ} {a b a' b' : Passage} (ha : Tame a) (hb : Tame b) (ha' : Tame a')
    (hb' : Tame b') {s t ε : ℝ} (hε : 0 < ε) {σ τ : ℝ → ℝ}
    (hσc : ContinuousOn σ (Icc (s - ε) (s + ε))) (hσm : StrictMonoOn σ (Icc (s - ε) (s + ε)))
    (hσ : ∀ r ∈ Icc (s - ε) (s + ε), a'.pos (σ r) = a.pos r)
    (hτc : ContinuousOn τ (Icc (t - ε) (t + ε))) (hτm : StrictMonoOn τ (Icc (t - ε) (t + ε)))
    (hτ : ∀ r ∈ Icc (t - ε) (t + ε), b'.pos (τ r) = b.pos r)
    (ho : ∃ j : ℤ, b'.offset - a'.offset = b.offset - a.offset + j * period k)
    (h1 : a'.sameIn b' (σ s) (τ t) →
      a'.matchedIn b' k (σ s) (τ t) ∧ a'.matchedOut b' k (σ s) (τ t))
    (h2 : ¬ a'.sameIn b' (σ s) (τ t) → a'.rule b' k (σ s) (τ t)) :
    ∃ A B : Passage, Tame A ∧ Tame B ∧ A.pos = a.pos ∧ B.pos = b.pos ∧
      (∃ j : ℤ, B.offset - A.offset = b.offset - a.offset + j * period k) ∧
      (A.sameIn B s t → A.matchedIn B k s t ∧ A.matchedOut B k s t) ∧
      (¬ A.sameIn B s t → A.rule B k s t) := by
  obtain ⟨σ', cA, hσs, hA⟩ := twin_of_germ ha ha' hε hσc hσm hσ
  obtain ⟨τ', cB, hτt, hB⟩ := twin_of_germ hb hb' hε hτc hτm hτ
  obtain ⟨j, hj⟩ := ho
  set B : Passage :=
    { b with offset := a.offset + (b'.offset - a'.offset) + ((cA - cB : ℤ) : ℝ) * period k } with hBd
  have hbB : Tame B := ⟨hb.all, hb.cont, hb.arcs, hb.proper⟩
  have hBB : Twin B b' t cB τ' := ⟨hB.pos, hB.arg⟩
  have hoff : B.offset - a.offset = b'.offset - a'.offset + ((cA - cB : ℤ) : ℝ) * period k := by
    simp only [hBd]; ring
  rw [← hσs, ← hτt] at h1 h2
  have h := meet_twin ha hbB ha' hb' hA hBB hoff h1 h2
  refine ⟨a, B, ha, hbB, rfl, rfl, ⟨j + (cA - cB), ?_⟩, h.1, h.2⟩
  rw [hoff, hj]; push_cast; ring

end IGBlueprint.Lib.N34_4
