import IGBlueprint.Lib.N77_5FinPrdFgoPin

/-!
# 77.5, clean ribbons: near a contact on the flank of the first ribbon

`chain_up`, `chain_down`: the translates through a contact of a line with its translate, in the order of the times.
`off_times`: a neighbourhood without the translates at given times. `fill_side`: if one side of a line at a flank point is off the stubs
and has points of the ribbon, then this side is in the disk of the ribbon.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N77_5FinPrd.Cln

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)
open IGBlueprint.Lib.N29_5Fin (deck_add Below)
open IGBlueprint.Lib.N77_2Fin (Cuts contact_order proper_deck deck_cancel local_finite)

/-! ### The translates through a contact -/

section chain

variable {f : ℝ → ℂ} (h : Cuts f)
include h

theorem deck_inj (n : ℤ) {x y : ℝ} (e : deck n (f x) = deck n (f y)) : x = y :=
  h.line.inj (N77_5Tips.deck_injective n e)

omit h in
/-- The next contact after a contact. -/
theorem step {n : ℕ} {s₀ s₁ u : ℝ} (e : f s₀ = deck 1 (f s₁)) (hu : f s₀ = deck ((n + 1 + 1 : ℕ) : ℤ) (f u)) :
    f s₁ = deck ((n + 1 : ℕ) : ℤ) (f u) := by
  have h1 : deck (-1) (f s₀) = f s₁ := by rw [e, deck_cancel]
  rw [← h1, hu, deck_add]
  congr 1; push_cast; ring

theorem order1 {s₀ s₁ t₀ t₁ : ℝ} (e : f s₀ = deck 1 (f s₁)) (e' : f t₀ = deck 1 (f t₁)) (hs : s₀ < t₀) : s₁ < t₁ :=
  contact_order h.line (proper_deck h.line 1) h.below e e' hs

theorem up_ge : ∀ (n : ℕ) {s₀ s₁ : ℝ}, f s₀ = deck 1 (f s₁) → s₀ < s₁ → ∀ u, f s₀ = deck ((n + 1 : ℕ) : ℤ) (f u) → s₁ ≤ u := by
  intro n
  induction n with
  | zero => intro s₀ s₁ e _ u hu; exact (deck_inj h 1 (e.symm.trans (by simpa using hu))).le
  | succ n ih =>
    intro s₀ s₁ e hs u hu
    have h1 := step e hu
    obtain ⟨v, hv⟩ := h.next (by push_cast; omega) h1
    have h2 := order1 h e hv hs
    exact h2.le.trans (ih hv h2 u h1)

theorem up_le : ∀ (n : ℕ) {s₀ s₁ : ℝ}, f s₀ = deck 1 (f s₁) → s₁ < s₀ → ∀ u, f s₀ = deck ((n + 1 : ℕ) : ℤ) (f u) → u ≤ s₁ := by
  intro n
  induction n with
  | zero => intro s₀ s₁ e _ u hu; exact (deck_inj h 1 (e.symm.trans (by simpa using hu))).ge
  | succ n ih =>
    intro s₀ s₁ e hs u hu
    have h1 := step e hu
    obtain ⟨v, hv⟩ := h.next (by push_cast; omega) h1
    have h2 := order1 h hv e hs
    exact (ih hv h2 u h1).trans h2.le

omit h in
theorem dn_step {n : ℕ} {s₀ u v : ℝ} (hu : f u = deck ((n + 1 : ℕ) : ℤ) (f s₀)) (hv : f u = deck 1 (f v)) : f v = deck (n : ℤ) (f s₀) := by
  have h1 : deck (-1) (f u) = f v := by rw [hv, deck_cancel]
  rw [← h1, hu, deck_add]
  congr 1; push_cast; ring

theorem dn_le : ∀ (n : ℕ) {s₀ s₁ : ℝ}, f s₀ = deck 1 (f s₁) → s₀ < s₁ → ∀ u, f u = deck (n : ℤ) (f s₀) → u ≤ s₀ := by
  intro n
  induction n with
  | zero => intro s₀ s₁ e _ u hu; exact (h.line.inj (by simpa [deck] using hu)).le
  | succ n ih =>
    intro s₀ s₁ e hs u hu
    obtain ⟨v, hv⟩ := h.next (by push_cast; omega) hu
    have h1 := ih e hs v (dn_step hu hv)
    by_contra hn
    exact absurd ((order1 h e hv (not_le.1 hn)).trans_le h1) (not_lt.2 hs.le)

theorem dn_ge : ∀ (n : ℕ) {s₀ s₁ : ℝ}, f s₀ = deck 1 (f s₁) → s₁ < s₀ → ∀ u, f u = deck (n : ℤ) (f s₀) → s₀ ≤ u := by
  intro n
  induction n with
  | zero => intro s₀ s₁ e _ u hu; exact (h.line.inj (by simpa [deck] using hu)).ge
  | succ n ih =>
    intro s₀ s₁ e hs u hu
    obtain ⟨v, hv⟩ := h.next (by push_cast; omega) hu
    have h1 := ih e hs v (dn_step hu hv)
    by_contra hn
    exact absurd (h1.trans_lt (order1 h hv e (not_le.1 hn))) (not_lt.2 hs.le)

omit h in
theorem flip {k : ℤ} {x y : ℝ} (e : f x = deck k (f y)) : f y = deck (-k) (f x) := by rw [e, deck_cancel]

/-- The first time is before the second one. -/
theorem chain_up {s₀ s₁ : ℝ} (e : f s₀ = deck 1 (f s₁)) (hs : s₀ < s₁) :
    (∀ k : ℤ, 1 ≤ k → ∀ u, f s₀ = deck k (f u) → s₁ ≤ u) ∧ ∀ k : ℤ, k ≤ 0 → ∀ u, f s₀ = deck k (f u) → u ≤ s₀ := by
  constructor
  · intro k hk u hu
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = ((n + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by push_cast; omega⟩
    exact up_ge h n e hs u hu
  · intro k hk u hu
    obtain ⟨n, hn⟩ : ∃ n : ℕ, -k = (n : ℤ) := ⟨(-k).toNat, by omega⟩
    exact dn_le h n e hs u (hn ▸ flip hu)

/-- The second time is before the first one. -/
theorem chain_down {s₀ s₁ : ℝ} (e : f s₀ = deck 1 (f s₁)) (hs : s₁ < s₀) :
    (∀ k : ℤ, 1 ≤ k → ∀ u, f s₀ = deck k (f u) → u ≤ s₁) ∧ ∀ k : ℤ, k ≤ 0 → ∀ u, f s₀ = deck k (f u) → s₀ ≤ u := by
  constructor
  · intro k hk u hu
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = ((n + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by push_cast; omega⟩
    exact up_le h n e hs u hu
  · intro k hk u hu
    obtain ⟨n, hn⟩ : ∃ n : ℕ, -k = (n : ℤ) := ⟨(-k).toNat, by omega⟩
    exact dn_ge h n e hs u (hn ▸ flip hu)

omit h in
theorem ne_times {s₀ s₁ : ℝ} (e : f s₀ = deck 1 (f s₁)) : s₀ ≠ s₁ := by
  rintro rfl
  exact N29_5Fin.deck_ne (m := 0) (n := 1) (by norm_num) (f s₀) (by rw [← e]; simp [deck])

/-- A common point with any other translate is a contact with a neighbour. -/
theorem near_one {k : ℤ} (hk : k ≠ 0) {s u : ℝ} (e : f s = deck k (f u)) : (∃ v, f s = deck 1 (f v)) ∨ ∃ v, f v = deck 1 (f s) := by
  rcases lt_or_gt_of_ne hk with h1 | h1
  · right
    have h2 := flip e
    have h3 : f s ∉ downSet (deck (-1) ∘ f) := by
      have := h.le (m := -1) (n := 0) (by omega)
      rw [N29_5Fin.deck_zero_comp] at this
      exact this.up h.line s
    have h4 : f s ∉ upSet (deck (-1) ∘ f) := by
      rw [e]; exact (h.le (m := k) (n := -1) (by omega)).down (proper_deck h.line k) u
    obtain ⟨v, hv⟩ := N29_5Fin.mem_range_of_notMem (proper_deck h.line (-1)) h4 h3
    refine ⟨v, ?_⟩
    have hv' : f s = deck (-1) (f v) := hv.symm
    rw [hv', deck_add]; simp [deck]
  · left; exact h.next (by omega) e

end chain

/-- **A neighbourhood without the translates at given times.** -/
theorem off_times {f : ℝ → ℂ} (hf : ProperLine f) {K : Set ℝ} (hK : IsClosed K) (J : Set ℤ) {w : ℂ}
    (hw : ∀ k ∈ J, ∀ u ∈ K, deck k (f u) ≠ w) : ∃ O ∈ 𝓝 w, ∀ y ∈ O, ∀ k ∈ J, ∀ u ∈ K, deck k (f u) ≠ y := by
  obtain ⟨M, hM⟩ := local_finite hf w
  have hcl : ∀ k : ℤ, IsClosed ((deck k ∘ f) '' K) := by
    intro n
    have hp := proper_deck hf n
    have : IsClosedEmbedding (deck n ∘ f) := by
      refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hp.cont hp.inj ?_
      refine IsProperMap.isClosedMap (isProperMap_iff_tendsto_cocompact.2 ⟨hp.cont, ?_⟩)
      rw [cocompact_eq_atBot_atTop, tendsto_sup, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded, ← tendsto_norm_atTop_iff_cobounded]
      exact ⟨hp.tendsto_norm_atBot, hp.tendsto_norm_atTop⟩
    exact this.isClosedMap _ hK
  have hfin : ∀ k ∈ Finset.Icc (-(M : ℤ)) M, ∀ᶠ y in 𝓝 w, k ∈ J → ∀ u ∈ K, deck k (f u) ≠ y := by
    intro k _
    by_cases hk : k ∈ J
    · filter_upwards [(hcl k).isOpen_compl.mem_nhds (show w ∈ ((deck k ∘ f) '' K)ᶜ from fun ⟨u, hu, e⟩ => hw k hk u hu e)] with y hy _ u hu e
      exact hy ⟨u, hu, e⟩
    · exact Eventually.of_forall fun _ h => absurd h hk
  refine ⟨_, inter_mem (ball_mem_nhds w one_pos) ((Finset.eventually_all _).2 hfin), ?_⟩
  rintro y ⟨hy1, hy2⟩ k hk u hu e
  have h1 := hM k u (e ▸ hy1)
  exact hy2 k (Finset.mem_Icc.2 (by omega)) hk u hu e

theorem ball_nhds' {x : Sph} {ε : ℝ} (hε : 0 < ε) : sBall x ε ∈ 𝓝 x := by
  have h := (N15_1.continuous_sdist x).continuousAt (x := x)
  exact h.preimage_mem_nhds (Iio_mem_nhds (by rw [CurveBorel.sdist_self]; exact hε))

/-- **One side at a flank point is in the disk of the ribbon.** -/
theorem fill_side {B : Ribbon} {R : Region} (hB : B.valid) (hF : flankFull B R) (hd : Disjoint B.outer R)
    {ℓ : ℝ → ℂ} (hℓ : ProperLine ℓ) {S S' : Set ℂ} (hS : SidePair ℓ S S') {t : ℝ} {O : Set ℂ} (hO : O ∈ 𝓝 (ℓ t))
    (h1 : ∀ y ∈ S ∩ O, pt (Complex.exp y) ∉ R) (h2 : ∀ M ∈ 𝓝 (ℓ t), ∃ y ∈ S ∩ M, pt (Complex.exp y) ∈ B.inner)
    (hz : pt (Complex.exp (ℓ t)) ∈ R) : ∃ M ∈ 𝓝 (ℓ t), ∀ y ∈ S ∩ M, pt (Complex.exp y) ∈ B.outer := by
  obtain ⟨⟨⟨hun, hcc⟩, -, -⟩, hio, hcl, -⟩ := hB
  have hbij : BijOn B.chart half B.outer := hun.2.2.1
  set Φ : ℂ → Sph := fun y => pt (Complex.exp y) with hΦ
  have hΦc : Continuous Φ := OnePoint.continuous_coe.comp Complex.continuous_exp
  have h3 : ∀ n : ℕ, ∃ y x, y ∈ S ∩ ball (ℓ t) (1 / ((n : ℝ) + 1)) ∧ x ∈ half ∧ B.chart x = Φ y ∧ Φ y ∈ B.inner := by
    intro n
    obtain ⟨y, hy, hyB⟩ := h2 _ (ball_mem_nhds _ (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    obtain ⟨x, hx, e⟩ := hbij.surjOn (hio hyB)
    exact ⟨y, x, hy, hx, e, hyB⟩
  choose y x hy hx hxy hyB using h3
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hyt : Tendsto y 𝒰 (𝓝 (ℓ t)) := by
    refine (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)).mono_left h𝒰
    exact (mem_ball.1 (hy n).2).le
  obtain ⟨u, -, hu⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map x) (by simp)
  have hu' : Tendsto x 𝒰 (𝓝 u) := hu
  have hucl : u ∈ closure half := mem_closure_of_tendsto hu' (Eventually.of_forall hx)
  have hcu : B.chart u = Φ (ℓ t) := by
    have a1 : Tendsto (B.chart ∘ x) 𝒰 (𝓝 (B.chart u)) := (hcc u hucl).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hu', Eventually.of_forall fun n => subset_closure (hx n)⟩)
    have a2 : Tendsto (B.chart ∘ x) 𝒰 (𝓝 (Φ (ℓ t))) := ((hΦc.tendsto _).comp hyt).congr fun n => (hxy n).symm
    exact tendsto_nhds_unique a1 a2
  have hzo : Φ (ℓ t) ∉ B.outer := fun h => disjoint_left.1 hd h hz
  have hunot : u ∉ half := fun h => hzo (hcu ▸ hbij.mapsTo h)
  have hflank : B.chart u ∈ B.endFlanks := by
    by_contra hn
    refine hzo (hcl ⟨mem_closure_of_tendsto ((hΦc.tendsto _).comp hyt) (Eventually.of_forall hyB), hcu ▸ hn⟩)
  obtain ⟨δ, hδ, h4⟩ := hF u ⟨hucl, hunot⟩ hflank
  have hO' : O ∩ Φ ⁻¹' sBall (B.chart u) δ ∈ 𝓝 (ℓ t) :=
    inter_mem hO (hΦc.continuousAt (by rw [hcu]; exact ball_nhds' hδ))
  obtain ⟨M, hM, T, hT, hMT, hTO⟩ := N34_4.side_locally hℓ hS t hO'
  refine ⟨M, hM, fun p hp => ?_⟩
  have h5 : ∀ᶠ n in (𝒰 : Filter ℕ), connectedComponentIn (sBall (B.chart u) δ \ R) (B.chart (x n)) ⊆ B.outer :=
    (tendsto_nhdsWithin_iff.2 ⟨hu', Eventually.of_forall hx⟩ : Tendsto x 𝒰 (𝓝[half] u)).eventually h4
  obtain ⟨n, h6, h7⟩ := (h5.and (hyt.eventually_mem hM)).exists
  have hsub : Φ '' T ⊆ sBall (B.chart u) δ \ R := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(hTO hq).2.2, h1 q ⟨(hTO hq).1, (hTO hq).2.1⟩⟩
  rw [hxy n] at h6
  exact h6 ((hT.image _ hΦc.continuousOn).subset_connectedComponentIn ⟨_, hMT ⟨(hy n).1, h7⟩, rfl⟩ hsub ⟨p, hMT hp, rfl⟩)

end IGBlueprint.Lib.N77_5FinPrd.Cln
