import IGBlueprint.Lib.N76_4BridgeLaw
import IGBlueprint.Lib.CurveBorel
import SupercriticalConformalCovariance.Selection.JVN

/-!
# The measurable choice of the diagonal welding

`weld_select_of_analytic`: the measurable selection of the welding follows once the welding relation
contains, over almost every configuration, a non-empty section of an analytic relation on a Polish
code of the configuration. The selection is the analytic uniformization theorem; all bridge laws
give the configuration one law.

`chain_bound`: for a compact, strictly monotone relation on the line, the pairs of a compact set of
equivalent points away from the diagonal are joined by chains of bounded length. So "every pair
identified by the curve is equivalent under the seam relation" can be written with countably many
chain bounds and closed relations.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open IGBlueprint

namespace IGBlueprint.Lib.N76_4Select

/-! ### Selection from an analytic relation -/

/-- The topology of curves is that of the curve metric, so it is Polish and Borel. -/
lemma curve_polish : PolishSpace Curve ∧ BorelSpace Curve := by
  have e : IGBlueprint.curveTopology
      = (inferInstance : MetricSpace Curve).toUniformSpace.toTopologicalSpace :=
    IGBlueprint.Lib.CurveBorel.topology_eq_generateFrom.symm
  rw [e]
  exact ⟨inferInstance, inferInstance⟩

theorem weld_select_of_analytic (γ T ℓ : ℝ) (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    {Y : Type} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (κ : Measure (ℝ × Fld quantumStrip) → Y) (hκ : Measurable κ)
    (G : Set (Y × Curve)) (hG : AnalyticSet G)
    (hweld : ∀ R, bridgeBeads γ T ℓ P q R → ∀ᵐ D ∂R,
      (∃ A, (κ (bridgeConfiguration T D), A) ∈ G) ∧
        ∀ A, (κ (bridgeConfiguration T D), A) ∈ G → diagonalWeld γ ℓ D T A) :
    ∃ f : Measure (ℝ × Fld quantumStrip) → Curve, Measurable f ∧
      ∀ R, bridgeBeads γ T ℓ P q R →
        ∀ᵐ D ∂R, diagonalWeld γ ℓ D T (f (bridgeConfiguration T D)) := by
  by_cases h : ∃ R, bridgeBeads γ T ℓ P q R
  swap
  · exact ⟨fun _ => default, measurable_const, fun R hR => absurd ⟨R, hR⟩ h⟩
  obtain ⟨R0, hR0⟩ := h
  haveI := hR0.1
  haveI := curve_polish.1
  haveI := curve_polish.2
  obtain ⟨f0, hf0, hm⟩ := SupercriticalConformalCovariance.Selection.analytic_uniformization hG
  have hc : Measurable (bridgeConfiguration T) := IGBlueprint.Lib.N76_4.config_measurable T
  have hκc : Measurable (fun D => κ (bridgeConfiguration T D)) := hκ.comp hc
  set ν : Measure Y := R0.map (fun D => κ (bridgeConfiguration T D)) with hν
  have hae : AEMeasurable f0 ν := SupercriticalConformalCovariance.Selection.umap_aemeasurable hm ν
  refine ⟨fun c => hae.mk f0 (κ c), hae.measurable_mk.comp hκ, fun R hR => ?_⟩
  haveI := hR.1
  have hlaw : R.map (fun D => κ (bridgeConfiguration T D)) = ν := by
    have e : ∀ R' : Measure BeadSequence, R'.map (fun D => κ (bridgeConfiguration T D))
        = (R'.map (bridgeConfiguration T)).map κ := fun R' => (Measure.map_map hκ hc).symm
    rw [hν, e, e, IGBlueprint.Lib.N76_4.bridge_config γ T ℓ P q R R0 hR hR0]
  have h1 : ∀ᵐ D ∂R, f0 (κ (bridgeConfiguration T D)) = hae.mk f0 (κ (bridgeConfiguration T D)) := by
    have h2 : ∀ᵐ y ∂R.map (fun D => κ (bridgeConfiguration T D)), f0 y = hae.mk f0 y := by
      rw [hlaw]; exact hae.ae_eq_mk
    exact ae_of_ae_map hκc.aemeasurable h2
  filter_upwards [h1, hweld R hR] with D e hD
  obtain ⟨⟨A, hA⟩, hs⟩ := hD
  have hsel := hf0 (κ (bridgeConfiguration T D)) ⟨(κ (bridgeConfiguration T D), A), hA, rfl⟩
  rw [e] at hsel
  exact hs _ hsel

/-! ### Chain bounds for a strictly monotone relation -/

/-- Points joined by at most `n` steps of `S` in either direction. -/
def chain (S : Set (ℝ × ℝ)) : ℕ → Set (ℝ × ℝ)
  | 0 => {p | p.1 = p.2}
  | n + 1 => chain S n ∪ {p | ∃ y, (p.1, y) ∈ chain S n ∧ ((y, p.2) ∈ S ∨ (p.2, y) ∈ S)}

lemma chain_mono (S : Set (ℝ × ℝ)) : Monotone (chain S) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

lemma isClosed_chain {S : Set (ℝ × ℝ)} (hS : IsCompact S) (n : ℕ) : IsClosed (chain S n) := by
  induction n with
  | zero => exact isClosed_eq continuous_fst continuous_snd
  | succ n ih =>
    refine ih.union ?_
    set C : Set ℝ := Prod.fst '' S ∪ Prod.snd '' S with hC
    have hCc : IsCompact C := (hS.image continuous_fst).union (hS.image continuous_snd)
    haveI : CompactSpace C := isCompact_iff_compactSpace.1 hCc
    set F : Set ((ℝ × ℝ) × C) := {z | (z.1.1, (z.2 : ℝ)) ∈ chain S n ∧
      (((z.2 : ℝ), z.1.2) ∈ S ∨ (z.1.2, (z.2 : ℝ)) ∈ S)} with hF
    have hy : Continuous fun z : (ℝ × ℝ) × C => (z.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    have hFc : IsClosed F := by
      refine (ih.preimage (Continuous.prodMk (continuous_fst.comp continuous_fst) hy)).inter ?_
      exact (hS.isClosed.preimage (hy.prodMk (continuous_snd.comp continuous_fst))).union
        (hS.isClosed.preimage ((continuous_snd.comp continuous_fst).prodMk hy))
    have e : {p : ℝ × ℝ | ∃ y, (p.1, y) ∈ chain S n ∧ ((y, p.2) ∈ S ∨ (p.2, y) ∈ S)}
        = Prod.fst '' F := by
      ext p
      constructor
      · rintro ⟨y, h1, h2⟩
        have hyC : y ∈ C := by
          rcases h2 with h2 | h2
          · exact Or.inl ⟨_, h2, rfl⟩
          · exact Or.inr ⟨_, h2, rfl⟩
        exact ⟨(p, ⟨y, hyC⟩), ⟨h1, h2⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, hz⟩
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ hFc

/-- A walk of `k` forward steps. -/
def Walk (S : Set (ℝ × ℝ)) (k : ℕ) (x y : ℝ) : Prop :=
  ∃ w : ℕ → ℝ, w 0 = x ∧ w k = y ∧ ∀ i < k, (w i, w (i + 1)) ∈ S

lemma Walk.mem_chain {S : Set (ℝ × ℝ)} {k : ℕ} {x y : ℝ} (h : Walk S k x y) :
    (x, y) ∈ chain S k ∧ (y, x) ∈ chain S k := by
  obtain ⟨w, h0, hk, hs⟩ := h
  have fwd : ∀ j ≤ k, (w 0, w j) ∈ chain S j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      exact Or.inr ⟨w j, ih (by omega), Or.inl (hs j (by omega))⟩
  have bwd : ∀ j ≤ k, (w k, w (k - j)) ∈ chain S j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      refine Or.inr ⟨w (k - j), ih (by omega), Or.inr ?_⟩
      have := hs (k - (j + 1)) (by omega)
      rwa [show k - (j + 1) + 1 = k - j by omega] at this
  refine ⟨h0 ▸ hk ▸ fwd k le_rfl, ?_⟩
  have := bwd k le_rfl
  rwa [Nat.sub_self, h0, hk] at this

section

variable {S : Set (ℝ × ℝ)} (hmono : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 0 < (q.1 - p.1) * (q.2 - p.2))

include hmono

lemma snd_unique {a b b' : ℝ} (h : (a, b) ∈ S) (h' : (a, b') ∈ S) : b = b' := by
  by_contra hne
  have := hmono _ h _ h' (fun e => hne (Prod.ext_iff.1 e).2)
  simp at this

lemma fst_unique {a a' b : ℝ} (h : (a, b) ∈ S) (h' : (a', b) ∈ S) : a = a' := by
  by_contra hne
  have := hmono _ h _ h' (fun e => hne (Prod.ext_iff.1 e).1)
  simp at this

lemma exists_walk {x y : ℝ} (h : Relation.EqvGen (fun a b => (a, b) ∈ S) x y) :
    ∃ k, Walk S k x y ∨ Walk S k y x := by
  have concat : ∀ k l x y z, Walk S k x y → Walk S l y z → Walk S (k + l) x z := by
    rintro k l x y z ⟨w, w0, wk, ws⟩ ⟨v, v0, vl, vs⟩
    refine ⟨fun i => if i ≤ k then w i else v (i - k), by simp [w0], ?_, fun i hi => ?_⟩
    · by_cases hl : l = 0
      · subst hl; simp [wk, ← v0, vl]
      · simp only [show ¬ k + l ≤ k by omega, if_false, Nat.add_sub_cancel_left, vl]
    · dsimp only
      rcases lt_trichotomy i k with hik | hik | hik
      · rw [if_pos (by omega : i ≤ k), if_pos (by omega : i + 1 ≤ k)]
        exact ws i hik
      · subst hik
        rw [if_pos le_rfl, if_neg (by omega : ¬ i + 1 ≤ i), wk, ← v0,
          show i + 1 - i = 1 by omega]
        exact vs 0 (by omega)
      · rw [if_neg (by omega : ¬ i ≤ k), if_neg (by omega : ¬ i + 1 ≤ k),
          show i + 1 - k = (i - k) + 1 by omega]
        exact vs (i - k) (by omega)
  have sameEnd : ∀ k l x y z, k ≤ l → Walk S k x y → Walk S l z y → Walk S (l - k) z x := by
    rintro k l x y z hkl ⟨w, w0, wk, ws⟩ ⟨v, v0, vl, vs⟩
    have key : ∀ j ≤ k, w (k - j) = v (l - j) := by
      intro j
      induction j with
      | zero => intro _; simp [wk, vl]
      | succ j ih =>
        intro hj
        have h1 := ws (k - (j + 1)) (by omega)
        have h2 := vs (l - (j + 1)) (by omega)
        rw [show k - (j + 1) + 1 = k - j by omega] at h1
        rw [show l - (j + 1) + 1 = l - j by omega, ← ih (by omega)] at h2
        exact fst_unique hmono h1 h2
    have := key k le_rfl
    rw [Nat.sub_self, w0] at this
    exact ⟨v, v0, this.symm, fun i hi => vs i (by omega)⟩
  have sameStart : ∀ k l x y z, k ≤ l → Walk S k y x → Walk S l y z → Walk S (l - k) x z := by
    rintro k l x y z hkl ⟨w, w0, wk, ws⟩ ⟨v, v0, vl, vs⟩
    have key : ∀ j ≤ k, w j = v j := by
      intro j
      induction j with
      | zero => intro _; rw [w0, v0]
      | succ j ih =>
        intro hj
        have h1 := ws j (by omega)
        have h2 := vs j (by omega)
        rw [← ih (by omega)] at h2
        exact snd_unique hmono h1 h2
    refine ⟨fun i => v (k + i), ?_, ?_, fun i hi => ?_⟩
    · simp only [Nat.add_zero, ← key k le_rfl, wk]
    · simp only [show k + (l - k) = l by omega, vl]
    · exact vs (k + i) (by omega)
  induction h with
  | rel a b hab =>
    exact ⟨1, Or.inl ⟨fun i => if i = 0 then a else b, by simp, by simp, fun i hi => by
      have : i = 0 := by omega
      subst this; simpa using hab⟩⟩
  | refl a => exact ⟨0, Or.inl ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  | symm a b _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k, hk.symm⟩
  | trans a b c _ _ ih1 ih2 =>
    obtain ⟨k, hk⟩ := ih1
    obtain ⟨l, hl⟩ := ih2
    rcases hk with hk | hk <;> rcases hl with hl | hl
    · exact ⟨_, Or.inl (concat _ _ _ _ _ hk hl)⟩
    · rcases le_total k l with h | h
      · exact ⟨_, Or.inr (sameEnd _ _ _ _ _ h hk hl)⟩
      · exact ⟨_, Or.inl (sameEnd _ _ _ _ _ h hl hk)⟩
    · rcases le_total k l with h | h
      · exact ⟨_, Or.inl (sameStart _ _ _ _ _ h hk hl)⟩
      · exact ⟨_, Or.inr (sameStart _ _ _ _ _ h hl hk)⟩
    · exact ⟨_, Or.inr (concat _ _ _ _ _ hl hk)⟩

/-- A walk between two different points has a step no longer than the mean step, inside them. -/
lemma short_step {k : ℕ} {x y : ℝ} (h : Walk S k x y) (hxy : x ≠ y) :
    ∃ a b, (a, b) ∈ S ∧ a ∈ Icc (min x y) (max x y) ∧ |b - a| ≤ |y - x| / k := by
  obtain ⟨w, w0, wk, ws⟩ := h
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; exact absurd (w0.symm.trans wk) hxy
    · exact h
  -- all steps have the sign of the first one
  have step : ∀ i, i + 1 < k → 0 < (w (i + 1) - w i) * (w 1 - w 0) → 0 <
      (w (i + 2) - w (i + 1)) * (w 1 - w 0) := by
    intro i hi hpos
    have h1 := ws i (by omega)
    have h2 := ws (i + 1) hi
    have hne : (w i, w (i + 1)) ≠ (w (i + 1), w (i + 2)) := by
      intro e
      have e1 := (Prod.ext_iff.1 e).1
      simp only at e1
      rw [e1, sub_self, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have := hmono _ h1 _ h2 hne
    simp only at this
    rcases mul_pos_iff.1 hpos with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact mul_pos (pos_of_mul_pos_right this a1.le) a2
    · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_right this a1.le) a2
  have h10 : w 1 - w 0 ≠ 0 := by
    intro e
    have e' : w 1 = w 0 := by linarith [sub_eq_zero.1 e]
    have h01 := ws 0 hk
    rw [zero_add, e'] at h01
    have const : ∀ i ≤ k, w i = w 0 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have h2 := ws i (by omega)
        rw [ih (by omega)] at h2
        exact snd_unique hmono h2 h01
    exact hxy (w0.symm.trans ((const k le_rfl).symm.trans wk))
  have all : ∀ i, i < k → 0 < (w (i + 1) - w i) * (w 1 - w 0) := by
    intro i
    induction i with
    | zero => intro _; exact mul_self_pos.2 h10
    | succ i ih => intro hi; exact step i hi (ih (by omega))
  have hsum : ∑ i ∈ Finset.range k, (w (i + 1) - w i) = y - x := by
    rw [Finset.sum_range_sub, wk, w0]
  have habs : ∑ i ∈ Finset.range k, |w (i + 1) - w i| = |y - x| := by
    rcases h10.lt_or_gt with hn | hp
    · have neg : ∀ i ∈ Finset.range k, w (i + 1) - w i ≤ 0 := fun i hi =>
        (neg_of_mul_pos_left (all i (Finset.mem_range.1 hi)) hn.le).le
      rw [Finset.sum_congr rfl fun i hi => abs_of_nonpos (neg i hi), Finset.sum_neg_distrib, hsum,
        abs_of_nonpos (hsum ▸ Finset.sum_nonpos neg)]
    · have pos : ∀ i ∈ Finset.range k, 0 ≤ w (i + 1) - w i := fun i hi =>
        (pos_of_mul_pos_left (all i (Finset.mem_range.1 hi)) hp.le).le
      rw [Finset.sum_congr rfl fun i hi => abs_of_nonneg (pos i hi), hsum,
        abs_of_nonneg (hsum ▸ Finset.sum_nonneg pos)]
  have hmem : ∀ i ≤ k, w i ∈ Icc (min x y) (max x y) := by
    intro i hi
    rcases h10.lt_or_gt with hn | hp
    · have anti : AntitoneOn w (Iic k) := by
        refine antitoneOn_of_succ_le ordConnected_Iic fun j _ _ hj => ?_
        rw [Nat.succ_eq_succ] at hj ⊢
        have := neg_of_mul_pos_left (all j (Nat.lt_of_succ_le hj)) hn.le
        exact (sub_neg.1 this).le
      have h1 := anti (show 0 ∈ Iic k from Nat.zero_le _) (show i ∈ Iic k from hi) (Nat.zero_le _)
      have h2 := anti (show i ∈ Iic k from hi) (mem_Iic.2 (le_refl k)) hi
      rw [w0] at h1; rw [wk] at h2
      exact ⟨(min_le_right _ _).trans h2, h1.trans (le_max_left _ _)⟩
    · have mono : MonotoneOn w (Iic k) := by
        refine monotoneOn_of_le_succ ordConnected_Iic fun j _ _ hj => ?_
        rw [Nat.succ_eq_succ] at hj ⊢
        have := pos_of_mul_pos_left (all j (Nat.lt_of_succ_le hj)) hp.le
        exact (sub_pos.1 this).le
      have h1 := mono (show 0 ∈ Iic k from Nat.zero_le _) (show i ∈ Iic k from hi) (Nat.zero_le _)
      have h2 := mono (show i ∈ Iic k from hi) (mem_Iic.2 (le_refl k)) hi
      rw [w0] at h1; rw [wk] at h2
      exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
  have : ∃ i ∈ Finset.range k, |w (i + 1) - w i| ≤ |y - x| / k := by
    refine Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.2 hk⟩ (le_of_eq ?_)
    rw [habs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  obtain ⟨i, hi, hle⟩ := this
  rw [Finset.mem_range] at hi
  exact ⟨w i, w (i + 1), ws i hi, hmem i hi.le, hle⟩

theorem chain_bound (hS : IsCompact S) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKr : ∀ p ∈ K, Relation.EqvGen (fun a b => (a, b) ∈ S) p.1 p.2)
    (hKd : ∀ p ∈ K, p.1 ≠ p.2) : ∃ N, K ⊆ chain S N := by
  by_contra hcon
  push_neg at hcon
  choose p hpK hpn using fun n => not_subset.1 (hcon n)
  obtain ⟨l, hlK, φ, hφ, hlim⟩ := hK.tendsto_subseq hpK
  have hstep : ∀ n, ∃ a b, (a, b) ∈ S ∧
      a ∈ Icc (min (p (φ n)).1 (p (φ n)).2) (max (p (φ n)).1 (p (φ n)).2) ∧
      |b - a| ≤ |(p (φ n)).2 - (p (φ n)).1| / (n + 1) := by
    intro n
    have hrel := hKr _ (hpK (φ (n + 0)))
    rw [Nat.add_zero] at hrel
    obtain ⟨k, hk⟩ := exists_walk hmono hrel
    have hkn : φ n < k := by
      by_contra hle
      push_neg at hle
      refine hpn (φ n) (chain_mono S hle ?_)
      rcases hk with hk | hk
      · exact hk.mem_chain.1
      · exact hk.mem_chain.2
    have hk' : (n : ℝ) + 1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt ((hφ.id_le n).trans_lt hkn))
    have hne := hKd _ (hpK (φ n))
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    rcases hk with hk | hk
    · obtain ⟨a, b, hab, ha, hb⟩ := short_step hmono hk hne
      exact ⟨a, b, hab, ha, hb.trans (div_le_div_of_nonneg_left (abs_nonneg _) hn1 hk')⟩
    · obtain ⟨a, b, hab, ha, hb⟩ := short_step hmono hk hne.symm
      rw [min_comm, max_comm] at ha
      rw [abs_sub_comm (p (φ n)).1] at hb
      exact ⟨a, b, hab, ha, hb.trans (div_le_div_of_nonneg_left (abs_nonneg _) hn1 hk')⟩
  choose a b hab ha hb using hstep
  have haS : ∀ n, a n ∈ Prod.fst '' S := fun n => ⟨_, hab n, rfl⟩
  obtain ⟨z, -, ψ, hψ, hz⟩ := (hS.image continuous_fst).tendsto_subseq haS
  have h1 : Tendsto (fun n => (p (φ (ψ n))).1) atTop (𝓝 l.1) :=
    ((continuous_fst.tendsto l).comp hlim).comp hψ.tendsto_atTop
  have h2 : Tendsto (fun n => (p (φ (ψ n))).2) atTop (𝓝 l.2) :=
    ((continuous_snd.tendsto l).comp hlim).comp hψ.tendsto_atTop
  have hzI : z ∈ Icc (min l.1 l.2) (max l.1 l.2) :=
    ⟨le_of_tendsto_of_tendsto' (h1.min h2) hz fun n => (ha (ψ n)).1,
      le_of_tendsto_of_tendsto' hz (h1.max h2) fun n => (ha (ψ n)).2⟩
  have hd : Tendsto (fun n => b (ψ n) - a (ψ n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => |(p (φ (ψ n))).2 - (p (φ (ψ n))).1| * (1 / ((ψ n : ℝ) + 1)))
        atTop (𝓝 (|l.2 - l.1| * 0)) :=
      (h2.sub h1).abs.mul (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
    rw [mul_zero] at h0
    refine squeeze_zero_norm (fun n => ?_) h0
    rw [Real.norm_eq_abs, mul_one_div]
    exact hb (ψ n)
  have hbz : Tendsto (fun n => b (ψ n)) atTop (𝓝 z) := by
    have := hd.add hz
    simpa using this
  have hzz : (z, z) ∈ S :=
    hS.isClosed.mem_of_tendsto (hz.prodMk_nhds hbz) (Eventually.of_forall fun n => hab (ψ n))
  -- a fixed point is crossed by no step
  have side : ∀ u v, (u, v) ∈ S → ((u < z ↔ v < z) ∧ (z < u ↔ z < v)) := by
    intro u v huv
    by_cases e : (u, v) = (z, z)
    · simp only [Prod.mk.injEq] at e
      rw [e.1, e.2]; simp
    have := hmono _ hzz _ huv (Ne.symm e)
    simp only at this
    rcases mul_pos_iff.1 this with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨iff_of_false (by linarith) (by linarith), iff_of_true (by linarith) (by linarith)⟩
    · exact ⟨iff_of_true (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩
  have inv : ∀ u v, Relation.EqvGen (fun a b => (a, b) ∈ S) u v →
      ((u < z ↔ v < z) ∧ (z < u ↔ z < v)) := by
    intro u v h
    induction h with
    | rel a b hab => exact side a b hab
    | refl a => exact ⟨Iff.rfl, Iff.rfl⟩
    | symm a b _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans a b c _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩
  have hl := inv _ _ (hKr l hlK)
  have hne := hKd l hlK
  obtain ⟨z1, z2⟩ := hzI
  rcases lt_trichotomy l.1 z with h | h | h
  · have h' := hl.1.1 h
    exact absurd z2 (not_le.2 (max_lt h h'))
  · have n1 : ¬ l.2 < z := fun c => (lt_irrefl z) (h ▸ hl.1.2 c)
    have n2 : ¬ z < l.2 := fun c => (lt_irrefl z) (h ▸ hl.2.2 c)
    exact hne (h.trans (le_antisymm (not_lt.1 n1) (not_lt.1 n2)))
  · have h' := hl.2.1 h
    exact absurd z1 (not_le.2 (lt_min h h'))

end

/-! ### The seam relation of a bead sequence -/

/-- A set of positive times closed under passing to earlier positive times. -/
def Initial (X : Set ℝ) : Prop := X ⊆ Ioi 0 ∧ ∀ x ∈ X, Ioc 0 x ⊆ X

lemma Initial.measurable {X : Set ℝ} (h : Initial X) : MeasurableSet X := by
  have : OrdConnected X := ⟨fun x hx y hy z hz =>
    h.2 y hy ⟨(mem_Ioi.1 (h.1 hx)).trans_le hz.1, hz.2⟩⟩
  exact this.measurableSet

lemma Initial.total {X Y : Set ℝ} (hX : Initial X) (hY : Initial Y) : X ⊆ Y ∨ Y ⊆ X := by
  by_contra h
  rw [not_or, not_subset, not_subset] at h
  obtain ⟨⟨x, hx, hxY⟩, y, hy, hyX⟩ := h
  rcases le_total x y with hle | hle
  · exact hxY (hY.2 y hy ⟨hX.1 hx, hle⟩)
  · exact hyX (hX.2 x hx ⟨hY.1 hy, hle⟩)

/-- The pairs of masses of the initial sets. -/
def cumulative (μ ν : Measure ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ X, Initial X ∧ p = (μ.real X, ν.real X)}

lemma isCompact_cumulative (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsCompact (cumulative μ ν) := by
  refine IsSeqCompact.isCompact fun x hx => ?_
  choose X hX hxX using hx
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq (· ⊆ ·) X
  have lim : ∀ (Z : Set ℝ) (κ : Measure ℝ) [IsFiniteMeasure κ] (W : ℕ → Set ℝ),
      Tendsto (fun n => κ (W n)) atTop (𝓝 (κ Z)) →
      Tendsto (fun n => κ.real (W n)) atTop (𝓝 (κ.real Z)) := fun Z κ _ W h =>
    (ENNReal.tendsto_toReal (measure_ne_top κ Z)).comp h
  have conv : ∀ Z, Initial Z →
      (∀ (κ : Measure ℝ) [IsFiniteMeasure κ],
        Tendsto (fun n => κ (X (g n))) atTop (𝓝 (κ Z))) →
      ∃ a ∈ cumulative μ ν, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) := by
    intro Z hZ h
    refine ⟨(μ.real Z, ν.real Z), ⟨Z, hZ, rfl⟩, g, fun a b hab => g.strictMono hab, ?_⟩
    have : x ∘ g = fun n => (μ.real (X (g n)), ν.real (X (g n))) := funext fun n => hxX (g n)
    rw [this]
    exact (lim Z μ _ (h μ)).prodMk_nhds (lim Z ν _ (h ν))
  rcases hg with hinc | hdec
  · have mono : Monotone fun n => X (g n) := fun a b hab => by
      rcases hab.eq_or_lt with h | h
      · subst h; exact Subset.rfl
      · exact hinc a b h
    refine conv (⋃ n, X (g n)) ⟨iUnion_subset fun n => (hX (g n)).1, fun y hy => ?_⟩
      (fun κ _ => tendsto_measure_iUnion_atTop mono)
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    exact ((hX (g n)).2 y hn).trans (subset_iUnion (fun n => X (g n)) n)
  · have anti : Antitone fun n => X (g n) := fun a b hab => by
      rcases hab.eq_or_lt with h | h
      · subst h; exact Subset.rfl
      · rcases (hX (g a)).total (hX (g b)) with h' | h'
        · exact absurd h' (hdec a b h)
        · exact h'
    refine conv (⋂ n, X (g n))
      ⟨(iInter_subset (fun n => X (g n)) 0).trans (hX (g 0)).1,
        fun y hy => subset_iInter fun n => (hX (g n)).2 y (mem_iInter.1 hy n)⟩
      (fun κ _ => tendsto_measure_iInter_atTop
        (fun n => (hX (g n)).measurable.nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩)

lemma mono_cumulative (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : ∀ A, MeasurableSet A → (μ A = 0 ↔ ν A = 0)) :
    ∀ p ∈ cumulative μ ν, ∀ q ∈ cumulative μ ν, p ≠ q → 0 < (q.1 - p.1) * (q.2 - p.2) := by
  have key : ∀ X Y : Set ℝ, Initial X → Initial Y → X ⊆ Y →
      (μ.real X, ν.real X) ≠ (μ.real Y, ν.real Y) →
      0 < (μ.real Y - μ.real X) * (ν.real Y - ν.real X) := by
    intro X Y hX hY hXY hne
    have e : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ], κ.real Y - κ.real X = κ.real (Y \ X) :=
      fun κ _ => (measureReal_sdiff hXY hX.measurable).symm
    have z : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ], κ.real (Y \ X) = 0 ↔ κ (Y \ X) = 0 :=
      fun κ _ => measureReal_eq_zero_iff
    have hD := hμν _ (hY.measurable.diff hX.measurable)
    have h0 : μ (Y \ X) ≠ 0 := by
      intro h
      refine hne (Prod.ext ?_ ?_)
      · have := (e μ).trans ((z μ).2 h)
        exact (sub_eq_zero.1 this).symm
      · have := (e ν).trans ((z ν).2 (hD.1 h))
        exact (sub_eq_zero.1 this).symm
    rw [e μ, e ν]
    exact mul_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm (mt (z μ).1 h0)))
      (lt_of_le_of_ne measureReal_nonneg (Ne.symm (mt (z ν).1 (mt hD.2 h0))))
  rintro p ⟨X, hX, rfl⟩ q ⟨Y, hY, rfl⟩ hne
  rcases hX.total hY with h | h
  · exact key X Y hX hY h hne
  · have := key Y X hY hX h (Ne.symm hne)
    dsimp only
    nlinarith

/-- The seam relation of a bead sequence with finite side masses, whose beads have two shores of
positive length, lies in a compact strictly monotone relation. -/
theorem seam_compact_mono (γ T : ℝ) (D : BeadSequence)
    (hfin : ∀ s, sideMass γ D s (Ioo 0 T) < ⊤)
    (hpos : ∀ n, (D n).1 ∈ Ioo 0 T → ∀ s, (D n).2.length γ s univ ≠ 0) :
    let S := {p : ℝ × ℝ | seamRelation γ D (Ioo 0 T) p.1 p.2}
    IsCompact S ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 0 < (q.1 - p.1) * (q.2 - p.2) := by
  intro S
  set μ : Side → Measure ℝ := fun s => Measure.sum fun n =>
    if (D n).1 ∈ Ioo 0 T then (D n).2.length γ s univ • Measure.dirac (D n).1 else 0 with hμ
  have app : ∀ s A, MeasurableSet A → μ s A = sideMass γ D s (A ∩ Ioo 0 T) := by
    intro s A hA
    rw [hμ]
    dsimp only
    rw [Measure.sum_apply _ hA]
    unfold sideMass
    refine tsum_congr fun n => ?_
    by_cases h : (D n).1 ∈ Ioo 0 T
    · rw [if_pos h, Measure.smul_apply, Measure.dirac_apply' _ hA]
      by_cases h' : (D n).1 ∈ A
      · rw [if_pos ⟨h', h⟩, indicator_of_mem h']; simp
      · rw [if_neg fun c => h' c.1, indicator_of_notMem h']; simp
    · rw [if_neg h, if_neg fun c => h c.2]; simp
  haveI : ∀ s, IsFiniteMeasure (μ s) := fun s => ⟨by
    rw [app s univ MeasurableSet.univ, univ_inter]; exact hfin s⟩
  have null : ∀ A, MeasurableSet A → (μ .left A = 0 ↔ μ .right A = 0) := by
    intro A hA
    have z : ∀ s, μ s A = 0 ↔ ∀ n, (D n).1 ∈ A ∩ Ioo 0 T → False := by
      intro s
      rw [app s A hA]
      unfold sideMass
      rw [ENNReal.tsum_eq_zero]
      refine forall_congr' fun n => ?_
      by_cases h : (D n).1 ∈ A ∩ Ioo 0 T
      · rw [if_pos h]
        exact ⟨fun c _ => hpos n h.2 s c, fun c => (c h).elim⟩
      · rw [if_neg h]
        exact ⟨fun _ c => h c, fun _ => rfl⟩
    rw [z, z]
  have hsub : S ⊆ cumulative (μ .left) (μ .right) := by
    intro p hp
    refine closure_minimal ?_ (isCompact_cumulative _ _).isClosed hp
    rintro q ⟨n, hn, hq⟩
    have tot : ∀ X, Initial X → X ⊆ Ioo 0 T →
        beadTotals γ D X ∈ cumulative (μ .left) (μ .right) := by
      intro X hX hXT
      refine ⟨X, hX, ?_⟩
      unfold beadTotals Measure.real
      rw [app .left X hX.measurable, app .right X hX.measurable, inter_eq_left.2 hXT]
    rcases hq with rfl | rfl
    · exact tot _ ⟨Ioo_subset_Ioi_self, fun x hx y hy => ⟨hy.1, hy.2.trans_lt hx.2⟩⟩
        (Ioo_subset_Ioo_right hn.2.le)
    · exact tot _ ⟨Ioc_subset_Ioi_self, fun x hx y hy => ⟨hy.1, hy.2.trans hx.2⟩⟩
        fun y hy => ⟨hy.1, hy.2.trans_lt hn.2⟩
  have hcl : IsClosed S := by
    have : S = closure {z : ℝ × ℝ | ∃ n, (D n).1 ∈ Ioo 0 T ∧
        (z = beadTotals γ D (Ioo 0 (D n).1) ∨ z = beadTotals γ D (Ioc 0 (D n).1))} := rfl
    rw [this]; exact isClosed_closure
  exact ⟨(isCompact_cumulative _ _).of_isClosed_subset hcl hsub, fun p hp q hq =>
    mono_cumulative _ _ null p (hsub hp) q (hsub hq)⟩

/-- The pairs identified by a curve read in a clock are equivalent only through chains whose length
is bounded in terms of the distance of the two clock readings. -/
theorem identification_bound {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hmono : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 0 < (q.1 - p.1) * (q.2 - p.2))
    {X : Type*} [TopologicalSpace X] [T2Space X] {A : ℝ → X} {c : ℝ → ℝ} {I : Set ℝ}
    (hI : IsCompact I) (hA : ContinuousOn A I) (hc : ContinuousOn c I)
    (h : ∀ t ∈ I, ∀ u ∈ I, A t = A u → Relation.EqvGen (fun a b => (a, b) ∈ S) (c t) (c u)) :
    ∃ N : ℕ → ℕ, ∀ m : ℕ, ∀ t ∈ I, ∀ u ∈ I, A t = A u → 1 / ((m : ℝ) + 1) ≤ |c t - c u| →
      (c t, c u) ∈ chain S (N m) := by
  have : ∀ m : ℕ, ∃ N, ∀ t ∈ I, ∀ u ∈ I, A t = A u → 1 / ((m : ℝ) + 1) ≤ |c t - c u| →
      (c t, c u) ∈ chain S N := by
    intro m
    have hcc : ContinuousOn (fun p : ℝ × ℝ => (c p.1, c p.2)) (I ×ˢ I) :=
      (hc.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hc.comp continuousOn_snd fun p hp => hp.2)
    have hf : ContinuousOn (fun p : ℝ × ℝ => (A p.1, A p.2, |c p.1 - c p.2|)) (I ×ˢ I) :=
      (hA.comp continuousOn_fst fun p hp => hp.1).prodMk
        ((hA.comp continuousOn_snd fun p hp => hp.2).prodMk
          (hcc.fst.sub hcc.snd).abs)
    set Z : Set (X × X × ℝ) := {z | z.1 = z.2.1 ∧ 1 / ((m : ℝ) + 1) ≤ z.2.2} with hZ
    have hZc : IsClosed Z := (isClosed_eq continuous_fst (continuous_fst.comp continuous_snd)).inter
      (isClosed_le continuous_const (continuous_snd.comp continuous_snd))
    set F := (I ×ˢ I) ∩ (fun p : ℝ × ℝ => (A p.1, A p.2, |c p.1 - c p.2|)) ⁻¹' Z with hF
    have hFc : IsCompact F := (hI.prod hI).of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed (hI.prod hI).isClosed hZc) inter_subset_left
    have hKc := hFc.image_of_continuousOn (hcc.mono inter_subset_left)
    obtain ⟨N, hN⟩ := chain_bound hmono hS hKc
      (by
        rintro _ ⟨p, ⟨hp, hz⟩, rfl⟩
        exact h _ hp.1 _ hp.2 hz.1)
      (by
        rintro _ ⟨p, ⟨hp, hz⟩, rfl⟩ e
        have h2 : 1 / ((m : ℝ) + 1) ≤ |c p.1 - c p.2| := hz.2
        dsimp only at e
        rw [e, sub_self, abs_zero] at h2
        exact absurd h2 (not_le.2 (by positivity)))
    exact ⟨N, fun t ht u hu he hd => hN ⟨(t, u), ⟨⟨ht, hu⟩, he, hd⟩, rfl⟩⟩
  choose N hN using this
  exact ⟨N, hN⟩

end IGBlueprint.Lib.N76_4Select
