import IGBlueprint.Lib.N10_7FinRok
import IGBlueprint.Lib.N10_7FinArc
import IGBlueprint.Lib.N10_7FinSpl

/-!
# Node 10.7: banks of both passes at the two ends

Bottom end: `bot_far`, `bot_mono`, `bot_lad`. Top end: `top_far`, `top_mono`, `top_lad`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N8_1Fin (mvU mvM)
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub cht_exchange opp_opp)

theorem lev_anti {ρ L a b : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (h : a ≤ b) : lev ρ L b ≤ lev ρ L a :=
  mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h hL))) hρ

theorem notMem_mono {q : Sph} {r r' : ℝ} (h : r' ≤ r) (hq : q ∉ lowC r) : q ∉ lowC r' :=
  fun h' => hq (lowC_mono h h')

theorem FarHigh.mono {p : Pass} {Φ : SphereMap} {r r' : ℝ} (h : FarHigh p Φ r) (hr : r' ≤ r) : FarHigh p Φ r' :=
  ⟨notMem_mono hr h.1, fun i hi x hx => notMem_mono hr (h.2 i hi x hx)⟩

theorem BankMono.mono {s : Side} {Φ : SphereMap} {r r' : ℝ} (h : BankMono s Φ r) (hr : r' ≤ r) : BankMono s Φ r' :=
  fun a h0 h1 => h a h0 (h1.trans hr)

theorem PieceHigh.mono {p : Pass} {Φ : SphereMap} {r r' : ℝ} {n : ℕ} (h : PieceHigh p Φ r n) (hr : r' ≤ r) :
    PieceHigh p Φ r' n := fun q hq => notMem_mono hr (h q hq)

theorem PastHigh.mono {p : Pass} {Φ : SphereMap} {r r' : ℝ} {n : ℕ} (h : PastHigh p Φ r n) (hr : r' ≤ r) :
    PastHigh p Φ r' n := fun q hq => notMem_mono hr (h q hq)

/-! ### Charts that agree -/

theorem FarHigh.congr {p : Pass} {Φ Φ' : SphereMap} {r : ℝ} (he : EqOn Φ Φ' (closure half)) (h : FarHigh p Φ r) :
    FarHigh p Φ' r :=
  ⟨by rw [← he N17_2Chart.pole_mem]; exact h.1, fun i hi x hx => by rw [← he (realPt_mem _)]; exact h.2 i hi x hx⟩

theorem BankMono.congr {s : Side} {Φ Φ' : SphereMap} {r : ℝ} (he : EqOn Φ Φ' (closure half)) (h : BankMono s Φ r) :
    BankMono s Φ' r := fun a h0 h1 x x' hx hxx' h2 => by
  rw [← he (realPt_mem _)] at h2 ⊢; exact h a h0 h1 x x' hx hxx' h2

theorem PieceHigh.congr {p : Pass} (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {Φ Φ' : SphereMap}
    {r : ℝ} {n : ℕ} (h0 : (p.cursor n).done = false) (he : EqOn Φ Φ' (closure half)) (h : PieceHigh p Φ r n) :
    PieceHigh p Φ' r n := fun q hq => by
  have hT := (st_all hk hu hR n h0).1.trav
  rw [← he (hT.emb.maps ((N12_1Fin.piece_walk hk hu hR h0).1.sub hq))]
  exact h q hq

theorem PastHigh.congr {p : Pass} (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {Φ Φ' : SphereMap}
    {r : ℝ} {n : ℕ} (h0 : (p.cursor n).done = false) (he : EqOn Φ Φ' (closure half)) (h : PastHigh p Φ r n) :
    PastHigh p Φ' r n := fun q hq => by
  rw [← he ((st_all hk hu hR n h0).1.trav.walk.sub hq)]
  exact h q hq

theorem Lad.congr {s : Side} {Φ Φ' : SphereMap} {ρ L : ℝ} {N : ℕ} {y : ℕ → ℝ} (he : EqOn Φ Φ' (closure half))
    (h : Lad s Φ ρ L N y) : Lad s Φ' ρ L N y :=
  ⟨h.nn, fun j hj x h0 h1 => by rw [← he (realPt_mem _)]; exact h.hi j hj x h0 h1,
    fun j hj x h1 => by rw [← he (realPt_mem _)]; exact h.lo j hj x h1⟩

/-! ### The bottom end -/

section Bot

variable {D : SphereMap} {T : ℝ ≃o ℝ} {p : Pass}

theorem bot_far (hD : Dsk p.side D T) (hm : ∀ i ∈ p.data.steps, T 1 ≤ i.1) {r : ℝ} (hr : r < 1) :
    FarHigh p D r := by
  refine ⟨by rw [hD.inf]; exact pole_lowC r, fun i hi x hx => ?_⟩
  have h1 := (hm i hi).trans hx
  have h0 : 0 ≤ x := (hD.pos zero_le_one).trans h1
  obtain ⟨h2, h3⟩ := hD.of h0
  rw [h3, real_low h2, not_le]
  exact hr.trans_le (by rw [← T.symm_apply_apply 1]; exact T.symm.monotone h1)

theorem bot_mono {s : Side} (hD : Dsk s D T) (r : ℝ) : BankMono s D r := by
  intro r' _ _ x x' hx hxx' h
  obtain ⟨h2, h3⟩ := hD.of hx
  obtain ⟨h4, h5⟩ := hD.of (hx.trans hxx')
  rw [h3, real_low h2, not_le] at h
  rw [h5, real_low h4, not_le]
  exact h.trans_le (T.symm.monotone hxx')

/-- **The ladder of the second pass at the bottom end.** -/
theorem bot_lad (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (hD : Dsk p.side D T) {m : ℕ}
    (h0 : (p.cursor m).done = false) (h1 : (p.cursor (m + 1)).done = true)
    (hm : ∀ i ∈ p.data.steps, T 1 ≤ i.1) {ρ L : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hL : 0 < L) {N : ℕ}
    (hs : (p.cursor 0).w.ready → ∀ j ≤ N + 1, SplitAt D (pth p 0) (lev ρ L (8 * j + 1)) (lev ρ L (8 * j + 4)))
    (hhigh : ∀ n ≤ m, 0 < n → PieceHigh p D ρ n) :
    ∃ y : ℕ → ℝ, Lad p.side.opp (D ∘ p.retained.chart ∘ exchange) (lev ρ L 8) L N y ∧
      ∀ i ∈ p.remaining.flip.steps, i.1 ≤ y 0 := by
  have hg := (end_at hk hu hR h0 h1).1
  have hle : ∀ a : ℝ, 0 ≤ a → lev ρ L a ≤ ρ := fun a ha =>
    mul_le_of_le_one_left hρ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha hL.le)))
  have hh : ∀ j : ℕ, ∀ n ≤ m, 0 < n → PieceHigh p D (lev ρ L (8 * j + 4)) n := fun j n hn hn0 =>
    (hhigh n hn hn0).mono (hle _ (by positivity))
  by_cases hr : (p.cursor 0).w.ready
  · obtain ⟨y, h2, h3, -⟩ := lad_of_cuts (N := N) (v := 0) hg hD.cht hD.inf hρ hL fun j hj =>
      cut_path hk hu hR hD.zero h0 h1 hr (lev_pos hρ L _).le (hs hr j hj) (hh j)
    exact ⟨y, h2, h3⟩
  · obtain ⟨y, h2, h3, -⟩ := lad_of_cuts (N := N) hg hD.cht hD.inf hρ hL fun j _ =>
      ⟨_, cut_line hk hu hR hD h0 h1 hr hm (lev_pos hρ L (8 * j + 1))
        ((hle _ (by positivity)).trans_lt hρ1) (lev_anti hρ.le hL.le (by linarith)) (hh j)⟩
    exact ⟨y, h2, h3⟩

end Bot

/-! ### The top end -/

section Top

variable {s : Side} {D : SphereMap} {T : ℝ ≃o ℝ} {p : Pass}

theorem exch_low {s : Side} {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    exchange (realPt (s.sign * x)) ∈ lowC a ↔ a⁻¹ ≤ x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [mul_zero, realPt_zero]
    have : exchange (pt 0) = pole := N6_3.exchange_zero
    rw [this]
    exact ⟨fun h => absurd h (pole_lowC a), fun h => absurd h (not_le.2 (inv_pos.2 ha))⟩
  · rw [exch_bank' s hx, real_low (inv_nonneg.2 hx.le)]
    exact inv_le_comm₀ hx ha

theorem top_low (hD : Dsk s D T) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    exchange (D (realPt (s.sign * x))) ∈ lowC a ↔ T a⁻¹ ≤ x := by
  obtain ⟨h1, h2⟩ := hD.of hx
  rw [h2, exch_low h1 ha]
  rw [← T.symm_apply_apply a⁻¹, T.symm.le_iff_le, T.apply_symm_apply]

/-- **The ladder of the first pass at the top end.** -/
theorem top_lad (hD : Dsk s D T) {ρ L : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hL : 0 < L) (N : ℕ) {l : Marks}
    (hm : ∀ i ∈ l, i.1 ≤ T 1) :
    ∃ y : ℕ → ℝ, Lad s (exchange ∘ D) ρ L N y ∧ ∀ i ∈ l, i.1 ≤ y 0 := by
  have hp := fun a => lev_pos hρ L a
  have hy : ∀ j : ℕ, 0 ≤ T (lev ρ L (8 * j + 2))⁻¹ := fun j => hD.pos (inv_nonneg.2 (hp _).le)
  refine ⟨fun j => T (lev ρ L (8 * j + 2))⁻¹, ⟨fun j _ => hy j, fun j _ x h0 h1 => ?_, fun j _ x h1 => ?_⟩,
    fun i hi => (hm i hi).trans (T.monotone ?_)⟩
  · show exchange (D _) ∉ _
    rw [top_low hD h0 (hp _), not_le]
    refine lt_of_le_of_lt h1 (T.strictMono (inv_strictAnti₀ (hp _) ?_))
    exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by nlinarith)) hρ
  · show exchange (D _) ∈ _
    rw [top_low hD ((hy j).trans h1) (hp _)]
    exact (T.monotone (inv_anti₀ (hp _) (lev_anti hρ.le hL.le (by linarith)))).trans h1
  · refine (one_le_inv₀ (hp _)).2 ?_
    exact (mul_le_of_le_one_left hρ.le (Real.exp_le_one_iff.2 (by
      have : 0 ≤ (8 * ((0 : ℕ) : ℝ) + 2) * L := by positivity
      linarith))).trans hρ1

/-- **The bank of the second pass at the top end.** -/
theorem top_far (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (hD : Dsk p.side D T) {m : ℕ}
    (h0 : (p.cursor m).done = false) (h1 : (p.cursor (m + 1)).done = true) {r : ℝ}
    (hpast : PastHigh p (exchange ∘ D) r m) :
    FarHigh p.down (exchange ∘ D ∘ p.retained.chart ∘ exchange) r := by
  have hg := (end_at hk hu hR h0 h1).1
  obtain ⟨hv, -, hS⟩ := data_of_remaining hg
  obtain ⟨z₀, hz, hz1, hz2, -⟩ := pole_end hk hu hR h0 h1
  refine ⟨?_, fun i hi x hx => ?_⟩
  · show exchange (D (p.retained.chart (exchange pole))) ∉ _
    rw [N6_3.exchange_pole, hS.ends.1, hD.zero, N6_3.exchange_zero]
    exact pole_lowC r
  · obtain ⟨i', hi', he⟩ := flip_steps hv hi
    have hi0 : 0 < i'.1 := ((valid_iff _).1 hv).2 i' hi'
    have hx0 : 0 < x := (inv_pos.2 hi0).trans_le (he ▸ hx)
    show exchange (D (p.retained.chart (exchange (realPt (p.side.opp.sign * x))))) ∉ _
    rw [exch_bank p.side hx0]
    refine hpast _ (hz1 _ (inv_nonneg.2 hx0.le) (le_trans ?_ (hz2 i' hi')))
    exact inv_le_of_inv_le₀ hi0 (he ▸ hx)

theorem isClosed_rim (s : Side) : IsClosed (Rim s) := by rw [← closure_ray]; exact isClosed_closure

/-- **The low part of the bank of the second pass is an interval at its start.** -/
theorem top_mono (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (hD : Dsk p.side D T) {m : ℕ}
    (h0 : (p.cursor m).done = false) (h1 : (p.cursor (m + 1)).done = true) (hr : ¬ (p.cursor m).w.ready)
    {r t : ℝ} (hpast : PastHigh p (exchange ∘ D) r m) (hp : Pos p m t)
    (ht : ∀ x, 0 ≤ x → x ≤ t → (exchange ∘ D) (realPt (p.side.sign * x)) ∉ lowC r) :
    BankMono p.side.opp (exchange ∘ D ∘ p.retained.chart ∘ exchange) r := by
  intro r' hr0 hrr x x' hx hxx' h
  have hg := (end_at hk hu hR h0 h1).1
  obtain ⟨hv, -, hS⟩ := data_of_remaining hg
  have harc : ∀ q, (exchange ∘ D) q ∈ lowC r' → (q ∈ p.arc.trace ↔ q ∈ Rim p.side) := fun q hq =>
    (arc_last hk hu hR h0 h1 (hpast.mono hrr) hq).trans (last_rim hk hu hR h0 h1 hr hp
      (fun x h2 h3 => notMem_mono hrr (ht x h2 h3)) hq)
  have hΨ : ContinuousOn (exchange ∘ D) (closure half) :=
    cht_exchange.cont.comp hD.cht.cont hD.cht.maps
  set S : Set Sph := {q ∈ Rim p.side | (exchange ∘ D) q ∈ lowC r'} with hSd
  have hform : S = (fun y : ℝ => realPt (p.side.sign * y)) '' Ici (T r'⁻¹) ∪ {pole} := by
    ext q
    constructor
    · rintro ⟨hq, hq'⟩
      rcases rim_cases hq with rfl | ⟨y, hy, rfl⟩
      · exact Or.inr rfl
      · have e : y = p.side.sign * (p.side.sign * y) := (sgn _ _).symm
        rw [e] at hq'
        exact Or.inl ⟨_, (top_low hD hy hr0).1 hq', congrArg realPt (sgn _ _)⟩
    · rintro (⟨y, hy, rfl⟩ | rfl)
      · have hy0 : 0 ≤ y := (hD.pos (inv_nonneg.2 hr0.le)).trans hy
        exact ⟨rim_real (by rw [sgn]; exact hy0), (top_low hD hy0 hr0).2 hy⟩
      · refine ⟨Or.inr (Or.inl rfl), ?_⟩
        show exchange (D pole) ∈ _
        rw [hD.inf, N6_3.exchange_pole, mem_lowC, norm_zero]
        exact hr0.le
  have hcl : IsClosed S := by
    have h2 := hΨ.preimage_isClosed_of_isClosed isClosed_closure (isClosed_lowC r')
    have e : S = (closure half ∩ (exchange ∘ D) ⁻¹' lowC r') ∩ Rim p.side := by
      ext q
      exact ⟨fun h => ⟨⟨rim_sub _ h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    rw [e]; exact h2.inter (isClosed_rim _)
  have hco : IsPreconnected S := by
    have h2 : IsPreconnected ((fun y : ℝ => realPt (p.side.sign * y)) '' Ici (T r'⁻¹)) :=
      isPreconnected_Ici.image _ (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id))).continuousOn
    rw [hform]
    refine h2.subset_closure subset_union_left (union_subset subset_closure ?_)
    rintro _ rfl
    exact mem_closure_of_tendsto (far_pole p.side) ((eventually_ge_atTop (T r'⁻¹)).mono fun y hy => ⟨y, hy, rfl⟩)
  obtain ⟨x₀, hx0, hcut⟩ := cut_pole (f := p.retained.chart) (σ := p.side) hS.emb.cont hS.emb.inj hcl hco
    (fun q hq => by rw [side_image hS]; exact (harc q hq.2).2 hq.1)
    (by
      rw [hS.ends.1]
      rintro ⟨-, h2⟩
      refine pole_lowC r' ?_
      have : (exchange ∘ D) (pt 0) = pole := by show exchange (D (pt 0)) = _; rw [hD.zero, N6_3.exchange_zero]
      rwa [this] at h2)
    (by rw [hS.ends.2, hform]; exact Or.inr rfl)
    (by
      rw [hS.ends.2, hform]
      exact ⟨_, Or.inl ⟨_, le_refl (T r'⁻¹), rfl⟩, OnePoint.coe_ne_infty _⟩)
  have hiff : ∀ z, 0 < z → ((exchange ∘ D ∘ p.retained.chart ∘ exchange) (realPt (p.side.opp.sign * z)) ∈ lowC r' ↔
      x₀ ≤ z⁻¹) := fun z hz => by
    show exchange (D (p.retained.chart (exchange (realPt (p.side.opp.sign * z))))) ∈ _ ↔ _
    rw [exch_bank p.side hz, ← hcut _ (inv_nonneg.2 hz.le)]
    refine ⟨fun h2 => ⟨(harc _ h2).1 ?_, h2⟩, fun h2 => h2.2⟩
    rw [← side_image hS]
    exact ⟨_, rim_real (by rw [sgn]; exact inv_nonneg.2 hz.le), rfl⟩
  have hx1 : 0 < x := by
    refine hx.lt_of_ne fun h2 => h ?_
    rw [← h2, mul_zero, realPt_zero]
    show exchange (D (p.retained.chart (exchange (pt 0)))) ∈ _
    rw [N6_3.exchange_zero, hS.ends.2, hD.inf, N6_3.exchange_pole, mem_lowC, norm_zero]
    exact hr0.le
  have hx2 := hx1.trans_le hxx'
  rw [hiff x hx1, not_le] at h
  rw [hiff x' hx2, not_le]
  exact (inv_anti₀ hx1 hxx').trans_lt h

end Top

end IGBlueprint.Lib.N10_7Fin
