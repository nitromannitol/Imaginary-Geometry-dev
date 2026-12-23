import IGBlueprint.Lib.N16_1FinFold
import IGBlueprint.Lib.N16_1FinGeo
import IGBlueprint.Lib.N15_1Gt4
import IGBlueprint.Lib.N15_3Ret
import IGBlueprint.Derivatives

/-!
# Node 16.1: a chordal reversal excludes folds

If the reversal of the adjacent chord with the small left weight is a chord of a word, then the chord has
almost surely no fold: with `-z` visited before `-y` choose a rational `q` between `y` and `z`; the chord
visits `-q` exactly once, before `-z`; the reversed path visits `1/y` before `1/q`, against the order.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2 (rawOf run_Phi)

local notation "I" => unitInterval

attribute [-instance] curveTopology

/-- The order on an axis in any parametrization. -/
theorem Nice.order_ofFun {a : Stage} (h : Nice a) {F : ℝ → Sph} (hF : ContinuousOn F I)
    (ha : a.path = Curve.ofFun F) {x y : ℝ} (hxy : (x < y ∧ y < 0) ∨ (0 < y ∧ y < x)) {s : ℝ}
    (hs : s ∈ I) (hsx : F s = realPt x) (hy : ∃ t ∈ I, F t = realPt y) :
    ∃ t ∈ I, t ≤ s ∧ F t = realPt y := by
  have hne : x ≠ y := by rcases hxy with h | h <;> [exact h.1.ne; exact h.2.ne']
  obtain ⟨t₀, ht₀, hty⟩ := hy
  have hL : 0 < Curve.clock (rawOf F) 1 := by
    refine N5_2.clock_pos_of_ne (rawOf F) (a := ⟨s, hs⟩) (b := ⟨t₀, ht₀⟩) ?_
    rw [show rawOf F ⟨s, hs⟩ = F s from N1_2.ofFun_spec hF ⟨s, hs⟩,
      show rawOf F ⟨t₀, ht₀⟩ = F t₀ from N1_2.ofFun_spec hF ⟨t₀, ht₀⟩, hsx, hty]
    exact fun e => hne (N15_5Fin.realPt_injective e)
  have hr := run_Phi hF hL
  have h1 : a.path.run (N4_3Rep.Phi (rawOf F) ⟨s, hs⟩) = realPt x := by rw [ha, hr]; exact hsx
  obtain ⟨t', ht', hle, he⟩ := h.order hxy (N4_3Rep.Phi (rawOf F) ⟨s, hs⟩).2 h1
    ⟨_, (N4_3Rep.Phi (rawOf F) ⟨t₀, ht₀⟩).2, by rw [ha, hr]; exact hty⟩
  obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj (rawOf F) hL ⟨t', ht'⟩
  have hFu : F u = realPt y := by
    rw [← he, ha, ← hr u, hu]
  refine ⟨u, u.2, ?_, hFu⟩
  by_contra hn
  have h2 := N4_3Rep.Phi_mono (rawOf F) (show (⟨s, hs⟩ : I) ≤ u from (not_le.1 hn).le)
  have h3 : N4_3Rep.Phi (rawOf F) u ≤ N4_3Rep.Phi (rawOf F) ⟨s, hs⟩ := by rw [hu]; exact hle
  have h4 := N4_3Rep.eq_of_Phi_eq (rawOf F) hL (le_antisymm h2 h3)
  rw [show rawOf F ⟨s, hs⟩ = F s from N1_2.ofFun_spec hF ⟨s, hs⟩,
    show rawOf F u = F u from N1_2.ofFun_spec hF u, hsx, hFu] at h4
  exact hne (N15_5Fin.realPt_injective h4)

theorem changeEnds_eq (c : Curve) : changeEnds c = Curve.ofFun fun s => exchange (c.run (1 - s)) := by
  have h : ContinuousOn (fun s => c.run (1 + (0 - 1) * s)) I :=
    (N1_2.continuousOn_run c).comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  show ((Curve.ofFun fun s => c.run (1 + (0 - 1) * s)).map exchange) = _
  rw [N5_2.map_ofFun h mob_exchange.cont]
  congr 1
  funext s
  show exchange (c.run (1 + (0 - 1) * s)) = _
  congr 2; ring

theorem measurable_changeEnds : Measurable changeEnds := by
  have hrev : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable
  exact (N61_1.measurable_cmap mob_exchange.cont).comp hrev

theorem ae_visit {K b a : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) (ha : -2 < a) :
    ∀ᵐ c ∂adjLaw K b a, ∀ x < 0, realPt x ∈ c.trace := by
  filter_upwards [(N15_2Fill.n15_2 K b a hK hb ha .left).1 hb'.le] with c hc x hx
  exact hc ⟨x, left_ray.2 hx, rfl⟩

/-- A fixed point of the filled axis is visited exactly once. -/
theorem ae_once {K b a : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) (ha : -2 < a)
    {x : ℝ} (hx : x < 0) : ∀ᵐ c ∂adjLaw K b a, c.visits (realPt x) = 1 := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hr : ∀ {t : ℝ}, t ∈ Side.left.ray → t < 0 := left_ray.1
  refine ((N15_3Ret.n15_3_of_band K hK (Word.adjacent b a) (N5_2.ready_of_legal (N7_1.legal_adj hb ha))
    ((ae_halfChord hK0 hb ha).mono fun c hc => hc.2.1) .left (Iio 0) (fun t ht => left_ray.2 ht)
    ((ae_visit hK hb hb' ha).mono fun c hc t ht => hc t ht)
    (fun w' hw' hq => (N15_1.chord_clauses_gt4 K hK.1 w' hw').mono fun c hc => (hc.2 hq).2.2))
    (Iio 0) Subset.rfl isOpen_Iio isConnected_Iio ?_ x hx).2.mono fun c hc => hc.1
  refine Set.disjoint_left.2 fun t (ht : t < 0) hm => ?_
  have := N15_5Fin.adjacent_marks b a hm
  rw [mem_singleton_iff] at this
  exact ht.ne this

/-- **No fold.** -/
theorem noFold_of_reverse {K b a : ℝ} (hK : narrow K) (hb : -2 < b) (hb' : b < crit K) (ha : -2 < a)
    {w : Word} (hw : w.ordered) (h : reverseLaw (adjLaw K b a) = chordal K w) :
    ∀ᵐ c ∂adjLaw K b a, ¬ Fold 0 c := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h1 := ae_nice hK0 (N3_2.ordered_adj b a)
  have h4 := ae_nice hK0 hw
  rw [← h, reverseLaw] at h4
  have h4' := ae_of_ae_map measurable_changeEnds.aemeasurable h4
  have h3 : ∀ᵐ c ∂adjLaw K b a, ∀ q : ℚ, 0 < q → c.visits (realPt (-(q : ℝ))) = 1 :=
    ae_all_iff.2 fun q => by
      by_cases hq : 0 < q
      · exact (ae_once hK hb hb' ha (by simpa using hq)).mono fun c hc _ => hc
      · exact Eventually.of_forall fun c h => absurd h hq
  filter_upwards [h1, h4', ae_halfChord hK0 hb ha, ae_visit hK hb hb' ha, h3] with c g1 g2 g3 g4 g5
  rintro ⟨s, hs, t, ht, hst, y, z, hy, hyz, he⟩
  have hsz : c.run s = realPt (-z) := congrArg Prod.fst he
  have hty : c.run t = realPt (-y) := congrArg Prod.snd he
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hyz
  have hq0 : (0 : ℝ) < q := hy.trans hq1
  obtain ⟨a₁, ha₁, rfl⟩ := g1 g3.2.1
  -- the only visit of `-q` precedes `-z`
  obtain ⟨v, hv, hvs, hvq⟩ := ha₁.order (x := -z) (y := -(q : ℝ)) (Or.inl ⟨by linarith, by linarith⟩) hs hsz
    (g4 _ (by linarith))
  -- the reversed path
  set F : ℝ → Sph := fun s => exchange (a₁.path.run (1 - s)) with hF
  have hFc : ContinuousOn F I := mob_exchange.cont.comp_continuousOn
    ((N1_2.continuousOn_run a₁.path).comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  have hfin : (changeEnds a₁.path).finish = pole := by
    show (a₁.path.rev.map exchange).finish = pole
    rw [N6_3Fin.map_finish_of mob_exchange.cont, N31_6.finish_rev,
      show a₁.path.start = pt 0 from g3.1, N7_1C.exchange_zero]
  obtain ⟨a₂, ha₂, he₂⟩ := g2 hfin
  rw [changeEnds_eq] at he₂
  have hex : ∀ {p : ℝ} {r : ℝ}, 0 < r → a₁.path.run p = realPt (-r) → F (1 - p) = realPt r⁻¹ := by
    intro p r hr hp
    show exchange (a₁.path.run (1 - (1 - p))) = _
    rw [sub_sub_cancel, hp, DefectA03.exchange_realPt (neg_ne_zero.2 hr.ne'), inv_neg, neg_neg]
  have hI : ∀ {p : ℝ}, p ∈ I → 1 - p ∈ I := fun hp => ⟨by linarith [hp.2], by linarith [hp.1]⟩
  obtain ⟨u, hu, hut, huq⟩ := ha₂.order_ofFun hFc he₂ (x := y⁻¹) (y := (q : ℝ)⁻¹)
    (Or.inr ⟨inv_pos.2 hq0, inv_strictAnti₀ hy hq1⟩) (hI ht) (hex hy hty)
    ⟨_, hI hv, hex hq0 hvq⟩
  have huq' : a₁.path.run (1 - u) = realPt (-(q : ℝ)) := by
    have h5 := congrArg exchange huq
    rw [hF] at h5
    simp only at h5
    rw [N3_2.exchange_exchange, DefectA03.exchange_realPt (inv_ne_zero hq0.ne'), inv_inv] at h5
    exact h5
  -- both visits of `-q` agree
  have hone := g5 q (by exact_mod_cast hq0)
  obtain ⟨m, hm⟩ := Set.encard_eq_one.1 hone
  have e1 : v ∈ a₁.path.times (realPt (-(q : ℝ))) := ⟨hv, hvq⟩
  have e2 : 1 - u ∈ a₁.path.times (realPt (-(q : ℝ))) := ⟨hI hu, huq'⟩
  rw [hm, mem_singleton_iff] at e1 e2
  have hvt : v = t := le_antisymm (hvs.trans hst) (by linarith)
  rw [← hvt, hvq] at hty
  have := N15_5Fin.realPt_injective hty
  linarith

end IGBlueprint.Lib.N16_1Fin
