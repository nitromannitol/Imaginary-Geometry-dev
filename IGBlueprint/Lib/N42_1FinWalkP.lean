import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.N42_1FinFlowP
import IGBlueprint.Lib.N7_3FinPiece
import IGBlueprint.Lib.N5_2FinC
import IGBlueprint.Lib.N5_2Y

/-!
# Node 42.1: walking along a real interval, and the trivial piece

* `geo_id`, `piece_id`: the identity chart and the constant curve.
* `geo_translate`, `piece_walk`: the translation across a real interval on which the outgoing word reads
  at most `-2`; the interval becomes the flank of the other side with the reading `-2 - c ≥ 0`.
* `Geo.congr`, `Piece.congr`: charts matter only on the closed half-plane.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N5_2Fin

theorem Geo.congr {f f' : SphereMap} {q : Curve} (h : Geo f q) (he : EqOn f' f (closure half)) :
    Geo f' q := by
  have h0 : ∀ x : ℝ, f' (realPt x) = f (realPt x) := fun x => he (realPt_mem x)
  have hh : EqOn f' f half := fun z hz => he (subset_closure hz)
  refine ⟨h.cont.congr he, ?_, ?_, h.inj.congr hh.symm, h.up.congr hh.symm, ?_, ?_, ?_, h.start, h.sub,
    h.simple, h.inc, h.fin⟩
  · rw [he N1_1.pole_mem_closure_half, h.inf]
  · rw [← h.tip, ← realPt_zero, h0]
  · intro s x hx
    rw [h0]
    exact h.bd s x hx
  · intro s x hx x' hl y
    rw [h0, h0]
    exact h.mono s x hx x' hl y
  · intro s x hx y
    rw [h0]
    exact h.far s x hx y

theorem Piece.congr {k : ℝ} {v w' : Word} {ζ ζ' : SphereMap} {c : Curve} (h : Piece k v ζ c w')
    (he : EqOn ζ' ζ (closure half)) : Piece k v ζ' c w' := by
  have h0 : ∀ x : ℝ, ζ' (realPt x) = ζ (realPt x) := fun x => he (realPt_mem x)
  refine ⟨h.geo.congr he, h.ord, ?_, ?_, ?_⟩
  · simp only [h0]; exact h.vis
  · simp only [h0]; exact h.flank
  · simp only [h0]; exact h.mrk

theorem mem_const {x : ℝ} : realPt x ∈ (Curve.const (pt 0)).trace ↔ x = 0 := by
  rw [DefectA06.trace_const, ← realPt_zero]
  exact ⟨fun h => realPt_inj h, fun h => by rw [h]; rfl⟩

theorem geo_id : Geo id (Curve.const (pt 0)) := by
  refine ⟨continuousOn_id, rfl, (finish_const _).symm, injOn_id _, fun z hz => ⟨hz, ?_⟩,
    fun s x hx => Or.inr ⟨x, hx, rfl⟩, ?_, ?_, start_const _, ?_, ?_, ?_, ?_⟩
  · rw [DefectA06.trace_const]
    rintro rfl
    exact realPt_not_half 0 (realPt_zero ▸ hz)
  · intro s x hx x' hl y he hn
    obtain rfl : x = y := realPt_inj he
    refine ⟨x', rfl, fun h => ?_, hl⟩
    rw [mem_const.1 h] at hl
    have : 0 < s.sign * x := hx
    linarith
  · intro s x hx y he hn z hz hz'
    exact absurd (mem_const.1 hz') (ray_ne hz)
  · rw [DefectA06.trace_const, singleton_subset_iff, ← realPt_zero]
    exact realPt_mem 0
  · intro h
    rw [Curve.Nontrivial, DefectA06.trace_const] at h
    exact absurd h not_nontrivial_singleton
  · intro e s hs t ht hst x hx y hy h1 h2
    rw [const_run _ _ hs, ← realPt_zero] at h1
    exact absurd (realPt_inj h1).symm (ray_ne hx)
  · rw [DefectA06.trace_const, ← realPt_zero]
    exact fun h => realPt_ne_pole 0 h.symm

/-- The heights as steps of the word itself. -/
theorem breaks_iff {v : Word} {x : ℝ} : x ∈ v.breaks ↔ x ∈ v.marks := by
  rw [N7_1H.mem_marks]
  simp [Word.breaks]

theorem breaks_valid (k : ℝ) (v : Word) : (⟨v.heights k, v.breaks⟩ : Steps).valid :=
  fun _ hy => heights_near k v fun h => hy (breaks_iff.2 h)

theorem linePiece_trace {s : Side} {y₀ : ℝ} (hy : 0 ≤ s.sign * y₀) :
    (linePiece 0 y₀).trace = realPt '' {x | 0 ≤ s.sign * x ∧ s.sign * x ≤ s.sign * y₀} := by
  rcases hy.eq_or_lt with h | h
  · have h0 : y₀ = 0 := by
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact absurd h' (N7_3Fin.sign_ne s)
      · exact h'
    subst h0
    rw [linePiece_eq, N19_2.trace_ofRaw]
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨0, ⟨by simp, by simp⟩, by show realPt 0 = realPt (u * 0); rw [mul_zero]⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [mul_zero] at h2
      have h3 : x = 0 := (mul_eq_zero.1 (le_antisymm h2 h1)).resolve_left (N7_3Fin.sign_ne s)
      exact ⟨0, by show realPt (_ * 0) = realPt x; rw [mul_zero, h3]⟩
  · exact (trav_translate h).2.2

theorem mem_linePiece {s : Side} {y₀ : ℝ} (hy : 0 ≤ s.sign * y₀) (x : ℝ) :
    realPt x ∈ (linePiece 0 y₀).trace ↔ 0 ≤ s.sign * x ∧ s.sign * x ≤ s.sign * y₀ := by
  rw [linePiece_trace hy]
  constructor
  · rintro ⟨x', h, he⟩
    rw [← realPt_inj he]
    exact h
  · exact fun h => ⟨x, h, rfl⟩

theorem sign_opp {s s' : Side} (h : s' ≠ s) : s'.sign = -s.sign := by
  cases s <;> cases s' <;> simp [Side.sign] at h ⊢

theorem geo_translate {s : Side} {y₀ : ℝ} (hy : 0 ≤ s.sign * y₀) :
    Geo (translate (y₀ : ℂ)) (linePiece 0 y₀) := by
  have hE : Emb (translate (y₀ : ℂ)) := by rw [translate_eq]; exact Emb.aff one_pos y₀
  have hm := mem_linePiece hy
  have hbd : ∀ s' : Side, ∀ x ∈ s'.ray, realPt (x + y₀) ∉ (linePiece 0 y₀).trace → x + y₀ ∈ s'.ray := by
    intro s' x hx hn
    rw [hm] at hn
    have hx' : 0 < s'.sign * x := hx
    show 0 < s'.sign * (x + y₀)
    by_cases h : s' = s
    · subst h
      rw [mul_add]
      linarith
    · rw [sign_opp h] at hx' ⊢
      by_contra h2
      refine hn ⟨by linarith, ?_⟩
      rw [mul_add]
      linarith
  refine ⟨hE.cont, hE.inf, ?_, hE.inj.mono subset_closure, fun z hz => ⟨hE.up hz, ?_⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [linePiece_eq, N4_3Rep.finish_ofRaw, ← realPt_zero, N7_3Fin.translate_realPt, zero_add]
    show realPt y₀ = realPt (1 * y₀)
    rw [one_mul]
  · intro h
    rw [linePiece_trace hy] at h
    obtain ⟨x, -, hx⟩ := h
    exact realPt_not_half x (hx ▸ hE.up hz)
  · intro s' x hx
    rw [N7_3Fin.translate_realPt]
    by_cases h : realPt (x + y₀) ∈ (linePiece 0 y₀).trace
    · exact Or.inl h
    · exact Or.inr ⟨_, hbd s' x hx h, rfl⟩
  · intro s' x hx x' hl y he hn
    rw [N7_3Fin.translate_realPt] at he ⊢
    obtain rfl := realPt_inj he
    have h1 := hbd s' x hx hn
    have h1' : 0 < s'.sign * (x + y₀) := h1
    have hl' : s'.sign * (x + y₀) < s'.sign * (x' + y₀) := by rw [mul_add, mul_add]; linarith
    refine ⟨x' + y₀, rfl, ?_, hl'⟩
    rw [hm] at hn ⊢
    by_cases h : s' = s
    · subst h
      rintro ⟨h2, h3⟩
      exact hn ⟨h1'.le, hl'.le.trans h3⟩
    · rw [sign_opp h] at h1' hl'
      rintro ⟨h2, h3⟩
      linarith
  · intro s' x hx y he hn z hz hz'
    rw [N7_3Fin.translate_realPt] at he
    obtain rfl := realPt_inj he
    have h1 : 0 < s'.sign * (x + y₀) := hbd s' x hx hn
    have hz0 : 0 < s'.sign * z := hz
    rw [hm] at hz' hn
    by_cases h : s' = s
    · subst h
      by_contra h2
      exact hn ⟨h1.le, (not_lt.1 h2).trans hz'.2⟩
    · rw [sign_opp h] at hz0
      linarith [hz'.1]
  · rw [linePiece_eq, N4_3Rep.start_ofRaw]
    show realPt (0 * y₀) = pt 0
    rw [zero_mul, realPt_zero]
  · rw [linePiece_trace hy]
    rintro _ ⟨x, -, rfl⟩
    exact realPt_mem x
  · intro hnt
    rcases hy.eq_or_lt with h | h
    · rw [Curve.Nontrivial, linePiece_trace hy, ← h] at hnt
      refine absurd hnt (not_nontrivial_iff.2 ?_)
      rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩ _ ⟨x', ⟨h1', h2'⟩, rfl⟩
      have h3 := (mul_eq_zero.1 (le_antisymm h2 h1)).resolve_left (N7_3Fin.sign_ne s)
      have h3' := (mul_eq_zero.1 (le_antisymm h2' h1')).resolve_left (N7_3Fin.sign_ne s)
      rw [h3, h3']
    · exact (trav_translate h).2.1
  · rw [linePiece_eq]
    refine inc_ofRaw (F := fun u => realPt (u * y₀)) (fun u => rfl) ?_
    intro e a ha c hc hac x hx y hy' h1 h2
    rw [← realPt_inj h1, ← realPt_inj h2, abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg hc.1]
    exact mul_le_mul_of_nonneg_right hac (abs_nonneg _)
  · rw [linePiece_trace hy]
    rintro ⟨x, -, hx⟩
    exact realPt_ne_pole x hx

/-- The cumulative is constant up to the first site. -/
theorem cum_first {v : Word} (hv : v.ordered) {s : Side} {z : ℝ} (hz : z ∈ s.ray)
    (hfree : ∀ x ∈ v.sites s, x ∈ s.ray → s.sign * z < s.sign * x) : v.cum s |z| = v.cum s 0 := by
  rw [N14_1.cum_list', N14_1.cum_list']
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have h1 := ordered_side hv hm
  rcases h1.eq_or_lt with h | h
  · have h2 : m.1 = 0 := (mul_eq_zero.1 h.symm).resolve_left (N7_3Fin.sign_ne s)
    simp [h2]
  · have h2 := hfree m.1 ⟨m.2, hm⟩ h
    rw [ite_eq_right, ite_eq_right]
    · rw [abs_ray (s := s) h]; exact not_le.2 h
    · rw [abs_ray (s := s) h, abs_ray hz]; exact not_le.2 h2

theorem piece_walk {k : ℝ} (hk : flowing k) {v : Word} (hv : v.ordered) {s : Side} {y₀ : ℝ}
    (hy : 0 ≤ s.sign * y₀) (hcum : v.cum s 0 ≤ -2)
    (hfree : ∀ x ∈ v.sites s, x ∈ s.ray → s.sign * y₀ ≤ s.sign * x) :
    Piece k v (translate (y₀ : ℂ)) (linePiece 0 y₀) (v.atNewRoot k y₀) := by
  have hval : ∀ x : ℝ, x ≠ 0 → x + y₀ ∉ v.breaks →
      (v.atNewRoot k y₀).heights k x = v.heights k (x + y₀) := fun x hx hn => by
    have h := heights_value (b := ⟨v.heights k, v.breaks⟩) hk.1 (breaks_valid k v) y₀ 0 hx hn
    rw [zero_mul, add_zero] at h
    exact h
  have hfin : {x : ℝ | x + y₀ ∈ v.breaks}.Finite :=
    v.breaks.finite_toSet.preimage fun a _ b _ h => add_right_cancel h
  refine ⟨geo_translate hy, N5_2.word_ordered _ _ _ _, ⟨_, hfin, fun s' x hx hn y he _ => ?_⟩,
    ⟨_, hfin, fun s' x hx hn he δ hδ => ?_⟩, fun s' x hx hm y he _ => ?_⟩
  · rw [N7_3Fin.translate_realPt] at he
    rw [hval x (ray_ne hx) hn, realPt_inj he]
  · rw [N7_3Fin.translate_realPt, mem_linePiece hy] at he
    have hx' : 0 < s'.sign * x := hx
    have hs : s' ≠ s := by
      rintro rfl
      rw [mul_add] at he
      linarith [he.2]
    have hn' : x + y₀ ∉ v.marks := fun h => hn (breaks_iff.2 h)
    have h0 : x + y₀ ≠ 0 := fun h => hn' ((N7_1H.mem_marks _ _).2 (Or.inl h))
    have hray : x + y₀ ∈ s.ray := lt_of_le_of_ne he.1 fun h =>
      h0 ((mul_eq_zero.1 h.symm).resolve_left (N7_3Fin.sign_ne s))
    rw [sign_opp hs] at hx'
    have hlt : s.sign * (x + y₀) < s.sign * y₀ := by rw [mul_add]; linarith
    have h1 := cum_first hv hray fun z hz hz' => hlt.trans_le (hfree z hz hz')
    have h2 := heights_cum (k := k) hv hray hn'
    rw [hval x (ray_ne hx) hn, h2, h1]
    refine (flank_value hk s' hδ).trans ?_
    have h3 := lam_pos hk.1
    have h4 := N7_3Fin.sign_sq s
    rw [sign_opp hs, add_le_add_iff_left, div_le_div_iff_of_pos_right h3]
    have h5 : -s.sign * (-s.sign * lam k + δ * chi k) = lam k + -s.sign * (δ * chi k) := by
      linear_combination lam k * h4
    have h6 : -s.sign * (s.sign * lam k * (1 + v.cum s 0) + δ * chi k) =
        -(lam k * (1 + v.cum s 0)) + -s.sign * (δ * chi k) := by
      linear_combination (-(lam k * (1 + v.cum s 0))) * h4
    rw [h5, h6]
    nlinarith
  · rw [N7_3Fin.translate_realPt] at he
    rw [← realPt_inj he]
    have h1 := (word_marks (b := ⟨v.heights k, v.breaks⟩) (breaks_valid k v) k y₀ 0 x).1 hm
    refine breaks_iff.1 ?_
    by_contra hn
    refine h1.elim (ray_ne hx) fun h => h ?_
    have h2 := lim_eq_of_notMem (b := ⟨v.heights k, v.breaks⟩) (breaks_valid k v) hn
    exact h2.1.trans h2.2.symm

end IGBlueprint.Lib.N42_1Fin
