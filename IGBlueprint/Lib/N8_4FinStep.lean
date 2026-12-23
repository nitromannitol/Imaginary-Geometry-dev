import IGBlueprint.Lib.N8_4FinMir
import IGBlueprint.Lib.N8_4FinBot

/-!
# Node 8.4: couplings and steps of related states

`far_cp`: the couplings with words that are neutral beyond a remote point, on either side. `act_step`:
an active piece that follows the coupling keeps the relation `Rl`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit Stop)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem Cp.congr {k : ℝ} {w : Word} {T : ℕ → ℝ ≃o ℝ} {ν ν' : ℕ → Measure Curve}
    {E E' : ℕ → Curve → Curve → Prop} (h : Cp k w T ν E) (hν : ∀ n, ν' n = ν n)
    (hE : ∀ n c c', E n c c' → E' n c c') : Cp k w T ν' E' := by
  obtain rfl : ν' = ν := funext hν
  obtain ⟨J, B, g, h1, h2, h3, h4⟩ := h
  refine ⟨J, B, g, h1, h2, h3, ?_⟩
  filter_upwards [h4] with c hc ns hns c' hg hB
  obtain ⟨h5, h6⟩ := hc ns hns c' hg hB
  exact ⟨h5, fun hf => ⟨(h6 hf).1, (h6 hf).2.mono fun i hi => hE _ _ _ hi⟩⟩

theorem total_swap (w : Word) (s : Side) : w.swap.total s = w.total s.opp := by
  rw [N8_3Fin.total_eq_sum, N8_3Fin.total_eq_sum]
  congr 1
  cases s <;> simp [Word.swap, Word.atSide, Side.select, Side.opp, List.map_map, Function.comp_def]

/-- **Couplings with remotely neutral words.** -/
theorem far_cp {k : ℝ} (hk : ordinary k) (σ : Side) {w : Word} (hw : w.ready) {T : ℕ → ℝ ≃o ℝ}
    (hT : ∀ y, Tendsto (T · y) atTop (𝓝 y)) (h0 : ∀ j, T j 0 = 0) (ht : ∀ s, -2 < w.total s)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hb : ∀ n, Beyond (mvW (T n) w) (L n)) {W : ℕ → Word}
    (hWo : ∀ n, (W n).ordered) (hW : ∀ n, ∃ S : Set ℝ, S.Finite ∧ ∀ z ∉ S,
      (L n ≤ σ.sign * T n z → (W n).heights k (T n z) = -(σ.sign * lam k)) ∧
      (σ.sign * T n z < L n → (W n).heights k (T n z) = w.heights k z)) :
    Cp k w T (fun n => chordal k (W n))
      fun n _ c' => c'.finish = pole ∨ ∃ x : ℝ, L n ≤ σ.sign * x ∧ c'.finish = realPt x := by
  have left : ∀ {w : Word}, w.ready → ∀ {T : ℕ → ℝ ≃o ℝ}, (∀ y, Tendsto (T · y) atTop (𝓝 y)) →
      (∀ j, T j 0 = 0) → (∀ s, -2 < w.total s) → (∀ n, Beyond (mvW (T n) w) (L n)) →
      ∀ {W : ℕ → Word}, (∀ n, (W n).ordered) → (∀ n, ∃ S : Set ℝ, S.Finite ∧ ∀ z ∉ S,
        (L n ≤ -(T n z) → (W n).heights k (T n z) = lam k) ∧
        (-(T n z) < L n → (W n).heights k (T n z) = w.heights k z)) →
      Cp k w T (fun n => chordal k (W n))
        fun n _ c' => c'.finish = pole ∨ ∃ x : ℝ, x ≤ -L n ∧ c'.finish = realPt x := by
    intro w hw T hT h0 ht hb W hWo hW
    refine (far_left hk hw hT h0 ht hL hb).congr (fun n => ?_) fun n c c' h => h
    obtain ⟨S, hS, h⟩ := hW n
    exact far_word hk.1 hw.1 (h0 n) (N8_3Fin.beyond_pos (hb n)) (hb n)
      (N8_3Fin.ready_lw ((mvW_ready (h0 n) hw.1).2 hw) (N8_3Fin.beyond_pos (hb n)) fun m hm =>
        hb n _ (N8_3Fin.mem_marks_left hm)).1.1 (hWo n) hS h
  cases σ
  · refine (left hw hT h0 ht hb hWo fun n => ?_).congr (fun n => rfl) fun n c c' h => ?_
    · obtain ⟨S, hS, h⟩ := hW n
      refine ⟨S, hS, fun z hz => ?_⟩
      have := h z hz
      simpa only [Side.sign, neg_mul, one_mul, neg_neg] using this
    · refine h.imp id fun ⟨x, h1, h2⟩ => ⟨x, ?_, h2⟩
      simp only [Side.sign]
      linarith
  · refine cp_mirror hk.1 hw.1 hWo (E := fun n _ c' => c'.finish = pole ∨ ∃ x : ℝ, x ≤ -L n ∧
      c'.finish = realPt x) ?_ fun n c c' h => ?_
    · refine left (N5_4.swap_ready _ hw) (T := fun n => nT (T n)) (fun y => ?_) (fun j => ?_)
        (fun s => ?_) (fun n => ?_) (fun n => N15_3.ordered_swap (hWo n)) fun n => ?_
      · have := (hT (-y)).neg
        rwa [neg_neg] at this
      · rw [nT_apply, neg_zero, h0, neg_zero]
      · rw [total_swap]
        exact ht _
      · rw [mvW_swap]
        intro x hx
        rw [← abs_neg]
        exact hb n _ (N15_3.marks_swap hx)
      · obtain ⟨S, hS, h⟩ := hW n
        obtain ⟨S1, hS1, h1⟩ := heights_swap (k := k) (hWo n)
        obtain ⟨S2, hS2, h2⟩ := heights_swap (k := k) hw.1
        refine ⟨Neg.neg ⁻¹' S ∪ (nT (T n) ⁻¹' S1 ∪ S2), (hS.preimage neg_injective.injOn).union
          ((hS1.preimage (OrderIso.injective _).injOn).union hS2), fun z hz => ?_⟩
        simp only [mem_union, not_or, mem_preimage] at hz
        have h3 := h (-z) hz.1
        rw [h1 _ hz.2.1, h2 _ hz.2.2, nT_apply, neg_neg]
        simp only [Side.sign, one_mul] at h3
        exact ⟨fun h4 => by rw [h3.1 h4, neg_neg], fun h4 => by rw [h3.2 h4]⟩
    · have e : (mir c').finish = mirror c'.finish := N15_3.finish_cmap c'
      rw [e] at h
      have e' : mirror (mirror c'.finish) = c'.finish := N1_1.mirror_mirror _
      refine h.imp (fun h1 => ?_) fun ⟨x, h1, h2⟩ => ⟨-x, ?_, ?_⟩
      · rw [← e', h1]; rfl
      · simp only [Side.sign]
        linarith
      · rw [← e', h2, mirror_real]

variable {k : ℝ} {s : Side} {T : ℕ → ℝ ≃o ℝ} {I : ℕ → Set ℝ} {X : ℕ → St} {x : St}

/-- **An active piece that follows the coupling keeps the relation.** -/
theorem act_step (h : Rl k s T I X x) {us : ℕ → Wall} {u : Wall} (hX : ∀ j, Inv k s (us j) (X j))
    (hx : Inv k s u x) (hr : x.2.1.ready) {a : Stage} (ha : Fit s x.2.1 a) (hl : a.life ≠ ⊤)
    {b : ℕ → Stage} (hb : ∀ j, Fit s (X j).2.1 (b j)) {d : ℕ → ℝ≥0} (hd0 : ∀ j, 0 < d j)
    (hd : Tendsto (fun j => (d j : ℝ)) atTop (𝓝 1)) (hs : ∀ j, Scaled (d j) a (b j))
    (hp : ∀ j, (b j).path = a.path.map (dilation (d j))) (F : Finset ℝ) (hF : ∀ z ∈ F, s.sign * z ≤ 0)
    (hf : ∀ z ∈ x.2.1.breaks, a.path.finish = realPt z → ∀ᶠ j in atTop, T j z = d j * z) :
    ∃ (φ : ℕ → ℝ ≃o ℝ) (xa : ℝ) (A : ℝ ≃o ℝ), (∀ y, Tendsto (fun j => φ j y) atTop (𝓝 y)) ∧
      (∀ᶠ j in atTop, ∀ z ∈ F, φ j z = z) ∧ Ax s (a.zipChart a.life.toNNReal) xa a.path A ∧
      (∀ᶠ j in atTop, ∀ z ∈ x.2.1.breaks, φ j z = z) ∧
      Rl k s (fun j => pu A (d j) (hd0 j) ((φ j).trans (T j))) (fun j => pI s A (d j) (hd0 j) (I j))
        (fun j => actS (X j) (b j)) (actS x a) := by
  obtain ⟨xa, Sa, -, -⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  obtain ⟨A, hA⟩ := ax_of_stop Sa
  have hy : Tendsto (fun j => (T j).symm (d j * xa)) atTop (𝓝 xa) := by
    refine iso_inv h.lim ?_
    have := hd.mul_const xa
    rwa [one_mul] at this
  obtain ⟨φ, h1, h2⟩ := exists_adj (x.2.1.breaks ∪ F) hy fun hm => by
    rcases Finset.mem_union.1 hm with hm | hm
    · filter_upwards [hf xa hm Sa.fin] with j hj
      rw [← hj, OrderIso.symm_apply_apply]
    · exact absurd hA.pos (not_lt.2 (hF _ hm))
  have h3 : ∀ᶠ j in atTop, ∀ z ∈ x.2.1.breaks, φ j z = z :=
    h2.mono fun j hj z hz => hj.1 z (Finset.mem_union_left _ hz)
  refine ⟨φ, xa, A, h1, h2.mono fun j hj z hz => hj.1 z (Finset.mem_union_right _ hz), hA, h3, ?_⟩
  refine rl_act (rl_adj h h1 h3) (fun j => (hX j).trav) hx.trav (fun j => (hX j).ord) hx.ord hr ha hl hb
    hd0 hd hs hp hA ?_
  filter_upwards [h2] with j hj
  rw [OrderIso.trans_apply, hj.2, OrderIso.apply_symm_apply]

end IGBlueprint.Lib.N8_4Fin
