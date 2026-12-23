import IGBlueprint.Lib.N8_2FinSetup
import IGBlueprint.Lib.N8_1FinTv
import IGBlueprint.Lib.N19_4Gir
import IGBlueprint.Lib.N5_4FinTrace

/-!
# Node 8.2: words that agree near the root

`far_cmp`: two ready words whose cumulative weights agree at all distances below `X` are compared, in
the sense of `Cmp`, up to the exit of the ball of radius `R`, with energy of order `(R / X)²`.
`far_meas`: the two chordal laws of a set of chords that stay in the ball differ by `O(R / X)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint InteractingSLE InteractingSLE.Sec2 MartChar MartChar.RealFlow
  IGBlueprint.Lib.N6_1 IGBlueprint.Lib.N8_2Cmp
open IGBlueprint.Lib.N6_3Fin (Miss through_miss through_hit)

/-- The outside of the open ball of radius `R`. -/
def outB (R : ℝ) : Set Sph := {p | p = pole ∨ R ≤ ‖value p‖}

theorem isClosed_outB (R : ℝ) : IsClosed (outB R) := by
  have h : outB R = (((↑) : ℂ → Sph) '' ball 0 R)ᶜ := by
    ext p
    constructor
    · rintro (rfl | h) ⟨z, hz, e⟩
      · exact OnePoint.coe_ne_infty _ e
      · rw [← e] at h
        have h' : R ≤ ‖z‖ := h
        rw [mem_ball_zero_iff] at hz
        linarith
    · intro h
      by_cases hp : p = pole
      · exact Or.inl hp
      · refine Or.inr (not_lt.1 fun hl => h ⟨value p, mem_ball_zero_iff.2 hl, ?_⟩)
        exact N17_2Chart.pt_value hp
  rw [h]
  exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl

/-! ### Sums over lists that agree below `X` -/

section Lists

variable {l₁ l₂ : Marks} {X : ℝ}

/-- The list with the weights beyond `y` removed. -/
def trunc (y : ℝ) (l : Marks) : Marks := l.map fun p => (p.1, if p.1 ≤ y then p.2 else 0)

theorem msum_trunc (y : ℝ) (l : Marks) (f : ℝ → ℝ) :
    msum (trunc y l) f = msum l fun x => if x ≤ y then f x else 0 := by
  unfold msum trunc
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
  simp only [List.get_eq_getElem, List.getElem_map, finCongr_apply, Fin.val_cast]
  split_ifs <;> simp

theorem ccum_trunc {l : Marks} (hl : ∀ p ∈ l, 0 ≤ p.1) (y r : ℝ) :
    ccum (trunc y l) r = ccum l (min r y) := by
  have h1 : ∀ p ∈ trunc y l, 0 ≤ p.1 := by
    intro p hp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
    exact hl m hm
  rw [← msum_le_eq_ccum h1, ← msum_le_eq_ccum hl, msum_trunc]
  refine msum_congr fun p _ => ?_
  by_cases h : p.1 ≤ y <;> by_cases h' : p.1 ≤ r <;> simp [h, h']

theorem msum_near (hl₁ : ∀ p ∈ l₁, 0 ≤ p.1) (hl₂ : ∀ p ∈ l₂, 0 ≤ p.1) (hX : 0 < X)
    (hc : ∀ y, 0 ≤ y → y < X → ccum l₁ y = ccum l₂ y) (f : ℝ → ℝ) :
    msum l₁ (fun x => if x < X then f x else 0) = msum l₂ (fun x => if x < X then f x else 0) := by
  classical
  set T : Finset ℝ := insert 0 ((posSet l₁ ∪ posSet l₂).filter (· < X)) with hT
  have hne : T.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  set y₀ := T.max' hne with hy₀
  have h0 : 0 ≤ y₀ := T.le_max' 0 (Finset.mem_insert_self _ _)
  have hlt : y₀ < X := by
    rcases Finset.mem_insert.1 (T.max'_mem hne) with h | h
    · rw [hy₀, h]; exact hX
    · exact (Finset.mem_filter.1 h).2
  have hiff : ∀ x ∈ posSet l₁ ∪ posSet l₂, x < X ↔ x ≤ y₀ := fun x hx =>
    ⟨fun h => T.le_max' x (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hx, h⟩)),
      fun h => h.trans_lt hlt⟩
  have e : ∀ l, (∀ p ∈ l, p.1 ∈ posSet l₁ ∪ posSet l₂) →
      msum l (fun x => if x < X then f x else 0) = msum (trunc y₀ l) f := fun l hl => by
    rw [msum_trunc]
    refine msum_congr fun p hp => ?_
    simp only [hiff _ (hl p hp)]
  rw [e l₁ fun p hp => mem_posSet_union (Or.inl hp), e l₂ fun p hp => mem_posSet_union (Or.inr hp)]
  have hpos : ∀ l, (∀ p ∈ l, 0 ≤ p.1) → ∀ p ∈ trunc y₀ l, 0 ≤ p.1 := by
    intro l hl p hp
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
    exact hl m hm
  refine msum_eq_of_cum (S := (∅ : Finset (Fin 0))) (α := fun _ => 0) (β := fun _ => 0) (hpos _ hl₁)
    (hpos _ hl₂) (by simp) (by simp) ?_ (fun y hy _ => ?_) (by simp)
  · rw [ccum_trunc hl₁, ccum_trunc hl₂]
    exact hc _ (le_min le_rfl h0) ((min_le_right _ _).trans_lt hlt)
  · rw [ccum_trunc hl₁, ccum_trunc hl₂]
    exact hc _ (le_min hy.le h0) ((min_le_right _ _).trans_lt hlt)

variable {g : ℝ → ℝ} {M s : ℝ}

open scoped Classical in
theorem ind_eq (hl₁ : ∀ p ∈ l₁, 0 ≤ p.1) (hl₂ : ∀ p ∈ l₂, 0 ≤ p.1) (hX : 0 < X)
    (hc : ∀ y, 0 ≤ y → y < X → ccum l₁ y = ccum l₂ y) (hg : Continuous g) (hg0 : g 0 = 0)
    (hs : 0 ≤ s) (hM : g s ≤ M) (hMX : M < X) :
    msum l₁ (fun x => if rightImg g x s = g s then 1 else 0) =
      msum l₂ (fun x => if rightImg g x s = g s then 1 else 0) := by
  have e : ∀ l : Marks, (∀ p ∈ l, 0 ≤ p.1) → msum l (fun x => if rightImg g x s = g s then 1 else 0) =
      msum l (fun x => if x < X then (if rightImg g x s = g s then 1 else 0) else 0) := fun l hl => by
    refine msum_congr fun p hp => ?_
    split_ifs with h1 h2 <;> try rfl
    have := N19_4Gir.rightImg_gap hg hg0 (hl p hp) hs
    rw [h1] at this
    linarith
  rw [e l₁ hl₁, e l₂ hl₂]
  exact msum_near hl₁ hl₂ hX hc _

theorem gap_le (hl₁ : ∀ p ∈ l₁, 0 ≤ p.1) (hl₂ : ∀ p ∈ l₂, 0 ≤ p.1) (hX : 0 < X)
    (hc : ∀ y, 0 ≤ y → y < X → ccum l₁ y = ccum l₂ y) (hg : Continuous g) (hg0 : g 0 = 0)
    (hs : 0 ≤ s) (hM : g s ≤ M) (hMX : M < X) :
    |msum l₁ (fun x => gapInv g x s) - msum l₂ (fun x => gapInv g x s)| ≤
      (absMass l₁ + absMass l₂) / (X - M) := by
  have hd : 0 < X - M := sub_pos.2 hMX
  have e : ∀ l : Marks, msum l (fun x => gapInv g x s) =
      msum l (fun x => if x < X then gapInv g x s else 0) +
      msum l (fun x => if x < X then 0 else gapInv g x s) := fun l => by
    unfold msum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ * gapInv g _ s = _ * (if _ then _ else _) + _ * (if _ then _ else _)
    split_ifs <;> ring
  have hb : ∀ l : Marks, (∀ p ∈ l, 0 ≤ p.1) →
      |msum l (fun x => if x < X then 0 else gapInv g x s)| ≤ absMass l / (X - M) := fun l hl => by
    unfold msum absMass
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    show |if _ then _ else _| ≤ _
    split_ifs with h
    · rw [abs_zero]; positivity
    · have h' := not_lt.1 h
      exact (N19_4Gir.abs_gapInv_le hg hg0 (hl _ (List.get_mem l i)) hs hM (hMX.trans_le h')).trans
        (one_div_le_one_div_of_le hd (by linarith))
  rw [e l₁, e l₂, msum_near hl₁ hl₂ hX hc, add_sub_add_left_eq_sub, add_div]
  exact (abs_sub _ _).trans (add_le_add (hb l₁ hl₁) (hb l₂ hl₂))

end Lists

/-! ### The comparison -/

section Compare

variable {w v : Word} {R X : ℝ} {a : Stage}

theorem ccum_negM (l : Marks) (y : ℝ) : ccum (negM l) y = ccum l y := by
  unfold ccum negM
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
  simp only [List.get_eq_getElem, List.getElem_map, finCongr_apply, Fin.val_cast, abs_neg]

theorem right_nn (hw : w.ordered) : ∀ p ∈ w.right, 0 ≤ p.1 := fun p hp => by
  obtain ⟨i, hi⟩ := List.get_of_mem hp
  rw [← hi]; exact hw.2.2.2 i

theorem left_nn (hw : w.ordered) : ∀ p ∈ negM w.left, 0 ≤ p.1 := fun p hp => by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
  obtain ⟨i, hi⟩ := List.get_of_mem hm
  rw [← hi]; exact neg_nonneg.2 (hw.2.1 i)

theorem far_cmp {q : ℝ} (hq : 0 < q) (hw : w.ready) (hv : v.ready) (hR : 0 < R) (hX : 10 * R ≤ X)
    (hc : ∀ s r, 0 ≤ r → r < X → w.cum s r = v.cum s r) :
    Cmp q (outB R) w v (2 * (massTot w v * R / X) ^ 2 / q) := by
  have hX0 : 0 < X := by linarith
  have hM0 : 0 ≤ massTot w v := by
    unfold massTot
    linarith [absMass_nonneg w.left, absMass_nonneg w.right, absMass_nonneg v.left,
      absMass_nonneg v.right]
  have hcR : ∀ y, 0 ≤ y → y < X → ccum w.right y = ccum v.right y := fun y h1 h2 => by
    have := hc .right y h1 h2
    rwa [cum_eq_ccum, cum_eq_ccum] at this
  have hcL : ∀ y, 0 ≤ y → y < X → ccum (negM w.left) y = ccum (negM v.left) y := fun y h1 h2 => by
    have := hc .left y h1 h2
    rw [cum_eq_ccum, cum_eq_ccum] at this
    rw [ccum_negM, ccum_negM]
    exact this
  have hin : ∀ z : ℂ, pt z ∉ outB R → z ∈ closedBall (0 : ℂ) R := fun z h => by
    rw [mem_closedBall_zero_iff]
    exact (not_le.1 fun hh => h (Or.inr hh)).le
  refine ⟨hw, hv, isClosed_outB R, ⟨R / 2, by linarith, fun z hz => ?_⟩, by positivity,
    fun a hg hW hW0 T₀ hT₀ hTl hU => ?_, fun a hg hW hW0 t ht hU => ?_⟩
  · rcases hz with h | h
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have : R ≤ ‖z‖ := h
      linarith
  · -- the thresholds
    have hgc := continuous_realDriver hW
    have hg0 := realDriver_zero hW0
    have hb : |a.realDriver T₀| ≤ 5 * R := by
      have h1 : ∀ s : ℝ≥0, s < T₀ → |a.W s| ≤ 5 * R := fun s hs =>
        N5_4Fin.abs_W_le_of_trace hg hW hW0 ((ENNReal.coe_lt_coe.2 hs).trans_le hTl) hR fun t ht =>
          hin _ (hU t (ht.trans_lt hs))
      have h2 : ∀ᶠ s in 𝓝[<] T₀, |a.W s| ≤ 5 * R := by
        filter_upwards [self_mem_nhdsWithin] with s hs using h1 s hs
      haveI : (𝓝[<] T₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT₀⟩
      have h3 := le_of_tendsto (hW.abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h2
      rwa [realDriver_coe]
    have hR' := ind_eq (right_nn hw.1) (right_nn hv.1) hX0 hcR hgc hg0 T₀.coe_nonneg
      ((le_abs_self _).trans hb) (by linarith)
    have hL' := ind_eq (g := fun s => -a.realDriver s) (left_nn hw.1) (left_nn hv.1) hX0 hcL hgc.neg
      (by simp [hg0]) T₀.coe_nonneg ((neg_le_abs _).trans hb) (by linarith)
    unfold ForceWord.ThresholdCondition
    rw [rsum_eq, rsum_eq, lsum_eq, lsum_eq]
    rw [hL', hR']
  · -- the energy
    have hgc := continuous_realDriver hW
    have hg0 := realDriver_zero hW0
    have hb : ∀ s : ℝ, 0 ≤ s → s ≤ t → |a.realDriver s| ≤ 5 * R := fun s hs hst => by
      lift s to ℝ≥0 using hs
      rw [realDriver_coe]
      have hst' : s ≤ t := by exact_mod_cast hst
      exact N5_4Fin.abs_W_le_of_trace hg hW hW0 ((ENNReal.coe_le_coe.2 hst').trans_lt ht) hR
        fun r hr => hin _ (hU r (hr.trans hst'))
    have htR := N5_4Fin.time_le_of_trace hg hW hW0 ht hR fun r hr => hin _ (hU r hr)
    set c := 2 * (massTot w v / X) with hcdef
    have hpt : ∀ s ∈ Ioc (0 : ℝ) t, ENNReal.ofReal ((wdrift w a.realDriver s -
        wdrift v a.realDriver s) ^ 2) ≤ ENNReal.ofReal (c ^ 2) := by
      intro s hs
      refine ENNReal.ofReal_le_ofReal ?_
      have hbs := hb s hs.1.le hs.2
      have h1 := gap_le (right_nn hw.1) (right_nn hv.1) hX0 hcR hgc hg0 hs.1.le
        ((le_abs_self _).trans hbs) (by linarith)
      have h2 := gap_le (g := fun s => -a.realDriver s) (left_nn hw.1) (left_nn hv.1) hX0 hcL hgc.neg
        (by simp [hg0]) hs.1.le ((neg_le_abs _).trans hbs) (by linarith)
      have hd : X / 2 ≤ X - 5 * R := by linarith
      have h3 : massTot w v / (X - 5 * R) ≤ c := by
        calc massTot w v / (X - 5 * R) ≤ massTot w v / (X / 2) :=
              div_le_div_of_nonneg_left hM0 (by linarith) hd
          _ = c := by rw [hcdef]; field_simp
      have h4 : |wdrift w a.realDriver s - wdrift v a.realDriver s| ≤ c := by
        refine le_trans ?_ h3
        have e : wdrift w a.realDriver s - wdrift v a.realDriver s =
            (msum w.right (fun x => gapInv a.realDriver x s) -
              msum v.right (fun x => gapInv a.realDriver x s)) -
            (msum (negM w.left) (fun y => gapInv (fun s => -a.realDriver s) y s) -
              msum (negM v.left) (fun y => gapInv (fun s => -a.realDriver s) y s)) := by
          simp only [wdrift, left_term_eq]; ring
        rw [e]
        refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
        rw [absMass_negM, absMass_negM, ← add_div, massTot]
        congr 1; ring
      exact sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
    calc _ ≤ ∫⁻ _ in Ioc (0 : ℝ) t, ENNReal.ofReal (c ^ 2) :=
          setLIntegral_mono measurable_const hpt
      _ = ENNReal.ofReal (c ^ 2) * ENNReal.ofReal t := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (c ^ 2 * t) := (ENNReal.ofReal_mul (sq_nonneg _)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_mul_cancel₀ _ hq.ne']
          have h5 : c ^ 2 * t ≤ c ^ 2 * (R ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
          refine h5.trans (le_of_eq ?_)
          rw [hcdef]; ring

/-- **Chords that stay in a ball** have nearly the same law for two words that agree up to a remote
distance. -/
theorem far_meas {q : ℝ} (hq : 0 < q) (hw : w.ready) (hv : v.ready) (hR : 0 < R) (hX : 10 * R ≤ X)
    (hc : ∀ s r, 0 ≤ r → r < X → w.cum s r = v.cum s r) {A : Set Curve} (hA : MeasurableSet A)
    (hAm : A ⊆ Miss (outB R)) : |(chordal q w A).toReal - (chordal q v A).toReal| ≤
      √(Real.exp (2 * (massTot w v * R / X) ^ 2 / q) - 1) := by
  have hcm := far_cmp hq hw hv hR hX hc
  have hU := isClosed_outB R
  have hm := N6_1C.measurable_through hU
  have : IsProbabilityMeasure (chordal q w) := StageLaw.isProbabilityMeasure_chordal hq hw.1
  have : IsProbabilityMeasure (chordal q v) := StageLaw.isProbabilityMeasure_chordal hq hv.1
  have hpre : (fun c : Curve => c.through (outB R)) ⁻¹' A = A := by
    ext c
    by_cases hc : c ∈ Miss (outB R)
    · rw [mem_preimage, through_miss hc]
    · exact ⟨fun h1 => absurd (hAm h1) (through_hit hU hc), fun h1 => absurd (hAm h1) hc⟩
  have e : ∀ u, stopA (outB R) q u A = chordal q u A := fun u => by
    rw [stopA, Measure.map_apply hm hA, hpre]
  have : IsFiniteMeasure (stopA (outB R) q w) := by unfold stopA; infer_instance
  have : IsFiniteMeasure (stopA (outB R) q v) := by unfold stopA; infer_instance
  have h1 := (N25_2.le_tv (μ := stopA (outB R) q w) (ν := stopA (outB R) q v) hA).trans
    (tv_stopA_le hq hcm)
  rwa [e, e] at h1

end Compare

end IGBlueprint.Lib.N8_2Fin
