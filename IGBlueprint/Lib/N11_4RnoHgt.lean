import IGBlueprint.Lib.N11_4RnoTyp

/-! # Node 11.4, `NearOrd`: the boundary values of the mean on the two sides of the path

At a point `x` on the left side all marks on the left go to the left of `x` and the tip and the marks on the right to its right; so the limit of the
means of the reworded words has the value `-π / √k` at `x`. On the right side it has the value `π / √k`. At a free point it has the height of the word. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped NNReal ENNReal
open InteractingSLE InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.N11_4Rno

open IGBlueprint
open IGBlueprint.Lib.N11_1Rep (off tail driver_cont driver_zero comb comb_close Piece Mean tail_neBot tail_lt tendsto_arg_left tendsto_arg_right
  arg_sub_mono arg_pos_mul tendsto_tail exists_up Up)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinGeo (pt_inj pt_open value_pt)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N4_1Diff (activeMean mean_reword_eq hull_mono)
open QuantumZipper (fwdMap logDerivFwd)

variable {w : Word} {a : Stage} {T τ : ℝ≥0∞} {O : Set ℂ} {Y : ℂ → ℂ} {l : ℂ → ℝ} {v c : ℝ≥0 → ℝ} {k : ℝ}

/-- The two constants. -/
def cSide (k A : ℝ) : ℝ := Real.pi / Real.sqrt k * (-1 + 2 * (1 - A / Real.pi))

theorem comb_side (k : ℝ) (w : Word) (A : ℝ) : comb k w A (fun _ => 0) (fun _ => Real.pi) = cSide k A := by
  simp [comb, cSide]

theorem arg_mem' {z : ℂ} (hz : 0 < z.im) (p : ℝ) : (z - (p : ℝ)).arg ∈ Icc 0 Real.pi :=
  ⟨Complex.arg_nonneg_iff.2 (by simpa using hz.le), Complex.arg_le_pi _⟩

/-- **The mean of the reworded word between two points of one side.** -/
theorem mean_side (k : ℝ) (w : Word) (ho : w.ordered) : ∃ C, 0 ≤ C ∧ ∀ (a : Stage) (s : ℝ≥0) (z : ℂ) (q₁ q₂ A : ℝ), Fine w a →
    (s : ℝ≥0∞) < a.life → 0 < z.im → lo a s ≤ q₁ → q₂ ≤ hi a s → ((A = Real.pi ∧ q₂ ≤ 0) ∨ (A = 0 ∧ 0 ≤ q₁)) →
    lo a s ≤ 0 → 0 ≤ hi a s → q₁ ≤ q₂ →
    |(a.reword w s).mean k z - cSide k A| ≤ C * max (z - (q₁ : ℝ)).arg (Real.pi - (z - (q₂ : ℝ)).arg) := by
  obtain ⟨C, hC, h⟩ := comb_close k w
  refine ⟨C, hC, fun a s z q₁ q₂ A ha hs hz h1 h2 hA h3 h4 h5 => ?_⟩
  have hW := driver_cont ha
  have h6 : ∀ s : ℝ≥0, a.toDrive.realDriver s = a.W s := fun s => by simp [Drive.realDriver]
  have hl : ∀ i, min 0 (a.toDrive.left w i s - a.W s) ≤ lo a s := fun i => by
    refine (min_le_right _ _).trans ?_
    have h5 := rightImg_mono_index (w := fun s => -a.toDrive.realDriver s) hW.neg s.coe_nonneg (neg_nonneg.2 (ho.2.1 i))
    rw [N42_1Fin.left_img ha.traced.frozen.1 ha.traced.transports hs i, ← h6]
    unfold lo N11_1Rep.bm
    linarith
  have hr : ∀ j, hi a s ≤ max 0 (a.toDrive.right w j s - a.W s) := fun j => by
    refine le_trans ?_ (le_max_right _ _)
    have h5 := rightImg_mono_index hW s.coe_nonneg (ho.2.2.2 j)
    rw [N42_1Fin.right_img ha.traced.frozen.1 ha.traced.zero ha.traced.transports hs j, ← h6]
    unfold hi N11_1Rep.bp
    linarith
  rw [mean_reword_eq k w a s hz, ← comb_side k w A]
  refine h _ z.arg A (fun i => (z - (min 0 (a.toDrive.left w i s - a.W s) : ℝ)).arg) (fun _ => 0)
    (fun j => (z - (max 0 (a.toDrive.right w j s - a.W s) : ℝ)).arg) (fun _ => Real.pi) ?_ (fun i => ?_) fun j => ?_
  · have e0 : z.arg = (z - ((0 : ℝ) : ℂ)).arg := by simp
    have b := arg_mem' hz 0
    rw [e0]
    rcases hA with ⟨rfl, hA⟩ | ⟨rfl, hA⟩
    · refine le_trans ?_ (le_max_right _ _)
      rw [abs_of_nonpos (by linarith [b.2])]
      linarith [arg_sub_mono hz hA]
    · refine le_trans ?_ (le_max_left _ _)
      rw [sub_zero, abs_of_nonneg b.1]
      exact arg_sub_mono hz hA
  · refine le_trans ?_ (le_max_left _ _)
    rw [sub_zero, abs_of_nonneg (arg_mem' hz _).1]
    exact arg_sub_mono hz ((hl i).trans h1)
  · refine le_trans ?_ (le_max_right _ _)
    rw [abs_of_nonpos (by linarith [(arg_mem' hz (max 0 (a.toDrive.right w j s - a.W s))).2])]
    linarith [arg_sub_mono hz (h2.trans (hr j))]

namespace Site

variable (h : Site w a T τ O Y l v c)

include h

/-- **The limit mean on one side of the path.** -/
theorem side_lim {b : ℂ → ℝ} (ho : w.ordered) (hb : ∀ z ∈ O, Tendsto (fun s => (a.reword w s).mean k (a.toDrive.centered s z)) (tail τ) (𝓝 (b (Y z))))
    {j : Kind} {A : ℝ} (hj : (j = .l ∧ A = Real.pi) ∨ (j = .r ∧ A = 0)) {x : ℝ} (hx : Is a O Y τ j x) :
    Tendsto b (𝓝[H] (x : ℂ)) (𝓝 (cSide k A)) := by
  have := tail_neBot h.last.pos
  obtain ⟨C, hC, hcl⟩ := mean_side k w ho
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (h.is_open (j := j) (hj.imp And.left And.left)) x hx
  set x₁ := x - δ / 2 with hx₁
  set x₂ := x + δ / 2 with hx₂
  have m₁ : Is a O Y τ j x₁ := hball (by rw [mem_ball, Real.dist_eq, hx₁, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
  have m₂ : Is a O Y τ j x₂ := hball (by rw [mem_ball, Real.dist_eq, hx₂, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
  -- the two points at the late times
  obtain ⟨s₀, p₁, p₂, -, a1, a2, a3, a4, a5⟩ := h.two m₁ m₂
  have hev : ∀ s : ℝ≥0, ∃ q₁ q₂ : ℝ, s₀ ≤ s → (s : ℝ≥0∞) < τ → View a O Y s x₁ q₁ ∧ Kd a j s q₁ ∧ View a O Y s x₂ q₂ ∧ Kd a j s q₂ := fun s => by
    by_cases hs : s₀ ≤ s ∧ (s : ℝ≥0∞) < τ
    · obtain ⟨q₁, b1, b2⟩ := h.keep hs.1 hs.2 a2 a3
      obtain ⟨q₂, b3, b4⟩ := h.keep hs.1 hs.2 a4 a5
      exact ⟨q₁, q₂, fun _ _ => ⟨b1, b2, b3, b4⟩⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
  choose q₁ q₂ hq using hev
  have hlate : ∀ᶠ s in tail τ, s₀ ≤ s ∧ (s : ℝ≥0∞) < τ := (N11_1Rep.tail_ge a1).and (tail_lt τ)
  have n₁ := h.flow.norm x₁ q₁ (hlate.mono fun s hs => (hq s hs.1 hs.2).1)
  have n₂ := h.flow.norm x₂ q₂ (hlate.mono fun s hs => (hq s hs.1 hs.2).2.2.1)
  -- the bound at one point
  have key : ∀ ζ ∈ H, |b ζ - cSide k A| ≤ C * max (ζ - (x₁ : ℝ)).arg (Real.pi - (ζ - (x₂ : ℝ)).arg) := fun ζ hζ => by
    obtain ⟨z, hz, rfl⟩ := h.frame.bij.surjOn hζ
    have harg : ∀ {q : ℝ≥0 → ℝ} {y : ℝ}, Tendsto (fun s => (q s - v s) / c s) (tail τ) (𝓝 y) →
        Tendsto (fun s => (a.toDrive.centered s z - (q s : ℝ)).arg) (tail τ) (𝓝 (Y z - (y : ℝ)).arg) := fun {q y} hq => by
      have h1 : Tendsto (fun s => (a.toDrive.centered s z - v s) / c s - (((q s - v s) / c s : ℝ) : ℂ)) (tail τ) (𝓝 (Y z - (y : ℝ))) :=
        (h.frame.conv.tendsto_at hz).sub ((Complex.continuous_ofReal.tendsto y).comp hq)
      have h2 : Y z - (y : ℝ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (by
        simpa using (show 0 < (Y z).im from hζ).ne'))
      refine ((Complex.continuousAt_arg h2).tendsto.comp h1).congr' ?_
      filter_upwards [h.frame.pos] with s hs
      rw [Function.comp, ← arg_pos_mul (a.toDrive.centered s z - (q s : ℝ)) hs]
      congr 1
      have : (c s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      push_cast; field_simp; ring
    refine le_of_tendsto_of_tendsto ((hb z hz).sub_const _).abs (((harg n₁).max (tendsto_const_nhds.sub (harg n₂))).const_mul C) ?_
    filter_upwards [hlate] with s hs
    obtain ⟨b1, b2, b3, b4⟩ := hq s hs.1 hs.2
    have hle := (h.flow.ord s x₁ x₂ _ _ hs.2 b1 b3 (by rw [hx₁, hx₂]; linarith)).le
    have e1 := h.lo_le s; have e2 := h.le_hi s
    refine hcl a s _ _ _ A h.fine (hs.2.trans_le (h.last.le.trans h.le)) ?_ ?_ ?_ ?_ e1 e2 hle
    · exact QuantumZipper.FwdHolo.mapsTo_fwdMap (driver_cont h.fine) s.coe_nonneg ⟨h.half hz, disjoint_left.1 (h.last.off s hs.2) hz⟩
    · rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp only [Kd] at b2 <;> linarith [b2.1]
    · rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp only [Kd] at b4 <;> linarith [b4.2]
    · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Kd] at b2 b4
      · exact Or.inl ⟨rfl, b4.2.le⟩
      · exact Or.inr ⟨rfl, b2.1.le⟩
  have hlim : Tendsto (fun ζ : ℂ => C * max (ζ - (x₁ : ℝ)).arg (Real.pi - (ζ - (x₂ : ℝ)).arg)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    have h1 := ((tendsto_arg_left (show x₁ < x by rw [hx₁]; linarith)).max
      ((tendsto_const_nhds (x := Real.pi)).sub (tendsto_arg_right (show x < x₂ by rw [hx₂]; linarith)))).const_mul C
    rw [sub_self, max_self, mul_zero] at h1
    exact h1
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  rw [Real.dist_eq]; exact key ζ hζ

/-- **The limit mean at a free point** has the height of the word. -/
theorem free_lim {b : ℂ → ℝ} {m : ℂ → ℝ} (hO : ∃ z ∈ off (cutE a T), O = connectedComponentIn (off (cutE a T)) z) (hT0 : 0 < T)
    (hm : Mean k w a T m) (he : ∀ z ∈ O, m z = b (Y z) - chi k * l z)
    {G : ℝ → Sph} (hG : ∀ x : ℝ, Tendsto (fun ζ => pt (invFunOn Y O ζ)) (𝓝[H] (x : ℂ)) (𝓝 (G x))) {x r : ℝ}
    (hr : G x = realPt r) (h1 : r ∉ w.marks) (h2 : realPt r ∉ (cutE a T).trace) : Tendsto b (𝓝[H] (x : ℂ)) (𝓝 (w.heights k r)) := by
  have : (𝓝[H] (x : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x
  have hmem : ∀ ζ ∈ H, invFunOn Y O ζ ∈ O ∧ Y (invFunOn Y O ζ) = ζ := fun ζ hζ =>
    ⟨invFunOn_mem (h.frame.bij.surjOn hζ), invFunOn_eq (h.frame.bij.surjOn hζ)⟩
  have hoff : O ⊆ off (cutE a T) := by obtain ⟨z, -, rfl⟩ := hO; exact connectedComponentIn_subset _ _
  have h3 : Tendsto (invFunOn Y O) (𝓝[H] (x : ℂ)) (𝓝 (r : ℂ)) := by
    have h4 := hG x
    rw [hr] at h4
    exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty (r : ℂ))).tendsto.comp h4
  have h4 : Tendsto (invFunOn Y O) (𝓝[H] (x : ℂ)) (𝓝[O] (r : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h3, by filter_upwards [self_mem_nhdsWithin] with ζ hζ using (hmem ζ hζ).1⟩
  have hcl : (r : ℂ) ∈ closure O := mem_closure_of_tendsto h3 (by filter_upwards [self_mem_nhdsWithin] with ζ hζ using (hmem ζ hζ).1)
  have h5 := (N11_1Rep.free w a T τ O Y l v c h.fine hT0 h.le hO h.last h.frame r hcl h2).1.comp h4
  have h6 := (hm.calm r h2).comp (h4.mono_right (nhdsWithin_mono _ hoff))
  have h7 := ((N4_1.mean_spec' k w).2.2 r h1).comp (h4.mono_right (nhdsWithin_mono _ h.half))
  have h8 := (h6.add h7).add (h5.const_mul (chi k))
  rw [zero_add, mul_zero, add_zero] at h8
  refine h8.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  obtain ⟨c1, c2⟩ := hmem ζ hζ
  simp only [Function.comp]
  rw [he _ c1, c2]; ring

end Site

/-- The mean on a component is the one of its piece. -/
theorem mean_piece {m : ℂ → ℝ} {b : ℂ → ℝ} {Bad : Finset ℝ} {ht : ℝ → ℝ} (ha : Fine w a) (hT0 : 0 < T) (hT : T ≤ a.life) (hm : Mean k w a T m)
    (hOo : O ⊆ off (cutE a T)) (hP : Piece k w a T O τ Y b l Bad ht v c) : ∀ z ∈ O, m z = b (Y z) - chi k * l z := fun z hz => by
  have hzo := hOo hz
  obtain ⟨s, hs⟩ := exists_up (T := T) ha hT0 hzo.1
  have h1 := hm.at_up ha hT hzo hs
  refine tendsto_nhds_unique h1 ((hP.lim.tendsto_at hz).comp (tendsto_tail (Eventually.of_forall fun j => not_le.1 fun hj => ?_) fun t ht => ?_))
  · rcases hP.last.last with e | ⟨t, rfl, ht⟩
    · exact absurd (hs.lt j) (by rw [← e]; exact not_lt.2 hj)
    · exact hs.off j (hull_mono (ENNReal.coe_le_coe.1 hj) (ht hz))
  · exact hs.late t (ht.trans_le hP.last.le) (disjoint_left.1 (hP.last.off t ht) hz)

/-- The means of the reworded words converge. -/
theorem mean_lim {b : ℂ → ℝ} {Bad : Finset ℝ} {ht : ℝ → ℝ} (hP : Piece k w a T O τ Y b l Bad ht v c) {z : ℂ} (hz : z ∈ O) :
    Tendsto (fun s => (a.reword w s).mean k (a.toDrive.centered s z)) (tail τ) (𝓝 (b (Y z))) := by
  have h1 := (hP.lim.tendsto_at hz).add ((hP.frame.arg.tendsto_at hz).const_mul (chi k))
  rw [sub_add_cancel] at h1
  refine h1.congr fun s => ?_
  show (a.reword w s).mean k (a.toDrive.centered s z) - chi k * (logDerivFwd a.toDrive.realDriver s z).im + chi k * (logDerivFwd a.toDrive.realDriver s z).im = _
  ring

end IGBlueprint.Lib.N11_4Rno
