import IGBlueprint.Lib.N69_4FinGrw
import IGBlueprint.Lib.N69_4FinStr
import IGBlueprint.Lib.N65_4FinJ2
import IGBlueprint.Lib.N49_5FinAsm

/-!
# Node 69.4: the upper bank before a common point of two consecutive lower stems (`sideStep`)

`Qs u n`: an exhaustion of the half-plane by compact convex sets around the image of the target. `low_in`: a bank which stays over `Q` up to a time `t` runs up to
this time on its sheet. `side_det`: at a common point of the lower stem and its translate the upper bank passes, by `cage`, before it leaves the set over `Q`.
`sideStep`: the step `SideStep`, with no input besides a part of 66.3. `strong_of'`: the strong form of 69.4 without `SideStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_1Fin (ctr lg over_lg ctr_mem lg_inj)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)

local notation "I" => unitInterval

variable {u : ℂ} {Z : BankPair} {X : Curve} {a c : Passage}

/-! ### The exhaustion -/

/-- Compact convex sets in the half-plane around the image of the target. -/
def Qs (u : ℂ) (n : ℕ) : Set ℂ := {z | (ctr u).im / (n + 1) ≤ z.im} ∩ Metric.closedBall (ctr u) n

theorem qs_convex (n : ℕ) : Convex ℝ (Qs u n) := (convex_halfSpace_im_ge _).inter (convex_closedBall _ _)

theorem qs_ctr (hu : u ∈ H) (n : ℕ) : ctr u ∈ Qs u n := by
  have h : 0 < (ctr u).im := ctr_mem hu
  refine ⟨div_le_self h.le (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]), Metric.mem_closedBall_self n.cast_nonneg⟩

theorem qs_compact (n : ℕ) : IsCompact (Qs u n) :=
  (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)

theorem qs_sub (hu : u ∈ H) (n : ℕ) : Qs u n ⊆ H := fun z hz => by
  have h : 0 < (ctr u).im := ctr_mem hu
  exact lt_of_lt_of_le (div_pos h (by positivity)) hz.1

theorem qs_ex {J : Set ℂ} (hJ : IsCompact J) (hH : J ⊆ H) : ∃ n, J ⊆ Qs u n := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, empty_subset _⟩
  obtain ⟨z₀, hz₀, h1⟩ := hJ.exists_isMinOn hne Complex.continuous_im.continuousOn
  obtain ⟨R, hR⟩ := hJ.isBounded.subset_closedBall (ctr u)
  have h0 : 0 < z₀.im := hH hz₀
  obtain ⟨n, hn⟩ := exists_nat_ge (max R ((ctr u).im / z₀.im))
  refine ⟨n, fun z hz => ⟨?_, Metric.closedBall_subset_closedBall ((le_max_left _ _).trans hn) (hR hz)⟩⟩
  have h2 : z₀.im ≤ z.im := h1 hz
  refine le_trans ?_ h2
  rw [div_le_iff₀ (by positivity)]
  have h3 := (div_le_iff₀ h0).1 ((le_max_right _ _).trans hn)
  nlinarith

/-- The set over `Qs u n` contains with a point the horizontal ray to its left. -/
theorem qs_left (hu : u ∈ H) (n : ℕ) (ζ : ℂ) (h : ctr u + Complex.exp ζ ∈ Qs u n) (x : ℝ) (hx : 0 ≤ x) : ctr u + Complex.exp (ζ - x) ∈ Qs u n := by
  have h1 := (qs_convex n) (qs_ctr hu n) h (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hx))) (Real.exp_pos (-x)).le (by ring)
  convert h1 using 1
  rw [sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  simp only [Complex.real_smul]
  push_cast
  ring

/-! ### One bank -/

theorem lg_shift {v : ℂ} (hv : v ∈ H) : ∃ v' ∈ H, coverShift 1 (pt v) = pt v' ∧ lg u v' = deck 1 (lg u v) := by
  have h0 : v ≠ 0 := N59_2Fin.ne_zero_of_H hv
  set w : ℂ := -v⁻¹ + fullTurn * (1:ℤ) with hw
  have hw' : w ∈ H := by
    have : 0 < (-v⁻¹).im := N57_2Fin.neg_inv_mem hv
    show 0 < w.im
    rw [hw]; simpa using this
  have hw0 : w ≠ 0 := N59_2Fin.ne_zero_of_H hw'
  refine ⟨-w⁻¹, N57_2Fin.neg_inv_mem hw', ?_, ?_⟩
  · show exchange (translate _ (exchange (pt v))) = _
    rw [N33_1Fin.exchange_pt h0]
    show exchange (pt (-v⁻¹ + _)) = _
    rw [N33_1Fin.exchange_pt hw0]
  · have h1 : coverTurn (-w⁻¹) = coverTurn v + 2 * π * Complex.I := by
      unfold coverTurn
      rw [neg_inv, div_eq_mul_inv, inv_inv, hw]
      unfold fullTurn; push_cast; field_simp
    unfold lg
    rw [h1, Complex.exp_periodic (coverTurn v)]
    unfold deck fullTurn; push_cast; ring

theorem lg_shift_neg {v : ℂ} (hv : v ∈ H) : ∃ v' ∈ H, coverShift (-1) (pt v) = pt v' :=
  ⟨N59_2Fin.sh (-1) v, N59_2Fin.sh_mem (-1) hv, N59_2Fin.shift_H (-1) hv⟩

/-- **A bank which stays over `Q` runs on its sheet.** -/
theorem low_in (hu : u ∈ H) {Y : Curve} {L : ℝ → ℂ} {E T : ℝ} {κ : ℝ → ℝ} (h : Lgc u Y L E 0 T κ) (hL : Continuous L) {Q : Set ℂ} (hQ : IsClosed Q)
    (hE : ctr u + Complex.exp (L E) ∉ Q) {t : ℝ} (ht : 0 < t) (hin : ∀ r ∈ Ioc 0 t, coverOut u (Y.run r) ∈ pt '' Q) :
    t < T ∧ lg u (value (Y.run t)) = L (κ t) ∧ ∀ r ≤ κ t, ctr u + Complex.exp (L r) ∈ Q := by
  have hd0 : ∀ z, deck 0 z = z := fun z => by simp [deck]
  have key : ∀ r ∈ Ioo 0 T, r ≤ t → ctr u + Complex.exp (L (κ r)) ∈ Q := fun r hr hrt => by
    obtain ⟨q, hq, e⟩ := hin r ⟨hr.1, hrt⟩
    obtain ⟨g1, g2⟩ := h.half r hr
    rw [g2, over_lg hu g1, h.eq r hr, hd0] at e
    rw [← OnePoint.coe_injective e]; exact hq
  have hlt : t < T := by
    by_contra hc
    have hc := not_lt.1 hc
    refine hE ?_
    have h1 : ContinuousWithinAt (fun r => ctr u + Complex.exp (L r)) (Iio E) E := (by fun_prop : Continuous fun r => ctr u + Complex.exp (L r)).continuousWithinAt
    refine hQ.closure_subset_iff.2 ?_ (h1.mem_closure_image (by rw [closure_Iio]; exact self_mem_Iic))
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨t', ht', rfl⟩ := h.surj r hr
    exact key t' ht' (ht'.2.le.trans hc)
  refine ⟨hlt, (h.eq t ⟨ht, hlt⟩).trans (hd0 _), fun r hr => ?_⟩
  obtain ⟨t', ht', rfl⟩ := h.surj r (hr.trans_lt (h.lt t ⟨ht, hlt⟩))
  exact key t' ht' ((h.mono.le_iff_le ht' ⟨ht, hlt⟩).1 hr)

/-- **The upper bank passes a common point of the lower bank and its translate inside the half-plane** (one field). -/
theorem side_det (hu : u ∈ H) (hO : Z.occupiedAt u X) (hX : X.finish = pt 0)
    (hs : ∀ n, ∃ a c, Sht a c ∧ ∀ s, ∃ E T κ, Lgc u (Z s) (sl a c s) E 0 T κ ∧ ctr u + Complex.exp (sl a c s E) ∉ Qs u n)
    {y : Sph} (hy : y ∈ half) (h1 : y ∈ ((Z .right).through (frontier half \ {pt 0})).trace)
    (h2 : y ∈ (((Z .right).through (frontier half \ {pt 0})).map (coverShift 1)).trace) : beforeGenuine (Z .left) y := by
  have hb := N69_1Fin.ord_bk hO.1.1
  have hcl : ∀ s, ∀ t ∈ I, (Z s).run t ∈ closure half := fun s t ht => hO.1.2.2.1 (N47_2Fin.walk_closed s (run_mem _ ht))
  have h00 : ∀ s, (Z s).run 0 = pt 0 := fun s => (hO.1.1.1 s).2.1.trans hX
  set R := Z .right with eR
  set σ := R.firstTime (frontier half \ {pt 0}) with eσ
  have hσ : σ ∈ I := N4_1.firstTime_mem _ _
  have hSt : (R.through (frontier half \ {pt 0})).trace = R.run '' Icc 0 σ := N15_1.trace_part R le_rfl hσ.1 hσ.2
  -- the lower bank before a point of the open half-plane on its stem
  have low : ∀ t ∈ Icc 0 σ, R.run t ∈ half → 0 < t ∧ ∀ r ∈ Ioc 0 t, R.run r ∈ half := fun t ht hh => by
    refine ⟨ht.1.lt_of_ne fun e => N57_2Fin.half_ne hh (by rw [← e]; exact h00 .right), fun r hr => ?_⟩
    rcases hr.2.eq_or_lt with rfl | hlt
    · exact hh
    have hrI : r ∈ I := ⟨hr.1.le, hr.2.trans (ht.2.trans hσ.2)⟩
    by_contra hc
    have h0 : R.run r ≠ pt 0 := fun e => hr.1.ne' (hb.simple .right hrI ⟨le_rfl, zero_le_one⟩ (e.trans (h00 .right).symm))
    exact absurd (N4_1.firstTime_le hrI (A := frontier half \ {pt 0}) ⟨by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨hcl .right r hrI, hc⟩, h0⟩)
      (not_le.2 (hlt.trans_le ht.2))
  -- the two times
  obtain ⟨t₁, ht₁, e₁⟩ : ∃ t ∈ Icc 0 σ, R.run t = y := by rwa [hSt] at h1
  obtain ⟨z, hz, e₂⟩ : y ∈ coverShift 1 '' (R.through (frontier half \ {pt 0})).trace := by rwa [N59_2Fin.map_shift_trace] at h2
  obtain ⟨t₂, ht₂, e₃⟩ : ∃ t ∈ Icc 0 σ, R.run t = z := by rwa [hSt] at hz
  obtain ⟨v, hv, ev⟩ := id hy
  have hzh : z ∈ half := by
    have : z = coverShift (-1) (pt v) := by
      apply N59_2Fin.shift_inj 1
      rw [e₂, ev, N59_2Fin.shift_neg' 1 y]
    obtain ⟨v', hv', e⟩ := lg_shift_neg (v := v) hv
    exact this ▸ e ▸ ⟨v', hv', rfl⟩
  obtain ⟨v₂, hv₂, ev₂⟩ := id hzh
  obtain ⟨p₁, q₁⟩ := low t₁ ht₁ (e₁ ▸ hy)
  obtain ⟨p₂, q₂⟩ := low t₂ ht₂ (e₃ ▸ hzh)
  -- the compact set
  have hco : ContinuousOn (coverOut u) Z.closed := (N49_5Fin.toOut_cont hu).comp_continuousOn hO.2.1
  have hcomp : ∀ t ∈ Icc 0 σ, IsCompact (coverOut u '' (R.run '' Icc 0 t)) := fun t ht => by
    refine (isCompact_Icc.image (N17_2Window.continuous_run R)).image_of_continuousOn (hco.mono ?_)
    rintro _ ⟨r, hr, rfl⟩
    exact N47_2Fin.walk_closed .right (run_mem _ ⟨hr.1, hr.2.trans (ht.2.trans hσ.2)⟩)
  have hhalf : ∀ t, (∀ r ∈ Ioc 0 t, R.run r ∈ half) → coverOut u '' (R.run '' Icc 0 t) ⊆ half := by
    rintro t h _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    rcases hr.1.eq_or_lt with h0 | h0
    · rw [← h0, h00 .right, cov_ctr hu]; exact ⟨_, ctr_mem hu, rfl⟩
    · exact N57_2Fin.out_half hu (h r ⟨h0, hr.2⟩)
  obtain ⟨n, hn⟩ : ∃ n, pt ⁻¹' (coverOut u '' (R.run '' Icc 0 t₁) ∪ coverOut u '' (R.run '' Icc 0 t₂)) ⊆ Qs u n := by
    refine qs_ex ?_ ?_
    · refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' ((hcomp t₁ ht₁).union (hcomp t₂ ht₂)) ?_
      rintro x (h | h)
      · obtain ⟨z, -, e⟩ := hhalf t₁ q₁ h; exact ⟨z, e⟩
      · obtain ⟨z, -, e⟩ := hhalf t₂ q₂ h; exact ⟨z, e⟩
    · rintro x (h | h)
      · obtain ⟨z, hz, e⟩ := hhalf t₁ q₁ h; exact OnePoint.coe_injective e ▸ hz
      · obtain ⟨z, hz, e⟩ := hhalf t₂ q₂ h; exact OnePoint.coe_injective e ▸ hz
  have in₁ : ∀ r ∈ Ioc 0 t₁, coverOut u (R.run r) ∈ pt '' Qs u n := fun r hr => by
    have h : coverOut u (R.run r) ∈ coverOut u '' (R.run '' Icc 0 t₁) := ⟨_, ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩, rfl⟩
    obtain ⟨z, -, e⟩ := hhalf t₁ q₁ h
    exact ⟨z, hn (Or.inl (by rw [← e] at h; exact h)), e⟩
  have in₂ : ∀ r ∈ Ioc 0 t₂, coverOut u (R.run r) ∈ pt '' Qs u n := fun r hr => by
    have h : coverOut u (R.run r) ∈ coverOut u '' (R.run '' Icc 0 t₂) := ⟨_, ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩, rfl⟩
    obtain ⟨z, -, e⟩ := hhalf t₂ q₂ h
    exact ⟨z, hn (Or.inr (by rw [← e] at h; exact h)), e⟩
  -- the sheets
  obtain ⟨a, c, S, hL⟩ := hs n
  obtain ⟨E, T, κ, g1, g2⟩ := hL .right
  obtain ⟨E', T', κ', k1, k2⟩ := hL .left
  obtain ⟨-, a2, a3⟩ := low_in hu g1 S.la.cont (qs_compact n).isClosed g2 p₁ in₁
  obtain ⟨-, b2, b3⟩ := low_in hu g1 S.la.cont (qs_compact n).isClosed g2 p₂ in₂
  rw [show value (R.run t₁) = v by rw [e₁, ← ev]; rfl] at a2
  rw [show value (R.run t₂) = v₂ by rw [e₃, ← ev₂]; rfl] at b2
  have he : a.pos (κ t₁) = (deck 1 ∘ a.pos) (κ t₂) := by
    obtain ⟨v', -, d1, d2⟩ := lg_shift (u := u) hv₂
    have : v' = v := OnePoint.coe_injective (show pt v' = pt v by rw [← d1, ev₂, e₂, ev])
    show _ = deck 1 (a.pos (κ t₂))
    rw [show a.pos (κ t₁) = lg u v from a2.symm, show a.pos (κ t₂) = lg u v₂ from b2.symm, ← d2, this]
  have hda : ProperLine (deck 1 ∘ a.pos) := N29_2.properLine_deck S.la 1
  obtain ⟨m, hm⟩ := N37_4Fin.middle_time S.la S.lc hda S.h1 S.h2 he
  have hK : ∀ r ≤ m, ctr u + Complex.exp (c.pos r) ∈ Qs u n := fun r hr =>
    cage S.la S.lc hda S.h1 S.h2 he hm (K := {ζ | ctr u + Complex.exp ζ ∈ Qs u n}) (fun ζ h x hx => qs_left hu n ζ h x hx) a3
      (fun r hr => by
        show ctr u + Complex.exp (deck 1 (a.pos r)) ∈ Qs u n
        rw [show Complex.exp (deck 1 (a.pos r)) = Complex.exp (a.pos r) from by
          rw [show deck 1 (a.pos r) = a.pos r + 2 * π * Complex.I by unfold deck fullTurn; push_cast; ring]
          exact Complex.exp_periodic _]
        exact b3 r hr) hr
  have hmE : m < E' := not_le.1 fun h => k2 (hK E' h)
  obtain ⟨t₃, ht₃, e₄⟩ := k1.surj m hmE
  have hy3 : (Z .left).run t₃ = y := by
    obtain ⟨j1, j2⟩ := k1.half t₃ ht₃
    have : lg u (value ((Z .left).run t₃)) = lg u v := by
      rw [k1.eq t₃ ht₃, e₄, a2]
      refine (show deck 0 (c.pos m) = c.pos m by simp [deck]).trans hm
    rw [j2, lg_inj hu j1 hv this, ev]
  have ht₃I : t₃ ∈ I := ⟨ht₃.1.le, ht₃.2.le.trans k1.T1⟩
  refine ⟨hy3 ▸ run_mem _ ht₃I, disjoint_left.2 fun q hq hq' => ?_⟩
  unfold Curve.through at hq
  rw [← hy3, N15_1.firstTime_run (hb.simple .left) ht₃I, N15_1.openTrace_part' (hb.simple .left) le_rfl ht₃.1 ht₃I.2] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  obtain ⟨j1, j2⟩ := k1.half t ⟨ht.1, ht.2.trans ht₃.2⟩
  rw [N1_1.isOpen_half.frontier_eq] at hq'
  exact hq'.2 (by rw [j2]; exact ⟨_, j1, rfl⟩)

/-- **`SideStep`**, from a part of 66.3. -/
theorem sideStep (h66 : N56_9Fin.Used66_3) : SideStep := fun K w u hK hw hu => by
  have hA := pair_ae hK (N47_2Fin.outerSteps_valid K w) (ctr_mem hu) (ι := ℕ) (Q := Qs u) qs_compact
    (fun n => ((qs_convex n).isPathConnected ⟨_, qs_ctr hu n⟩).isConnected) (qs_ctr hu) (qs_sub hu)
  filter_upwards [N65_4Fin.out_ae w hA, (h66 K w u hK hw hu).1.2.2, (h66 K w u hK hw hu).2] with g hg h1 h2 y hy hy'
  obtain ⟨-, hX, -, -, hO⟩ := h1.1
  refine side_det hu hO hX (fun n => ?_) hy.2 hy'.1 hy'.2
  obtain ⟨a, c, S, hS⟩ := hg n
  refine two_lgc hu hO hX S hS fun s => ?_
  have e := h2 s
  unfold outwardArrival Arrival.stem at e
  simp only [add_sub_cancel_right] at e
  exact ⟨_, N4_1.firstTime_mem _ _, e⟩

/-- **69.4 in the strong form**, conditional on 69.1, 69.2 in the strong form, the step for the copies after the seam, and parts of 66.3 and 35.3. -/
theorem strong_of' (h1 : N69_1Fin.Statement) (h2 : N69_3Fin.Strong69_2) (h3 : N69_3Fin.TailC rationalAngles) (h66 : N56_9Fin.Used66_3) (h35 : N36_2Fin.Open35_3) :
    Strong := strong_of h1 h2 h3 h66 h35 (sideStep h66)

end IGBlueprint.Lib.N69_4Fin
