import IGBlueprint.Lib.N79_1FedRwdAsm
import IGBlueprint.Lib.N79_1FedTsdWin
import IGBlueprint.Lib.N79_1FedMis
import IGBlueprint.Lib.N79_1FedConWrd

/-!
# Node 79.1: the repeated contact in a half disc with one constant

`flat_win`: a repeated contact with the line of the edge `(c, ε, y)` is one with a line of a small half disc, where the steps have one constant.
`stayHold_of_flat`: so the repaired part is needed only for steps with one constant (`RawFlat`), where each ready word is legal. The part `RootDoor` is used
as it is: for `(c, ε)` it gives that the line does not end, for the small half disc it gives the door.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedRwd

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.Lib.N79_1Pos (subarc_eq part_subarc)
open IGBlueprint.Lib.N79_1FedTsd
open IGBlueprint.Lib.N79_1PosSta (jumps height_const edgeSteps_spec)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {h : Fld I.window}

/-- `A` on `[a, t]` is `E` on `[q, τ]`. From the time `s` of `E` on, `A` starts at a later time. -/
theorem later {A E : Curve} (hA : A.Simple) (hE : E.Simple) {a t q s τ : ℝ} (ha : 0 < a) (hat : a < t) (ht : t ≤ 1) (hq : 0 ≤ q) (hqs : q ≤ s) (hs : s < τ)
    (hτ : τ ≤ 1) (e : E.part q τ = A.part a t) : ∃ a₁, 0 < a₁ ∧ a₁ < t ∧ A.part a₁ t = E.part s τ := by
  have h1 : (E.part s τ).subarc A := by
    refine N63_1Fin.subarc_trans (part_subarc E hqs hs.le le_rfl (hqs.trans_lt hs)) ?_
    rw [e]; exact ⟨a, ⟨ha.le, hat.le.trans ht⟩, t, ⟨hat.le, ht⟩, rfl⟩
  obtain ⟨a₁, t₁, h2, h3, h4, h5⟩ := subarc_eq hE (hq.trans hqs) hs hτ h1
  have f1 : A.run t₁ = E.run τ := by
    have := congrArg Curve.finish h5
    rwa [N31_6.finish_part, N31_6.finish_part] at this
  have f2 : E.run τ = A.run t := by
    have := congrArg Curve.finish e
    rwa [N31_6.finish_part, N31_6.finish_part] at this
  obtain rfl : t₁ = t := hA ⟨h2.trans h3.le, h4⟩ ⟨ha.le.trans hat.le, ht⟩ (f1.trans f2)
  have h6 : A.run '' Icc a₁ t₁ ⊆ A.run '' Icc a t₁ := by
    rw [← N15_1.trace_part A h2 h3.le h4, ← N15_1.trace_part A ha.le hat.le ht, h5, ← e, N15_1.trace_part E (hq.trans hqs) hs.le hτ,
      N15_1.trace_part E hq (hqs.trans hs.le) hτ]
    exact image_mono (Icc_subset_Icc_left hqs)
  obtain ⟨u, hu, e2⟩ := h6 ⟨a₁, ⟨le_rfl, h3.le⟩, rfl⟩
  have : u = a₁ := hA ⟨ha.le.trans hu.1, hu.2.trans ht⟩ ⟨h2, h3.le.trans h4⟩ e2
  exact ⟨a₁, by linarith [hu.1], h3, h5⟩

/-- A simple curve is near an inner point of its arc in this arc. -/
theorem near_arc {E E' : Curve} (hE : E.Simple) (hE' : E'.Simple) {u v τ τ' : ℝ} (hu : 0 ≤ u) (huτ : u < τ) (hτv : τ < v) (hv : v ≤ 1)
    (hs : (E.part u v).subarc E') (hτ' : τ' ∈ Icc (0:ℝ) 1) (e : E'.run τ' = E.run τ) : ∃ O ∈ 𝓝 (E.run τ), E'.trace ∩ O ⊆ E.trace := by
  obtain ⟨q, r, h1, h2, h3, h4⟩ := subarc_eq hE hu (huτ.trans hτv) hv hs
  have hT : E'.run '' Icc q r = E.run '' Icc u v := by rw [← N15_1.trace_part E' h1 h2.le h3, ← N15_1.trace_part E hu (huτ.trans hτv).le hv, h4]
  have f1 : E'.run q = E.run u := by have := congrArg Curve.start h4; rwa [N31_6.start_part, N31_6.start_part] at this
  have f2 : E'.run r = E.run v := by have := congrArg Curve.finish h4; rwa [N31_6.finish_part, N31_6.finish_part] at this
  have iτ : τ ∈ Icc (0:ℝ) 1 := ⟨hu.trans huτ.le, hτv.le.trans hv⟩
  have h5 : τ' ∈ Icc q r := by
    obtain ⟨w, hw, e2⟩ : E.run τ ∈ E'.run '' Icc q r := hT ▸ ⟨τ, ⟨huτ.le, hτv.le⟩, rfl⟩
    rwa [← hE' ⟨h1.trans hw.1, hw.2.trans h3⟩ hτ' (e2.trans e.symm)]
  have h6 : τ' ≠ q := fun h => huτ.ne (hE ⟨hu, huτ.le.trans iτ.2⟩ iτ (f1.symm.trans (h ▸ e)))
  have h7 : τ' ≠ r := fun h => hτv.ne' (hE ⟨iτ.1.trans hτv.le, hv⟩ iτ (f2.symm.trans (h ▸ e)))
  have h8 : τ' ∈ Ioo q r := ⟨lt_of_le_of_ne h5.1 h6.symm, lt_of_le_of_ne h5.2 h7⟩
  have hcl : IsClosed (E'.run '' (Icc 0 q ∪ Icc r 1)) :=
    ((isCompact_Icc.union isCompact_Icc).image (N17_2Window.continuous_run E')).isClosed
  refine ⟨(E'.run '' (Icc 0 q ∪ Icc r 1))ᶜ, hcl.isOpen_compl.mem_nhds ?_, ?_⟩
  · rintro ⟨w, hw, e2⟩
    have hw' : w ∈ Icc (0:ℝ) 1 := hw.elim (fun h => ⟨h.1, h.2.trans (h2.le.trans h3)⟩) fun h => ⟨(h1.trans h2.le).trans h.1, h.2⟩
    obtain rfl := hE' hw' hτ' (e2.trans e.symm)
    exact hw.elim (fun h => absurd h.2 (not_le.2 h8.1)) fun h => absurd h.1 (not_le.2 h8.2)
  · rintro _ ⟨⟨w, hw, rfl⟩, h9⟩
    have h10 : w ∈ Icc q r := by
      by_contra hn
      refine h9 ⟨w, ?_, rfl⟩
      rcases le_total w q with h | h
      · exact Or.inl ⟨hw.1, h⟩
      · rcases le_total r w with h' | h'
        · exact Or.inr ⟨h', hw.2⟩
        · exact absurd ⟨h, h'⟩ hn
    obtain ⟨z, hz, e3⟩ : E'.run w ∈ E.run '' Icc u v := hT ▸ ⟨w, h10, rfl⟩
    exact ⟨z, ⟨hu.trans hz.1, hz.2.trans hv⟩, e3⟩

/-- Near a height without a jump the steps have one constant. -/
theorem const_near {y₀ : ℝ} (hj : y₀ ∉ jumps I) : ∃ r > 0, ∀ c ε : ℝ, 0 < ε → ε + |c - y₀| < r → Const (I.edgeSteps p c ε) := by
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 (height_const p I hj)
  refine ⟨δ/2, by linarith, fun c ε h0 h1 => ⟨_, fun z hz => ((edgeSteps_spec p I c ε).2 z hz).trans (congrArg (· + π * chi p.q / 2) (hd ?_))⟩⟩
  obtain ⟨a1, a2⟩ := abs_lt.1 (show |c - y₀| < δ/2 - ε by linarith)
  have b1 : c - 2 * ε ≤ max (c - 2 * ε) (min (c + 2 * ε) (-z)) := le_max_left _ _
  have b2 : max (c - 2 * ε) (min (c + 2 * ε) (-z)) ≤ c + 2 * ε := max_le (by linarith) (min_le_left _ _)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **A repeated contact in a small half disc with one constant.** -/
theorem flat_win (hh : Lines p I x h) (hs : ∀ c ε y : ℚ, OkT p I (mid I x) c ε y → (I.edgeLine p false c ε y h).Simple) {A : Curve} (hA : A.Simple)
    {c ε y : ℚ} {a t τ : ℝ} (hR : AtRepeat p I x h A c ε y a t τ) (hτ : τ < 1) {y₀ : ℝ} (hy : A.run t = pt (y₀ * Complex.I)) (hj : y₀ ∉ jumps I) :
    ∃ (c' ε' y' : ℚ) (a' τ' : ℝ), Const (I.edgeSteps p c' ε') ∧ AtRepeat p I x h A c' ε' y' a' t τ' ∧
      ∃ O ∈ 𝓝 (A.run t), (I.edgeLine p false c' ε' y' h).trace ∩ O ⊆ (I.edgeLine p false c ε y h).trace := by
  obtain ⟨r, hr, hc⟩ := const_near (p := p) hj
  have eE := hR.at_time.trans hy
  obtain ⟨-, c', ε', y', hO, h1, h2, u, v, h3, h4, h5, h6, h7⟩ := small_win hh hR.ok ⟨hR.time.1, hτ⟩ eE hr
  have hE := hs c ε y hR.ok
  have hE' := hs c' ε' y' hO
  have hε : (0:ℝ) < ε' := by exact_mod_cast hO.pos
  obtain ⟨q, τ₁, k1, k2, k3, k4⟩ := subarc_eq hA hR.pos.le hR.lt hR.lt1.le hR.sub
  obtain rfl : τ₁ = τ := hE ⟨k1.trans k2.le, k3⟩ ⟨hR.time.1.le, hR.time.2⟩ (by
    have := congrArg Curve.finish k4
    rw [N31_6.finish_part, N31_6.finish_part] at this
    exact this.trans hR.at_time.symm)
  obtain ⟨a', l1, l2, l3⟩ := later hA hE hR.pos hR.lt hR.lt1.le k1 (le_max_left q u) (max_lt k2 h4) k3 k4
  have hsub : (A.part a' t).subarc (I.edgeLine p false c' ε' y' h) := by
    rw [l3]; exact N63_1Fin.subarc_trans (part_subarc _ (le_max_right q u) (max_lt k2 h4).le h5.le (h4.trans h5)) h7
  obtain ⟨q', τ', m1, m2, m3, m4⟩ := subarc_eq hA l1.le l2 hR.lt1.le hsub
  have e' : (I.edgeLine p false c' ε' y' h).run τ' = A.run t := by
    have := congrArg Curve.finish m4
    rwa [N31_6.finish_part, N31_6.finish_part] at this
  refine ⟨c', ε', y', a', τ', hc _ _ hε h2, ⟨hO, l1, l2, hR.lt1, hR.base, hR.rep, hR.past, ?_, hsub, ⟨m1.trans_lt m2, m3⟩, e'⟩, ?_⟩
  · refine ⟨y₀ * Complex.I, ?_, hy.symm⟩
    rw [mem_ball_iff_norm, show (y₀ : ℂ) * Complex.I - ((c' : ℝ) : ℂ) * Complex.I = ((y₀ - c' : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real]
    exact h1
  · rw [← hR.at_time]
    exact near_arc hE hE' h3 h4 h5 h6 h7 ⟨(m1.trans_lt m2).le, m3⟩ (e'.trans hR.at_time.symm)

section
variable {L : CircleWord → Measure DiskPair}

/-- The line of the edge does not end at a repeated contact. -/
theorem no_end (g3 : RootDoor) (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx : x ∈ Ioo 0 I.modulus)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (c ε : ℚ) : ∀ᵐ w ∂L (refWord p I), ∀ A : Curve, RefLine I x w.1 A →
      ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → ∀ (y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ → τ < 1 := by
  by_cases hO : 0 < ε ∧ 2 * (ε : ℝ) < min π I.modulus
  swap
  · exact .of_forall fun w A _ h _ y a t τ hR => absurd ⟨hR.ok.pos, hR.ok.small⟩ hO
  obtain ⟨P, hPf, hP⟩ := N79_1FedPsd.coupled (c := c) hp hI hs ht hL hO.1 hO.2
  refine of_code (Q := fun w => ∀ A : Curve, RefLine I x w.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → ∀ (y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ → τ < 1) hp hI hs ht hL hP ?_
  filter_upwards [g3 p I hp hI hs ht x hx L hL c ε P hP] with ω k A hA h hh y a t τ hR
  exact (k A hA h hh y a t τ hR).1

end

/-- **The path stays on the line**, from the repaired part for steps with one constant. -/
theorem stayAll_of_flat (g1 : PathDoor) (g2 : RawFlat) (g3 : RootDoor) (g4 : DoorList) (g5 : ValueRead) (g6 : BadEvent) : StayAll := by
  intro p I hp hI hs ht x hx L hL
  obtain ⟨V, hV⟩ := g5
  have k0 : ∀ᵐ w ∂L (refWord p I), ∀ c ε : ℚ, Const (I.edgeSteps p c ε) → ∀ A : Curve, RefLine I x w.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) w.2 → ∀ (y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ → Stays p I h A c ε y t τ := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ?_
    by_cases hc : Const (I.edgeSteps p c ε)
    · filter_upwards [stays_at (c := c) (ε := ε) g1 g3 g4 hV g6 (g2 p.q hp.1 V hV _ (edgeSteps_spec p I (c : ℝ) ε).1 hc) hp hI hs ht hx hL] with w k _ using k
    · exact .of_forall fun w h => absurd h hc
  filter_upwards [k0, ae_all_iff.2 fun c : ℚ => ae_all_iff.2 fun ε : ℚ => no_end g3 hp hI hs ht hx hL c ε, edge_simple hp hI hs ht hx hL,
    refs_lines ⟨hp, hI, hs, ht, hx, hL⟩, N79_1FedMis.missStep p I hp hI hs ht x hx L hL] with w k1 k2 k3 k4 k5 A hA h hh c ε y a t τ hR
  have hτ := k2 c ε A hA h hh y a t τ hR
  have ht0 : 0 < t := hR.pos.trans hR.lt
  have hj := (k5 A hA h hh).1 t ⟨ht0, hR.lt1⟩ hR.base
  have hy : A.run t = pt ((hgtA A t : ℂ) * Complex.I) := by
    have h1 := line_pt hA ⟨ht0.le, hR.lt1.le⟩
    obtain ⟨z, hz, e⟩ := hR.base
    rw [← e]
    refine congrArg pt (Complex.ext ?_ ?_)
    · rw [show z.re = 0 from hz]; simp
    · simp [hgtA, ← e]
  obtain ⟨c', ε', y', a', τ', h1, h2, O, hO, hsub⟩ := flat_win (k4 h hh) (fun c ε y hO => k3 c ε y hO h hh) hA.1 hR hτ hy hj
  obtain ⟨-, w', hw, hw1, hon⟩ := k1 c' ε' h1 A hA h hh y' a' t τ' h2
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 ((N17_2Window.continuous_run A).continuousAt.eventually_mem hO)
  refine ⟨hτ, min w' (t + δ/2), lt_min hw (by linarith), (min_le_left _ _).trans_lt hw1, fun v hv => ?_⟩
  have h3 := hv.2.trans (min_le_right w' (t + δ/2))
  exact hsub ⟨hon v ⟨hv.1, hv.2.trans (min_le_left _ _)⟩, hnear (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1])⟩

/-- **`StayRepeatHold` from the repaired part for steps with one constant and the five other parts.** -/
theorem stayHold_of_flat (g1 : PathDoor) (g2 : RawFlat) (g3 : RootDoor) (g4 : DoorList) (g5 : ValueRead) (g6 : BadEvent) : StayRepeatHold :=
  stayHold_of_all (stayAll_of_flat g1 g2 g3 g4 g5 g6)

/-- In steps with one constant each ready word is legal. -/
theorem legal_of_const {q : ℝ} (hq : 0 < q) {b : Steps} (hb : b.valid) (hc : Const b) {x θ : ℝ} (hr : (b.word q x θ).ready) : (b.word q x θ).legal := by
  obtain ⟨v, hv⟩ := hc
  have hl : lam q ≠ 0 := by
    show InteractingSLE.sleLambda q ≠ 0
    unfold InteractingSLE.sleLambda
    exact div_ne_zero Real.pi_ne_zero (Real.sqrt_ne_zero'.2 hq)
  have hlim : ∀ z : ℝ, N5_2Fin.limL b.value z = v ∧ N5_2Fin.limR b.value z = v := fun z =>
    N79_1FedCon.flat_lims hb one_pos fun t _ h => hv t h
  refine ⟨hr.1, fun s r h0 => ?_⟩
  have h1 := (N42_1Fin.ready_iff.1 hr).2 s
  have e : (b.word q x θ).cum s r = (b.word q x θ).cum s 0 := by
    cases s with
    | left =>
      have a1 := N5_2Fin.cum_left_lim hq hb x θ h0
      have a2 := N5_2Fin.cum_left_lim hq hb x θ (le_refl (0:ℝ))
      rw [(hlim _).1] at a1 a2
      have := mul_left_cancel₀ (neg_ne_zero.2 hl) (a1.trans a2.symm)
      linarith
    | right =>
      have a1 := N5_2Fin.cum_right_lim hq hb x θ h0
      have a2 := N5_2Fin.cum_right_lim hq hb x θ (le_refl (0:ℝ))
      rw [(hlim _).2] at a1 a2
      have := mul_left_cancel₀ hl (a1.trans a2.symm)
      linarith
  rw [e]; exact h1

end IGBlueprint.Lib.N79_1FedRwd
