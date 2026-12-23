import IGBlueprint.Lib.N72_6FinCarClk
import IGBlueprint.Lib.N72_7FinAbtCal
import IGBlueprint.Lib.N72_7FinCrtSec
import IGBlueprint.Lib.N72_5FinTas

/-!
# Node 72.8, `LookStep`: from the walk to its continuation

`R` is the piece `[0, T]` of a simple curve `A` from `0` to `∞`. `to_whole`: a piece of `R` which the chart `f` sends to a piece of `X` is a piece of `A`, and the pair
stays calibrated. `sec_after`, `sec_before`: the normalised secants at a real point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (SecantLift Calibrated chord_sec sec_conv)
open IGBlueprint.Lib.N47_2FinLaw (ar0 ar0_argOf ar0_mem ar0_cont ar0_pos vl path01_of)

variable {R A X : Curve} {T c c₀ l r q w : ℝ} {f : SphereMap} {a : ℂ → ℝ}

/-- **The clock from a piece to the whole curve.** -/
theorem whole_clock (hA : A.Simple) (hT : T ∈ Ioc (0 : ℝ) 1) (e : R = A.part 0 T) : R.Simple ∧ ∃ μ : ℝ → ℝ, ContinuousOn μ (Icc 0 1) ∧ StrictMonoOn μ (Icc 0 1) ∧
    μ 0 = 0 ∧ μ 1 = T ∧ ∀ v ∈ Icc (0 : ℝ) 1, A.run (μ v) = R.run v := by
  have hR : R.Simple := by rw [e]; exact N43_4Fin.part_simple hA hT.1 hT.2
  obtain ⟨-, μ, m1, m2, m3, m4, m5⟩ := N72_6Fin.Car.exists_clock (f := id) hR hA le_rfl zero_le_one le_rfl le_rfl hT.1 hT.2 continuousOn_id
    (by rw [N1_1.map_id, N60_4Fin.part_all, e])
  exact ⟨hR, μ, m1, fun v hv v' hv' h => lt_of_le_of_ne (m2 hv hv' h.le) fun h1 => h.ne (hR hv hv' ((m5 v hv).symm.trans ((congrArg A.run h1).trans (m5 v' hv')))), m3, m4, m5⟩

theorem part_whole {μ : ℝ → ℝ} (m1 : ContinuousOn μ (Icc 0 1)) (m2 : StrictMonoOn μ (Icc 0 1)) (m5 : ∀ v ∈ Icc (0 : ℝ) 1, A.run (μ v) = R.run v)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) : R.part u v = A.part (μ u) (μ v) := by
  have hs : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu hv
  exact (N47_2Fin.part_of huv (m1.mono hs) (m2.monotoneOn.mono hs) fun t ht => m5 t (hs ht)).symm

/-- **The secants of a piece are those of the whole curve.** -/
theorem whole_sec (h0 : A.start = pt 0) {μ : ℝ → ℝ} (m1 : ContinuousOn μ (Icc 0 1)) (m2 : StrictMonoOn μ (Icc 0 1)) (m3 : μ 0 = 0) (m4 : μ 1 ≤ 1)
    (m5 : ∀ v ∈ Icc (0 : ℝ) 1, A.run (μ v) = R.run v) {β γ : ℝ → ℝ → ℝ} (hβ : SecantLift R β) (hγ : SecantLift A γ) :
    ∀ o o', 0 ≤ o → o < o' → o' < 1 → β o o' = γ (μ o) (μ o') := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlt : ∀ u ∈ Ico (0 : ℝ) 1, μ u ∈ Ico (0 : ℝ) 1 := fun u hu => ⟨by rw [← m3]; exact m2.monotoneOn i0 ⟨hu.1, hu.2.le⟩ hu.1, (m2 ⟨hu.1, hu.2.le⟩ i1 hu.2).trans_le m4⟩
  have hd : ∀ q ∈ secantDomain (Ico (0 : ℝ) 1), (μ q.1, μ q.2) ∈ secantDomain (Ico (0 : ℝ) 1) := fun q hq =>
    ⟨hlt _ hq.1, hlt _ hq.2.1, m2 ⟨hq.1.1, hq.1.2.le⟩ ⟨hq.2.1.1, hq.2.1.2.le⟩ hq.2.2⟩
  have hcc : ContinuousOn (fun q : ℝ × ℝ => (μ q.1, μ q.2)) (secantDomain (Ico (0 : ℝ) 1)) :=
    (m1.comp continuousOn_fst fun q hq => ⟨hq.1.1, hq.1.2.le⟩).prodMk (m1.comp continuousOn_snd fun q hq => ⟨hq.2.1.1, hq.2.1.2.le⟩)
  have e2 : ∀ q ∈ secantDomain (Ico (0 : ℝ) 1), ArgOf (γ (μ q.1) (μ q.2)) (value (R.run q.2) - value (R.run q.1)) := fun q hq => by
    have := hγ.1.2 _ (hd q hq)
    simp only [m5 q.1 ⟨hq.1.1, hq.1.2.le⟩, m5 q.2 ⟨hq.2.1.1, hq.2.1.2.le⟩] at this
    exact this
  have hz : ((0 : ℝ), (1 / 2 : ℝ)) ∈ secantDomain (Ico (0 : ℝ) 1) := ⟨by norm_num, by norm_num, by norm_num⟩
  have hs : R.start = pt 0 := by
    have := m5 0 i0
    rw [m3] at this; exact this.symm.trans h0
  have hμ : μ (1 / 2) ∈ Ioo (0 : ℝ) 1 := ⟨by rw [← m3]; exact m2 i0 (by norm_num) (by norm_num), (hlt _ (by norm_num)).2⟩
  have h4 : β 0 (1 / 2) = γ (μ 0) (μ (1 / 2)) := by
    refine N29_1.arg_close_eq (hβ.1.2 _ hz) (e2 _ hz) ?_
    have a1 := hβ.2.1 hs (1 / 2) (by norm_num)
    have a2 := hγ.2.1 h0 _ hμ
    simp only [m3]
    unfold fullTurn
    have := Real.pi_pos
    rw [abs_lt]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  intro o o' ho hoo ho'
  exact N27_1Fin.lift_unique (X := ℝ × ℝ) (S := secantDomain (Ico (0 : ℝ) 1)) (a := fun q => β q.1 q.2) (b := fun q => γ (μ q.1) (μ q.2)) (sec_conv 0).isPreconnected
    hβ.1.1 (hγ.1.1.comp hcc hd) hβ.1.2 e2 hz h4 (o, o') ⟨⟨ho, hoo.trans ho'⟩, ⟨ho.trans hoo.le, ho'⟩, hoo⟩

/-- **From the walk to its continuation.** -/
theorem to_whole (hA : A.Simple) (hAh : halfChord A) (hT : T ∈ Icc (0 : ℝ) 1) (e : R = A.part 0 T) (hX : X.Simple) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hc₀ : 0 ≤ c₀) (hcq : c₀ ≤ q) (hqw : q ≤ w) (hw : w ≤ 1) (hc : c ∈ Icc (0 : ℝ) 1) (hRc : R.part 0 c₀ = A.part 0 c)
    (hfc : ContinuousOn f (closure half)) (hm : (R.part q w).map f = X.part l r) (hcal : Calibrated f a X R (Ioo l r) (Ioo q w)) :
    ∃ q' w', c ≤ q' ∧ q' < w' ∧ w' ≤ 1 ∧ R.part q w = A.part q' w' ∧ Calibrated f a X A (Ioo l r) (Ioo q' w') := by
  have hq : 0 ≤ q := hc₀.trans hcq
  have hsubA : R.trace ⊆ closure half := by
    rw [e, N15_1.trace_part A le_rfl hT.1 hT.2]
    rintro _ ⟨v, hv, rfl⟩; exact hAh.2.2 ⟨v, ⟨hv.1, hv.2.trans hT.2⟩, rfl⟩
  have hcont : ContinuousOn f (R.part q w).trace := hfc.mono fun x hx => hsubA (by
    rw [N15_1.trace_part R hq hqw hw] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨v, ⟨hq.trans hv.1, hv.2.trans hw⟩, rfl⟩)
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hT.1 fun h => ?_
    have h1 : ∀ y ∈ (R.part q w).trace, y = A.run 0 := fun y hy => by
      rw [N15_1.trace_part R hq hqw hw] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      have h2 : R.run v ∈ (A.part 0 T).trace := by rw [← e]; exact ⟨v, ⟨hq.trans hv.1, hv.2.trans hw⟩, rfl⟩
      rw [N15_1.trace_part A le_rfl hT.1 hT.2, ← h, Icc_self, image_singleton] at h2
      exact h2
    have h3 : f '' (R.part q w).trace = X.run '' Icc l r := by rw [← N67_1Fin.trace_map' hcont, hm, N15_1.trace_part X hl hlr.le hr]
    obtain ⟨x, hx, hx'⟩ : X.run l ∈ f '' (R.part q w).trace := by rw [h3]; exact ⟨l, ⟨le_rfl, hlr.le⟩, rfl⟩
    obtain ⟨x', hx1, hx2⟩ : X.run r ∈ f '' (R.part q w).trace := by rw [h3]; exact ⟨r, ⟨hlr.le, le_rfl⟩, rfl⟩
    rw [h1 x hx] at hx'; rw [h1 x' hx1] at hx2
    exact hlr.ne (hX ⟨hl, hlr.le.trans hr⟩ ⟨hl.trans hlr.le, hr⟩ (hx'.symm.trans hx2))
  obtain ⟨hR, μ, m1, m2, m3, m4, m5⟩ := whole_clock hA ⟨hT0, hT.2⟩ e
  obtain ⟨hlt, -⟩ := N72_6Fin.Car.exists_clock hR hX hq hqw hw hl hlr hr hcont hm
  have iq : q ∈ Icc (0 : ℝ) 1 := ⟨hq, hqw.trans hw⟩
  have iw : w ∈ Icc (0 : ℝ) 1 := ⟨hq.trans hqw, hw⟩
  have ic : c₀ ∈ Icc (0 : ℝ) 1 := ⟨hc₀, hcq.trans iq.2⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmem : ∀ v ∈ Icc (0 : ℝ) 1, μ v ∈ Icc (0 : ℝ) 1 := fun v hv => ⟨by rw [← m3]; exact m2.monotoneOn i0 hv hv.1,
    (m2.monotoneOn hv ⟨zero_le_one, le_rfl⟩ hv.2).trans (m4.le.trans hT.2)⟩
  have hcc : μ c₀ = c := hA (hmem _ ic) hc (by
    rw [m5 _ ic, ← N47_3Fin.run_part_one R 0 c₀, hRc, N47_3Fin.run_part_one])
  refine ⟨μ q, μ w, by rw [← hcc]; exact m2.monotoneOn ic iq hcq, m2 iq iw hlt, (hmem w iw).2, part_whole m1 m2 m5 hq hqw hw, ?_⟩
  obtain ⟨α, β, hα, hβ, t, ht, v, hv, h1, h2⟩ := hcal
  obtain ⟨γ, hγ, -⟩ := chord_sec hA hAh
  have hsec := whole_sec hAh.1 m1 m2 m3 (m4.le.trans hT.2) m5 hβ hγ
  have iv : v ∈ Icc (0 : ℝ) 1 := ⟨hq.trans hv.1.le, hv.2.le.trans hw⟩
  have iv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hq.trans_lt hv.1, hv.2.trans_le hw⟩
  refine ⟨α, γ, hα, hγ, t, ht, μ v, ⟨m2 iq iv hv.1, m2 iv iw hv.2⟩, by rw [m5 v iv]; exact h1, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h3⟩ := h2 ε hε
  -- the times near `μ v`
  set d := min δ (min v (1 - v)) / 2 with hd
  have hm0 : 0 < min δ (min v (1 - v)) := lt_min hδ (lt_min iv'.1 (by linarith [iv'.2]))
  have hd0 : 0 < d := half_pos hm0
  have d1 : d < δ := (half_lt_self hm0).trans_le (min_le_left _ _)
  have d2 : d < v := (half_lt_self hm0).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have d3 : d < 1 - v := (half_lt_self hm0).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have j1 : v - d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [iv.2]⟩
  have j2 : v + d ∈ Icc (0 : ℝ) 1 := ⟨by linarith [iv.1], by linarith⟩
  have k1 : μ (v - d) < μ v := m2 j1 iv (by linarith)
  have k2 : μ v < μ (v + d) := m2 iv j2 (by linarith)
  have back : ∀ o, μ (v - d) < o → o < μ (v + d) → ∃ o₁ ∈ Ioo (v - d) (v + d), μ o₁ = o := fun o h4 h5 => by
    have := intermediate_value_Ioo (show v - d ≤ v + d by linarith) (m1.mono (Icc_subset_Icc j1.1 j2.2)) ⟨h4, h5⟩
    exact this
  refine ⟨min δ (min (μ v - μ (v - d)) (μ (v + d) - μ v)), lt_min hδ (lt_min (by linarith) (by linarith)), ?_⟩
  set δ' := min δ (min (μ v - μ (v - d)) (μ (v + d) - μ v))
  have e1 : δ' ≤ δ := min_le_left _ _
  have e2 : δ' ≤ μ v - μ (v - d) := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : δ' ≤ μ (v + d) - μ v := (min_le_right _ _).trans (min_le_right _ _)
  intro s hs s' hs' o ho o' ho' g1 g2 z hz hzv
  obtain ⟨o₁, n1, rfl⟩ := back o (by linarith [ho.1]) (by linarith [ho.2])
  obtain ⟨o₂, n2, rfl⟩ := back o' (by linarith [ho.1, ho'.1]) (by linarith [ho'.2])
  have i1 : o₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [n1.1, j1.1], by linarith [n1.2, j2.2]⟩
  have i2 : o₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [n2.1, j1.1], by linarith [n2.2, j2.2]⟩
  have n3 : o₁ < o₂ := (m2.lt_iff_lt i1 i2).1 ho'.1
  rw [m5 o₁ i1] at g1; rw [m5 o₂ i2] at g2; rw [m5 v iv] at hzv
  have := h3 s ⟨by linarith [hs.1], by linarith [hs.2]⟩ s' ⟨hs'.1, by linarith [hs'.2]⟩ o₁ ⟨by linarith [n1.1], by linarith [n1.2]⟩ o₂ ⟨n3, by linarith [n2.2]⟩ g1 g2 z hz
    (hzv.trans_le e1)
  rwa [hsec o₁ o₂ i1.1 n3 (by linarith [n2.2, j2.2])] at this

/-! ### The secants at a real point -/

/-- The secants to a positive point. -/
theorem real_pos {R : Curve} (hs : R.Simple) (hh : halfChord R) {β : ℝ → ℝ → ℝ} (hβ : SecantLift R β) {s u : ℝ} (hs0 : 0 < s) (hu : u ∈ Ioo (0:ℝ) 1)
    (he : vl R u = s) : ∀ o ∈ Ico 0 u, β o u = ar0 (vl R o - s) - π := by
  obtain ⟨hW, h0, -, -⟩ := path01_of hs hh
  have hdom : ∀ o ∈ Ico 0 u, (o, u) ∈ secantDomain (Ico (0:ℝ) 1) := fun o ho => ⟨⟨ho.1, ho.2.trans hu.2⟩, ⟨hu.1.le, hu.2⟩, ho.2⟩
  have m0 : (0:ℝ) ∈ Ico 0 u := ⟨le_rfl, hu.1⟩
  have hne : ∀ o ∈ Ico 0 u, vl R o - s ≠ 0 := fun o ho e => by
    have h1 := (hβ.1.2 _ (hdom o ho)).1
    rw [← he] at e
    exact h1 (sub_eq_zero.2 (sub_eq_zero.1 e).symm)
  have him : ∀ o ∈ Ico 0 u, 0 ≤ (vl R o - s).im := fun o ho => by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hW.up o ⟨ho.1, ho.2.trans hu.2⟩
  have hb : ∀ o ∈ Ico 0 u, ArgOf (ar0 (vl R o - s) - π) (vl R u - vl R o) := fun o ho => by
    have h1 := N72_7Fin.Abt.arg_neg (ar0_argOf (hne o ho))
    rw [neg_sub, show (s : ℂ) - vl R o = vl R u - vl R o by rw [he]] at h1
    have h2 := N27_3Fin.argOf_add_turn h1 (-1)
    convert h2 using 1; unfold fullTurn; push_cast; ring
  have ha : ∀ o ∈ Ico 0 u, ArgOf (β o u) (vl R u - vl R o) := fun o ho => hβ.1.2 _ (hdom o ho)
  refine fun o ho => N5_3LiftBase.arg_lifts_eqOn (D := Ico 0 u) isPreconnected_Ico (f := fun o => vl R u - vl R o) (a := fun o => β o u)
    (hβ.1.1.comp (f := fun o : ℝ => (o, u)) (by fun_prop) hdom) (fun o ho => ?_) ha hb m0 ?_ ho
  · have c : ContinuousWithinAt (fun o => vl R o - s) (Ico 0 u) o := (hW.cont.mono (fun o ho => ⟨ho.1, ho.2.trans hu.2⟩) o ho).sub continuousWithinAt_const
    exact (ContinuousAt.comp_continuousWithinAt (g := ar0) (f := fun o => vl R o - s) (ar0_cont (him o ho) (hne o ho)) c).sub continuousWithinAt_const
  · refine N29_1.arg_close_eq (ha 0 m0) (hb 0 m0) ?_
    have h1 := hβ.2.1 hh.1 u hu
    have h2 : ar0 (vl R 0 - s) = π := by
      rw [h0, zero_sub, ← Complex.ofReal_neg]; exact N47_2FinLaw.ar0_neg (neg_neg_of_pos hs0)
    rw [h2]; unfold fullTurn
    have := Real.pi_pos
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]

/-- **The secants which arrive at a real point**: in `[-π, 0]` right of `0`, in `[π, 2π]` left of `0`. -/
theorem sec_before {R : Curve} (hs : R.Simple) (hh : halfChord R) {β : ℝ → ℝ → ℝ} (hβ : SecantLift R β) {s u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (he : R.run u = realPt s) : (0 < s → ∀ o ∈ Ico 0 u, β o u ∈ Icc (-π) 0) ∧ (s < 0 → ∀ o ∈ Ico 0 u, β o u ∈ Icc π (2 * π)) := by
  obtain ⟨hW, -, -, -⟩ := path01_of hs hh
  have hv : vl R u = s := by show value (R.run u) = _; rw [he]; rfl
  have him : ∀ o ∈ Ico 0 u, ar0 (vl R o - s) ∈ Icc 0 π := fun o ho => ar0_mem (by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hW.up o ⟨ho.1, ho.2.trans hu.2⟩)
  constructor <;> intro h o ho <;> have h1 := him o ho
  · rw [real_pos hs hh hβ h hu hv o ho]; constructor <;> linarith [h1.1, h1.2]
  · rw [N72_7Fin.Abt.real_end hs hh hβ h hu hv o ho]; constructor <;> linarith [h1.1, h1.2]

end IGBlueprint.Lib.N72_8Fin
