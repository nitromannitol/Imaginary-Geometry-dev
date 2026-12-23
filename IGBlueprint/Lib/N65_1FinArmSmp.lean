import IGBlueprint.Lib.N65_1FinArmLiv
import IGBlueprint.Lib.N62_6FinGst
import IGBlueprint.Lib.N63_3FinRpr
import IGBlueprint.Lib.N11_1FinNor
import IGBlueprint.Lib.N43_2FinChd
import IGBlueprint.Lib.N7_4FinC
import IGBlueprint.Lib.N6_3FinFront

/-!
# Node 65.1, `ArmStep`: a chord and the line of the same field from a real point

`Flat k w x R h₀`: the word `w` has no mark in the interval of radius `R` around `x`, and there it has the height `h₀`. `Tie c D x R`: the chord `c`, the
curve `D` from the real point `x`: `D` meets `c` when `x` is on the base of a small pocket of `c`; after a contact the two run together; the curve `D` ends at
infinity or outside of the interval. `ae_tie`: this holds almost surely for the chord of a legal word and the line of its field from `x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Supp9B
open IGBlueprint.Lib.N62_6Fin
open IGBlueprint.Lib.N5_3Fin (Good)

/-- The word `w` has the height `h₀` and no mark on the interval of radius `R` around `x`. -/
def Flat (k : ℝ) (w : Word) (x R h₀ : ℝ) : Prop := 0 < R ∧ ∀ y : ℝ, |y - x| < R → y ∉ w.marks ∧ w.heights k y = h₀

/-- The word of the line from `x` in the field of `w`. -/
def lw (k : ℝ) (w : Word) (x : ℝ) : Word := (N7_1H.stepsOf k w).word k x 0

/-- A chord and a curve from a real point. -/
structure Tie (c D : Curve) (x R : ℝ) : Prop where
  good : Good c
  off : realPt x ∉ c.trace
  start : D.run 0 = realPt x
  upper : D.trace ⊆ closure half
  simple : D.Simple
  meets : ∀ p : Pocket, p.ofChord c → p.last < 1 → realPt x ∈ p.base → (∀ y : ℝ, realPt y ∈ p.base → |y - x| < R) →
    ∃ t ∈ Ico (0:ℝ) 1, D.run t ∈ c.trace
  agrees : Agrees c D
  far : D.run 1 = pole ∨ R ≤ ‖value (D.run 1) - x‖

variable {k x R h₀ : ℝ} {w : Word}

theorem Flat.mono (h : Flat k w x R h₀) {x' R' : ℝ} (hR : 0 < R') (hh : |x' - x| + R' ≤ R) : Flat k w x' R' h₀ :=
  ⟨hR, fun y hy => h.2 y (by
    have : |y - x| ≤ |y - x'| + |x' - x| := by have := abs_add_le (y - x') (x' - x); rwa [sub_add_sub_cancel] at this
    linarith)⟩

theorem Flat.ne (h : Flat k w x R h₀) : x ≠ 0 := fun e => (h.2 x (by simpa using h.1)).1 (by subst e; exact (N7_1H.mem_marks w 0).2 (.inl rfl))

theorem Flat.change (h : Flat k w x R h₀) {y : ℝ} (hy : |y - x| < R) : y ∉ (N7_1H.stepsOf k w).changes := by
  have h1 := (h.2 y hy).1
  rw [← N7_1H.coe_marksF] at h1; exact h1

/-- The marks of the line from `x`. -/
theorem lw_marks (h : Flat k w x R h₀) {y : ℝ} (hy : |y| < R) (hm : y ∈ (lw k w x).marks) : y = 0 := by
  have hv := N7_1H.stepsOf_valid k w
  rcases (N5_2Fin.word_marks hv k x 0 y).1 hm with h1 | h1
  · exact h1
  · refine absurd ?_ h1
    have h2 : ∀ᶠ z in 𝓝 (y + x), (N7_1H.stepsOf k w).value z = h₀ := by
      have h3 : ∀ᶠ z in 𝓝 (y + x), |z - x| < R := by
        have : Tendsto (fun z : ℝ => |z - x|) (𝓝 (y + x)) (𝓝 |y|) := by
          have h4 : Continuous fun z : ℝ => |z - x| := by fun_prop
          simpa using h4.tendsto (y + x)
        exact this.eventually_lt_const hy
      filter_upwards [h3] with z hz using (h.2 z hz).2
    rw [N5_2Fin.limL_eq (nhdsWithin_le_nhds h2), N5_2Fin.limR_eq (nhdsWithin_le_nhds h2)]

/-- The heights of the line from `x`. -/
theorem lw_heights (hk : 0 < k) (h : Flat k w x R h₀) {y : ℝ} (h0 : y ≠ 0) (hy : |y| < R) : (lw k w x).heights k y = h₀ := by
  unfold lw
  have h1 : |y + x - x| < R := by simpa using hy
  rw [N5_2Fin.heights_value hk (N7_1H.stepsOf_valid k w) x 0 h0 (h.change h1), zero_mul, add_zero]
  exact (h.2 _ h1).2

theorem lw_cum (hk : 0 < k) (h : Flat k w x R h₀) (hh : |h₀| < lam k) (s : Side) {r : ℝ} (hr : 0 ≤ r) (hrR : r < R) : -2 < (lw k w x).cum s r := by
  have h1 := N5_2Fin.cum_out hk (N7_1H.stepsOf_valid k w) x 0 s hr
  have h2 : ∀ᶠ z in 𝓝 (s.sign * r + x), (N7_1H.stepsOf k w).value z = h₀ := by
    have h3 : ∀ᶠ z in 𝓝 (s.sign * r + x), |z - x| < R := by
      have h4 : Continuous fun z : ℝ => |z - x| := by fun_prop
      have : Tendsto (fun z : ℝ => |z - x|) (𝓝 (s.sign * r + x)) (𝓝 r) := by
        have h5 := h4.tendsto (s.sign * r + x)
        rwa [show |s.sign * r + x - x| = r by cases s <;> simp [Side.sign, abs_of_nonneg hr]] at h5
      exact this.eventually_lt_const hrR
    filter_upwards [h3] with z hz using (h.2 z hz).2
  have h3 : N5_2Fin.outL (N7_1H.stepsOf k w).value s (s.sign * r + x) = h₀ := by
    cases s
    · exact N5_2Fin.limL_eq (nhdsWithin_le_nhds h2)
    · exact N5_2Fin.limR_eq (nhdsWithin_le_nhds h2)
  rw [h3] at h1
  have hl := N4_3.lam_pos hk
  rw [abs_lt] at hh
  show -2 < ((N7_1H.stepsOf k w).word k x 0).cum s r
  by_contra hc
  push Not at hc
  cases s <;> simp only [Side.sign] at h1 <;> nlinarith [hh.1, hh.2]

theorem lw_ready (hk : 0 < k) (h : Flat k w x R h₀) (hh : |h₀| < lam k) : (lw k w x).ready :=
  N42_1Fin.ready_iff.2 ⟨N5_2.word_ordered _ _ _ _, fun s => lw_cum hk h hh s le_rfl h.1⟩

theorem tr_zero (X : Curve) : X.map (translate (-((0:ℝ):ℂ))) = X := by
  have e : translate (-((0:ℝ):ℂ)) = id := by
    funext z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (z + -((0:ℝ):ℂ)) = pt z; simp
  rw [e]; exact N63_3Fin.fun_run X

theorem graph_eq (hk : 0 < k) (hw : w.ordered) : graphPath k (N7_1N.fw k w) = graphPath k w := by
  have h : FieldGraph k (N7_1N.fw k w) = FieldGraph k w := by
    funext G
    unfold FieldGraph
    rw [show paired k (N7_1N.fw k w) = paired k w from N11_1FinWord.paired_norm hk hw]
  unfold graphPath
  rw [h]

theorem move_eq (h : HField) (x : ℝ) : pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => (0:ℝ) * chi k) h = moveField hWin (x:ℂ) 0 h := by
  unfold moveField; simp only [zero_mul]

theorem line_zero (hk : 0 < k) (hw : w.ordered) (h : HField) : (N7_1H.stepsOf k w).line k 0 0 h = graphPath k w h := by
  show (graphPath k (N7_1N.fw k w) (pullAdd hWin (fun z => z + ((0:ℝ) : ℂ)) (fun _ => 0 * chi k) h)).map (translate ((0:ℝ):ℂ)) = _
  have e1 : pullAdd hWin (fun z => z + ((0:ℝ) : ℂ)) (fun _ => 0 * chi k) h = h := by
    rw [show pullAdd hWin (fun z => z + ((0:ℝ) : ℂ)) (fun _ => 0 * chi k) h = pullAdd hWin (fun z => z) (fun _ => 0) h from
      N14_1.pullAdd_congrOn (fun _ _ => by simp) (fun _ _ => by simp) h, N27_3Fin.pullAdd_self le_rfl]
    exact N21_2.restrictField_self h
  rw [e1, graph_eq hk hw]
  have := tr_zero (graphPath k w h)
  rwa [show (-((0:ℝ):ℂ)) = ((0:ℝ):ℂ) by simp] at this

/-- **The chord of a legal word and the line of its field from a real point.** -/
theorem ae_tie (hk : flowing k) {U : Set (Word × (Curve × HField))} (hU : MarkSet k U) (hw : w.legal) (hx : Flat k w x R h₀) (hh : |h₀| < lam k) :
    ∀ᵐ p ∂paired k w, ∃ β, (lw k w x, (β, moveField hWin (x:ℂ) 0 p.2)) ∈ U ∧ Tie p.1 (β.map (translate x)) x R := by
  set b := N7_1H.stepsOf k w with hbdef
  have hb : b.valid := N7_1H.stepsOf_valid k w
  have hP : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  have hgff := N27_4Fin.gff_law hb
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := 0) (θ := 0) hgff
  obtain ⟨Δ, ξ, hG⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := 0) hgff
  have hu : (b.word k 0 0).legal := N7_1All.legal_fw hk.1 hw
  have hru := N5_2.ready_of_legal hu
  have hrv : (b.word k x 0).ready := lw_ready hk.1 hx hh
  have eA := N27_4Fin.line_eq hk.1 hF
  have eB := N27_4Fin.line_eq hk.1 hG
  have hA : BoundaryLine k b 0 0 b.law id (fun h => b.line k 0 0 h) :=
    ⟨(N27_3Fin.measurable_line hk b 0 0).aemeasurable, Γ, ζ, hF, eA⟩
  have hB : BoundaryLine k b x 0 b.law id (fun h => b.line k x 0 h) :=
    ⟨(N27_3Fin.measurable_line hk b x 0).aemeasurable, Δ, ξ, hG, eB⟩
  have h52 := N5_2Fin.clause2 hk (IGBlueprint.Lib.N4_1Final.n4_1 k hk.1).1 hb hgff hA hB
  -- the point `x` is not on the chord
  have hoff : ∀ᵐ p ∂paired k w, realPt x ∉ p.1.trace := by
    have h1 := N63_6Fin.ae_avoid hk hw hx.ne
    have h2 : ∀ᵐ c ∂chordal k w, realPt x ∉ c.trace :=
      (ae_map_iff (PathMeasurable.aemeasurable_path hk.1 hw.1) (N15_3.measurableSet_mem_trace' _).compl).2 h1
    rw [← N15_6.paired_fst hk.1 hw.1] at h2
    exact ae_of_ae_map measurable_fst.aemeasurable h2
  -- the sample of the line
  have hsamp : ∀ᵐ h ∂b.law, (lw k w x, (completedTrace (fun t => Δ h t - x) (ξ h), moveField hWin (x:ℂ) 0 h)) ∈ U := by
    have h1 := (N27_4Fin.path_line hk hrv hG).1
    have h2 := hU.car.2.2 _ hrv
    rw [← h1.2] at h2
    filter_upwards [ae_of_ae_map h1.1 h2] with h h3
    rw [move_eq] at h3; exact h3
  have hall : ∀ᵐ h ∂b.law, (realPt x ∉ (graphPath k w h).trace → ∃ β, (lw k w x, (β, moveField hWin (x:ℂ) 0 h)) ∈ U ∧ Tie (graphPath k w h) (β.map (translate x)) x R) := by
    filter_upwards [eA, eB, h52, hsamp, N27_4Fin.ae_full hk hb hgff hu hF, N27_4Fin.ae_nice hk hb hgff hru hF,
      N27_4Fin.ae_nice hk hb hgff hrv hG, N5_2.ae_agree hk hb hgff hF hG] with h a1 a2 a3 a4 a5 a7 a8 a9 hoff
    obtain ⟨b1, b2, b3⟩ := a5
    obtain ⟨⟨g1, g2, g3, g4⟩, -⟩ := hU.good _ a4
    have e0 : (graphPath k w h) = completedTrace (Γ h) (ζ h) := by rw [← a1, ← line_zero hk.1 hw.1 h]
    have e1 : (completedTrace (fun t => Γ h t - ((0:ℝ):ℂ)) (ζ h)) = graphPath k w h := by
      rw [e0]; simp
    have e2 : (completedTrace (fun t => Δ h t - x) (ξ h)).map (translate x) = b.line k x 0 h := by
      rw [a2, ← N5_2.map_translate_ct a8.reg x, N6_3Fin.map_translate_back]
    set c := graphPath k w h with hc
    set β := completedTrace (fun t => Δ h t - x) (ξ h) with hβ
    set D := β.map (translate x) with hD
    have hmf := N7_4Fin.map_facts' (c := β) (f := translate (x:ℂ)) (N5_2.continuous_translate _).continuousOn
    rw [e1] at b3
    have hDs : D.Simple := N62_6Fin.simple_trn g3 x
    have hDcl : D.trace ⊆ closure half := by
      rw [hD, hmf.2.2]
      exact (image_mono g2).trans (image_subset_iff.2 (N5_2L.translate_closure (Complex.ofReal_im x)))
    have him : ∀ {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {x : ℝ}, N27_4Fin.Nice x Γ ζ → ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → 0 ≤ (Γ t).im := fun N t ht => N.im t ht.le
    obtain ⟨τ, hL⟩ := exists_liv a7.reg a7.inj a7.pos (by simp [a7.zero]) (him a7)
    obtain ⟨σ, hM⟩ := exists_liv a8.reg a8.inj a8.pos (by simp [a8.zero]) (him a8)
    rw [← e0] at hL
    rw [← a2, ← e2] at hM
    refine ⟨β, a4, b3, hoff, ?_, hDcl, hDs, fun p hp hl hxp hbs => ?_, fun s hs r hr e => ?_, ?_⟩
    · show D.start = _
      refine hmf.1.trans ?_
      rw [show β.run 0 = pt 0 from g1]
      show pt (0 + (x:ℂ)) = _
      rw [zero_add]; rfl
    · obtain ⟨s, t, hs1, hs2, ht, -, hcm⟩ := a3 p ⟨by rw [line_zero hk.1 hw.1, tr_zero]; exact hp, hl, by simpa using hxp, fun s y hy hyp => by
        have h1 := hbs (y + x) (by simpa using hyp)
        exact lw_cum hk.1 hx hh s (abs_nonneg y) (by simpa using h1)⟩
      rw [line_zero hk.1 hw.1, tr_zero, tr_zero, ← e2] at hcm
      have hs : s ∈ Icc (0:ℝ) 1 := ⟨hp.1.trans hs1.le, (hs2.trans hl).le⟩
      have h1 : c.run s = D.run t := by
        rcases lk_of_comparable hs ⟨ht.1.le, ht.2.le⟩ hcm with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> exact h1.bot
      exact ⟨t, ⟨ht.1.le, ht.2⟩, h1 ▸ ⟨s, hs, rfl⟩⟩
    · refine hL.tails hM b3.1 hDs hs hr (a9 _ _ (hL.lt s hs).le (hM.lt r hr).le ?_)
      have := e; rw [hL.run s hs, hM.run r hr] at this
      exact OnePoint.coe_injective this
    · have h1 : D.run 1 = translate x (β.run 1) := hmf.2.1
      rw [h1]
      rcases g4 with h2 | h2
      · left; rw [show β.run 1 = pole from h2]; rfl
      · by_cases hp : β.run 1 = pole
        · left; rw [hp]; rfl
        right
        obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hp
        have h3 : ‖value (translate x (β.run 1)) - x‖ = ‖value β.finish‖ := by
          show ‖value (translate x (β.run 1)) - x‖ = ‖value (β.run 1)‖
          rw [← hz]
          show ‖z + x - x‖ = ‖z‖
          rw [add_sub_cancel_right]
        rw [h3]
        by_contra hcon
        push Not at hcon
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hcon
        refine absurd (h2 q fun s y hy hyq => ?_) (not_le.2 hq1)
        exact lw_marks hx (abs_lt.2 ⟨by linarith [hyq.1], by linarith [hyq.2]⟩) (N6_3Fin.sites_marks hy)
  have h1 : ∀ᵐ p ∂paired k w, graphPath k w p.2 = p.1 :=
    N6_3Fin.ae_graph hk.1 hw.1 (P := paired k w) (h := Prod.snd) (c := Prod.fst) ⟨aemeasurable_id, Measure.map_id⟩
  have h2 : ∀ᵐ p ∂paired k w, (realPt x ∉ (graphPath k w p.2).trace → ∃ β, (lw k w x, (β, moveField hWin (x:ℂ) 0 p.2)) ∈ U ∧ Tie (graphPath k w p.2) (β.map (translate x)) x R) := by
    have h3 : ∀ᵐ h ∂(paired k w).map Prod.snd, (realPt x ∉ (graphPath k w h).trace → ∃ β, (lw k w x, (β, moveField hWin (x:ℂ) 0 h)) ∈ U ∧ Tie (graphPath k w h) (β.map (translate x)) x R) := ?_
    · exact ae_of_ae_map measurable_snd.aemeasurable h3
    rw [N4_1.paired_snd' hk.1 hw.1, ← N43_2Fin.law_stepsOf]; exact hall
  filter_upwards [h1, h2, hoff] with p e1 e2 e3
  rw [e1] at e2; exact e2 e3

end IGBlueprint.Lib.N65_1Fin.ArmS
