import IGBlueprint.Lib.N78_MrlDat
import IGBlueprint.Lib.N79_1FedConTop
import IGBlueprint.Lib.N79_1CloMrk
import IGBlueprint.Lib.N78_MshTop

/-!
# Node 78.1, `RealStep`: the contacts in one fibre of the seed line

`ae_reads`: the readers give the lines of almost every field. `ae_runner`: in one window the path of the word runs, near each contact, along a line of the field.
`real_fib`: in a fibre of the seed line the continuation runs along boundary lines at its contacts with the real line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mrl

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N42_1Fin (fib)
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N62_2Fin (Hyd)

open IGBlueprint.Lib.N79_1FedPsd (flat)
open IGBlueprint.Lib.N79_1FedRwl (flat_valid)
open IGBlueprint.Lib.N78_Mom (OnLine)
open IGBlueprint.AnnularCut (halfDisc)

attribute [-instance] curveTopology

variable {q : ℝ} {b : Steps}

/-- The line of `b` from `-y`, stopped at its exit from the half disc. -/
def ln (q : ℝ) (b : Steps) (c ε y : ℚ) (h : HField) : Curve :=
  (b.line q (-(y : ℝ)) 0 h).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + ((c : ℝ) : ℂ)‖ < (ε : ℝ)})ᶜ

/-- The readers give the lines of the field `h`. -/
def Reading (q : ℝ) (b : Steps) (h : HField) : Prop := ∀ c ε y : ℚ, (∃ v : ℝ, Flat b c ε v ∧ |(y : ℝ) - c| < ε ∧ ((flat v).word q (-(y : ℝ)) 0).ready) →
  rd q b c ε y (restrictField (halfDisc c ε) h) = ln q b c ε y h

theorem ae_reads (hq : flowing q) (hb : b.valid) : ∀ᵐ h ∂b.law, Reading q b h := by
  refine ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ae_all_iff.2 fun y => ?_
  by_cases hv : ∃ v : ℝ, Flat b c ε v ∧ |(y : ℝ) - c| < ε ∧ ((flat v).word q (-(y : ℝ)) 0).ready
  · obtain ⟨v, h1, h2, h3⟩ := hv
    exact (rd_spec hq hb h1 h2 h3).2.2.mono fun h hh _ => hh
  · exact .of_forall fun h h' => absurd h' hv

/-- In the window with these data the path `G` runs, near each contact, along a line of `h`. -/
def Runner (q : ℝ) (b : Steps) (L : Curve) (y : ℝ) (x₀ δ c ε : ℚ) (G : Curve) (h : HField) : Prop :=
  ∃ (Υ Φ : ℂ → ℂ) (a : ℂ → ℝ), Win L y Υ Φ a x₀ δ c ε ∧ ∀ τ ∈ Ioo (0:ℝ) 1, ∀ x₁ : ℝ, G.run τ = pt x₁ → |x₁ - x₀| < δ → ‖Υ x₁ + ((c : ℝ) : ℂ)‖ < ε →
    ∃ y' : ℚ, |(y' : ℝ) - c| < ε ∧ (b.word q (-(y' : ℝ)) 0).ready ∧ ∃ u v : ℝ, 0 ≤ u ∧ u < τ ∧ τ < v ∧ v ≤ 1 ∧ N79_1Fed.Runs Υ x₀ δ G (ln q b c ε y' h) u v

theorem ae_runner (hq : flowing q) (hb : b.valid) {κ : Measure HField} {W : Word} (hW : W.legal) {L : Curve} {y : ℝ}
    (hg : HasLawOn κ (fun h => pullAdd hWin (Uy L y) (my q L y) h : HField → HField) (W.field q)) (hr : ∀ᵐ h ∂κ, Reading q b h) {x₀ δ c ε : ℚ} {v : ℝ}
    {Υ Φ : ℂ → ℂ} {a : ℂ → ℝ} (hw : Win L y Υ Φ a x₀ δ c ε) (hd : ∀ x : ℝ, |x - x₀| < δ → x ≠ 0 ∧ x ∉ W.marks ∧ W.heights q x = v)
    (hF : Flat b c ε v) : ∀ᵐ h ∂κ, Runner q b L y x₀ δ c ε (graphPath q W (pullAdd hWin (Uy L y) (my q L y) h)) h := by
  have h1 := N79_1FedCon.contactStep q hq W hW (flat v) (flat_valid v) v (fun _ _ => rfl) Υ Φ a x₀ δ c ε hw.cht hw.bck hd
    (fun y' => rd q b c ε y') fun y' hy hry => (rd_spec hq hb hF hy hry).1
  have hp : HasLawOn κ (fun h => (graphPath q W (pullAdd hWin (Uy L y) (my q L y) h), pullAdd hWin (Uy L y) (my q L y) h)) (paired q W) :=
    N14_1.pathOf_graphPath hq.1 (N5_2.ready_of_legal hW).1 hg
  rw [← hp.2] at h1
  filter_upwards [ae_of_ae_map hp.1 h1, hr] with h a1 a2
  refine ⟨Υ, Φ, a, hw, fun τ hτ x₁ e h2 h3 => ?_⟩
  obtain ⟨y', k1, k2, u, v', k3, k4, k5, k6, k7⟩ := a1 τ hτ x₁ e h2 h3
  refine ⟨y', k1, ready_of_flat hq hb hF k1 k2, u, v', k3, k4, k5, k6, ?_⟩
  rw [← a2 c ε y' ⟨v, hF, k1, k2⟩, ← hw.fld q h]
  exact k7

/-- A given point off the origin is not visited. -/
theorem ae_off (hq : flowing q) {W : Word} (hW : W.legal) {m : ℝ} (hm : m ≠ 0) :
    ∀ᵐ g ∂W.field q, realPt m ∈ (graphPath q W g).trace → (graphPath q W g).finish = realPt m := by
  have hr := N5_2.ready_of_legal hW
  have h1 := N79_1RulMrk.ae_point ⟨hq.1, hq.2.le⟩ hr hm
  have h2 := N15_6.hasLawOn_graphPath hq.1 hr.1
  rw [← h2.2] at h1
  exact ae_of_ae_map h2.1 h1

/-- The curve runs along boundary lines at its contacts with the real line. -/
def Rl (q : ℝ) (w : Word) (h : HField) (C : Curve) : Prop := ∀ s ∈ Ioo (0:ℝ) 1, ∀ y : ℝ, C.run s = realPt y → OnLine q w h C s

/-- **A contact in one field.** -/
theorem contact_one (hq : flowing q) {w : Word} {z : ℂ} {h₀ h : HField}
    (S : Slit (arr q w z h₀).stem z (arr q w z h₀).x (arr q w z h₀).port (arr q w z h₀).seam) {γ : Ray}
    (hy : Hyd z γ (arr q w z h₀).stem (arr q w z h₀).x (arr q w z h₀).corners.1 (arr q w z h₀).corners.2) {G : Curve} (hG : N78_Msh.Whole G)
    (ho : N78_Msh.Off G ((arr q w z h₀).seam - cor q w z h₀) ((arr q w z h₀).port (arr q w z h₀).chosen.opp - cor q w z h₀))
    (hm : ∀ m ∈ (N7_1H.stepsOf q w).changes, (arr q w z h₀).oldVertex m - cor q w z h₀ ≠ 0 →
      realPt ((arr q w z h₀).oldVertex m - cor q w z h₀) ∈ G.trace → G.finish = realPt ((arr q w z h₀).oldVertex m - cor q w z h₀))
    (hR : ∀ x₀ δ c ε : ℚ, (∃ (Υ Φ : ℂ → ℂ) (a : ℂ → ℝ) (v : ℝ), Win (arr q w z h₀).stem (cor q w z h₀) Υ Φ a x₀ δ c ε ∧
      (∀ x : ℝ, |x - x₀| < δ → x ≠ 0 ∧ x ∉ (contWord q w z h₀).marks ∧ (contWord q w z h₀).heights q x = v) ∧ Flat (N7_1H.stepsOf q w) c ε v) →
        Runner q (N7_1H.stepsOf q w) (arr q w z h₀).stem (cor q w z h₀) x₀ δ c ε G h) :
    Rl q w h (G.map (Fy (arr q w z h₀).stem (cor q w z h₀))) := by
  obtain ⟨c1, c2, -, c4⟩ := N78_Msh.image_whole S (arr q w z h₀).chosen hG ho
  obtain ⟨g1, g2, g3, g4⟩ := hG
  set F := Fy (arr q w z h₀).stem (cor q w z h₀) with hF
  intro s hs Y hY
  have ht : (G.map F).trace = F '' G.trace := N19_2.trace_map_eq g4 (Fy_cont S _)
  obtain ⟨p, ⟨τ, hτ, rfl⟩, hp⟩ : (G.map F).run s ∈ F '' G.trace := ht ▸ ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
  have hs0 : ∀ e : Side, G.run τ = pt 0 → False := fun _ h0 => by
    have h1 : (G.map F).run s = (G.map F).run 0 := by
      rw [← hp, h0, ← g2]
      exact (N43_4Fin.map_ends g4 (Fy_cont S _)).1.symm
    exact hs.1.ne' (c1 ⟨hs.1.le, hs.2.le⟩ ⟨le_rfl, zero_le_one⟩ h1)
  -- the point of the path is real
  have hpt := g4 ⟨τ, hτ, rfl⟩
  obtain ⟨t, htr⟩ : ∃ t : ℝ, G.run τ = realPt t := by
    rcases N7_3Fin.closed_cases hpt with h1 | h1 | h1
    · exfalso
      have h2 : F (G.run τ) ∈ F '' half := mem_image_of_mem _ h1
      rw [Fy_half S, hp, hY] at h2
      obtain ⟨u, hu, e⟩ := h2
      obtain rfl : u = (Y : ℂ) := OnePoint.coe_injective e
      have h3 : 0 < ((Y : ℝ) : ℂ).im := (S.ext_sub_H hu).1
      simp at h3
    · exfalso
      rw [h1, hF, Fy_pole S, hY] at hp
      exact OnePoint.infty_ne_coe _ hp
    · exact h1
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    exact hs0 .left g2
  have hτ1 : τ ≠ 1 := by
    rintro rfl
    exact OnePoint.infty_ne_coe _ (g3.symm.trans htr)
  have hτ' : τ ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hτ.1 hτ0.symm, lt_of_le_of_ne hτ.2 hτ1⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hs0 .left (by rw [htr]; simp [realPt])
  have hFt : F (G.run τ) = pt (N59_2Fin.hf (arr q w z h₀).stem ((t + cor q w z h₀ : ℝ) : ℂ)) := by rw [htr]; exact Fy_real S _ t
  -- it is outside the corners
  have hfree : Free q w z h₀ t := by
    by_contra hn
    have hn' : t + cor q w z h₀ ∈ Icc ((arr q w z h₀).port .left) ((arr q w z h₀).port .right) := by
      rw [Free, not_or, not_lt, not_lt] at hn; exact hn
    have h1 := S.inner_mem hn'
    have h2 : (arr q w z h₀).stem.hydroChart (realPt (t + cor q w z h₀)) = pt (Y : ℂ) := by rw [S.f_real, ← hFt, hp, hY]; rfl
    rw [h2] at h1
    have h3 : (Y : ℂ) = (arr q w z h₀).x := S.trace_real h1 (by simp)
    have h4 := (S.corner (t + cor q w z h₀)).1 (h2.trans (by rw [h3]; rfl))
    have h5 : ∀ s' : Side, t + cor q w z h₀ = (arr q w z h₀).port s' → False := fun s' e => by
      rcases (show s' = (arr q w z h₀).chosen ∨ s' = (arr q w z h₀).chosen.opp by
        cases s' <;> cases (arr q w z h₀).chosen <;> simp [Side.opp]) with e' | e'
      · rw [e'] at e
        exact ht0 (by have : cor q w z h₀ = (arr q w z h₀).port (arr q w z h₀).chosen := rfl; linarith)
      · rw [e'] at e
        exact ho.2 (by rw [← e, add_sub_cancel_right, ← htr]; exact ⟨τ, hτ, rfl⟩)
    rcases h4 with h4 | h4
    · exact h5 _ h4
    · exact h5 _ h4
  -- it is not over a change of the data
  have hnm : ovr q w z h₀ t ∉ (N7_1H.stepsOf q w).changes := fun hmm => by
    have h1 : (arr q w z h₀).oldVertex (ovr q w z h₀ t) = t + cor q w z h₀ := N62_7Fin.old_eq S (fun h => by
      rcases hfree with h2 | h2
      · exact absurd h.1 (not_le.2 h2)
      · exact absurd h.2 (not_le.2 h2)) (by rw [S.f_real]; rfl)
    have h2 := hm _ hmm
    rw [h1, add_sub_cancel_right] at h2
    exact OnePoint.infty_ne_coe _ (g3.symm.trans (h2 ht0 (htr ▸ ⟨τ, hτ, rfl⟩)))
  obtain ⟨η, hη, v, d1, d2⟩ := word_data hq S hfree hnm
  obtain ⟨x₀, δ, c, ε, e1, e2, e3, e4, Υ, Φ, a, hW⟩ := exists_win hy (y := cor q w z h₀) (t₀ := t) hη fun t' ht' => (d1 t' ht').1
  obtain ⟨Υ', Φ', a', hW', hrun⟩ := hR x₀ δ c ε ⟨Υ, Φ, a, v, hW, fun x hx => (d1 x (e2 x hx)).2, fun s' hs' _ => d2 s' (e3 s' hs')⟩
  have htb : ((t : ℝ) : ℂ) ∈ ball (((x₀ : ℚ) : ℝ) : ℂ) (δ : ℝ) := N79_1Fed.Cha.real_mem.2 e1
  obtain ⟨y', k1, k2, u, v', k3, k4, k5, k6, k7⟩ := hrun τ hτ' t htr e1 (by rw [hW'.eq _ htb (by simp)]; simpa using e4)
  obtain ⟨A, B, m1, m2, m3, m4, m5⟩ := run_piece S hW' g1 g4 c1 hs k3 k4 k5 k6 hp.symm k7
  have hε : (0 : ℝ) < ε := (abs_nonneg _).trans_lt k1
  refine ⟨-y', 2 * ε, by positivity, by rw [Rat.cast_neg]; exact k2, A, B, m1, m2, m3, m4, N63_1Fin.subarc_trans m5 ?_⟩
  rw [Rat.cast_neg]
  exact line_out _ k1

end IGBlueprint.Lib.N78_Mrl
