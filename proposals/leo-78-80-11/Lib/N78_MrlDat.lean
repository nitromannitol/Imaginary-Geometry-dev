import IGBlueprint.Lib.N78_MrlCht
import IGBlueprint.Lib.N78_MrlRdr
import IGBlueprint.Lib.N78_MocWrd
import IGBlueprint.Lib.N79_1GwgCrv
import IGBlueprint.Lib.N79_1FedCht

/-!
# Node 78.1, `RealStep`: the data near a free contact, and the piece of the path

`word_data`: near a real point outside the corners which does not lie over a change of the data, the word of the continuation has one height `v`, and the data of the
field have the same value over it. `run_piece`: a piece of the path which runs in a window along a curve gives a piece of its image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mrl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Moc

open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N5_2Fin (limL limR limL_eq limR_eq word_marks word_heights)

attribute [-instance] curveTopology

variable {q : ℝ} {w : Word} {z : ℂ} {h : HField}

/-- The point of the field over the point `t` of the word. -/
def ovr (q : ℝ) (w : Word) (z : ℂ) (h : HField) (t : ℝ) : ℝ := (hf (arr q w z h).stem ((t + cor q w z h : ℝ) : ℂ)).re

/-- The point `t` of the word is outside the corners. -/
def Free (q : ℝ) (w : Word) (z : ℂ) (h : HField) (t : ℝ) : Prop :=
  t + cor q w z h < (arr q w z h).corners.1 ∨ (arr q w z h).corners.2 < t + cor q w z h

theorem isOpen_free : IsOpen {t : ℝ | Free q w z h t} :=
  (isOpen_lt (f := fun t : ℝ => t + cor q w z h) (g := fun _ => (arr q w z h).corners.1) (by fun_prop) continuous_const).union
    (isOpen_lt (f := fun _ : ℝ => (arr q w z h).corners.2) (g := fun t => t + cor q w z h) continuous_const (by fun_prop))

theorem cor_mem (S : Slit (arr q w z h).stem z (arr q w z h).x (arr q w z h).port (arr q w z h).seam) :
    cor q w z h ∈ Icc (arr q w z h).corners.1 (arr q w z h).corners.2 := by
  have hm : (arr q w z h).corners.1 < (arr q w z h).seam ∧ (arr q w z h).seam < (arr q w z h).corners.2 := S.mid
  have h1 := (hm.1.trans hm.2).le
  unfold cor Arrival.port
  cases (arr q w z h).chosen
  · exact ⟨le_rfl, h1⟩
  · exact ⟨h1, le_rfl⟩

theorem ovr_cont (S : Slit (arr q w z h).stem z (arr q w z h).x (arr q w z h).port (arr q w z h).seam) : Continuous (ovr q w z h) := by
  have h1 : Continuous fun t : ℝ => hf (arr q w z h).stem ((t : ℝ) : ℂ) := S.cont.comp_continuous Complex.continuous_ofReal fun t => by
    show 0 ≤ ((t : ℝ) : ℂ).im
    simp
  exact Complex.continuous_re.comp (h1.comp (by fun_prop : Continuous fun t : ℝ => t + cor q w z h))

/-- The slit data at a free point. -/
theorem slit_value (S : Slit (arr q w z h).stem z (arr q w z h).x (arr q w z h).port (arr q w z h).seam) {t : ℝ} (ht : Free q w z h t) :
    (arr q w z h).slitData.value (t + cor q w z h) = (N7_1H.stepsOf q w).value (ovr q w z h t) := by
  show (if t + cor q w z h < (arr q w z h).corners.1 ∨ (arr q w z h).corners.2 < t + cor q w z h then
    (N7_1H.stepsOf q w).value (value ((arr q w z h).stem.hydroChart (realPt (t + cor q w z h)))).re + 0 * chi q else _) = _
  rw [ite_eq_left (show t + cor q w z h < (arr q w z h).corners.1 ∨ (arr q w z h).corners.2 < t + cor q w z h from ht), S.f_real, zero_mul, add_zero]; rfl

/-- **The data near a free contact.** -/
theorem word_data (hq : flowing q) (S : Slit (arr q w z h).stem z (arr q w z h).x (arr q w z h).port (arr q w z h).seam) {t₀ : ℝ} (ht : Free q w z h t₀)
    (hm : ovr q w z h t₀ ∉ (N7_1H.stepsOf q w).changes) : ∃ η > 0, ∃ v : ℝ,
      (∀ t : ℝ, |t - t₀| < η → Free q w z h t ∧ t ≠ 0 ∧ t ∉ (contWord q w z h).marks ∧ (contWord q w z h).heights q t = v) ∧
        ∀ s : ℝ, |s - ovr q w z h t₀| < η → (N7_1H.stepsOf q w).value s = v := by
  have hb := N7_1H.stepsOf_valid q w
  have hv : (arr q w z h).slitData.valid := N62_7Fin.slit_valid S hb
  obtain ⟨ρ, hρ, hd⟩ := Metric.isOpen_iff.1 ((N7_1H.stepsOf q w).changes.finite_toSet.isClosed.isOpen_compl) _ (show ovr q w z h t₀ ∈ _ from hm)
  have hd' : Disjoint (ball (ovr q w z h t₀) ρ) ((N7_1H.stepsOf q w).changes : Set ℝ) := disjoint_left.2 fun y hy hy2 => hd hy hy2
  have hO : IsOpen ({t : ℝ | Free q w z h t} ∩ ovr q w z h ⁻¹' ball (ovr q w z h t₀) ρ) := isOpen_free.inter ((ovr_cont S).isOpen_preimage _ isOpen_ball)
  obtain ⟨η, hη, hs⟩ := Metric.isOpen_iff.1 hO t₀ ⟨ht, mem_ball_self hρ⟩
  refine ⟨min η ρ, lt_min hη hρ, (N7_1H.stepsOf q w).value (ovr q w z h t₀), fun t h1 => ?_, fun s h1 =>
    N43_2Fin.value_const hb hd' (mem_ball.2 (by rw [Real.dist_eq]; exact h1.trans_le (min_le_right _ _)))⟩
  have h2 : t ∈ ball t₀ η := mem_ball.2 (by rw [Real.dist_eq]; exact h1.trans_le (min_le_left _ _))
  have h3 := (hs h2).1
  have h4 : ∀ᶠ u in 𝓝 (t + cor q w z h), (arr q w z h).slitData.value u = (N7_1H.stepsOf q w).value (ovr q w z h t₀) := by
    have h5 : ∀ᶠ u in 𝓝 (t + cor q w z h), u - cor q w z h ∈ ball t₀ η :=
      (by fun_prop : Continuous fun u : ℝ => u - cor q w z h).continuousAt.eventually (isOpen_ball.mem_nhds (by
        show t + cor q w z h - cor q w z h ∈ ball t₀ η
        rwa [add_sub_cancel_right]))
    filter_upwards [h5] with u hu
    have h6 := slit_value S (hs hu).1
    rw [sub_add_cancel] at h6
    rw [h6, N43_2Fin.value_const hb hd' (hs hu).2]
  have hL := limL_eq (nhdsWithin_le_nhds h4)
  have hR := limR_eq (nhdsWithin_le_nhds h4)
  have hne : t ≠ 0 := by
    rintro rfl
    have h8 := cor_mem S
    rcases h3 with h3 | h3
    · rw [zero_add] at h3; exact absurd h8.1 (not_le.2 h3)
    · rw [zero_add] at h3; exact absurd h8.2 (not_le.2 h3)
  have hnm : t ∉ (contWord q w z h).marks := by
    show t ∉ ((arr q w z h).slitData.word q (cor q w z h) 0).marks
    rw [word_marks hv, not_or, not_not]
    exact ⟨hne, hL.trans hR.symm⟩
  refine ⟨h3, hne, hnm, ?_⟩
  show ((arr q w z h).slitData.word q (cor q w z h) 0).heights q t = _
  exact (word_heights hq.1 hv (cor q w z h) 0 (y := t) hnm).trans (by rw [hR, zero_mul, add_zero])

/-! ### The piece of the path -/

variable {L : Curve} {x p y : ℝ} {e : Side → ℝ}

theorem Fy_win (S : Slit L z x e p) {Υ Φ : ℂ → ℂ} {a : ℂ → ℝ} {x₀ δ c ε : ℝ} (hW : Win L y Υ Φ a x₀ δ c ε) {v : ℂ} (hv : v ∈ ball (x₀ : ℂ) δ)
    (h0 : 0 ≤ v.im) : Fy L y (pt v) = pt (Υ v) := by
  rw [hW.eq v hv h0]
  exact S.f_pt (show 0 ≤ (v + (y : ℂ)).im by simpa using h0)

/-- **A piece of the path along a curve gives a piece of its image.** -/
theorem run_piece (S : Slit L z x e p) {Υ Φ : ℂ → ℂ} {a : ℂ → ℝ} {x₀ δ c ε : ℝ} (hW : Win L y Υ Φ a x₀ δ c ε) {G M : Curve} (hG : G.Simple)
    (hGt : G.trace ⊆ closure half) (hC : (G.map (Fy L y)).Simple) {τ s u v : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (h1 : 0 ≤ u) (h2 : u < τ) (h3 : τ < v) (h4 : v ≤ 1)
    (he : (G.map (Fy L y)).run s = Fy L y (G.run τ)) (hR : N79_1Fed.Runs Υ x₀ δ G M u v) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < s ∧ s < b ∧ b ≤ 1 ∧ ((G.map (Fy L y)).part a b).subarc M := by
  have hFc : ContinuousOn (Fy L y) G.trace := (Fy_cont S y).mono hGt
  obtain ⟨κ, -, -, hm, hmap, hrun, hpart⟩ := N79_1Gwg.map_parts hFc
  have iu : u ∈ Icc (0:ℝ) 1 := ⟨h1, (h2.trans h3).le.trans h4⟩
  have iv : v ∈ Icc (0:ℝ) 1 := ⟨h1.trans (h2.trans h3).le, h4⟩
  have iτ : τ ∈ Icc (0:ℝ) 1 := ⟨h1.trans h2.le, h3.le.trans h4⟩
  have hκ : κ τ = s := hC (hmap iτ) ⟨hs.1.le, hs.2.le⟩ ((hrun τ iτ).trans he.symm)
  -- the clock does not stop on the piece
  have hst : ∀ t ∈ Icc u v, κ t = κ τ → t = τ := fun t ht e => by
    have it : t ∈ Icc (0:ℝ) 1 := ⟨h1.trans ht.1, ht.2.trans h4⟩
    have h5 : Fy L y (G.run t) = Fy L y (G.run τ) := by rw [← hrun t it, ← hrun τ iτ, e]
    obtain ⟨a, a1, a2, a3⟩ := hR.1 t ht
    obtain ⟨b, b1, b2, b3⟩ := hR.1 τ ⟨h2.le, h3.le⟩
    rw [a3, b3, Fy_win S hW a1 a2, Fy_win S hW b1 b2] at h5
    have h6 := hW.cht.inj a1 b1 (OnePoint.coe_injective h5)
    exact hG it iτ (by rw [a3, b3, h6])
  have huv := (h2.trans h3).le
  refine ⟨κ u, κ v, (hmap iu).1, ?_, ?_, (hmap iv).2, ?_⟩
  · rw [← hκ]
    exact lt_of_le_of_ne (hm iu iτ h2.le) fun e => h2.ne (hst u ⟨le_rfl, huv⟩ e)
  · rw [← hκ]
    exact lt_of_le_of_ne (hm iτ iv h3.le) fun e => h3.ne' (hst v ⟨huv, le_rfl⟩ e.symm)
  · rw [hpart u v h1 huv h4]
    have e1 : (G.part u v).map (Fy L y) = (G.part u v).map fun x => pt (Υ (value x)) := by
      refine N60_4Fin.map_congr fun p hp => ?_
      rw [N15_1.trace_part G h1 huv h4] at hp
      obtain ⟨t, ht, rfl⟩ := hp
      obtain ⟨a, a1, a2, a3⟩ := hR.1 t ht
      rw [a3, Fy_win S hW a1 a2]; rfl
    rw [e1]; exact hR.2

end IGBlueprint.Lib.N78_Mrl
