import IGBlueprint.Lib.N72_8FinTwkStp
import IGBlueprint.Lib.N72_8FinTsrDefs
import IGBlueprint.Lib.N72_8FinTlaLow
import IGBlueprint.Lib.N72_7FinAcnFull
import IGBlueprint.Lib.N27_3K8Ref
import IGBlueprint.Lib.N21_2Anchor

/-!
# Node 72.8, `WalkStep`: the walks of the step data

`wd k C l`: the word of the data `sts C l`. `dta k s C l`: the data for the walk of the angle of the side `s`. `good_ae`: almost every field of the word gives a walk in the tests which is
the path of a sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Twk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N65_1Fin (lam_pos)
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N72_7Fin.Acn (first_chord tw_law)
open IGBlueprint.Lib.N72_8Fin.Lnr (pl pl_valid)
open IGBlueprint.Lib.N72_8Fin.Tsn (FullS StS)

variable {k : ℝ} {s : Side} {C : Finset ℝ} {l : List ℝ}

def wd (k : ℝ) (C : Finset ℝ) (l : List ℝ) : Word := (sts C l).word k 0 0

def dta (k : ℝ) (s : Side) (C : Finset ℝ) (l : List ℝ) : Steps := (sts C l).withHeight (-(s.θ * chi k))

theorem tw_dta : N72_7Fin.Acn.tw k s.θ (dta k s C l) = sts C l := by
  show (⟨fun x => (sts C l).value x + -(s.θ * chi k) + s.θ * chi k, C⟩ : Steps) = ⟨(sts C l).value, C⟩
  congr 1; funext x; ring

theorem dta_valid : (dta k s C l).valid := fun x hx => (sts_valid C l x hx).mono fun _ hz => congrArg (· + -(s.θ * chi k)) hz

theorem wd_marks {x : ℝ} (h0 : x ≠ 0) (hx : x ∉ C) : x ∉ (wd k C l).marks := fun h => by
  rcases (N5_2Fin.word_marks (sts_valid C l) k 0 0 x).1 h with h | h
  · exact h0 h
  · have h1 : x + 0 ∉ (sts C l).changes := by rw [add_zero]; exact hx
    exact h ((N5_2Fin.lim_eq_of_notMem (sts_valid C l) h1).1.trans (N5_2Fin.lim_eq_of_notMem (sts_valid C l) h1).2.symm)

theorem wd_heights (hk : 0 < k) {x : ℝ} (h0 : x ≠ 0) (hx : x ∉ C) : (wd k C l).heights k x = (sts C l).value x := by
  have := N5_2Fin.heights_value hk (sts_valid C l) 0 0 h0 (by rw [add_zero]; exact hx)
  rw [zero_mul, add_zero, add_zero] at this; exact this

/-- The heights allow a path which lives forever. -/
def Low (k : ℝ) (C : Finset ℝ) (l : List ℝ) : Prop := (0 : ℝ) ∈ C ∧ ∀ x ∉ C, (x < 0 → (sts C l).value x < lam k) ∧ (0 < x → -lam k < (sts C l).value x)

theorem wd_legal (hk : 0 < k) (h : Low k C l) : (wd k C l).legal := by
  have hl := lam_pos hk
  refine ⟨N5_2.word_ordered _ _ _ _, fun s r hr => ?_⟩
  cases s
  · have h1 := N5_2Fin.cum_left_lim hk (sts_valid C l) 0 0 hr
    obtain ⟨z, hz1, hz2⟩ := ((N5_2Fin.eventually_limL (sts_valid C l) (-r + 0)).and self_mem_nhdsWithin).exists
    have hz0 : z < 0 := lt_of_lt_of_le hz2 (by linarith)
    rw [zero_mul, add_zero, ← hz1.2] at h1
    have h3 : -lam k * (1 + (wd k C l).cum .left r) < lam k := by rw [show (wd k C l).cum .left r = ((sts C l).word k 0 0).cum .left r from rfl, h1]; exact (h.2 z hz1.1).1 hz0
    nlinarith
  · have h1 := N5_2Fin.cum_right_lim hk (sts_valid C l) 0 0 hr
    obtain ⟨z, hz1, hz2⟩ := ((N5_2Fin.eventually_limR (sts_valid C l) (r + 0)).and self_mem_nhdsWithin).exists
    have hz0 : 0 < z := lt_of_le_of_lt (by linarith) hz2
    rw [zero_mul, add_zero, ← hz1.2] at h1
    have h3 : -lam k < lam k * (1 + (wd k C l).cum .right r) := by rw [show (wd k C l).cum .right r = ((sts C l).word k 0 0).cum .right r from rfl, h1]; exact (h.2 z hz1.1).2 hz0
    nlinarith

/-- **The weights at the root are zero** if the heights near it are `∓λ`. -/
theorem wd_opening (hk : 0 < k) (h1 : ∀ᶠ x in 𝓝[<] (0 : ℝ), (sts C l).value x = -lam k) (h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), (sts C l).value x = lam k) :
    openingWord (wd k C l) = Word.adjacent 0 0 := by
  have hl := lam_pos hk
  have e1 := N5_2Fin.cum_left_lim hk (sts_valid C l) 0 0 le_rfl
  have e2 := N5_2Fin.cum_right_lim hk (sts_valid C l) 0 0 le_rfl
  rw [show (-0 + 0 : ℝ) = 0 by ring, N5_2Fin.limL_eq h1, zero_mul, add_zero] at e1
  rw [show (0 + 0 : ℝ) = 0 by ring, N5_2Fin.limR_eq h2, zero_mul, add_zero] at e2
  have c1 : (wd k C l).cum .left 0 = 0 := by
    have : lam k * (wd k C l).cum .left 0 = 0 := by unfold wd; linarith [mul_add (lam k) 1 (((sts C l).word k 0 0).cum .left 0)]
    exact (mul_eq_zero.1 this).resolve_left hl.ne'
  have c2 : (wd k C l).cum .right 0 = 0 := by
    have : lam k * (wd k C l).cum .right 0 = 0 := by unfold wd; linarith [mul_add (lam k) 1 (((sts C l).word k 0 0).cum .right 0)]
    exact (mul_eq_zero.1 this).resolve_left hl.ne'
  unfold openingWord; rw [c1, c2]

theorem dta_reading (hk : 0 < k) (h : Low k C l) (s' : Side) {x : ℝ} (hx : x ∈ s'.ray) (hC : x ∉ C) : -2 < (dta k s C l).reading k s.θ s' x := by
  have hl := lam_pos hk
  have e : (dta k s C l).value x + s.θ * chi k = (sts C l).value x := by
    show (sts C l).value x + -(s.θ * chi k) + s.θ * chi k = _; ring
  unfold Steps.reading
  rw [e]
  cases s'
  · have h0 : x < 0 := by have h2 : 0 < Side.left.sign * x := hx; simp only [Side.sign] at h2; linarith
    have h1 : (sts C l).value x / lam k < 1 := (div_lt_one hl).2 ((h.2 x hC).1 h0)
    have h2 : (Side.left.sign : ℝ) * (sts C l).value x / lam k = -((sts C l).value x / lam k) := by simp only [Side.sign]; ring
    rw [h2]; linarith
  · have h0 : 0 < x := by have h2 : 0 < Side.right.sign * x := hx; simp only [Side.sign] at h2; linarith
    have h1 : -1 < (sts C l).value x / lam k := by rw [lt_div_iff₀ hl]; linarith [(h.2 x hC).2 h0]
    have h2 : (Side.right.sign : ℝ) * (sts C l).value x / lam k = (sts C l).value x / lam k := by simp only [Side.sign]; ring
    rw [h2]; linarith

theorem dta_permits (hk : flowing k) (h : Low k C l) : (dta k s C l).permits k (pl s) := by
  intro i hi s' x hx hC
  obtain rfl := List.mem_singleton.1 hi
  have h1 := dta_reading (s := s) hk.1 h s' hx hC
  have := hk.2
  show avoid k - 2 < (dta k s C l).reading k s.θ s' x
  unfold avoid; linarith

/-- **A good field of the word.** -/
structure Good (k : ℝ) (s : Side) (E : Set StS) (S' : WalkTests) (C : Finset ℝ) (l : List ℝ) (G : HField) : Prop where
  test : G ∈ S' (dta k s C l) (pl s)
  simple : (Outward.result k (dta k s C l) (pl s) G).state.past.Simple
  chord : halfChord (Outward.result k (dta k s C l) (pl s) G).state.past
  sam : ∃ Y : Stage, (wd k C l, (Y, shift G (s.θ * chi k))) ∈ E ∧ Y.path = (Outward.result k (dta k s C l) (pl s) G).state.past

theorem good_ae (hk : flowing k) (s : Side) {E : Set StS} (hE : FullS k E) {S' : WalkTests} (hS : Full k S') (h : Low k C l) :
    ∀ᵐ h' ∂(wd k C l).field k, ∃ G, Good k s E S' C l G ∧ shift G (s.θ * chi k) = h' := by
  have hb := dta_valid (k := k) (s := s) (C := C) (l := l)
  have hp := dta_permits (s := s) hk h
  have hsm : Measurable fun g : HField => shift g (s.θ * chi k) := N25_2.measurable_add_fld _
  have hsm' : Measurable fun g : HField => shift g (-(s.θ * chi k)) := N25_2.measurable_add_fld _
  have hw := wd_legal hk.1 h
  have e : (N72_7Fin.Acn.tw k s.θ (dta k s C l)).word k 0 0 = wd k C l := by rw [tw_dta]; rfl
  have a1 := first_chord (θ := s.θ) (s := s) hk hb pl_valid hp (fun s' => by
      have h1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), s'.sign * z ∉ C := by
        have h2 : ((fun z : ℝ => s'.sign * z) ⁻¹' (C : Set ℝ)).Finite := C.finite_toSet.preimage fun a _ b _ e => mul_left_cancel₀ (N7_3Fin.sign_ne s') e
        filter_upwards [N8_2Fin.ne_of_finite h2 0] with z hz using hz
      filter_upwards [self_mem_nhdsWithin, h1] with z hz hC
      have hz' : 0 < z := hz
      exact dta_reading hk.1 h s' (by cases s' <;> simp [Side.ray, Side.sign, hz']) hC) (by rw [e]; exact hw)
  have hlaw := tw_law (θ := s.θ) hb hk.1
  rw [e] at a1 hlaw
  have a2 : ∀ᵐ G ∂(dta k s C l).law, (wd k C l, (graphPath k (wd k C l) (shift G (s.θ * chi k)), shift G (s.θ * chi k))) ∈ Tsn.Tla.Smp E k := by
    have h1 := Tsn.Tla.sample_ae ⟨hk.1, hk.2.le⟩ hE hw (N69_4Fin.path_graph hk.1 hw.1 (P := (wd k C l).field k) (F := id) ⟨aemeasurable_id, Measure.map_id⟩)
    rw [← hlaw] at h1
    exact ae_of_ae_map hsm.aemeasurable h1
  have a3 : ∀ᵐ G ∂(dta k s C l).law, Good k s E S' C l G := by
    filter_upwards [a1, a2, hS _ _ hb pl_valid hp] with G ⟨b1, b2, b3⟩ b4 b5
    exact ⟨b5, b2, b3, _, b4.1, (Tsn.Tla.smp_path b4).trans b1.symm⟩
  obtain ⟨D, hD, hDm, hDG⟩ := a3.exists_measurable_mem
  have back : ∀ g : HField, shift (shift g (s.θ * chi k)) (-(s.θ * chi k)) = g := fun g => by
    rw [N27_3K8.shift_shift, add_neg_cancel]; exact N21_2.shift_zero_window g
  have forth : ∀ g : HField, shift (shift g (-(s.θ * chi k))) (s.θ * chi k) = g := fun g => by
    rw [N27_3K8.shift_shift, neg_add_cancel]; exact N21_2.shift_zero_window g
  have a4 : ∀ᵐ h' ∂(wd k C l).field k, shift h' (-(s.θ * chi k)) ∈ D := by
    rw [← hlaw, ae_map_iff hsm.aemeasurable (hsm' hDm)]
    filter_upwards [hD] with G hG
    rw [back]; exact hG
  filter_upwards [a4] with h' hh
  exact ⟨_, hDG _ hh, forth h'⟩

end IGBlueprint.Lib.N72_8Fin.Twk
