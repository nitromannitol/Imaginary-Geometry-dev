import IGBlueprint.Lib.N47_2FinSli
import IGBlueprint.Lib.N47_2FinWalStep
import IGBlueprint.Lib.N47_2FinPieDsc

/-!
# Node 59.1, Step 1: the boundary data of a candidate in common coordinates

`clean`: the same boundary heights with the genuine jumps only. `prof_value`: after the translation by the root the data of a
candidate are the data `w.outerSteps K` of the common outward half-plane, off finitely many points. `run_eq`: programs in data which
agree off finitely many points are the same. So the program of a candidate runs in the translated clean data (`path_clean`), and its
law is the law of these data (`law_clean`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N5_2Fin (limL limR)
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)

variable {b b' : Steps} {k K : ℝ}

/-- The same heights with the genuine jumps only. -/
def clean (b : Steps) : Steps := ⟨rightLim b.value, jumpSet b.value b.changes⟩

theorem clean_value (hb : b.valid) {y : ℝ} (hy : y ∉ b.changes) : (clean b).value y = b.value y :=
  (N5_2Fin.lim_eq_of_notMem hb hy).2

theorem of_sides {p : ℝ → Prop} {y : ℝ} (h0 : p y) (h1 : ∀ᶠ z in 𝓝[<] y, p z) (h2 : ∀ᶠ z in 𝓝[>] y, p z) : ∀ᶠ z in 𝓝 y, p z := by
  have h3 : ∀ᶠ z in 𝓝[≠] y, p z := by
    rw [← nhdsLT_sup_nhdsGT]; exact eventually_sup.2 ⟨h1, h2⟩
  rw [eventually_nhdsWithin_iff] at h3
  filter_upwards [h3] with z hz
  by_cases h : z = y
  · rw [h]; exact h0
  · exact hz h

theorem clean_valid (hb : b.valid) : (clean b).valid := by
  intro y hy
  have h0 : leftLim b.value y = rightLim b.value y := by
    by_contra h; exact hy ((N47_2Fin.Wal.mem_jump hb).2 h)
  refine of_sides (p := fun z => rightLim b.value z = rightLim b.value y) rfl ?_ ?_
  · filter_upwards [N5_2Fin.eventually_limL hb y] with z hz
    exact ((N5_2Fin.lim_eq_of_notMem hb hz.1).2.trans hz.2).trans h0
  · filter_upwards [N5_2Fin.eventually_limR hb y] with z hz
    exact (N5_2Fin.lim_eq_of_notMem hb hz.1).2.trans hz.2

/-- The heights are not constant around a genuine jump. -/
theorem clean_jump (hb : b.valid) {y c : ℝ} (hy : y ∈ (clean b).changes) : ¬ ∀ᶠ z in 𝓝[≠] y, (clean b).value z = c := by
  intro h
  rw [← nhdsLT_sup_nhdsGT, eventually_sup] at h
  refine (N47_2Fin.Wal.mem_jump hb).1 hy ?_
  have h1 : ∀ᶠ z in 𝓝[<] y, b.value z = c := by
    filter_upwards [h.1, N5_2Fin.eventually_limL hb y] with z h1 h2
    rw [← clean_value hb h2.1]; exact h1
  have h2 : ∀ᶠ z in 𝓝[>] y, b.value z = c := by
    filter_upwards [h.2, N5_2Fin.eventually_limR hb y] with z h1 h2
    rw [← clean_value hb h2.1]; exact h1
  exact (N5_2Fin.limL_eq h1).trans (N5_2Fin.limR_eq h2).symm

/-- The word depends on the heights off finitely many points. -/
theorem word_agree (hb : b.valid) (hb' : b'.valid) {S : Finset ℝ} (h : ∀ y ∉ S, b'.value y = b.value y) :
    b'.word k 0 0 = b.word k 0 0 := by
  have hL := InteractingSLE.Restart.leftLim_congr h
  have hR := InteractingSLE.Restart.rightLim_congr h
  have hJ : jumpSet b'.value b'.changes = jumpSet b.value b.changes := by
    ext y; rw [N47_2Fin.Wal.mem_jump hb, N47_2Fin.Wal.mem_jump hb', hL, hR]
  have hm : N8_1Fin.jmark k b'.value 0 = N8_1Fin.jmark k b.value 0 := by
    funext y; unfold N8_1Fin.jmark; rw [hL, hR]
  have e1 : (b'.word k 0 0).left = (b.word k 0 0).left := by
    rw [N8_1Fin.word_left, N8_1Fin.word_left, hJ, hL, hm]
  have e2 : (b'.word k 0 0).right = (b.word k 0 0).right := by
    rw [N8_1Fin.word_right, N8_1Fin.word_right, hJ, hR, hm]
  cases h2 : b'.word k 0 0
  cases h3 : b.word k 0 0
  rw [h2, h3] at e1 e2
  exact congrArg₂ Word.mk e1 e2

/-- **The same program.** -/
theorem stage_agree (hb : b.valid) (hb' : b'.valid) {S : Finset ℝ} (h : ∀ y ∉ S, b'.value y = b.value y) (u : BoundaryPlan)
    (g : HField) (n : ℕ) : Outward.atStage k b' u g n = Outward.atStage k b u g n := by
  have h1 : Outward.initial k b' g = Outward.initial k b g := by
    unfold Outward.initial SwitchState.start
    rw [word_agree hb hb' h]
  unfold Outward.atStage
  rw [h1]

theorem result_agree (hb : b.valid) (hb' : b'.valid) {S : Finset ℝ} (h : ∀ y ∉ S, b'.value y = b.value y) (u : BoundaryPlan)
    (g : HField) : Outward.result k b' u g = Outward.result k b u g := by
  have h1 : Outward.atStage k b' u g = Outward.atStage k b u g := funext (stage_agree hb hb' h u g)
  unfold Outward.result Outward.count
  rw [h1]

theorem off_finset (T : Finset ℝ) (x : ℝ) : ∀ᶠ z in 𝓝[≠] x, z ∉ T := by
  have h1 : ((T : Set ℝ) \ {x})ᶜ ∈ 𝓝 x := ((T.finite_toSet.subset sdiff_subset).isClosed).isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hz' h
  exact hz ⟨h, hz'⟩

theorem permits_agree (hb' : b'.valid) {S : Finset ℝ} (h : ∀ y ∉ S, b'.value y = b.value y) {u : BoundaryPlan}
    (ha : b.permits k u) : b'.permits k u := by
  intro i hi s x hx hm
  have h1 : ∀ᶠ z in 𝓝 x, b'.value z = b'.value x := hb' x hm
  have h2 : ∀ᶠ z in 𝓝 x, z ∈ s.ray := by
    have : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
    exact this.mem_nhds hx
  have h3 : ∀ᶠ z in 𝓝[≠] x, z ∉ (S ∪ b.changes : Finset ℝ) := off_finset _ x
  have : (𝓝[≠] x).NeBot := inferInstance
  obtain ⟨z, h4, h5, h6⟩ := (h1.filter_mono nhdsWithin_le_nhds |>.and ((h2.filter_mono nhdsWithin_le_nhds).and h3)).exists
  rw [Finset.mem_union, not_or] at h6
  have h7 := ha i hi s z h5 h6.2
  unfold Steps.reading at h7 ⊢
  rwa [← h4, h z h6.1]

variable {w : Word} {d : Candidate}

/-- **The data of a candidate in common coordinates.** -/
theorem prof_value (hK : 0 < K) (hw : w.ordered) (h1 : d.e ∈ frontier half) (h2 : d.e ≠ pt 0) :
    ∃ S : Finset ℝ, ∀ y ∉ S, ((clean (w.outerSteps K)).moved (N47_2Fin.Pie.root d)).value y =
      ((d.profile K w).moved d.x).value y := by
  have h0 : ∃ S : Finset ℝ, ∀ y ∉ S, (w.outerSteps K).value (y + N47_2Fin.Pie.root d) = (d.profile K w).value (y + d.x) := by
    unfold Candidate.profile N47_2Fin.Pie.root
    by_cases he : d.e = pole
    · simp only [ite_eq_left he]
      exact ⟨∅, fun y _ => trivial⟩
    · simp only [ite_eq_right he]
      obtain ⟨S, hS, h3⟩ := N47_2Fin.retarget_out hK hw (N47_2Fin.target_ne h1 h2 he)
      refine ⟨hS.toFinset.image fun z => z - d.x, fun y hy => ?_⟩
      have h4 : y + d.x ∉ S := fun h => hy (Finset.mem_image.2 ⟨_, hS.mem_toFinset.2 h, by ring⟩)
      have h5 := h3 _ h4
      have h6 : (N19_1Cor.pastS K w (-(value d.e).re)).value (y + d.x) =
          (N19_1Cor.outS K w).value (y + d.x + (-(value d.e).re)⁻¹) := rfl
      rw [← h5, h6, N47_2Fin.outS_eq, inv_neg]
      congr 1; ring
  obtain ⟨S, h0⟩ := h0
  refine ⟨S ∪ (w.outerSteps K).changes.image fun z => z - N47_2Fin.Pie.root d, fun y hy => ?_⟩
  rw [Finset.mem_union, not_or] at hy
  refine (clean_value (N47_2Fin.outerSteps_valid K w) (y := y + N47_2Fin.Pie.root d) fun h => ?_).trans (h0 y hy.1)
  exact hy.2 (Finset.mem_image.2 ⟨_, h, by ring⟩)

end IGBlueprint.Lib.N59_1Fin
