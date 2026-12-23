import IGBlueprint.Lib.N67_1FinOpn
import IGBlueprint.Lib.N61_3FinRed
import IGBlueprint.Lib.N59_1FinTrn

/-!
# Node 65.4: two fields which agree in an open set

`Same O g h`: the fields agree in the part of `O` in the half-plane. `read_same`: heights at a real point of `O`. `twin_field`, `twin_open`: the comparison of
59.1 of two charts with a common piece, when each chart has its own field and the fields agree close to the landing point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N59_2Fin (LocalRead isOpen_uh points_half)
open IGBlueprint.Lib.N62_8Fin (Reads)

variable {O O' : Set ℂ} {g h : HField} {V : Window} {f : ℂ → ℂ} {a θ : ℂ → ℝ}

/-- The fields agree in the part of `O` in the half-plane. -/
def Same (O : Set ℂ) (g h : HField) : Prop := restrictField (win (H ∩ O)) g = restrictField (win (H ∩ O)) h

theorem Same.symm (h1 : Same O g h) : Same O h g := Eq.symm h1

theorem Same.mono (h1 : Same O g h) (hO : IsOpen O) (hO' : IsOpen O') (hs : O' ⊆ O) : Same O' g h := by
  have h2 : win (H ∩ O') ≤ win (H ∩ O) := fun z hz => by
    have h3 : z ∈ points (win (H ∩ O')) := hz
    show z ∈ points (win (H ∩ O))
    rw [N61_3Fin.pts hO'] at h3; rw [N61_3Fin.pts hO]; exact ⟨h3.1, hs h3.2⟩
  unfold Same
  rw [← N28_2Fin.restrict_restrict h2 (N61_3Fin.win_sub hO) g, ← N28_2Fin.restrict_restrict h2 (N61_3Fin.win_sub hO) h, show restrictField (win (H ∩ O)) g = _ from h1]

theorem Same.pull (h1 : Same O g h) (hO : IsOpen O) (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (H ∩ O)) (ha : ContinuousOn a (points V)) : pullAdd V f a g = pullAdd V f a h := by
  have hm' : MapsTo f (points V) (points (win (H ∩ O))) := by rw [N61_3Fin.pts hO]; exact hm
  rw [← N25_6Fin.pullAdd_restr hd hi hm' (N61_3Fin.win_sub hO) ha g, ← N25_6Fin.pullAdd_restr hd hi hm' (N61_3Fin.win_sub hO) ha h,
    show restrictField (win (H ∩ O)) g = _ from h1]

theorem Same.shift (h1 : Same O g h) (hO : IsOpen O) (c : ℝ) : Same O (shift g c) (shift h c) := by
  unfold Same
  rw [N14_1.restrictField_shift_H (N61_3Fin.win_sub hO), N14_1.restrictField_shift_H (N61_3Fin.win_sub hO), show restrictField (win (H ∩ O)) g = _ from h1]

/-- **The height at a real point depends on the field near this point.** -/
theorem read_same (h1 : Same O g h) (hO : IsOpen O) (hf : Plate f θ) {x ε χ : ℝ} {b : Side → ℝ} (hε : 0 < ε) (hx : f x ∈ O) (R : LocalRead f θ x ε χ g b) :
    ∃ ε' > 0, LocalRead f θ x ε' χ h b := by
  have h2 : ∀ᶠ z in 𝓝[H] (x : ℂ), f z ∈ O := (tendsto_real hf x).eventually (hO.mem_nhds hx)
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
  have h4 : 0 < min ε δ := lt_min hε hδ
  obtain ⟨r1, r2, r3, r4⟩ := R.shrink (min_le_left ε δ)
  refine ⟨min ε δ, h4, r1, r2, r3, fun s => ?_⟩
  have hUp := points_half x (min ε δ)
  have e : coordField (win (ball (x : ℂ) (min ε δ) ∩ H)) f θ χ h = coordField (win (ball (x : ℂ) (min ε δ) ∩ H)) f θ χ g := by
    unfold coordField
    refine h1.symm.pull hO ?_ r1 (fun z hz => ⟨r2 hz, ?_⟩) (continuousOn_const.mul r3.1)
    · exact hf.hol.mono (by rw [hUp]; exact inter_subset_right)
    · rw [hUp] at hz; exact h3 ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
  rw [e]; exact r4 s

/-- A height for a shifted field. -/
theorem read_unshift (hf : Plate f θ) {x ε χ c v : ℝ} (R : LocalRead f θ x ε χ (shift g c) fun _ => v) : LocalRead f θ x ε χ g fun _ => v - c := by
  obtain ⟨r1, r2, r3, r4⟩ := R
  refine ⟨r1, r2, r3, fun s => ?_⟩
  have hUp := points_half x ε
  have e : coordField (win (ball (x : ℂ) ε ∩ H)) f θ χ g = shift (coordField (win (ball (x : ℂ) ε ∩ H)) f θ χ (shift g c)) (-c) := by
    have e1 : coordField (win (ball (x : ℂ) ε ∩ H)) f θ χ (shift g c) = shift (coordField (win (ball (x : ℂ) ε ∩ H)) f θ χ g) c :=
      N21_2.pullAdd_shift_window (U := hWin) (hf.hol.mono (by rw [hUp]; exact inter_subset_right)) r1 r2 (continuousOn_const.mul r3.1) g c
    rw [e1, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
  rw [e]; exact N62_8Fin.bv_shift (r4 s)

/-! ### Two charts -/

variable {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ} {U : Set ℂ} {gA gB : HField}

/-- **The field in two charts.** -/
theorem twin_field (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over fA fB U) (hO : IsOpen O) (hs : Same O gA gB) (hUO : ∀ z ∈ U, z ∈ H → fA z ∈ O) (σ : ℝ) :
    restrictField (upWin hU.isOpen) (coordField hWin fA θA σ gA) =
      coordField (upWin hU.isOpen) (trans fA fB) (fun z => θA z - θB (trans fA fB z)) σ (coordField hWin fB θB σ gB) := by
  rw [← trans_field hA hB hU σ gB]
  have hle : upWin hU.isOpen ≤ hWin := fun z hz => hz.2
  have e : ∀ G : HField, restrictField (upWin hU.isOpen) (coordField hWin fA θA σ G) = pullAdd (upWin hU.isOpen) fA (fun z => -σ * θA z) G := fun G =>
    N21_2.restrictField_pullAdd (U := hWin) hle hA.hol hA.inj hA.up (continuousOn_const.mul hA.lift.1) G
  rw [e, e]
  exact hs.pull hO (hA.hol.mono fun z hz => hz.2) (hA.inj.mono fun z hz => hz.2) (fun z hz => ⟨hA.up hz.2, hUO z hz.1 hz.2⟩)
    ((continuousOn_const.mul hA.lift.1).mono fun z hz => hz.2)

/-- **The weights at the tips.** -/
theorem twin_open (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over fA fB U) (h0 : (0 : ℂ) ∈ U) (ht : trans fA fB 0 = 0)
    (hG : ∀ V : Set ℂ, IsOpen V → (0 : ℂ) ∈ V → ∃ p : ℝ, (p : ℂ) ∈ V ∧ Tendsto (fun z => θA z - θB (trans fA fB z)) (𝓝[H] (p : ℂ)) (𝓝 0))
    (hO : IsOpen O) (hs : Same O gA gB) (hUO : ∀ z ∈ U, z ∈ H → fA z ∈ O) {k : ℝ} (hk : 0 < k) {w₁ w₂ : Word}
    (h₁ : Reads k w₁ (coordField hWin fA θA (chi k) gA)) (h₂ : Reads k w₂ (coordField hWin fB θB (chi k) gB)) :
    N62_4.openingWord w₁ = N62_4.openingWord w₂ :=
  N67_1Fin.opening_cross hk hU.isOpen h0 (trans_diff hA hB hU) ht (by
      have h1 := trans_deriv hA hB hU (x := 0) (by rwa [Complex.ofReal_zero])
      rw [Complex.ofReal_zero] at h1
      exact (Complex.lt_def.1 h1).1) (fun z hz => trans_conj hA hB hU hz) hU.symm (fun z hz hz' => trans_mem hU hz hz') (trans_inj hA hB hU)
    (trans_lift hA hB hU) hG h₁ h₂ (twin_field hA hB hU hO hs hUO (chi k))

end IGBlueprint.Lib.N65_4Fin
