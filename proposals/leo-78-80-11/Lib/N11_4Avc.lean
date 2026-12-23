import IGBlueprint.Lib.N11_4AvcBnk
import IGBlueprint.Lib.N11_4CupPart

/-!
# Node 11.4, `ChartStepA`: the chart of the domain left by the key

The chart is `exists_chart`, rescaled so that the right mark is at `1`. Its marks and the banks of the slit are `Ctx.marks` and `Ctx.bank`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Avc

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
open IGBlueprint.Lib.N11_4FrC (line_cl line_off turn_ne line_turn turn_cl)

/-- The word: one mark on each side. -/
def wd (r b : Side → ℝ) : Word := ⟨[(Side.left.sign * b .left, r .left)], [(Side.right.sign * b .right, r .right)]⟩

theorem wd_ready {r b : Side → ℝ} (hb : ∀ s, 0 < b s) : (wd r b).ready := by
  have h1 := hb .left
  have h2 := hb .right
  refine ready_of_cum0 ?_ fun s => ?_
  · refine ⟨fun i j h => ?_, fun i => ?_, fun i j h => ?_, fun i => ?_⟩
    · change Fin 1 at i j
      obtain rfl := Subsingleton.elim i j
      exact le_rfl
    · change Fin 1 at i
      fin_cases i; simp [wd, Word.xL, Side.sign]; linarith
    · change Fin 1 at i j
      obtain rfl := Subsingleton.elim i j
      exact le_rfl
    · change Fin 1 at i
      fin_cases i; simp [wd, Word.xR, Side.sign]; linarith
  · rw [cum_eq]
    have h3 : ¬ |b .left| ≤ 0 := by rw [abs_of_pos h1]; exact not_le.2 h1
    have h4 : ¬ |b .right| ≤ 0 := by rw [abs_of_pos h2]; exact not_le.2 h2
    cases s
    · simp [wd, Word.atSide, Side.select, Side.sign, h1.ne']
    · simp [wd, Word.atSide, Side.select, Side.sign, h2.ne']

/-- **A3, the chart of the domain left by the key.** -/
theorem chartStepA : ChartStepA := by
  intro J hJ r hr k hk D
  obtain ⟨f₀, X₀⟩ := exists_chart hk D
  obtain ⟨b₀, hb₀⟩ := X₀.marks
  have X := X₀.scale (hb₀ .right).1
  set f := f₀ ∘ dilation (b₀ .right) with hf
  obtain ⟨b, hb⟩ := X.marks
  have hb1 : b .right = 1 := by
    have e1 : f (realPt (Side.right.sign * 1)) = corner J (arriveSide J.e .right) := by
      rw [← (hb₀ .right).2.1]
      show f₀ (dilation (b₀ .right) (pt ((Side.right.sign * 1 : ℝ) : ℂ))) = f₀ (pt ((Side.right.sign * b₀ .right : ℝ) : ℂ))
      congr 1
      show pt _ = pt _
      congr 1
      push_cast
      ring
    have h1 : realPt (Side.right.sign * b .right) = realPt (Side.right.sign * 1) :=
      X.once (X.im_out (line_cl _) (line_off _) |> fun h => by rwa [e1] at h) (D.corner _) (line_cl _) (line_cl _) e1 (hb .right).2.1
    have h2 : Side.right.sign * b .right = Side.right.sign * 1 := by exact_mod_cast OnePoint.coe_injective h1
    have h3 : Side.right.sign ≠ 0 := by simp [Side.sign]
    exact mul_left_cancel₀ h3 h2
  choose ℓ l0 l1 l2 l3 using fun s => X.bank s (hb s).1 (hb s).2.1 (hb s).2.2.2
  have hreg : f '' half = (acut J k)ᶜ := X.chart.1.1.2.2.1.image_eq
  exact ⟨⟨wd r b, f⟩, b, ℓ,
    { good := ⟨wd_ready fun s => (hb s).1, by show Extended f half (f '' half); rw [hreg]; exact X.chart.1, by
        show f '' half ⊆ half
        rw [hreg]; exact fun p hp => (mem_dom.1 hp).1⟩
      region := hreg
      launch := X.chart.2.1
      goal := X.chart.2.2.trans (congrArg (fun e => End.turn e (pt 0)) (hJ.models.midBox J.i).side).symm
      word := fun s => by cases s <;> rfl
      unit := hb1
      short := fun s => ⟨l0 s, l1 s⟩
      mark := fun s => (hb s).2.1
      outer := fun s => (hb s).2.2.1
      middle := l2
      bank := l3
      inj := fun u hu v hv h1 h2 e => by
        by_cases hK : f u ∈ acut J k
        · obtain ⟨t, ht, e'⟩ := line_form (X.im_cl hu) (fun h => mem_dom.2 ⟨h, h1, h2⟩ hK) h1
          exact X.once_line ht.le hu hv e' (e.trans e')
        · exact X.once_dom hu hv hK e
      tip := fun v hv e => X.once (Or.inr (start_mem _)) D.tip (line_cl 0 |> fun h => by simpa [realPt] using h) hv X.chart.2.1 e }⟩

end Lib.N11_4Avc
end IGBlueprint
