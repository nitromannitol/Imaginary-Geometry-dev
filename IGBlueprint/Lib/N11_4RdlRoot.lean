import IGBlueprint.Lib.N11_4RdlPos
import IGBlueprint.Lib.N11_4RdlMeas
import IGBlueprint.Lib.N11_4Rdd2Five

/-! # Node 11.4: `LivePart`, and `RedrawFor`, from the four parts on `liveS`

`livePart_of_four`: the four parts on the walks with the record of a live walk give `LivePart`.
`redrawForK_of_four`: so `RedrawFor AdmUsedK` needs these four parts and nothing else. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rdl
open IGBlueprint IGBlueprint.Lib IGBlueprint.R11w IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2

variable {Adm : Profile → ℝ → Scheme → Prop} {k : ℝ} {p : Profile}

/-- **`LivePart` from the four parts on `liveS`.** -/
theorem livePart_of_four (hAdm : ∀ {p L A}, Adm p L A → Root11_4R.Admissible p L A) (hk : ordinary k) (hp : p.valid)
    (h₁ : DepPartS Adm k p) (h₂ : MidPartS Adm k p) (h₃ : ArrPartS Adm k p) (h₄ : JoinPartS Adm k p) : LivePart Adm k p := by
  filter_upwards [h₁, h₂, h₃, h₄, eventually_gt_atTop (0:ℝ)] with L g₁ g₂ g₃ g₄ hL
  intro A hA
  obtain ⟨ι, _, J₀, J₁, hB, htie⟩ := exists_tied hL (hAdm hA)
  choose M₁ m₁ Q₁ p₁ H₁ _ using fun x => g₁ A hA (J₀ x) (J₁ x) (hB x)
  choose M₂ m₂ Q₂ p₂ H₂ _ using fun x => g₂ A hA (J₀ x) (J₁ x) (hB x)
  choose M₃ m₃ Q₃ p₃ H₃ _ using fun x => g₃ A hA (J₀ x) (J₁ x) (hB x)
  choose m₄ R₄ Q₄ H₄ using fun x => g₄ A hA (J₀ x) (J₁ x) (hB x)
  refine ⟨∑ x, (|m₁ x| + |m₂ x| + |m₃ x| + |m₄ x|), fun C hC D hD hcl => ?_⟩
  refine exists_V hk hp (hAdm hA).1 C fun w hw => ?_
  have hne : (C.mTest L D true false).Nonempty := by
    obtain ⟨w', hw', -⟩ := hw.2
    by_contra hn
    exact hw'.2 (by rw [not_nonempty_iff_eq_empty.1 hn, measure_empty])
  obtain ⟨x, D₀, D₁, T⟩ := htie C hC D hcl hne
  have h := Finset.single_le_sum (f := fun x => |m₁ x| + |m₂ x| + |m₃ x| + |m₄ x|)
    (fun y _ => by positivity) (Finset.mem_univ x)
  have := le_abs_self (m₁ x); have := le_abs_self (m₂ x); have := le_abs_self (m₃ x); have := le_abs_self (m₄ x)
  have := abs_nonneg (m₁ x); have := abs_nonneg (m₂ x); have := abs_nonneg (m₃ x); have := abs_nonneg (m₄ x)
  have hv : (box₀ (J₀ x)).box.valid := by
    have e : (box₀ (J₀ x)).box = ((J₀ x).A.mid (J₀ x).i).B := ((hB x).ends.ok₀.models.midBox (J₀ x).i).box
    rw [e]
    exact ((hB x).ends.ok₀.valid.1 (J₀ x).i).1
  exact live_of_parts hv (p₁ x) (p₃ x) (H₁ x C D D₀ D₁ (by linarith) T) (H₂ x C D D₀ D₁ (by linarith) T)
    (H₃ x C D D₀ D₁ (by linarith) T) (H₄ x C D D₀ D₁ (by linarith) T).1 hw

/-- **`RedrawFor` from the four parts on `liveS`**, for any condition on the labels which contains `Admissible`. -/
theorem redrawFor_of_four (hAdm : ∀ {p L A}, Adm p L A → Root11_4R.Admissible p L A)
    (h₁ : ∀ k p, ordinary k → p.valid → p.one = none → DepPartS Adm k p)
    (h₂ : ∀ k p, ordinary k → p.valid → p.one = none → MidPartS Adm k p)
    (h₃ : ∀ k p, ordinary k → p.valid → p.one = none → ArrPartS Adm k p)
    (h₄ : ∀ k p, ordinary k → p.valid → p.one = none → JoinPartS Adm k p) : Jn.RedrawFor Adm :=
  redrawFor_of_open hAdm (fun k p a b c => (h₁ k p a b c).dep) (fun k p a b c => (h₂ k p a b c).mid)
    (fun k p a b c => (h₃ k p a b c).arr) (fun k p a b c => (h₄ k p a b c).join)
    fun k p a b c => livePart_of_four hAdm a b (h₁ k p a b c) (h₂ k p a b c) (h₃ k p a b c) (h₄ k p a b c)

/-- The four parts for the labels which satisfy `Kept`. -/
theorem redrawForK_of_four
    (h₁ : ∀ k p, ordinary k → p.valid → p.one = none → DepPartS N11_4Gek.AdmUsedK k p)
    (h₂ : ∀ k p, ordinary k → p.valid → p.one = none → MidPartS N11_4Gek.AdmUsedK k p)
    (h₃ : ∀ k p, ordinary k → p.valid → p.one = none → ArrPartS N11_4Gek.AdmUsedK k p)
    (h₄ : ∀ k p, ordinary k → p.valid → p.one = none → JoinPartS N11_4Gek.AdmUsedK k p) : Jn.RedrawFor N11_4Gek.AdmUsedK :=
  redrawFor_of_four (fun h => h.used.1.redraw) h₁ h₂ h₃ h₄

end IGBlueprint.Lib.N11_4Rdl
