import IGBlueprint.Lib.N11_4LrcRdr

/-! # Node 11.4: `LivePart` and `RedrawFor` from the four parts on `liveS`, the middle for junctions with room only

`livePart_of_fourL`, `redrawFor_of_fourL` are those of `N11_4RdlRoot` with `MidPartSL` for `MidPartS`.
The proofs are the same as there; copy made by a script. -/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Lrc
open IGBlueprint IGBlueprint.Lib IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl

variable {Adm : Profile → ℝ → Scheme → Prop} {k : ℝ} {p : Profile}

/-- **`LivePart` from the four parts on `liveS`.** -/
theorem livePart_of_fourL (hAdm : ∀ {p L A}, Adm p L A → Root11_4R.Admissible p L A) 
    (hR : ∀ {p L A}, Adm p L A → ∀ e, Roomed (A e) p e L)
    (hk : ordinary k) (hp : p.valid) (h₁ : DepPartS Adm k p) (h₂ : MidPartSL Adm k p) (h₃ : ArrPartS Adm k p) (h₄ : JoinPartS Adm k p) : LivePart Adm k p := by
  filter_upwards [h₁, h₂, h₃, h₄, eventually_gt_atTop (0:ℝ)] with L g₁ g₂ g₃ g₄ hL
  intro A hA
  obtain ⟨ι, _, J₀, J₁, hB, hRm, htie⟩ := exists_tiedL hL (hAdm hA) (hR hA)
  choose M₁ m₁ Q₁ p₁ H₁ _ using fun x => g₁ A hA (J₀ x) (J₁ x) (hB x)
  choose M₂ m₂ Q₂ p₂ H₂ _ using fun x => g₂ A hA (J₀ x) (J₁ x) (hB x) (hRm x).1 (hRm x).2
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
theorem redrawFor_of_fourL (hAdm : ∀ {p L A}, Adm p L A → Root11_4R.Admissible p L A)
    (hR : ∀ {p L A}, Adm p L A → ∀ e, Roomed (A e) p e L)
    (h₁ : ∀ k p, ordinary k → p.valid → p.one = none → DepPartS Adm k p)
    (h₂ : ∀ k p, ordinary k → p.valid → p.one = none → MidPartSL Adm k p)
    (h₃ : ∀ k p, ordinary k → p.valid → p.one = none → ArrPartS Adm k p)
    (h₄ : ∀ k p, ordinary k → p.valid → p.one = none → JoinPartS Adm k p) : Jn.RedrawFor Adm :=
  redrawFor_ofL hAdm hR (fun k p a b c => (h₁ k p a b c).dep) (fun k p a b c => midPartL_of_ana (h₂ k p a b c).mid)
    (fun k p a b c => (h₃ k p a b c).arr) (fun k p a b c => (h₄ k p a b c).join) (fun p _ _ => recPart hAdm p)
    fun k p a b c => livePart_of_fourL hAdm hR a b (h₁ k p a b c) (h₂ k p a b c) (h₃ k p a b c) (h₄ k p a b c)

end IGBlueprint.Lib.N11_4Lrc
