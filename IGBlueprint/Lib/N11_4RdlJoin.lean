import IGBlueprint.Lib.N11_4RdjRoot
import IGBlueprint.Lib.N11_4RdlStep
import IGBlueprint.Lib.N11_4RdlRoot

/-! # Node 11.4, `LivePart`: `JoinPart` for all walks in `liveS`

`joinPartS`: the proof of `N11_4Rdj.joinPart` with `redrawPiecesS` for `redrawPiecesC`; the lemmas are those of `N11_4RdjRoot`.
`livePart_K`, `redrawForK_of_three`: so the departure, the middle and the arrival on `liveS` are all that is left for `RedrawFor`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rdl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall
open IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj

/-- **`JoinPart` on `liveS`**, for every condition on the labels which contains `Root11_4R.Admissible`. -/
theorem joinPartS {Adm : Profile → ℝ → Scheme → Prop} (hAdm : ∀ {p L A}, Adm p L A → Root11_4R.Admissible p L A)
    {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h1 : p.one = none) : JoinPartS Adm k p := by
  refine Eventually.of_forall fun L A hA J₀ J₁ b => ?_
  have hA' : Redrawn.Admissible0 p L A := hAdm hA
  obtain ⟨Dm, hP⟩ := redrawPiecesS hk hp h1 hA'.1 b
  have ok₀ := b.ends.ok₀
  have ok₁ := b.ends.ok₁
  have E₀ : (J₀.A.mid J₀.i).B.valid := (tubeOK_of ok₀).box
  have len := b.len
  refine ⟨max Dm (40 * L), 40 * L, fun C D => joinData E₀ (J₁.A.mid J₁.i) (C.height L D true .bottom)
    (C.height L D true .top) L (C.mTest L D true false), fun C D D₀ D₁ hD t => ⟨fun w hw => ?_, fun R hR y hy y' hy' h => ?_⟩⟩
  swap
  · exact near_fst E₀ hR hy hy' (h .bottom)
  have hD1 := (le_max_left _ _).trans hD
  have hD2 := (le_max_right _ _).trans hD
  have hwT := hw.1
  have hS : usable (shields w) := hwT.1.1
  obtain ⟨r₀, r₁, ρ, N₀, B₀, -, -, -, S, up⟩ := hP C D D₀ D₁ hD1 t w hw
  have o0 : 0 ≤ (J₀.box .free).off := mul_nonneg (Nat.cast_nonneg _) ok₀.pos.le
  have o1 : 0 ≤ (J₁.box .free).off := mul_nonneg (Nat.cast_nonneg _) ok₁.pos.le
  have hh : 80 * J₀.L ≤ h₀ J₀ D₀ + h₁ J₁ D₁ := by
    have := t.low₀; have := t.low₁
    unfold h₀ h₁; rw [len]; linarith
  obtain ⟨hg, hl, hla, hgo⟩ := redraw_good hk hp hS
  obtain ⟨K, md, ar, P⟩ := law_pieces hk b.ends b.bot b.top hh hg hl hla hgo S
  have mT := meas_mTest hA' C D true
  have hT : ∀ x, x ∈ C.mTest L D true false ↔ Middle x ∧ (J₀.A.mid J₀.i).fits .bottom (h₀ J₀ D₀) false x ∧
      (J₁.A.mid J₁.i).fits .top (h₁ J₁ D₁) false x := by
    intro x
    rw [← t.lab₀, ← t.lab₁, ← t.hgt₀, ← t.hgt₁]
    exact ⟨fun h => ⟨h.1, h.2 .bottom, h.2 .top⟩, fun h => ⟨h.1, fun e => by cases e; exacts [h.2.1, h.2.2]⟩⟩
  have O₀ := tubeOK_wide ok₀
  have O₁ := tubeOK_wide ok₁
  rw [b.bot] at O₀
  rw [b.top, ← b.ends.scale] at O₁
  have hC := chOf_good (exists_good O₀ O₁ (ok₀.valid.1 J₀.i).2.2.2.1 (ok₁.valid.1 J₁.i).2.2.2.1
    (by have := ok₀.pos; linarith) mT hT)
  have : IsProbabilityMeasure ((redrawData k p (shields w)).law k) := law_prob hk hg
  have g0 : C.mCut L D true .bottom = (J₀.A.mid J₀.i).gate .bottom (h₀ J₀ D₀) := by
    show (C.label true .bottom).gate .bottom (C.height L D true .bottom) = _
    rw [t.lab₀, t.hgt₀]
  have g1 : C.mCut L D true .top = (J₁.A.mid J₁.i).gate .top (h₁ J₁ D₁) := by
    show (C.label true .top).gate .top (C.height L D true .top) = _
    rw [t.lab₁, t.hgt₁]
  obtain ⟨a1, a2⟩ := holds_of ok₀ ok₁ b.bot b.top b.ends.scale hh P g0 g1 (ae_middle hk h1 hp hS) mT hT up hC
  have rd := read_of ok₀ ok₁ b.bot b.top P
  rw [← t.hgt₀, ← t.hgt₁] at a2
  rw [← t.hgt₀, len] at rd
  exact ⟨rd, a1, md, ar, P.finM, P.finA, P.mid, P.arr, a2⟩

/-- **`LivePart`** for the labels of `redrawForK_of_five`, from the departure, the middle and the arrival on `liveS`. -/
theorem livePart_K {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h1 : p.one = none) (hD : DepPartS N11_4Gek.AdmUsedK k p)
    (hM : MidPartS N11_4Gek.AdmUsedK k p) (hR : ArrPartS N11_4Gek.AdmUsedK k p) : LivePart N11_4Gek.AdmUsedK k p :=
  livePart_of_four (fun h => h.used.1.redraw) hk hp hD hM hR (joinPartS (fun h => h.used.1.redraw) hk hp h1)

/-- **`RedrawFor`** from the departure, the middle and the arrival on `liveS`. -/
theorem redrawForK_of_three (hD : ∀ k p, ordinary k → p.valid → p.one = none → DepPartS N11_4Gek.AdmUsedK k p)
    (hM : ∀ k p, ordinary k → p.valid → p.one = none → MidPartS N11_4Gek.AdmUsedK k p)
    (hR : ∀ k p, ordinary k → p.valid → p.one = none → ArrPartS N11_4Gek.AdmUsedK k p) : Jn.RedrawFor N11_4Gek.AdmUsedK :=
  redrawForK_of_four hD hM hR fun _ _ hk hp h1 => joinPartS (fun h => h.used.1.redraw) hk hp h1

end IGBlueprint.Lib.N11_4Rdl
