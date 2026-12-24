import IGBlueprint.Lib.N11_4LrcWrd
import IGBlueprint.Lib.N11_4LrcRdd
import IGBlueprint.Lib.N11_4RtmTop

/-! # Node 11.4: the middle of the redrawn chord from the middle comparison, for junctions with room

`exists_mid3L`, `midPartSL_of` are `N11_4Rtm.exists_mid3S`, `midPartS_of` over the words `MiddleTrimAtL .redraw`.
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
open IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Rtw IGBlueprint.Lib.N11_4Rtm
open IGBlueprint.Lib.N11_4Rgd (mcd)

variable {k : ℝ} {p : Profile} {J₀ J₁ : Junction}

/-- `MiddleTrimAtL .redraw` as data. -/
theorem exists_mid3L (h : MiddleTrimAtL .redraw) (hk : ordinary k) (hp : p.valid) (E : MidChord.Ends J₀ J₁)
    (hL₀ : J₀.LabelRoom .redraw) (hL₁ : J₁.LabelRoom .redraw) : Nonempty (Mid3S k p J₀ J₁) := by
  have gt : ∀ s, -2 < rdW k p s := fun s => by cases s <;> exact Crl.redrawWeight_gt hk hp _
  obtain ⟨N, B, δ, H, hB, hδ, C, alt, place, φ, pic, h1, h2, h3, h4, h5, h6, h7⟩ :=
    h J₀ J₁ E trivial trivial (rdW k p) (rdW k p) gt gt (fun s _ => rdW k p s) (fun _ => measurable_const) 1
      (|p.redrawWeight k .left| + |p.redrawWeight k .right|) hL₀ hL₁
  obtain ⟨R, rd, phys, Kp, f1, f2, f3, f4, f5⟩ := h5 k hk
  refine ⟨?_⟩
  exact {
    N := N, B := B, δ := δ, H := H, C := C, alt := alt, place := place, φ := φ, pic := pic, R := R, rd := rd, phys := phys, Kp := Kp,
    hB := hB, hδ := hδ, mAlt := h1, mF := h2, mPhi := h3, mPic := h4, finR := f1, mRd := f2, mPhys := f3, mKp := f4,
    law₁ := fun x hx => (f5 x hx.1 hx.2).1,
    law₀ := fun x hx => (f5 x hx.1 hx.2).2.1,
    image := fun x hx => (f5 x hx.1 hx.2).2.2.2.1,
    pre := fun x hx => (f5 x hx.1 hx.2).2.2.2.2.1,
    isArc := fun x hx => (f5 x hx.1 hx.2).2.2.2.2.2.1,
    stop := fun x hx => (f5 x hx.1 hx.2).2.2.2.2.2.2,
    valid := fun x hx => (h6 x hx.1 hx.2).1,
    d₀ := fun x hx => (h6 x hx.1 hx.2).2.1,
    d₁ := fun x hx => (h6 x hx.1 hx.2).2.2.1,
    gKey := fun x hx => (h6 x hx.1 hx.2).2.2.2.1,
    gPic := fun x hx => (h6 x hx.1 hx.2).2.2.2.2.1,
    gLev := fun x hx => (h6 x hx.1 hx.2).2.2.2.2.2.1,
    common := fun x hx => (h6 x hx.1 hx.2).2.2.2.2.2.2.1,
    loc := fun x y hx hy => h7 x y hx.1 hy.1 hx.2 hy.2 }

/-- **The middle of the redrawn chord from its parts.** -/
theorem midPartSL_of {Adm : Profile → ℝ → Scheme → Prop} (hk : ordinary k) (hp : p.valid) (hM : MiddleTrimAtL .redraw) (h₁ : NearOrd)
    (h₂ : FacFull) (h₃ : OkPartB k p Adm) (h₄ : TwinPartB k p Adm) : MidPartSL Adm k p := by
  filter_upwards [h₃, h₄] with L g₃ g₄ A hA J₀ J₁ hB hR₀ hR₁
  obtain ⟨Q⟩ := exists_mid3L hM hk hp hB.ends hR₀.1 hR₁.1
  obtain ⟨m₃, g₃⟩ := g₃ A hA J₀ J₁ hB
  obtain ⟨m₄, g₄⟩ := g₄ A hA J₀ J₁ hB
  obtain ⟨M, Rad, hM0, -, F⟩ := famStep h₁ h₂ hk Q.hδ Q.hB 3 Q.N
  have key : ∀ (C : Copy A) (D : ℝ), ∃ q : MidDataA, ∀ D₀ D₁, max m₃ m₄ ≤ D → Tied p L J₀ J₁ C D D₀ D₁ →
      MidHoldsOn (liveS C p k L D) q C p k L D J₀ J₁ D₀ D₁ M ∧
      ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, TwinsB k p C L D J₀ J₁ D₀ D₁ (Q.H + Rad ε + 1) R → MidNearA q C p L D J₀ D₀ R ε := by
    intro C D
    by_cases h : max m₃ m₄ ≤ D ∧ ∃ D₀ D₁, Tied p L J₀ J₁ C D D₀ D₁
    · obtain ⟨hD, D₀, D₁, ht⟩ := h
      obtain ⟨V, W, X, S, hP⟩ := g₃ C D D₀ D₁ ((le_max_left _ _).trans hD) ht
      obtain ⟨q, hq⟩ := mid_one hk Q F S hP hB ht
      refine ⟨q, fun D₀' D₁' _ ht' => ?_⟩
      obtain rfl := ht.unique ht'
      have e : D₁ = D₁' := by
        have : N11_4ProtectedStroke.h₁ J₁ D₁ = N11_4ProtectedStroke.h₁ J₁ D₁' := ht.hgt₁.symm.trans ht'.hgt₁
        unfold N11_4ProtectedStroke.h₁ at this
        linarith
      subst e
      exact hq
    · exact ⟨⟨0, fun _ => 0, ∅, inferInstance, measurable_const, MeasurableSet.empty.ana⟩, fun D₀ D₁ hD ht => (h ⟨hD, D₀, D₁, ht⟩).elim⟩
  choose q hq using key
  refine ⟨M, max m₃ m₄, q, hM0, fun C D D₀ D₁ hD ht => (hq C D D₀ D₁ hD ht).1, fun ε hε => ?_⟩
  filter_upwards [g₄ (Q.H + Rad ε + 1)] with R hR C D D₀ D₁ hD ht hc
  exact (hq C D D₀ D₁ hD ht).2 ε hε R (hR C D D₀ D₁ ((le_max_right _ _).trans hD) ht hc)

end IGBlueprint.Lib.N11_4Lrc
