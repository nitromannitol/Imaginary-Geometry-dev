import IGBlueprint.PlaneGrowth
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The exact inverse of the variable physical image capacity clock
is Borel on the cut record. After the source cutoff its extension
has unit slope; clipping the inverse reproduces the full actual
stopped marked-image clock. -/
theorem exists_variable_inverse_clock {X : Type*} [MeasurableSpace X]
    (θ : X×(PlaneRay×ℝ)→ℝ) (hθ : Measurable θ) :
    ∃ τ : (X×(PlaneRay×ℝ))×ℝ→ℝ,Measurable τ ∧
      ∀ x e T (σ : ℝ≃oℝ),
        (∀ s≤T,θ (x,e,s)=σ s) →
        ∀ u,τ ((x,e,T),u)=min T (σ.symm u) := by
  let Z := X×(PlaneRay×ℝ)
  let A (z : Z×ℝ) := θ (z.1.1,z.1.2.1,min z.2 z.1.2.2)+max 0 (z.2-z.1.2.2)
  have hA : Measurable A :=
    (hθ.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk (measurable_snd.min measurable_fst.snd.snd)))).add
      (measurable_const.max (measurable_snd.sub measurable_fst.snd.snd))
  let inv (z : Z×ℝ) : ℝ :=
    (⨅ q : ℚ,if z.2<A (z.1,(q:ℝ)) then (((q:ℝ):EReal)) else ⊤).toReal
  have hInvM : Measurable inv := by
    apply Measurable.ereal_toReal
    apply Measurable.iInf
    intro q
    exact Measurable.ite (measurableSet_lt measurable_snd
      (hA.comp (measurable_fst.prodMk measurable_const))) measurable_const measurable_const
  have hInvEq {z : Z} (hm : StrictMono (fun u=>A (z,u))) (u : ℝ) :
      inv (z,A (z,u))=u := by
    have h : (⨅ q : ℚ,if A (z,u)<A (z,(q:ℝ)) then (((q:ℝ):EReal)) else ⊤)=(u:EReal) := by
      apply le_antisymm
      · by_contra! hh
        obtain ⟨q,hq,hlt⟩ := EReal.exists_rat_btwn_of_lt hh
        have hu : u<(q:ℝ) := EReal.coe_lt_coe_iff.1 hq
        have hle := iInf_le (fun q : ℚ=>if A (z,u)<A (z,(q:ℝ)) then (((q:ℝ):EReal)) else ⊤) q
        rw [if_pos (hm hu)] at hle
        exact (not_lt_of_ge hle) hlt
      · apply le_iInf
        intro q
        by_cases hq : A (z,u)<A (z,(q:ℝ))
        · rw [if_pos hq,EReal.coe_le_coe_iff]
          exact (hm.lt_iff_lt.1 hq).le
        · rw [if_neg hq];exact le_top
    simp only [inv,h,EReal.toReal_coe]
  let τ (z : Z×ℝ) := min z.1.2.2 (inv z)
  refine ⟨τ,measurable_fst.snd.snd.min hInvM,?_⟩
  intro x e T σ hσ u
  let z : Z := (x,e,T)
  have hleft (s : ℝ) (hs : s≤T) : A (z,s)=σ s := by
    change θ (x,e,min s T)+max 0 (s-T)=_
    rw [min_eq_left hs,max_eq_left (sub_nonpos.2 hs),add_zero,hσ s hs]
  have hright (s : ℝ) (hs : T≤s) : A (z,s)=σ T+(s-T) := by
    change θ (x,e,min s T)+max 0 (s-T)=_
    rw [min_eq_right hs,max_eq_right (sub_nonneg.2 hs),hσ T le_rfl]
  have hStrict : StrictMono (fun s=>A (z,s)) := by
    intro s t hst
    by_cases ht : t≤T
    · rw [hleft s (hst.le.trans ht),hleft t ht]
      exact σ.strictMono hst
    · have ht' : T<t := lt_of_not_ge ht
      by_cases hs : T≤s
      · rw [hright s hs,hright t ht'.le]
        linarith
      · have hs' : s<T := lt_of_not_ge hs
        rw [hleft s hs'.le,hright t ht'.le]
        linarith [σ.strictMono hs']
  change min T (inv (z,u))=min T (σ.symm u)
  by_cases hu : u≤σ T
  · have hle : σ.symm u≤T := by rw [←σ.symm_apply_apply T];exact σ.symm.monotone hu
    have h := hleft (σ.symm u) hle
    rw [σ.apply_symm_apply] at h
    have hInv : inv (z,u)=σ.symm u := by
      nth_rw 1 [←h]
      exact hInvEq hStrict _
    rw [hInv]
  · let s := T+(u-σ T)
    have hle : T≤s := by dsimp [s];linarith
    have h := hright s hle
    have he : A (z,s)=u := by rw [h];dsimp [s];ring
    have hInv : inv (z,u)=s := by
      rw [←he,hInvEq hStrict]
    rw [hInv,min_eq_left hle]
    have hle' : T≤σ.symm u := by
      rw [←σ.symm_apply_apply T]
      exact σ.symm.monotone (le_of_not_ge hu)
    rw [min_eq_left hle']

end IGBlueprint.Lib.N28_2
