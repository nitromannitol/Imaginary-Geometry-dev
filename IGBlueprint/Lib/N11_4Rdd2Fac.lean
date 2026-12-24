import IGBlueprint.Lib.N11_4Rdd2Pack

/-! # Node 11.4: the law of the redrawn middle from the pack

`Pack.True s fr md ar`: the true pieces for the walks with record `s`, compared with the references of the pack.
* `Pack.law`: the law of the label and the missing ends is `B ⊗ L`;
* `Pack.full`: almost every label under `B` is good. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdd2.Pack

variable {U B Q O P M C Y E : Type} [MeasurableSpace U] [MeasurableSpace B] [MeasurableSpace Q] [MeasurableSpace O]
  [MeasurableSpace P] [MeasurableSpace M] [MeasurableSpace C] [MeasurableSpace Y] [MeasurableSpace E]
  (X : Pack U B Q O P M C Y E)

/-- The references for one record. -/
def e₁ (s : U × B) : Kernel Q O := X.E₁.comap (Prod.mk s) measurable_prodMk_left
def r (s : U × B) : Kernel Q M := X.R.comap (Prod.mk s.1) measurable_prodMk_left
def e₃ (s : U × B) : Kernel (Q × M) C := X.E₃.comap (Prod.mk s) measurable_prodMk_left

instance (s : U × B) : IsFiniteKernel (X.e₁ s) := by unfold e₁; infer_instance
instance (s : U × B) : IsFiniteKernel (X.r s) := by unfold r; infer_instance
instance (s : U × B) : IsFiniteKernel (X.e₃ s) := by unfold e₃; infer_instance

/-- What is asked of the true pieces for the walks with record `s`. -/
structure Tru (s : U × B) (fr : Measure P) (md : Kernel P M) (ar : Kernel (P × M) C) : Prop where
  mem : s ∈ X.Sg
  back : ∀ᵐ x ∂X.β ⊗ₘ X.e₁ s, X.cr (X.fO x) = x.1
  low : ∀ᵐ q ∂X.β, X.a ≤ (X.E₁ (s, q)).real univ
  front : fr = ((X.β ⊗ₘ X.e₁ s).withDensity fun x => ENNReal.ofReal (Real.exp (X.g₁ (s, x)))).map X.fO
  mid : ∀ᵐ u ∂fr, md u = (X.r s (X.cr u)).withDensity fun m => ENNReal.ofReal (Real.exp (X.g₂ ((s, u), m)))
  mid_full : ∀ᵐ u ∂fr, ∀ᵐ m ∂md u, ((s, u), m) ∈ X.T₂
  arr : ∀ᵐ u ∂fr, ∀ᵐ m ∂md u, ((s, u), m) ∈ X.T₃ ∧ X.a ≤ (X.E₃ (s, (X.cr u, m))).real univ ∧
    ar (u, m) = (X.E₃ (s, (X.cr u, m))).withDensity fun c => ENNReal.ofReal (Real.exp (X.g₃ (((s, u), m), c)))
  read : ∀ᵐ u ∂fr, ∀ᵐ m ∂md u, X.ps (X.gl (X.cr u, m)) = (X.cr u, m) ∧ X.gl (X.cr u, m) ∈ X.Y₀

variable {X} {s : U × B} {fr : Measure P} {md : Kernel P M} {ar : Kernel (P × M) C}

theorem Tru.three (h : X.Tru s fr md ar) (ha : 0 < X.a) :
    Three X.β (X.e₁ s) (X.r s) (X.e₃ s) (fun x => ENNReal.ofReal (Real.exp (X.g₁ (s, x))))
      (fun t => ENNReal.ofReal (Real.exp (X.g₂ ((s, t.1), t.2))))
      (fun t => ENNReal.ofReal (Real.exp (X.g₃ (((s, t.1.1), t.1.2), t.2)))) X.fO X.cr fr md ar where
  m₁ := by have := X.m₁; fun_prop
  m₂ := by have := X.m₂; fun_prop
  m₃ := by have := X.m₃; fun_prop
  mO := X.mO
  mcr := X.mcr
  p₁ x := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  p₂ x := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  back := h.back
  low := h.low.mono fun q hq h0 => by
    have h0' : X.E₁ (s, q) = 0 := h0
    rw [h0', measureReal_def] at hq
    simp at hq
    linarith
  front := h.front
  mid := h.mid
  arr := h.arr.mono fun u hu => hu.mono fun m hm => hm.2.2

/-- **The law of the label and the missing ends is `B ⊗ L`.** -/
theorem Tru.law [StandardBorelSpace Q] [StandardBorelSpace M] [SFinite fr] [IsSFiniteKernel md] [IsSFiniteKernel ar]
    (h : X.Tru s fr md ar) (ha : 0 < X.a) (hs : s.1 ∈ X.V) :
    (((fr ⊗ₘ md).restrict {t | (X.cr t.1, t.2) ∈ X.Ch}) ⊗ₘ ar).map
      (fun t => (X.gl (X.cr t.1.1, t.1.2), X.en (t.1.1, t.2))) =
      X.BB s.1 ⊗ₘ X.L.comap (Prod.mk s) measurable_prodMk_left := by
  rw [X.BB_in hs, BV_apply]
  refine (h.three ha).law_glue X.mgl X.mps X.men X.mCh (h.read.mono fun u hu => hu.mono fun m hm => hm.1)
    (measurableSet_eq_fun (X.mps.comp X.mgl) measurable_id) _ fun y f hf => ?_
  exact X.L_lintegral (s, y) f hf

/-- **Almost every label is good.** -/
theorem Tru.full [StandardBorelSpace Q] [StandardBorelSpace M] [StandardBorelSpace Y] (h : X.Tru s fr md ar)
    (ha : 0 < X.a) : ∀ᵐ y ∂X.BB s.1, (s, y) ∈ X.T := by
  by_cases hs : s.1 ∈ X.V
  swap
  · rw [X.BB_out hs]; simp
  have m4 := X.mps; have m5 := X.mgl
  have t := h.three ha
  rw [X.BB_in hs, BV_apply, ae_map_iff X.mgl.aemeasurable (X.meas_T.preimage measurable_prodMk_left)]
  refine ae_restrict_of_ae ?_
  rw [Measure.ae_compProd_iff (X.meas_T.preimage (measurable_const.prodMk X.mgl))]
  have k1 := t.transfer' (T := {p | X.ps (X.gl p) = p ∧ X.gl p ∈ X.Y₀})
    ((measurableSet_eq_fun (X.mps.comp X.mgl) measurable_id).inter (X.mY.preimage X.mgl)) h.read
  have k2 := t.transfer' (T := {p | X.a ≤ (X.E₃ (s, p)).real univ})
    (measurableSet_le measurable_const
      ((X.E₃.measurable_coe MeasurableSet.univ).comp measurable_prodMk_left).ennreal_toReal)
    (h.arr.mono fun u hu => hu.mono fun m hm => hm.2.1)
  have k3 := t.transfer (T := {p | ((s, p.1), p.2) ∈ X.T₂ ∩ X.T₃}) ((X.mT₂.inter X.mT₃).preimage (by fun_prop))
    (h.mid_full.mp (h.arr.mono fun u h1 h2 => h2.mp (h1.mono fun m h1 h2 => ⟨h2, h1.1⟩)))
  filter_upwards [k1, k2, k3, h.low, Measure.ae_ae_of_ae_compProd h.back] with q k1 k2 k3 k4 k5
  filter_upwards [k1, k2, k3] with m k1 k2 k3
  refine ⟨h.mem, k1.2, ?_, ?_, ?_, ?_⟩
  · show X.gl (X.ps (X.gl (q, m))) = _
    rw [k1.1]
  · show X.a ≤ (X.E₁ (s, (X.ps (X.gl (q, m))).1)).real univ
    rw [k1.1]; exact k4
  · show X.a ≤ (X.E₃ (s, X.ps (X.gl (q, m)))).real univ
    rw [k1.1]; exact k2
  · show ∀ᵐ o ∂X.E₁ (s, (X.ps (X.gl (q, m))).1), ((s, X.fO ((X.ps (X.gl (q, m))).1, o)), (X.ps (X.gl (q, m))).2) ∈ _ ∧
      X.cr (X.fO ((X.ps (X.gl (q, m))).1, o)) = (X.ps (X.gl (q, m))).1
    rw [k1.1]; exact k3.and k5

end IGBlueprint.Lib.N11_4Rdd2.Pack
