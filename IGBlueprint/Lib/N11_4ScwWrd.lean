import IGBlueprint.Lib.N11_4SdmPar

/-! # Node 11.4, the middle of a walk, `CapWish`: the corrected words

`Ready.clean` allows marks at an end without a box anywhere on the run of the path along the flank. The gate beside the middle has its rail there, and its place
depends on the key only; so `CapWish` is false as typed. `Neat` is the missing clause: at such an end the only mark in the window is the end point.
`CapWishN`: the words of `CapWish` with `Rdy` (`Ready` and `Neat`) in place of `Ready`. If `Ready.clean` is corrected, `Neat` follows from `Ready`, and
`capWish_of_neat` gives `CapWish`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Scw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open Strand (Based)

variable {A : Scheme}

/-- At a first end without a box the only mark in the window is the end point. -/
def Neat (Φ : Strand A) (z : Pt) : Prop := ¬Boxed Φ.i Φ.a Φ.u → ∀ v ∈ z.d.w.marks, v ≠ 0 → z.d.f (realPt v) ∈ wnd Φ Φ.a →
  z.d.f (realPt v) = Φ.a.turn (pt 0)

/-- A state with this clause. -/
def Rdy (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (z : Pt) : Prop := Ready Φ N₀ B₀ z ∧ Neat Φ z

/-- The words of `CapOK` for the states in `Q`. -/
structure CapOn (Φ : Strand A) (Q : Pt → Prop) (N : ℕ) (B δ H : ℝ) (C : Fin 3 → Pt → Comparison 1) (T : Fin 4 → Pt → Measure Curve)
    (Rf : Kernel (Ref × Curve) Curve) : Prop where
  valid : ∀ z, Q z → ∀ j, Act j z → Comparison.validW (C j z) N B δ
  dom : ∀ z, Q z → (if z.μ = .fresh then C 0 z else C 1 z).before.d = z.d
  next₀ : ∀ z, Q z → z.μ = .fresh → (C 0 z).alt.d = (C 1 z).before.d
  next₁ : ∀ z, Q z → (C 1 z).alt.d = (C 2 z).before.d
  law : ∀ z, Q z → z.μ ≠ .idle → T 0 z = strokeLaw Φ z ∧ (z.μ ≠ .fresh → T 1 z = T 0 z) ∧ T 3 z = Rf (z.rf Φ) ∧
    ∀ j, Act j z → T j.castSucc z = ((C j z).law Φ.k false).map (C j z).before.physical ∧ T j.succ z = ((C j z).law Φ.k true).map (C j z).before.physical
  borel : ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (V : Set Z) (S : Z → Pt), Ana V → BorelPt V S →
    (∀ q ∈ V, Q (S q) ∧ (S q).μ ≠ .idle) → ∀ j, (∀ q ∈ V, Act j (S q)) → Fam V (fun q => C j (S q)) ∧
      (∃ Lw : Bool → Kernel Z Curve, (∀ t, IsFiniteKernel (Lw t)) ∧ ∀ q ∈ V, ∀ t, (C j (S q)).law Φ.k t = Lw t q) ∧
      ∃ ph rd : Z × Curve → Curve, Measurable ph ∧ Measurable rd ∧ ∀ q ∈ V,
        (∀ e : Curve, e.trace ⊆ closure half → ph (q, e) = (C j (S q)).before.physical e) ∧ ∀ᵐ e ∂(C j (S q)).law Φ.k false, rd (q, ph (q, e)) = e
  seat : ∀ z, Q z → ∀ j, Act j z → Seat Φ H z j ((C j z).before.place 0)
  place : ∀ z z', Q z → Q z' → key Φ z = key Φ z' → ∀ j, Act j z → Act j z' →
    EqOn ((C j z).before.place 0) ((C j z').before.place 0) withRails
  read : ∀ z z', Q z → Q z' → key Φ z = key Φ z' → ∀ j, Act j z → Act j z' → ∀ q ∈ withRails \ rect,
    (C j z).before.d.sameReading (C j z').before.d ((C j z).before.gate 0 q) ((C j z').before.gate 0 q)
  loc : ∀ z z', Q z → Q z' → key Φ z = key Φ z' → ∀ j, Act j z → Act j z' → ∀ σ σ', StrokeOr Φ z σ → StrokeOr Φ z' σ' →
    Firm z.d σ → Firm z'.d σ' → ∀ r : ℝ, 0 < r → Rad Φ H r → Twn Φ.k ((C j z).before.place 0 rCenter) r z.d σ z'.d σ' →
      ∀ t, Twn Φ.k ((C j z).before.place 0 rCenter) r ((C j z).A t).d σ ((C j z').A t).d σ'

theorem CapOn.capOK {Φ : Strand A} {Q : Pt → Prop} {N₀ : ℕ} {B₀ : ℝ} {N : ℕ} {B δ H : ℝ} {C : Fin 3 → Pt → Comparison 1} {T : Fin 4 → Pt → Measure Curve}
    {Rf : Kernel (Ref × Curve) Curve} (h : CapOn Φ Q N B δ H C T Rf) (hQ : ∀ z, Ready Φ N₀ B₀ z → Q z) : CapOK Φ N₀ B₀ N B δ H C T Rf where
  valid z hz := h.valid z (hQ z hz)
  dom z hz := h.dom z (hQ z hz)
  next₀ z hz := h.next₀ z (hQ z hz)
  next₁ z hz := h.next₁ z (hQ z hz)
  law z hz := h.law z (hQ z hz)
  borel Z _ _ V S hV hS hq := h.borel Z V S hV hS fun q hv => ⟨hQ _ (hq q hv).1, (hq q hv).2⟩
  seat z hz := h.seat z (hQ z hz)
  place z z' hz hz' := h.place z z' (hQ z hz) (hQ z' hz')
  read z z' hz hz' := h.read z z' (hQ z hz) (hQ z' hz')
  loc z z' hz hz' := h.loc z z' (hQ z hz) (hQ z' hz')

/-- **The comparisons at the gates exist**, for the states with the corrected clause. The words of `CapWish`. -/
def CapWishN (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H Dm : ℝ), 0 < B ∧ 0 < δ ∧ ∀ (C : Copy A) (D D₀ D₁ : ℝ),
      let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∃ (Cs : Fin 3 → Pt → Comparison 1) (T : Fin 4 → Pt → Measure Curve) (Rf : Kernel (Ref × Curve) Curve),
        IsFiniteKernel Rf ∧ CapOn Φ (Rdy Φ N₀ B₀) N B δ H Cs T Rf

/-- Once `Ready` has the clause `Neat`, this is `CapWish`. -/
theorem capWish_of_neat {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile}
    (hn : ∀ (A : Scheme) (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (z : Pt), Ready Φ N₀ B₀ z → Neat Φ z) (h : CapWishN Adm i k p) : CapWish Adm i k p := by
  filter_upwards [h] with L w A hA J₀ J₁ b₀ b₁ s N₀ B₀
  obtain ⟨N, B, δ, H, Dm, hB, hδ, c⟩ := w A hA J₀ J₁ b₀ b₁ s N₀ B₀
  refine ⟨N, B, δ, H, Dm, hB, hδ, fun C D D₀ D₁ ok => ?_⟩
  obtain ⟨Cs, T, Rf, f, o⟩ := c C D D₀ D₁ ok
  exact ⟨Cs, T, Rf, f, o.capOK fun z hz => ⟨hz, hn _ _ _ _ z hz⟩⟩

end IGBlueprint.Lib.N11_4Scw
