import MoT.S03F4O

/-!
# F4.

The text: "A finite energy shift is an equivalent change of law of the Gaussian coefficients with density
`exp(∑ a_i N_i - ∑ a_i²/2)` [...]. When a pin is imposed one shifts by the corresponding pinned
representative. In a smaller disk or free half-disk a smooth function through the indicated edge can be
cut off near the artificial boundary and so gives an equivalent change of law there. The same argument
conditional on an independent harmonic function proves equivalence of local Gaussian laws".

(a) `shift_free`, `shift_pin`, `shift_pin_smooth`, `shift_cell`; (b) `local_equiv`, `local_equiv_cond`;
(c) `dens_lim_free`, `dens_lim_cell`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F4

open MoT.S03F1 MoT.S03F2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {K : ℂ → ℂ → ℝ}

/-! ## (a) Finite energy shifts -/

/-- **F4 (a), free field modulo constants** on `ℂ`, `ℍ`, `𝔻`; `u` any function of finite energy. The law
of `h + u` has the density `exp((h,u)_∇ - ‖u‖²/2)` with respect to the law of `h`, and the two laws are
equivalent. -/
theorem shift_free (hM : Model U K) {h : Ω → Fld U} (hh : IsFree U K P h) {u : ℂ → ℝ} {G : ℂ → ℂ}
    (hu : FinE (freeDir U) U u G) :
    ∃ X : Ω → ℝ, IsDir (neutral U) P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE U G ∧
      (tilt P X (gradE U G)).map (fun ω => modConst (h ω)) =
        P.map (fun ω => modConst (h ω + regular U u)) ∧
      Equi (P.map fun ω => modConst (h ω + regular U u)) (P.map fun ω => modConst (h ω)) :=
  shift_free_aux hM hh hu

/-- Every function of finite energy has an average over every pin. -/
theorem mean_exists (hM : Flat U K) {σ : Measure ℂ} (hσ : IsPin U σ) {u : ℂ → ℝ} {G : ℂ → ℂ}
    (hu : FinE (freeDir U) U u G) : ∃ c, IsAvg (U := U) K σ u c :=
  mean_exists_aux hM hσ hu

/-- **F4 (a), pinned field** on `ℂ`, `ℍ`: "one shifts by the corresponding pinned representative"
`u - (u, σ)`. This is a statement on the laws of fields, constants included. -/
theorem shift_pin (hM : Flat U K) {σ : Measure ℂ} (hσ : IsPin U σ) {h : Ω → Fld U}
    (hh : IsGauss U (pinKer K σ) P h) {u : ℂ → ℝ} {G : ℂ → ℂ} (hu : FinE (freeDir U) U u G) {c : ℝ}
    (hc : IsAvg (U := U) K σ u c) :
    ∃ X : Ω → ℝ, IsDir (neutral U) P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE U G ∧
      (tilt P X (gradE U G)).map h = P.map (fun ω => h ω + regular U fun z => u z - c) ∧
      Equi (P.map fun ω => h ω + regular U fun z => u z - c) (P.map h) :=
  shift_pin_aux hM hσ hh hu hc

/-- **F4 (a), smooth pins** on `ℂ`, `ℍ`, `𝔻`. -/
theorem shift_pin_smooth (hM : Model U K) (ρ : Test U) (hρ : ∫ z, ρ z = 1) {h : Ω → Fld U}
    (hh : IsGauss U (pinT K ρ) P h) {u : ℂ → ℝ} {G : ℂ → ℂ} (hu : FinE (freeDir U) U u G) :
    ∃ X : Ω → ℝ, IsDir (neutral U) P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE U G ∧
      (tilt P X (gradE U G)).map h = P.map (fun ω => h ω + regular U fun z => u z - ∫ w, u w * ρ w) ∧
      Equi (P.map fun ω => h ω + regular U fun z => u z - ∫ w, u w * ρ w) (P.map h) :=
  shift_pin_smooth_aux hM ρ hρ hh hu

/-- **F4 (a), zero boundary field in a disk and mixed field in a half-disk.** -/
theorem shift_cell (C : Cell) (hr : 0 < C.rad) {Z : Ω → Fld C.dom} (hZ : C.IsLocal P Z) {u : ℂ → ℝ}
    {G : ℂ → ℂ} (hu : FinE (cellDir C) C.dom u G) :
    ∃ X : Ω → ℝ, IsDir ⊤ P Z u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE C.dom G ∧
      (tilt P X (gradE C.dom G)).map Z = P.map (fun ω => Z ω + regular C.dom u) ∧
      Equi (P.map fun ω => Z ω + regular C.dom u) (P.map Z) :=
  shift_cell_aux C hr hZ hu

/-- The density as a function of the field: `X = (h, u)_∇` is `D(h)` for a Borel function `D` on the
fields, and then a law of the form above has the density `exp(D - E/2)` with respect to the law
of `h`. -/
theorem density_on_fields {S : Submodule ℝ (Test U)} {h : Ω → Fld U} (hm : AEMeasurable h P)
    {u : ℂ → ℝ} {X : Ω → ℝ} (hX : IsDir S P h u X) (E : ℝ) :
    ∃ D : Fld U → ℝ, Measurable D ∧ X =ᵐ[P] (fun ω => D (h ω)) ∧
      (tilt P X E).map h = tilt (P.map h) D E :=
  density_aux hm hX E

/-! ## (b) Regular functions in a smaller cell -/

/-- A `C¹` function in the cell up to the flat side, with any normal derivative, is regular. -/
theorem reg_of_contDiffOn (C : Cell) {g : ℂ → ℝ} (hg : ContDiffOn ℝ 1 g C.body) : C.Reg g :=
  reg_aux C hg

/-- **F4 (b) for one function `g`**, regular in the cell `C` up to its flat side: the laws of `Z + g` and
`Z` on a smaller concentric cell are equivalent. -/
theorem local_equiv (C : Cell) {s : ℝ} (hs : 0 < s) (hsr : s < C.rad) {Z : Ω → Fld C.dom}
    (hZ : C.IsLocal P Z) {g : ℂ → ℝ} (hg : C.Reg g) :
    Equi (P.map fun ω => restrictField (C.conc s).dom (Z ω + regular C.dom g))
      (P.map fun ω => restrictField (C.conc s).dom (Z ω)) :=
  local_equiv_aux C hs hsr hZ hg

/-- **F4 (b).** `H` is a random field, almost surely a regular function in the cell up to the flat side,
`W` any other random element, and `Z` is independent of `(H, W)`. Conditionally on `(H, W)` the laws of
`Z + H` and of `Z` on a smaller concentric cell are equivalent: for almost every value `(k, w)` the
conditional law of `Z + H` is the law of `Z + k`, which is equivalent to the law of `Z`. The second
statement is the same for the joint laws. -/
theorem local_equiv_cond (C : Cell) {s : ℝ} (hs : 0 < s) (hsr : s < C.rad) {Z : Ω → Fld C.dom}
    (hZ : C.IsLocal P Z) {β : Type} [MeasurableSpace β] {H : Ω → Fld C.dom} {W : Ω → β}
    (hH : AEMeasurable H P) (hW : AEMeasurable W P) (hi : IndepFun Z (fun ω => (H ω, W ω)) P)
    (hr : ∀ᵐ ω ∂P, ∃ g, C.Reg g ∧ H ω = regular C.dom g) :
    (∃ κ : Kernel (Fld C.dom × β) (Fld (C.conc s).dom),
      (P.map fun ω => (H ω, W ω)) ⊗ₘ κ =
        P.map (fun ω => ((H ω, W ω), restrictField (C.conc s).dom (Z ω + H ω))) ∧
      ∀ᵐ p ∂(P.map fun ω => (H ω, W ω)),
        κ p = P.map (fun ω => restrictField (C.conc s).dom (Z ω + p.1)) ∧
        Equi (κ p) (P.map fun ω => restrictField (C.conc s).dom (Z ω))) ∧
    Equi (P.map fun ω => ((H ω, W ω), restrictField (C.conc s).dom (Z ω + H ω)))
      (P.map fun ω => ((H ω, W ω), restrictField (C.conc s).dom (Z ω))) :=
  local_equiv_cond_aux C hs hsr hZ hH hW hi hr

/-! ## (c) Continuity of the density -/

/-- **F4 (c), free fields** (modulo constants, or pinned: a pinned field is free, `S03F1.IsGauss.free`).
If `u n → u` in energy, then the densities converge in `L²`. -/
theorem dens_lim_free (hM : Model U K) {h : Ω → Fld U} (hh : IsFree U K P h) {u : ℕ → ℂ → ℝ}
    {G : ℕ → ℂ → ℂ} {u₀ : ℂ → ℝ} {G₀ : ℂ → ℂ} (hu : ∀ n, FinE (freeDir U) U (u n) (G n))
    (hu₀ : FinE (freeDir U) U u₀ G₀)
    (hl : Tendsto (fun n => gradE U fun z => G n z - G₀ z) atTop (𝓝 0))
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hX : ∀ n, IsDir (neutral U) P h (u n) (X n))
    (hX₀ : IsDir (neutral U) P h u₀ X₀) :
    Tendsto (fun n => eLpNorm (fun ω => dens (X n) (gradE U (G n)) ω - dens X₀ (gradE U G₀) ω) 2 P)
      atTop (𝓝 0) :=
  dens_lim_free_aux hM hh hu hu₀ hl hX hX₀

/-- **F4 (c), zero boundary and mixed fields.** -/
theorem dens_lim_cell (C : Cell) (hr : 0 < C.rad) {Z : Ω → Fld C.dom} (hZ : C.IsLocal P Z)
    {u : ℕ → ℂ → ℝ} {G : ℕ → ℂ → ℂ} {u₀ : ℂ → ℝ} {G₀ : ℂ → ℂ}
    (hu : ∀ n, FinE (cellDir C) C.dom (u n) (G n)) (hu₀ : FinE (cellDir C) C.dom u₀ G₀)
    (hl : Tendsto (fun n => gradE C.dom fun z => G n z - G₀ z) atTop (𝓝 0))
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hX : ∀ n, IsDir ⊤ P Z (u n) (X n)) (hX₀ : IsDir ⊤ P Z u₀ X₀) :
    Tendsto (fun n => eLpNorm
      (fun ω => dens (X n) (gradE C.dom (G n)) ω - dens X₀ (gradE C.dom G₀) ω) 2 P) atTop (𝓝 0) :=
  dens_lim_cell_aux C hr hZ hu hu₀ hl hX hX₀

end MoT.S03F4
