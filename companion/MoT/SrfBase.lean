import IGBlueprint.Lib.N25_6WindowReadMeas

/-!
# Quantum surfaces, marks, change of coordinates (text §3 "Which data are retained"; DMS Def. 1.1)

A field on the open set `U` is a distribution `h : Fld U` (Mathlib distribution, cylinder σ-algebra,
the fields of the imaginary geometry library). `chg` is the coordinate change `h ∘ f + Q log |f'|`.
A mark of a surface is a filter on the domain: the neighbourhoods of an interior point, or an access
to the boundary given by nested open sets which leave every compact set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

/-- `Q = 2/γ + γ/2`. Text, page 2; DMS after (1.2). -/
def Q (γ : ℝ) : ℝ := QuantumZipper.Qc γ

/-- The logarithmic correction `Q log |f'|` of DMS (1.3). -/
def corr (γ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ := Q γ * Real.log ‖deriv f z‖

/-- Coordinate change: `f` maps `V` conformally into `U`, and `chg γ V f h = h ∘ f + Q log |f'|` is a
field on `V`. Text §3: `f^* h = h ∘ f + Q log |f'|`; DMS (1.3). -/
def chg (γ : ℝ) {U : Window} (V : Window) (f : ℂ → ℂ) (h : Fld U) : Fld V :=
  pullAdd V f (corr γ f) h

/-- `f` is a conformal map of `V` into `U`. -/
structure Conf (f : ℂ → ℂ) (V U : Window) : Prop where
  diff : DifferentiableOn ℂ f (points V)
  inj : InjOn f (points V)
  maps : MapsTo f (points V) (points U)

/-- `f` is a conformal map of `V` onto `U`. -/
def ConfOnto (f : ℂ → ℂ) (V U : Window) : Prop :=
  DifferentiableOn ℂ f (points V) ∧ BijOn f (points V) (points U)

theorem ConfOnto.conf {f : ℂ → ℂ} {V U : Window} (h : ConfOnto f V U) : Conf f V U :=
  ⟨h.1, h.2.injOn, h.2.mapsTo⟩

theorem Conf.deriv_ne {f : ℂ → ℂ} {V U : Window} (h : Conf f V U) {z : ℂ} (hz : z ∈ points V) :
    deriv f z ≠ 0 :=
  QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen h.diff h.inj hz

theorem Conf.corr_cont {f : ℂ → ℂ} {V U : Window} (h : Conf f V U) (γ : ℝ) :
    ContinuousOn (corr γ f) (points V) := by
  refine continuousOn_const.mul (ContinuousOn.log ?_ fun z hz => norm_ne_zero_iff.2 (h.deriv_ne hz))
  exact ((h.diff.deriv V.isOpen).continuousOn).norm

theorem Conf.comp {f g : ℂ → ℂ} {U V W : Window} (hf : Conf f V U) (hg : Conf g W V) :
    Conf (f ∘ g) W U :=
  ⟨hf.diff.comp hg.diff hg.maps, hf.inj.comp hg.inj hg.maps, hf.maps.comp hg.maps⟩

/-- The coordinate change by a fixed chart is a measurable map of fields. -/
theorem measurable_chg (γ : ℝ) {f : ℂ → ℂ} {V U : Window} (h : Conf f V U) :
    Measurable (chg γ V f : Fld U → Fld V) :=
  Lib.N25_6.measurable_pullAdd_window h.diff h.inj h.maps (h.corr_cont γ)

/-- A quantum surface with `n` marked points in one embedding `(D, h, x_1, …, x_n)`: DMS Def. 1.1.
The domain is any open set, not necessarily connected. -/
structure Srf (n : ℕ) where
  dom : Window
  field : Fld dom
  mark : Fin n → Filter ℂ

/-- Admissible marks. An interior point is its neighbourhood filter. A boundary mark is an access:
text §3, "boundary marks given by nested nonempty relatively open sets eventually missing each
compact set, modulo mutual cofinality" (equality of filters is mutual cofinality). -/
def IsMark (U : Window) (F : Filter ℂ) : Prop :=
  (∃ z ∈ points U, F = 𝓝 z) ∨
  ∃ N : ℕ → Set ℂ, F.HasAntitoneBasis N ∧ (∀ n, IsOpen (N n) ∧ (N n).Nonempty ∧ N n ⊆ points U) ∧
    ∀ K ⊆ points U, IsCompact K → ∃ n, Disjoint (N n) K

def Srf.Valid {n : ℕ} (S : Srf n) : Prop := ∀ i, IsMark S.dom (S.mark i)

/-- The surface `ψ⁻¹ (D, h, x) = (ψ⁻¹ D, h ∘ ψ + Q log |ψ'|, ψ⁻¹ x)`, written with `ψ : V → D`:
the marks are carried back by `ψ⁻¹`. DMS (1.3) and Def. 1.1. -/
def Srf.pull (γ : ℝ) {n : ℕ} (S : Srf n) (V : Window) (ψ : ℂ → ℂ) : Srf n where
  dom := V
  field := chg γ V ψ S.field
  mark i := (S.mark i).comap ψ ⊓ 𝓟 (points V)

/-- Equality of quantum surfaces: DMS Def. 1.1. -/
def SameSrf (γ : ℝ) {n : ℕ} (S T : Srf n) : Prop :=
  ∃ ψ : ℂ → ℂ, ConfOnto ψ T.dom S.dom ∧ T = S.pull γ T.dom ψ

/-- The physical boundary point `x`, as an access of a domain which touches it from one side only. -/
def bdryMark (U : Window) (x : ℂ) : Filter ℂ := 𝓝 x ⊓ 𝓟 (points U)

/-- The mark at infinity. -/
def inftyMark (U : Window) : Filter ℂ := Bornology.cobounded ℂ ⊓ 𝓟 (points U)

/-- The doubly marked half-plane `(ℍ, h, 0, ∞)`. -/
def halfSrf (h : HField) : Srf 2 := ⟨hWin, h, ![bdryMark hWin 0, inftyMark hWin]⟩

/-- The doubly marked plane `(ℂ, h, 0, ∞)`. -/
def planeSrf (h : PlaneField) : Srf 2 := ⟨⊤, h, ![𝓝 0, inftyMark ⊤]⟩

end MoT
