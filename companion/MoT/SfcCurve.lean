import IGBlueprint.S32Contour

/-!
# The whole-plane space-filling curve from ∞ to ∞

Text: Section 17, "Conventions for the curve"; paper: the paragraphs before Theorem 1.9.

The curve is the ordinary plane contour of the Imaginary Geometry library: `IGBlueprint.planeContour k` is one Borel function
of the whole-plane field modulo `2πχ`, `IGBlueprint.contourLaw k` its law, for every `0 < k < 4` (`k = γ²`, `K = 16/k > 4`);
see `IGBlueprint.n32_2` (existence, area time, uniqueness for all dense families) and `IGBlueprint.n32_3` (the two frontier
walks at a visit, field and curve determine each other). `IGBlueprint.Contour` is a bare function `η : ℝ → ℂ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

/-- The law of the whole-plane space-filling SLE of parameter `16/γ²` from `∞` to `∞`, in Lebesgue area time, with the
first visit of the origin at time zero. -/
def curveLaw (γ : ℝ) : Measure Contour := contourLaw (γ ^ 2)

/-- Re-rooting at the time `t`: "shifting time by `t` and translating the new root to zero", `η(· + t) - η(t)`. -/
def reroot (c : Contour) (t : ℝ) : Contour := ⟨fun s => c.η (t + s) - c.η t⟩

/-- Change of clock. -/
def retime (c : Contour) (τ : ℝ → ℝ) : Contour := ⟨c.η ∘ τ⟩

/-- Rotation about the origin. -/
def rotate (θ : ℝ) (c : Contour) : Contour := ⟨fun t => cis θ * c.η t⟩

/-- The similarity `z ↦ a z`. The clock is not changed. -/
def dilate (a : ℂ) (c : Contour) : Contour := ⟨fun t => a * c.η t⟩

/-- The hull at time `t`: the closed set filled up to `t`; `P_t` of the text. -/
def past (c : Contour) (t : ℝ) : Set ℂ := c.η '' Iic t

/-- The closed set filled after `t`; `F_t` of the text. -/
def future (c : Contour) (t : ℝ) : Set ℂ := c.η '' Ici t

/-- The common boundary `Γ_t` of past and future. -/
def cut (c : Contour) (t : ℝ) : Set ℂ := past c t ∩ future c t

/-- `μ(η([s,t])) = t - s`. For `μ` Lebesgue measure this is `Contour.areaTime`, for the quantum area it is the clock of 1.9. -/
def MeasureTime (μ : Measure ℂ) (c : Contour) : Prop :=
  ∀ s t, s ≤ t → μ (c.interval s t) = ENNReal.ofReal (t - s)

/-- The signed `μ`-mass of the curve between the times `0` and `t`. -/
def clock (μ : Measure ℂ) (c : Contour) (t : ℝ) : ℝ :=
  if 0 ≤ t then (μ (c.interval 0 t)).toReal else -(μ (c.interval t 0)).toReal

/-- The curve parametrized by `μ`, with the time zero kept: the "reparametrized according to area" of 1.9. Meaningful when
`clock μ c` is a bijection of the line, see `clocked_unique`. -/
def clocked (μ : Measure ℂ) (c : Contour) : Contour := retime c (Function.invFun (clock μ c))

/-! ### The two directed frontier walks at a time -/

/-- The two walks at the origin as one Borel function of the curve: left, that is the flow line of angle `π/2` from `0`,
and right, that of angle `-π/2`, both directed from `0` to `∞`. By `IGBlueprint.n32_3` the curve determines them. -/
def WalkVersion (k : ℝ) (F : Contour → Curve × Curve) : Prop :=
  Measurable F ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (L R : Ω → Ray), IsProbabilityMeasure P →
    ordinarySample P (.plane (period k)) k 0 (π / 2) h L →
    ordinarySample P (.plane (period k)) k 0 (-π / 2) h R →
    ∀ᵐ x ∂P, F (ordinaryContour k (h x)) = (planeBranch 0 (L x), planeBranch 0 (R x))

def rootWalks (k : ℝ) : Contour → Curve × Curve := Classical.epsilon (WalkVersion k)

/-- The directed frontier walk of colour `i` at the time `t`, from `η(t)` to `∞`. The curve may have any increasing clock: it
is re-rooted at `t` and put into area time before the walks are read. The colours are those of the rays of the field `H`
(`left` for the angle `π/2`), "the physical left and right labels of the outward future". A function on almost all curves, so
to be used at prescribed times and at Lebesgue almost every time. The walks at all times are in `SfcTree`. -/
def walk (k : ℝ) (c : Contour) (t : ℝ) (i : Side) : Curve :=
  let W := rootWalks k (clocked volume (reroot c t))
  (i.select W.1 W.2).map (translate (c.η t))

/-! ### First tests -/

theorem flowing_sq {γ : ℝ} (h : γ ∈ Ioo 0 2) : flowing (γ ^ 2) :=
  ⟨by have := h.1; positivity, by nlinarith [h.1, h.2]⟩

theorem measureTime_volume (c : Contour) : MeasureTime volume c ↔ c.areaTime := Iff.rfl

theorem reroot_zero {c : Contour} (h : c.η 0 = 0) : reroot c 0 = c := by
  cases c; simp only [reroot] at *; simp [h]

theorem reroot_origin (c : Contour) (t : ℝ) : (reroot c t).η 0 = 0 := by simp [reroot]

theorem reroot_reroot (c : Contour) (s t : ℝ) : reroot (reroot c s) t = reroot c (s + t) := by
  simp [reroot, add_assoc]

theorem clock_eq {μ : Measure ℂ} {c : Contour} (h : MeasureTime μ c) (t : ℝ) : clock μ c t = t := by
  unfold clock
  split_ifs with h0
  · rw [h 0 t h0, sub_zero, ENNReal.toReal_ofReal h0]
  · have h1 : t ≤ 0 := (not_le.1 h0).le
    rw [h t 0 h1, ENNReal.toReal_ofReal (by linarith)]; ring

theorem interval_retime (c : Contour) (τ : ℝ ≃o ℝ) (s t : ℝ) :
    (retime c τ).interval s t = c.interval (τ s) (τ t) := by
  simp only [Contour.interval, retime, image_comp, OrderIso.image_Icc]

theorem clock_retime (μ : Measure ℂ) (c : Contour) (τ : ℝ ≃o ℝ) (h0 : τ 0 = 0) (t : ℝ) :
    clock μ (retime c τ) t = clock μ c (τ t) := by
  have h : 0 ≤ τ t ↔ 0 ≤ t := by rw [← h0, τ.le_iff_le, h0]
  simp only [clock, interval_retime, h0, h]

/-- The area-timed curve is the only one: every increasing change of clock which keeps zero and leads to the clock `μ` is
the one of `clocked`. -/
theorem clocked_unique {μ : Measure ℂ} {c a : Contour} (h : MeasureTime μ a) (τ : ℝ ≃o ℝ) (h0 : τ 0 = 0)
    (hc : c = retime a τ) : clocked μ c = a := by
  have h1 : clock μ c = τ := by
    ext t; rw [hc, clock_retime μ a τ h0, clock_eq h]
  have h2 : ∀ s, Function.invFun (clock μ c) s = τ.symm s := fun s => by
    rw [h1, ← τ.injective.eq_iff, τ.apply_symm_apply]
    exact Function.invFun_eq ⟨τ.symm s, τ.apply_symm_apply s⟩
  cases a with | mk η =>
  subst hc
  refine congrArg Contour.mk (funext fun s => ?_)
  show η (τ (Function.invFun (clock μ (retime ⟨η⟩ τ)) s)) = η s
  rw [h2, τ.apply_symm_apply]

theorem clocked_self {μ : Measure ℂ} {c : Contour} (h : MeasureTime μ c) : clocked μ c = c :=
  clocked_unique h (OrderIso.refl ℝ) rfl (by simp [retime])

theorem reroot_retime (c : Contour) (τ : ℝ ≃o ℝ) (t : ℝ) :
    ∃ τ' : ℝ ≃o ℝ, τ' 0 = 0 ∧ reroot (retime c τ) t = retime (reroot c (τ t)) τ' := by
  refine ⟨((OrderIso.addLeft t).trans τ).trans (OrderIso.addLeft (-τ t)), by simp, ?_⟩
  simp [reroot, retime, Function.comp_def]

theorem areaTime_reroot {c : Contour} (h : c.areaTime) (t : ℝ) : (reroot c t).areaTime := by
  intro s u hsu
  have e : (reroot c t).interval s u = (fun z => z + -c.η t) '' c.interval (t + s) (t + u) := by
    rw [Contour.interval, Contour.interval, image_image, ← image_const_add_Icc, image_image]
    simp [reroot, sub_eq_add_neg]
  rw [e, image_add_right, measure_preimage_add_right, h _ _ (by linarith)]
  congr 1; ring

/-- The walks do not depend on the clock of the curve. -/
theorem walk_retime (k : ℝ) {c : Contour} (h : c.areaTime) (τ : ℝ ≃o ℝ) (t : ℝ) (i : Side) :
    walk k (retime c τ) t i = walk k c (τ t) i := by
  obtain ⟨τ', h0, h1⟩ := reroot_retime c τ t
  have h2 := areaTime_reroot h (τ t)
  simp only [walk, h1, clocked_unique h2 τ' h0 rfl, clocked_self (μ := volume) h2]
  rfl

/-- Almost every curve: proper, onto, in area time and at `0` for the first time at time zero. -/
theorem curveLaw_good {γ : ℝ} (h : γ ∈ Ioo 0 2) : ∀ᵐ c ∂curveLaw γ, c.atArea ∧ c.centered :=
  (n32_2 _ (flowing_sq h)).2

theorem past_union_future {c : Contour} (h : Function.Surjective c.η) (t : ℝ) : past c t ∪ future c t = univ := by
  rw [past, future, ← image_union, Iic_union_Ici, image_univ, h.range_eq]

end MoT.Sfc
