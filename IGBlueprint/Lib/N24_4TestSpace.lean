import IGBlueprint.Lib.N24_4WeakMix

/-! Interpret matrix coefficients as ordinary mixed integrals. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate
namespace IGBlueprint.Lib.N24_4

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {T : Ω → Ω} {s : Set (Ω → ℂ)} {f g : Ω → ℂ}

def separates (P : Measure Ω) (s : Set (Ω → ℂ)) (f : Ω → ℂ) : Prop :=
  ∀ w : Ω → ℂ, Integrable w P → (∀ u ∈ s, (∫ x, u x * w x ∂P) = 0) →
    (∫ x, f x * w x ∂P) = 0

def testSpace (P : Measure Ω) (s : Set (Ω → ℂ)) : Set (Lp ℂ 2 P) :=
  {z | ∃ u ∈ s, (z : Ω → ℂ) =ᵐ[P] u}

theorem inner_integral {a b : Lp ℂ 2 P} (ha : (a : Ω → ℂ) =ᵐ[P] f)
    (hb : (b : Ω → ℂ) =ᵐ[P] g) :
    ⟪a,b⟫_ℂ = ∫ x, conj (f x) * g x ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha,hb] with x hx hy
  rw [hx,hy,RCLike.inner_apply']

theorem detected_test (hs : ∀ u ∈ s, MemLp u 2 P)
    (hc : ∀ u ∈ s, (fun x => conj (u x)) ∈ s)
    (hf : MemLp f 2 P) (he : separates P s (fun x => conj (f x))) :
    detected (testSpace P s) (hf.toLp f) := by
  intro w hw
  rw [inner_integral hf.coeFn_toLp (EventuallyEq.rfl (f := (w : Ω → ℂ)))]
  refine he w ((Lp.memLp w).integrable (by norm_num)) ?_
  intro u hu
  have h := hs _ (hc u hu)
  have hh := hw (h.toLp _) ⟨_,hc u hu,h.coeFn_toLp⟩
  rw [inner_integral h.coeFn_toLp (EventuallyEq.rfl (f := (w : Ω → ℂ)))] at hh
  simpa only [starRingEnd_self_apply] using hh

def factors (P : Measure Ω) (T : Ω → Ω) (f g : Ω → ℂ) : Prop :=
  Tendsto (fun n : ℕ => ∫ x, f x * g (T^[n] x) ∂P) atTop
    (𝓝 ((∫ x, f x ∂P) * ∫ x, g x ∂P))

def transport (hT : MeasurePreserving T P P) (n : ℕ) : Lp ℂ 2 P →ₗᵢ[ℂ] Lp ℂ 2 P :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (hT.iterate n)

theorem factors_iff (hT : MeasurePreserving T P P) {a b e : Lp ℂ 2 P}
    (ha : (a : Ω → ℂ) =ᵐ[P] f) (hb : (b : Ω → ℂ) =ᵐ[P] g)
    (he : (e : Ω → ℂ) =ᵐ[P] fun _ => (1 : ℂ)) :
    factors P T (fun x => conj (f x)) g ↔
      Tendsto (fun n => ⟪a,transport hT n b⟫_ℂ) atTop (𝓝 (⟪a,e⟫_ℂ * ⟪e,b⟫_ℂ)) := by
  have h (n : ℕ) : (transport hT n b : Ω → ℂ) =ᵐ[P] fun x => g (T^[n] x) :=
    (Lp.coeFn_compMeasurePreserving b (hT.iterate n)).trans
      ((hT.iterate n).quasiMeasurePreserving.ae hb)
  simp only [factors,inner_integral ha he,inner_integral he hb,inner_integral ha (h _),
    mul_one,map_one,one_mul]

end IGBlueprint.Lib.N24_4
