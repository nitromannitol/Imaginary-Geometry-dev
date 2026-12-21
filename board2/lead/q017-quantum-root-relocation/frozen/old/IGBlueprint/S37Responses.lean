import IGBlueprint.SlitViews
import IGBlueprint.S29Cones

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A sampling description of the proper-domain conditional law.
Once the first marked ray is fixed, each open face carries its own
response, sampled even on outcomes where that face is never entered. -/

namespace SlitFace

variable {U : Window}

def response (F : Window → Patch → Response) (C : Window) (h : Fld U) :=
  F C ⟨C,restrictField C h⟩

def observation (F : Window → Patch → Response) (C : Window) (x : MaxPair U) :=
  (response F C x.2,restrictField C x.2)

def read (F : Window → Patch → Response) (C : Window) (x : MaxPair U) :=
  (response F C x.2,(⟨C,restrictField C x.2⟩ : Patch))

def chord (d : SlitFace) (p : Seed) (a : Ray) (θ φ : ℝ) (J : Measure (Reply d.C))
    (B : Window) :=
  let w := coneWord p ((φ-θ)*p.σ)
  ∃ (s : ℝ × ℝ) (l : Lens), d.closes = some s ∧ d.sealed p B a s l ∧
    HasLawOn J (fun x => (graphPath p.q w (l.field p φ x.2),l.field p φ x.2))
      (paired p.q w) ∧
    ∀ᵐ x ∂J, x.1.endsAt ((graphPath p.q w (l.field p φ x.2)).map (l.chartAt 0))

def reply (d : SlitFace) (p : Seed) (a : Ray) (θ φ : ℝ) (B : Window)
    (J : Measure (Reply d.C)) :=
  let Δ := (φ-θ)*p.σ
  let l := (p.r-Δ)/lam p.q-2
  let r := Δ/lam p.q-2
  Recovers J Prod.snd Prod.fst ∧
  (∀ᵐ x ∂J, x.1.valid B ∧ (x.1.closed = true →
    ∃ v, d.closes = some v ∧ ∃ b, x.1.endsAt b ∧ b.finish = pt (Ray.atPoint B 0 a v.1))) ∧
  ∃ M : Fld d.C,
    HarmonicDist M (points d.C) ∧ J.map Prod.snd = gffLaw d.C (hvalue M) ∧
    if insideCompactly d.C B then d.chord p a θ φ J B else
      (∃ v : SlitView, v.followsBanks d B a) ∧
      (∀ v : SlitView, v.followsBanks d B a →
        v.inherited d.C p φ l r (Curve.const (v.f (pt 0))) M J) ∧
      allFreeTips p φ J

def decomposition (p : Seed) (U : Window) (a : Ray) (D₀ : Window → SlitFace) :=
  let A := points U \ Ray.rangeAt U 0 a
  (∀ C, IsComp A (points C) ↔ (D₀ C).C = C ∧ (D₀ C).valid p U a) ∧
    ∀ C B, IsComp A (points C) → IsComp A (points B) → C ≠ B →
      (D₀ C).inOrder (D₀ B) ∨ (D₀ B).inOrder (D₀ C)

def follows (a q : Ray) (D₀ : Window → SlitFace) (R : Window → Response) (B : Window) :=
  let A := points B \ Ray.rangeAt B 0 a
  let reached := fun C => (Ray.inFace B q C).Nonempty
  Ray.escapes B 0 q ∧
  {t | Ray.live B q t} ⊆ closure {t | Ray.live B q t ∧ Ray.atPoint B 0 q t ∈ A} ∧
  ∀ C, IsComp A (points C) →
    (reached C ↔ ∀ V, IsComp A (points V) → (D₀ V).inOrder (D₀ C) → (R V).closed = true) ∧
    (reached C → Ray.recordsFace B q C (R C)) ∧
    ∀ V, IsComp A (points V) → (D₀ C).inOrder (D₀ V) →
      ∀ s ∈ Ray.inFace B q C, ∀ t ∈ Ray.inFace B q V, s < t

def system (p : Seed) (θ φ : ℝ) (a : Ray) (J : Measure (MaxPair U)) :=
  let A := points U \ Ray.rangeAt U 0 a
  ∃ (D₀ : Window → SlitFace) (F : Window → Patch → Response),
    decomposition p U a D₀ ∧
    (∀ C, IsComp A (points C) →
      (D₀ C).reply p a θ φ U (J.map (observation F (D₀ C).C)) ∧
      Positive J {x | (Ray.inFace U x.1 C).Nonempty}) ∧
    (∀ (n : ℕ) (C : Fin n → Window), Function.Injective C →
      (∀ i, IsComp A (points (C i))) → iIndepFun (fun i => read F (C i)) J) ∧
    (∀ᵐ x ∂J, follows a x.1 D₀ (fun C => response F C x.2) U) ∧
    Recovers J (fun x C => if IsComp A (points C) then response F C x.2 else default)
      (Ray.geometry U 0 ∘ Prod.fst)

end SlitFace

/-- 37.4. First a single real mark, hence a product of
component responses. Mix over that mark for unmarked data. -/
theorem n37_4 {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω]
    (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω) (hd : d.valid P m) :
    let Y := fun x => (d.second x,d.h x)
    ∃ (L : OpenPath → Measure Ray) (K : Ray → Measure (MaxPair U)),
      Given P d.seen d.first L ∧ Given P d.first Y K ∧
      (∀ᵐ a ∂P.map d.first, SlitFace.system p (d.θ 0) (d.θ 1) a (K a)) ∧
      Given P d.seen Y (fun z => (L z).bind K) := by
  sorry

end IGBlueprint
