import IGBlueprint.Lib.N34_4MarkMeasurable
import IGBlueprint.Lib.N34_4MarkPreimage

/-! The preimages of the mark and of the points of `planeList` under the lens at the mark are a
measurable function of the first ray (node 34.4).

The preimage of one point is a Borel function of the closed chart (`exists_mark_preimage`),
and whether the lens contains the point is Borel too (`window_read`), so the same holds for any
lens read from a measurable closed chart (`lens_inverse`). The chart of the lens at the mark
is measurable (`markLens_chart`), and its projection is injective almost surely for the law of
the first ray (`ae_based_injective`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N34_3 (fp rayA rayB fieldS)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The marked point `m`, then the points of `planeList`. -/
def pts (m : ℂ) : ℕ → ℂ
  | 0 => m
  | n+1 => planeList n

/-- `ζ` is the preimage of `v` under `f`, and lies off the half-plane when there is none. -/
def Inv (f : Lens) (v ζ : ℂ) : Prop :=
  (v ∈ f.physical → ζ ∈ QuantumZipper.H ∧ f.project ζ = v) ∧
    (v ∉ f.physical → ζ ∉ QuantumZipper.H)

/-- One Borel function of the closed chart inverts every valid lens with injective projection
at the point `v`. -/
theorem exists_inverse_reading (v : ℂ) :
    ∃ ζ : SphereMap → ℂ, Measurable ζ ∧ ∀ l : Lens, l.valid → InjOn l.project QuantumZipper.H →
      ∀ F : SphereMap, EqOn F l.chart (closure half) → Inv l v (ζ F) := by
  have hI : (-Complex.I) ∉ QuantumZipper.H := fun h => by
    have : (0:ℝ) < (-Complex.I).im := h
    norm_num at this
  by_cases hv : v = 0
  · refine ⟨fun _ => -Complex.I, measurable_const, fun l _ _ F _ => ⟨fun h => ?_, fun _ => hI⟩⟩
    obtain ⟨u, _, hu⟩ := h
    exact absurd (hu.trans hv) (Complex.exp_ne_zero u)
  · obtain ⟨W, hWm, hW⟩ := window_read v hv
    obtain ⟨ζ, hζm, hζ⟩ := exists_mark_preimage v hv
    refine ⟨fun F => if F ∈ W then ζ F else -Complex.I, Measurable.ite hWm hζm measurable_const,
      fun l hl hinj F hF => ⟨fun h => ?_, fun h => ?_⟩⟩
    · dsimp only
      rw [if_pos ((hW l hl F hF).2 h)]
      exact hζ l hl hinj h F hF
    · dsimp only
      rw [if_neg (fun c => h ((hW l hl F hF).1 c))]
      exact hI

/-- The preimages of a sequence of points under a lens read from a measurable closed chart. -/
theorem lens_inverse {X : Type} [MeasurableSpace X] (l : X → Lens) (G : X → SphereMap)
    (hG : ∀ u, Measurable fun a => G a u) (v : ℕ → ℂ) :
    ∃ Z : X → ℕ → ℂ, Measurable Z ∧ ∀ a, (l a).valid → InjOn (l a).project QuantumZipper.H →
      EqOn (G a) (l a).chart (closure half) → ∀ n, Inv (l a) (v n) (Z a n) := by
  choose ζ hζm hζ using fun n => exists_inverse_reading (v n)
  have hGm : Measurable G := measurable_pi_iff.2 hG
  exact ⟨fun a n => ζ n (G a),
    measurable_pi_iff.2 fun n => (hζm n).comp hGm,
    fun a hv hi he n => hζ n (l a) hv hi (G a) he⟩

/-- For the law of the first ray, every lens based on it has an injective projection. -/
theorem ae_based_injective (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H γ)
    (h29_8 : type_of% @IGBlueprint.n29_8) :
    ∀ᵐ a ∂P.map (rayA γ), ∀ l : Lens, l.based (fp k) (π/2) a →
      InjOn l.project QuantumZipper.H := by
  obtain ⟨hp, hk4, hdk⟩ := seed_facts k S.hk
  obtain ⟨Ω', mΩ', sb, P', h', γ', hg', hlaw⟩ :=
    conic_standard (fp k) P _ H γ hp hk4 S.hc
  have : IsProbabilityMeasure P' := hg'.2.1
  set θ : Fin 2 → ℝ := ![π/2, 3*π/2] with hθ
  have hθ0 : θ 0 = π/2 := by simp [hθ]
  have hθ1 : θ 1 = 3*π/2 := by simp [hθ]
  have hd : θ 1 - θ 0 ∈ Ioo 0 ((fp k).r/(fp k).σ) := by rw [hθ0, hθ1]; exact hdk
  have h298 : ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
      flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
      θ 1 < (Seed.flow k α β).r/chi k →
      ∀ h, conicPair (Seed.flow k α β) P θ h γ →
        Conditional P (fun x => (γ x 0).ground)
          (fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField (Seed.flow k α β) (h x)))
          (LensGraphs (Seed.flow k α β) (θ 0) (θ 1)) :=
    fun k α β P θ γ a b c d e h hc => ((h29_8 k α β P θ γ a b c d e).1 h hc).2
  have htri : AEMeasurable (triple k γ H) P := triple_aemeasurable k P H γ S.hk S.hc @h298
  have htri' : AEMeasurable (triple k γ' h') P' :=
    triple_aemeasurable k P' h' γ' S.hk hg' @h298
  have hA : P'.map (fun y => (γ' y 0).ground) = P.map (rayA γ) := by
    have e1 : P'.map (fun y => (γ' y 0).ground) = (P'.map (triple k γ' h')).map Prod.fst :=
      (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable htri').symm
    have e2 : P'.map (triple k γ' h') = P.map (triple k γ H) := hlaw
    rw [e1, e2]
    exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable htri
  have hgm : AEMeasurable (fun y => (γ' y 0).ground) P' :=
    measurable_fst.comp_aemeasurable htri'
  have hge : ∀ᵐ y ∂P', (γ' y 0).ground = hgm.mk _ y := hgm.ae_eq_mk
  have hr : ∀ᵐ y ∂P', hgm.mk _ y ∈ goodRays := by
    filter_upwards [conic_continuous (fp k) P' θ h' γ' hp hk4 hg', hge] with y h1 h2
    rw [← h2]; exact h1.1
  have : StandardBorelSpace goodRays := goodRays_standard
  have : (ae P').NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P')
  have : Nonempty goodRays := by
    obtain ⟨y, hy⟩ := hr.exists
    exact ⟨⟨_, hy⟩⟩
  have hQ : ∀ᵐ y ∂P', ∀ l : Lens, l.based (fp k) (π/2) (hgm.mk _ y) →
      InjOn l.project QuantumZipper.H := by
    filter_upwards [gap_injective (fp k) P' θ h' γ' hp hk4 hg' hd 0, hge] with y h1 h2 l hl
    rw [← h2, ← hθ0] at hl
    exact (h1 l hl).1
  rw [← hA, Measure.map_congr hgm.ae_eq_mk]
  exact ae_map_standard P' _ hgm.measurable_mk (Subtype.val : goodRays → Ray)
    (MeasurableEmbedding.subtype_coe goodRays_measurable)
    (hr.mono fun y hy => ⟨⟨_, hy⟩, rfl⟩) _ hQ

/-- Piece 1 of `mark_pocket`: the preimages under the marked lens are a measurable function of
the first ray. -/
theorem mark_inverse (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (w : ℂ) (hw : w ≠ z)
    (hm : ∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧
      w-z ∈ f.physical) :
    ∃ Z : Ray → ℕ → ℂ, Measurable Z ∧
      ∀ᵐ a ∂P.map (rayA γ), ∀ n, Inv (markLens k (w-z) a) (pts (w-z) n) (Z a n) := by
  obtain ⟨G, hG, hGe⟩ := markLens_chart k P z h L R H γ S h29_7 h29_8 w hw hm
  obtain ⟨Z, hZm, hZ⟩ := lens_inverse (markLens k (w-z)) G hG (pts (w-z))
  refine ⟨Z, hZm, ?_⟩
  filter_upwards [hGe, hm, ae_based_injective k P z h L R H γ S h29_8] with a he hma hinj
  have spec : (markLens k (w-z) a).based (fp k) (π/2) a ∧ (markLens k (w-z) a).scaled ∧
      w-z ∈ (markLens k (w-z) a).physical := Classical.epsilon_spec hma
  exact hZ a spec.1.1.1 (hinj _ spec.1) he

end IGBlueprint.Lib.N34_4
