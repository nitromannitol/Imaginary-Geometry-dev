import IGBlueprint.Lib.N43_5FinMovC
import IGBlueprint.Lib.N43_3Fin

/-!
# Node 43.5: twins

`Tw K w z w' z' E ρ g`: the symmetry `E` of the fields carries the input `(w, z)` to `(w', z')`; the points move by `ρ`, and on the sphere
by `g`. Kernels and Poisson words are carried back (`pull`). The identity, the mirror, the exchange, and compositions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin

/-- A symmetry between two inputs. -/
structure Tw (K : ℝ) (w w' : Word) (E : HField → HField) (ρ : ℂ → ℂ) (g : SphereMap) : Prop where
  meas : Measurable E
  law : (w.unsigned K).law.map E = (w'.unsigned K).law
  maps : MapsTo ρ H H
  isOpen : ∀ V : Set ℂ, IsOpen V → V ⊆ H → IsOpen (ρ '' V)
  sph : ∀ v ∈ H, g (pt v) = pt (ρ v)
  pull : ∀ {Y : Type} [MeasurableSpace Y] (F : HField → Y) (A : HField → Set ℂ) (M : HField → HField), AEMeasurable F (w'.unsigned K).law →
    (∀ h, IsOpen (A h) ∧ A h ⊆ H) → GreenGiven (w'.unsigned K).law (readSigma (w'.unsigned K).law F) id M A →
    ∃ M₂ : HField → HField, GreenGiven (w.unsigned K).law (readSigma (w.unsigned K).law (F ∘ E)) id M₂ (fun h => ρ '' A (E h)) ∧
      ∀ h, poissonPieces (dual K) (A (E h)) (M (E h)) → poissonPieces (dual K) (ρ '' A (E h)) (M₂ h)

variable {K : ℝ} {w w' w'' : Word}

theorem prob_unsigned (hK : 8 ≤ K) (w : Word) : IsProbabilityMeasure (w.unsigned K).law :=
  N43_2Fin.isProb_law (dual_flowing hK).1 (steps_valid K w)

theorem tw_id : Tw K w w id id id where
  meas := measurable_id
  law := Measure.map_id
  maps _ h := h
  isOpen V h _ := by rwa [image_id]
  sph _ _ := rfl
  pull F A M _ _ h := ⟨M, by simpa using h, fun h hp => by simpa using hp⟩

theorem tw_of_mov {E : HField → HField} {T : HTest → HTest} {c : HTest → ℝ} {ε : ℝ} {ρ : ℂ → ℂ} {g : SphereMap} (hK : 8 ≤ K) (mv : Mov E T c ε ρ)
    (hl : (w.unsigned K).law.map E = (w'.unsigned K).law) (hs : ∀ v ∈ H, g (pt v) = pt (ρ v))
    (hp : ∀ (A : Set ℂ) (M : HField), IsOpen A → A ⊆ H → poissonPieces (dual K) A M → poissonPieces (dual K) (ρ '' A) (E M)) :
    Tw K w w' E ρ g where
  meas := mv.meas
  law := hl
  maps := mv.maps
  isOpen V h h' := mv.isOpen_image h h'
  sph := hs
  pull F A M hF hA hG := by
    have := prob_unsigned hK w
    exact ⟨_, mv.green_pull hl hF (ae_of_all _ hA) hG, fun h h' => hp _ _ (hA _).1 (hA _).2 h'⟩

theorem tw_flip (hK : 8 ≤ K) (hw : w.ordered) : Tw K w w.swap flip (fun z => -star z) mirror :=
  tw_of_mov hK mov_flip (law_swap hw) (fun _ _ => rfl) fun _ _ h1 h2 h3 => pieces_flip h1 h2 h3

theorem tw_exch (hK : 8 ≤ K) (hw : w.ordered) : Tw K w (w.complement K) (exchangeField (dual K)) (fun z => -z⁻¹) exchange :=
  tw_of_mov hK (mov_exch (dual K)) (law_compl (K_pos hK) hw) (fun _ hv => N6_3.exchange_pt (ne_zero_of_H hv))
    fun _ _ h1 h2 h3 => pieces_exch h1 h2 h3

/-- Two symmetries one after the other. -/
theorem Tw.comp {E E' : HField → HField} {ρ ρ' : ℂ → ℂ} {g g' : SphereMap} (a : Tw K w w' E ρ g) (b : Tw K w' w'' E' ρ' g') :
    Tw K w w'' (E' ∘ E) (ρ ∘ ρ') (g ∘ g') where
  meas := b.meas.comp a.meas
  law := by rw [← Measure.map_map b.meas a.meas, a.law, b.law]
  maps := a.maps.comp b.maps
  isOpen V h h' := by
    rw [image_comp]
    exact a.isOpen _ (b.isOpen V h h') (by rintro _ ⟨v, hv, rfl⟩; exact b.maps (h' hv))
  sph v hv := by show g (g' (pt v)) = _; rw [b.sph v hv, a.sph _ (b.maps hv)]; rfl
  pull F A M hF hA hG := by
    obtain ⟨M₁, h1, h2⟩ := b.pull F A M hF hA hG
    have hF' : AEMeasurable (F ∘ E') (w'.unsigned K).law := AEMeasurable.comp_aemeasurable (by rw [b.law]; exact hF) b.meas.aemeasurable
    obtain ⟨M₂, h3, h4⟩ := a.pull (F ∘ E') (fun h => ρ' '' A (E' h)) M₁ hF' (fun h => ⟨b.isOpen _ (hA _).1 (hA _).2, by
      rintro _ ⟨v, hv, rfl⟩; exact b.maps ((hA _).2 hv)⟩) h1
    refine ⟨M₂, ?_, fun h hh => ?_⟩
    · have e : (fun h => (ρ ∘ ρ') '' A ((E' ∘ E) h)) = fun h => ρ '' (ρ' '' A (E' (E h))) := funext fun h => image_comp _ _ _
      rw [e]; exact h3
    · rw [image_comp]; exact h4 h (h2 _ hh)

/-- The open part of a moved curve. -/
theorem Tw.off_map {E : HField → HField} {ρ : ℂ → ℂ} {g : SphereMap} (a : Tw K w w' E ρ g) {r : ℝ → ℝ} {τ : Side → Side} (hs : Symm g r τ)
    (c : Curve) : off (c.map g) = ρ '' off c := by
  have hb : ∀ v ∈ H, ρ (ρ v) = v := fun v hv => by
    have h1 := hs.invol (pt v)
    rw [a.sph v hv, a.sph _ (a.maps hv)] at h1
    exact OnePoint.coe_injective h1
  ext v
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨ρ v, ⟨a.maps h1, fun h3 => h2 ?_⟩, hb v h1⟩
    show pt v ∈ (c.map g).trace
    rw [hs.trace]
    exact ⟨pt (ρ v), h3, by rw [a.sph _ (a.maps h1), hb v h1]⟩
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    refine ⟨a.maps h1, fun h3 => h2 ?_⟩
    have h4 : pt (ρ u) ∈ (c.map g).trace := h3
    rw [hs.trace, ← a.sph u h1] at h4
    obtain ⟨p, hp, h5⟩ := h4
    rw [hs.inj h5] at hp; exact hp

end IGBlueprint.Lib.N43_5Fin
