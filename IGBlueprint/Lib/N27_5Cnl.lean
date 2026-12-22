import IGBlueprint.Lib.N27_5FinCon

/-!
# Node 27.5: from general windows to discs

`push_disint`: a disintegration of a law of samples is moved by a map which keeps the observation.
`family_map`: a family over a proper window is moved to another sample space. `conicPath_of`: `ConicPath` is the
case of two concentric discs and of a subfamily with one angle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- **A disintegration is moved by a map of the samples which keeps the observation.** -/
theorem push_disint {X S S' : Type} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace S']
    {Λ : Measure S} [SFinite Λ] {R : S → X} {R' : S' → X} (hR : Measurable R) (hR' : Measurable R')
    {T : S → S'} (hT : Measurable T) (hRT : ∀ e, R' (T e) = R e) {κ : Kernel X S} [IsMarkovKernel κ]
    (hκ : (Λ.map fun e => (R e, e)) = (Λ.map R) ⊗ₘ κ) :
    ((Λ.map T).map fun e => (R' e, e)) = ((Λ.map T).map R') ⊗ₘ κ.map T := by
  have e1 : (Λ.map T).map R' = Λ.map R := by
    rw [Measure.map_map hR' hT]; exact congrArg (fun f => Λ.map f) (funext hRT)
  have m1 : Measurable fun e : S' => (R' e, e) := hR'.prodMk measurable_id
  have m2 : Measurable fun e : S => (R e, e) := hR.prodMk measurable_id
  have e2 : ((Λ.map T).map fun e => (R' e, e)) = (Λ.map fun e => (R e, e)).map (Prod.map id T) := by
    rw [Measure.map_map m1 hT, Measure.map_map (measurable_id.prodMap hT) m2]
    exact congrArg (fun f => Λ.map f) (funext fun e => Prod.ext (hRT e) rfl)
  rw [e1, e2, hκ, Measure.compProd_map hT]

/-- **A family over a proper window is moved to another sample space.** -/
theorem family_map {ι Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W] {P : Measure Ω} {b : Background}
    {k : ℝ} {z : ι → ℂ} {θ : ι → ℝ} {h : W → Fld b.U} {γ : W → ι → Ray} {T : Ω → W} (hU : b.U ≠ ⊤)
    (hT : Measurable T) (hh : Measurable h) (hγ : Measurable γ)
    (hs : OrdinaryFamily b k P z θ (fun x => h (T x)) fun x => γ (T x)) :
    OrdinaryFamily b k (P.map T) z θ h γ := by
  obtain ⟨h0, h1, h2, h3, h4, K, h5, h6⟩ := hs
  have hP : IsProbabilityMeasure (P.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 h2
  have e : (P.map T).map h = P.map fun x => h (T x) := Measure.map_map hh hT
  refine ⟨h0, h1, hP, ⟨hh.aemeasurable, e.trans h3.2⟩, fun i => ?_, K, (N9_4Fin.given_map hT hh hγ).2 h5, ?_⟩
  · obtain ⟨k1, -, k3⟩ := h4 i
    have hi : Measurable fun y => γ y i := (measurable_pi_apply i).comp hγ
    refine ⟨k1, hi.aemeasurable, (ite_eq_right hU).mpr ?_⟩
    have k4 := (ite_eq_right hU ▸ k3 : HasLawOn P _ _)
    have hm : Measurable fun y => (γ y i, moveField (around b.U (z i)) (z i) (θ i * (Seed.flow k 0 0).σ) (h y)) :=
      hi.prodMk ((measurable_moveField around_maps).comp hh)
    exact ⟨hm.aemeasurable, (Measure.map_map hm hT).trans k4.2⟩
  · rw [e]; exact h6

/-- The rays of a sequence of seeds, as a sample of the standard space. -/
def subS {V : Window} (π : ℕ → ℕ) (e : Std V) : Std V := (e.1, fun i => e.2 (π i))

theorem measurable_subS {V : Window} (π : ℕ → ℕ) : Measurable (subS (V := V) π) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun i => (measurable_pi_apply (π i)).comp measurable_snd)

/-- **`ConicPath` from general windows.** -/
theorem conicPath_of {k : ℝ} (hG : ConicPathG k) : ConicPath k := by
  intro Ω _ P b p θ h γ l q ρ Λ z φ κ hP hρ hS hΛ hκ k1 π φ₀ m hπ hφ hd ho
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := q) hρ
  have hOV : insideCompactly (ballWin q (ρ / 2)) (ballWin q ρ) := inside_disc (by linarith)
  have hOV' : ballWin q (ρ / 2) ≤ ballWin q ρ := fun w hw => hOV.2 (subset_closure hw)
  have hOne : (points (ballWin q (ρ / 2))).Nonempty := (disc_facts (q := q) (half_pos hρ)).1.1
  have hPΛ : IsProbabilityMeasure Λ := hΛ.2.2.1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := id hS
  have hlawF : Λ.map Prod.fst = gffLaw (ballWin q ρ) 0 := hΛ.2.2.2.1.2.trans (ite_eq_right g2)
  have hR0 : Measurable (restrictField (ballWin q (ρ / 2)) : Fld (ballWin q ρ) → _) :=
    N25_2.measurable_restrictField hOV'
  have hRm : Measurable fun e : Std (ballWin q ρ) => restrictField (ballWin q (ρ / 2)) e.1 := hR0.comp measurable_fst
  have hT := measurable_subS (V := ballWin q ρ) π
  have eR : (Λ.map (subS π)).map (fun e : Std (ballWin q ρ) => restrictField (ballWin q (ρ / 2)) e.1) =
      (gffLaw (ballWin q ρ) 0).map (restrictField (ballWin q (ρ / 2))) := by
    rw [← hlawF, Measure.map_map hR0 measurable_fst, Measure.map_map hRm hT]; rfl
  have h1 : OrdinaryFamily (.proper (ballWin q ρ) 0) k (Λ.map (subS π)) (z ∘ π) (fun _ => φ₀) Prod.fst raysOf := by
    have h2 := ordinary_precomp hΛ π hπ
    rw [show φ ∘ π = fun _ => φ₀ from funext hφ] at h2
    exact family_map (b := .proper (ballWin q ρ) 0) (h := Prod.fst) (γ := raysOf) (T := subS π) g2 hT measurable_fst
      measurable_raysOf h2
  have h3 := hG P b p θ h γ (ballWin q (ρ / 2)) l (ballWin q ρ) (Λ.map (subS π)) (z ∘ π) φ₀ (κ.map (subS π)) hP
    ⟨a1, a2, a3, a4, a5, hOV'.trans a6, over_mono hOV' a7⟩ h1 hd hOV'
    (by rw [eR]; exact field_ac a1 a3 a4 g1 a6 hOne hOV.1 hOV.2 a7) (Kernel.IsMarkovKernel.map _ hT)
    (push_disint hRm hRm hT (fun _ => rfl) k1) m ho
  filter_upwards [h3] with x hx
  rw [Kernel.map_apply _ hT] at hx
  filter_upwards [ae_of_ae_map hT.aemeasurable hx] with e he α β a hαβ hI hsub hmk
  have h4 := he q (ρ / 2) (by rw [points_ball]) α β hαβ hI hsub hmk
  have h5 : (fun i => psg (ballWin q ρ) z φ k (raysOf e) (π i)) =
      fun i => Passage.ray (ballWin q ρ) ((z ∘ π) i) (raysOf (subS π e) i) k φ₀ := funext fun i => by
    unfold psg; rw [hφ]; rfl
  rw [h5]; exact h4

end IGBlueprint.Lib.N27_5Fin
