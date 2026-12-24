import IGBlueprint.Lib.N53_1FinWChn
import IGBlueprint.Lib.N27_5FinAsmB
import IGBlueprint.Lib.N27_5Cnl
import IGBlueprint.Lib.N27_5CnlAll
import IGBlueprint.Lib.N27_5FinHR
import IGBlueprint.Lib.N27_5Closed

/-!
# Node 72.8, `LineRay`: a conic line is followed by an ordinary ray at every time

`Foll`: near its time `s` the passage `a` is a part of one ray of the list, whose past is in `O`. `followed`: for a conic ray on a sheet, a disc and a dense list of the disc there is almost surely
a field of the disc with its rays, which agrees with the field of the sheet on the half disc, such that all visits of the half disc are followed. If `ρ < avoid k` this is `N28_2Fin.Cast.rep`, also at
the times where the line meets itself (`Persistence` is proved: `N53_1Fin.persist_all`). Otherwise each time is fresh and the helpers of 27.5 (`ConicHelp`) follow.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Drl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_5Fin
open IGBlueprint.Lib.N25_6Fin (Alive)

variable {k : ℝ}

/-- **Near its time `s` the passage `a` is a part of a passage of the list**, whose past is in `O`. -/
def Foll (a : Passage) (c : ℕ → Passage) (s : ℝ) (O : Set ℂ) : Prop :=
  ∃ i, ∃ r t, ∃ τ : ℝ → ℝ, r < s ∧ s < t ∧ Fol a.pos (c i).pos r t τ ∧ τ t ∈ (c i).I ∧ ∀ u ∈ (c i).I, u ≤ τ t → (c i).pos u ∈ O

theorem foll_of_followed {a : Passage} {c : ℕ → Passage} {s : ℝ} {O : Set ℂ} (h : Followed a c k s O) : Foll a c s O := by
  obtain ⟨i, r, t, τ, h1, h2, -, h4, h5, h6⟩ := h
  exact ⟨i, r, t, τ, h1, h2, ⟨h4.cont, h4.mono, h4.pos⟩, h5.2.1 ⟨h5.1.le, le_rfl⟩, fun u hu hut => h6 (mem_earlier hu hut)⟩

/-- A fresh visit with helpers is followed. -/
theorem foll_of_help {a : Passage} {c : ℕ → Passage} {s α β : ℝ} {O : Set ℂ} (pa : IsPath a) (hf : a.fresh s) (hO : IsOpen O) (hα : α < s) (hβ : s < β)
    (hs : a.pos '' Icc α β ⊆ O) (H : Help a c k α β) : Foll a c s O := by
  obtain ⟨r, v, h1, h2, h3, h4, hfr⟩ := exists_freshInterval pa hf hα hβ
  have hr : a.pos r ∈ O := hs ⟨r, ⟨h1.le, by linarith⟩, rfl⟩
  obtain ⟨i, s₁, hs₁, σ, T, -, e1, f1, -⟩ := H r s v h1 h4 h2 h3 hfr O (hO.mem_nhds hr)
  refine ⟨i, s₁, v, σ, hs₁.2, h3, ⟨T.cont, T.mono, T.pos⟩, f1.2.1 ⟨f1.1.le, le_rfl⟩, fun u hu huv => ?_⟩
  rcases le_total u (σ s₁) with h5 | h5
  · exact e1 (mem_earlier hu h5)
  · obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc (hs₁.2.trans h3).le T.cont ⟨h5, huv⟩
    rw [T.pos w hw]
    exact hs ⟨w, ⟨by linarith [hs₁.1, hw.1], by linarith [hw.2]⟩, rfl⟩

/-- **Each visit of a conic ray in a half disc is followed by an ordinary ray of the disc.** -/
theorem followed (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b : Background} {p : Seed} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    {l : Sheet} (hlz : l.z = 0) {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hS : OnSheet P k b p θ h γ (ballWin q ρ) l) (m : ℤ) {φ : ℝ} (hφ : -θ * p.σ - m * p.r = -φ * chi k)
    {z : ℕ → ℂ} (hz : denseList (ballWin q ρ) z) (hfr : ¬ p.ρ < avoid k → ∀ᵐ x ∂P, ∀ s, (Passage.fromRay b.U l.z (γ x) p θ m).fresh s)
    {Q : Std (ballWin q ρ) → Prop} (hQ : ∀ Λ : Measure (Std (ballWin q ρ)), OrdinaryFamily (.proper (ballWin q ρ) 0) k Λ z (fun _ => φ) Prod.fst raysOf → ∀ᵐ y ∂Λ, Q y) :
    ∀ᵐ x ∂P, ∃ y : Std (ballWin q ρ), Q y ∧ restrictField (ballWin q (ρ / 2)) y.1 = l.field (ballWin q (ρ / 2)) p (h x) ∧
      ∀ s ∈ Alive (around b.U l.z) (γ x), l.marked b.U (γ x) s m → (Passage.fromRay b.U l.z (γ x) p θ m).pos s ∈ ball q (ρ / 4) →
        Foll (Passage.fromRay b.U l.z (γ x) p θ m) (fun i => Passage.ray (ballWin q ρ) (z i) (raysOf y i) k φ) s (ball q (ρ / 4)) := by
  set O := ballWin q (ρ / 2) with hO
  obtain ⟨g1, g2, g3⟩ := disc_facts (q := q) hρ
  have hOV : insideCompactly O (ballWin q ρ) := inside_disc (by linarith)
  have hOV' : O ≤ (ballWin q ρ) := fun w hw => hOV.2 (subset_closure hw)
  have hOne : (points O).Nonempty := (disc_facts (q := q) (half_pos hρ)).1.1
  have hzV : ∀ i, z i ∈ points (ballWin q ρ) := fun i => hz.1 (mem_range_self i)
  have hpO : points O = ball q (ρ / 2) := points_ball _ _
  have h42 : ball q (ρ / 4) ⊆ ball q (ρ / 2) := ball_subset_ball (by linarith)
  by_cases hc : p.ρ < avoid k
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := id hS
    subst a2
    have hSO : OnSheet P p.q b p θ h γ O l := ⟨a1, rfl, a3, a4, a5, hOV'.trans a6, over_mono hOV' a7⟩
    obtain ⟨Λ, J, C, -, hback, -⟩ := exists_cast N22_1Fin.n22_1_of hk.2 hSO a7 g1 g2 g3 a6 hOne hOV hzV φ (J₀ := P) measurable_id Measure.map_id
    have r1 := C.rep N22_1Fin.n22_1_of N23_1Fin.n23_1 N27_5Closed.n27_5 (N53_1Fin.persist_all hk) (N27_5Cnl.conicalHelpers hk) hc hlz hz m hφ
    have r2 : ∀ᵐ w ∂J, Q w.2 := ae_of_ae_map C.mY.aemeasurable (C.lY.ae_le (hQ Λ C.fam))
    refine (hback _ (r1.and (r2.and C.field))).mono fun x ⟨y, b1, b2, b3⟩ => ⟨y, b2, b3, fun s hs hm hsO => ?_⟩
    exact foll_of_followed (b1 s hs hm _ isOpen_ball (hpO ▸ h42) hsO)
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := id hS
    have hk4 : p.q < 4 := a2 ▸ hk.2
    have hcon : ConicHelp k := conicHelp_of (N27_5FinHR.heightRead hk) (conicPath_of (N27_5Closed.conicPathG hk))
    have fa := ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 a1 hk4 a3 a5
    have hFA : AEMeasurable (fun x => l.field O p (h x)) P :=
      ((N25_2.measurable_add_fld _).comp (N25_2.measurable_restrictField (hOV'.trans a6))).comp_aemeasurable a4.1
    have acA := field_ac a1 a3 a4 g1 a6 hOne hOV.1 hOV.2 a7
    obtain ⟨Λ, J, hΛ, hJ, j1, j2, j3, -, κ, hκ, F', hF', k1, k2, k3⟩ := N27_5Fin.exists_cast hk g1 g2 g3 hOV' (z := z) hzV (fun _ => φ) hFA acA
    have hPΛ : IsProbabilityMeasure Λ := hΛ.2.2.1
    have hlawF : Λ.map Prod.fst = gffLaw (ballWin q ρ) 0 := hΛ.2.2.2.1.2.trans (ite_eq_right g2)
    have hR : Measurable fun e : Std (ballWin q ρ) => restrictField O e.1 := (N25_2.measurable_restrictField hOV').comp measurable_fst
    have eR : Λ.map (fun e : Std (ballWin q ρ) => restrictField O e.1) = (gffLaw (ballWin q ρ) 0).map (restrictField O) := by
      rw [← hlawF, Measure.map_map (N25_2.measurable_restrictField hOV') measurable_fst]; rfl
    have hread : ∀ᵐ x ∂P, ∀ᵐ e ∂κ (l.field O p (h x)), restrictField O e.1 = l.field O p (h x) := by
      have h1 : ∀ᵐ e ∂P ⊗ₘ κ.comap F' hF', restrictField O e.2.1 = l.field O p (h e.1) := by rw [← k3]; exact j3
      filter_upwards [Measure.ae_ae_of_ae_compProd h1, k2] with x hx hx'
      rw [Kernel.comap_apply, ← hx'] at hx
      exact hx
    have hall := ae_fiber hFA hR (by rw [eR]; exact acA) k1 (hQ Λ hΛ)
    have cA := hcon P b p θ h γ l q ρ Λ z (fun _ => φ) κ inferInstance hρ hS hΛ hκ k1 id φ m Function.injective_id (fun _ => rfl) hz hφ
    filter_upwards [hread, hall, cA, fa, hfr hc] with x x1 x2 x3 x4 x5
    obtain ⟨y, y1, y2, y3⟩ := (x1.and (x2.and x3)).exists
    refine ⟨y, y2, y1, fun s hs hm hsO => ?_⟩
    obtain ⟨α, β, hα, hβ, i1, i2⟩ := exists_stay (x5 s) isOpen_ball hsO
    have hmA : ∀ s' ∈ Icc α β, l.marked b.U (γ x) s' m := fun s' hs' =>
      x4.marked_persist (p := p) (θ := θ) (over_mono hOV' a7) isPreconnected_Icc i1 (fun r hr => by rw [hpO]; exact h42 (i2 ⟨r, hr, rfl⟩)) ⟨hα.le, hβ.le⟩ hs' hm
    exact foll_of_help x4.isPath (x5 s) isOpen_ball hα hβ i2 (y3 α β (hα.trans hβ) i1 (i2.trans h42) hmA)

end IGBlueprint.Lib.N72_8Fin.Drl
