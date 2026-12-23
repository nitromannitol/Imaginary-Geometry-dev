import IGBlueprint.Lib.N62_6FinQEKrn
import IGBlueprint.Lib.N62_6FinQEGrm

/-!
# Node 62.6, east: the line from the corner is the probe after its landing

`ea_join`: for a good sample the image of the line of the sampled field from the corner runs along the line with constant data, after the landing of the latter.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N5_3Fin (Good)

variable {k θ φ l c₀ : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField}
  {Φ : Curve × ℂ → ℂ} {T : HField} {i : Idx} {U : Set (Word × (Curve × HField))} {d₀ : ℕ → ℂ} {h g : HField}

/-- **The line from the corner after the landing.** -/
theorem ea_join (hR : Read k θ d z G ρ p x t Z) (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w)
    (hh : h ∈ G) {B : Set ℂ} {J : Set ℝ} (Ha : EaH k φ c₀ d B T U d₀ J h) {R' m q : ℝ} (Hj : EaJ k θ φ l c₀ R' m q T Φ ρ p x t Z U h g) (hR' : 0 < R')
    (hRp : R' < p .right (ρ h) - (ρ h).2.2) (hM : ρ h ∈ eaM Φ p R' m q) {v : ℚ} (hv : (v:ℝ) < x (ρ h)) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (hsy : (eaV k c₀ φ T v h).run s = realPt (x (ρ h) - v)) :
    ∃ e ∈ Ioo (0:ℝ) 1, ∃ w < 1, Lk ((translate (-((v:ℝ):ℂ)) ∘ (⟨k,θ,d,z,h⟩ : Arrival).place .right) ∘ (chd (two l c₀) k 0 φ g).run) (eaV k c₀ φ T v h).run 0 s e w := by
  obtain ⟨P1, P2, P3⟩ := place_disk hR hh (r := R'/2) (by linarith)
  obtain ⟨e, -, -, S⟩ := rec_slit hR hh
  set Ψ := (⟨k,θ,d,z,h⟩ : Arrival).place .right with hΨ
  have ct := N5_2.continuous_translate (-((v:ℝ):ℂ))
  have em : ∀ s ∈ pt '' hdat 0 (R'/2), eaMap Φ p (ρ h) s = Ψ s := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hΨ, place_pt hR hh hw.1]
    exact congrArg pt (hΦ _ _ _ _ _ S _ (by show 0 ≤ (w + (p .right (ρ h) : ℂ)).im; rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw.1))
  refine join_lines (ρ := R'/2) (v := v) (y := x (ρ h) - v) (D := eaD k c₀ φ T v h) (ξ := fun v' => eaXi p t v' (ρ h))
    (X := fun v' => (eaX k φ l c₀ (eaPos (eaXi p t v' (ρ h))) g).map (translate ((eaPos (eaXi p t v' (ρ h)) : ℝ) : ℂ))) Hj.cor.good Hj.cor.ret (Ha.host.facts v).1 hs
    (sub_pos.2 hv) hsy (Ha.far v) (Ha.host.pair v) (Ha.cor v) (by linarith) (ct.comp_continuousOn P1) ((N5_2L.translate_injective _).injOn.comp P2 (mapsTo_univ _ _)) ?_ ?_ ⟨?_, ?_⟩
  · show translate (-((v:ℝ):ℂ)) (Ψ (pt 0)) = _
    rw [hΨ, place_pt hR hh (by simp), eastF_zero hR hh]
    show pt (((x (ρ h) : ℝ) : ℂ) + -((v:ℝ):ℂ)) = pt ((x (ρ h) - v : ℝ) : ℂ)
    push_cast; rfl
  · rintro ⟨s', hs', e1⟩
    refine P3 ⟨s', hs', N5_2L.translate_injective (-((v:ℝ):ℂ)) ?_⟩
    exact e1
  · obtain ⟨δ, hδ, h1⟩ := eaXi_small (t := t) hR hh hR'
    refine ⟨δ, hδ, fun v' hv' => ?_⟩
    have hx : x (ρ h) < v' := by linarith [hv'.1]
    obtain ⟨h2, h3⟩ := eaXi_spec hR hh hx
    have h4 := h1 v' hx (by linarith [hv'.2])
    have ok := Hj.evt hM v' hx h2 h4
    show Mate _ _ _ _ ((eaX k φ l c₀ (eaPos (eaXi p t v' (ρ h))) g).map (translate ((eaPos (eaXi p t v' (ρ h)) : ℝ) : ℂ))) _
    have ok' : EaOk (chd (two l c₀) k 0 φ g) (eaX k φ l c₀ (eaPos (eaXi p t v' (ρ h))) g) ((two c₀ c₀).line k v' φ (h + T)) (eaMap Φ p (ρ h)) (R'/2) (eaPos (eaXi p t v' (ρ h))) := ok
    rw [eaPos_eq h2] at ok' ⊢
    set ξ := eaXi p t v' (ρ h) with hξ
    set c := eaX k φ l c₀ ξ g with hc
    obtain ⟨κ, hκ⟩ := exists_mv ok'.good.1 (ξ:ℂ)
    have PR := Ha.host.pair v v'
    refine ⟨h2, simple_trn ok'.good.1 _, ?_, ?_, (goes_trn ok'.good.1 ok'.good.2.2.2 ξ).2, ok'.off, ok'.late, fun q' hq' hin => ?_, ?_⟩
    · have h5 := hκ.run 0 h01
      rw [hκ.zero, show c.run 0 = pt 0 from ok'.good.2.1] at h5
      refine h5.trans ?_
      show pt (0 + (ξ:ℂ)) = pt (ξ:ℂ)
      rw [zero_add]
    · have h5 := hκ.run 1 h11
      rw [hκ.one, show c.run 1 = pole from ok'.good.2.2.1] at h5
      exact h5
    · have h5 := ok'.under q' hq' hin
      rw [em _ (hin q' ⟨hq'.1, le_rfl⟩)] at h5
      show translate (-((v:ℝ):ℂ)) (Ψ _) ∈ (((two c₀ c₀).line k v' φ (h + T)).map (translate (-((v:ℝ):ℂ)))).trace
      rw [trace_map' ct.continuousOn]
      exact ⟨_, h5, rfl⟩
    · refine Eq.trans ?_ PR.start.symm
      show translate (-((v:ℝ):ℂ)) (Ψ (pt (ξ:ℂ))) = _
      rw [hΨ, place_pt hR hh (Complex.ofReal_im ξ).ge]
      have h6 : eastF p (ρ h) ξ = ((v':ℝ):ℂ) := Complex.ext (by rw [Complex.ofReal_re]; exact h3) (by rw [Complex.ofReal_im]; exact eastF_im hR hh h2)
      rw [h6]
      show pt (((v':ℝ):ℂ) + -((v:ℝ):ℂ)) = pt (((v':ℝ) - (v:ℝ) : ℝ) : ℂ)
      push_cast; rfl
  · intro η hη
    obtain ⟨δ, hδ, h1⟩ := eaXi_small (t := t) hR hh hη
    exact ⟨δ, hδ, fun v' hv' => h1 v' (by linarith [hv'.1]) (by linarith [hv'.2])⟩

end IGBlueprint.Lib.N62_6Fin
