import IGBlueprint.Lib.N37_2FinRes
import IGBlueprint.Lib.N37_2FinFre
import IGBlueprint.Lib.N30_4FinCap

/-!
# Node 37.2: two marked conical observations, corrected

`n37_2_corrected`: the statement with the corrected data `ZC`. `n37_2_started`: the frozen text for a second ray which is started.
No hypothesis on open nodes is used; node 34.5 is not needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_4Fin

section
variable {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω]
variable {d : ConeSample p U Ω} {m : ℂ → ℝ} {P : Measure Ω} {S : Ω → RayCut}

/-- The transfer theorem for the second ray of the run. -/
theorem gd_ae (hd : d.valid P m) (hs : d.stop P S) : ∀ᵐ x ∂P, ∀ (k : ℕ) (t : ℝ), t < Ray.endTime U (d.second x) k →
    (rn d m S).current x 1 t → (rn d m S).position x 1 t ∉ closure ((rn d m S).others x 1) →
    Gd p 0 (d.θ 1) (d.second x k) (d.h x) t := by
  have h := gd_far (r := rn d m S) (ne_top hd) (N30_4FinCap.capVersion_capGraph hd.2.1.1) (samples_sv hd) (adapted_rn hd hs)
  refine h.mono fun x hx k t ht hc ho => hx 1 k t ?_ hc ho
  rw [around_z]; exact ht

/-- **The tips.** -/
theorem tips_ae (hd : d.valid P m) (hs : d.stop P S) {M : Ω → Fld U} (h1 : Recovers P (ZC d S) M)
    (h2 : GreenGiven P (readSigma P (ZC d S)) d.h M (points ∘ d.remains S))
    (h3 : ∀ᵐ x ∂P, HarmonicDist (M x) (points (d.remains S x))) :
    ∀ᵐ x ∂P, ∀ t, S x = .cut t → d.free x t → d.tip S x t (M x) := by
  have a4 := ae_compl hd hs
  have a5 := (ae_rg hd).2
  filter_upwards [h3, free_data hd hs, res_ae hd hs h1 h2, a4, a5, gd_ae hd hs] with x a1 a2 a3 a4 a5 a6 t ht hf
  obtain ⟨k, b1, b2, b3, b4, b5, b6⟩ := a2 t ht hf
  have hW := a4.2.2
  rw [ht] at hW
  exact tip_fix hd.1 (a5 1) (d.h x) (M x) b1 b2 (a6 k t b1 b5 b6) b3 b4 hW a1 fun j h8 hb => a3 k j t ht b1 h8 hb

end

/-- **Node 37.2 with the corrected data.** -/
theorem n37_2_corrected : Corrected := by
  intro p U Ω _ d m P hd S hs
  obtain ⟨M, h1, h2, h3⟩ := kernel_zc hd hs
  exact ⟨recovers_ray hd hs, M, h1, h2, h3.and (tips_ae hd hs h1 h2 h3)⟩

/-- **Node 37.2 exactly as frozen, if the second ray is started.** -/
theorem n37_2_started : Started := by
  intro p U Ω _ d m P hd S hs h0
  have he : d.Z S =ᵐ[P] ZC d S := h0.mono fun x hx => by
    show (S x, d.past x (S x)) = _
    unfold ZC pastC; rw [ite_eq_right hx]
  have hr : ∀ {Y : Type} [MeasurableSpace Y] {g : Ω → Y}, Recovers P (ZC d S) g → Recovers P (d.Z S) g := by
    rintro Y _ g ⟨h1, f, hf, hfe⟩
    exact ⟨h1.congr he.symm, f, hf, by filter_upwards [he, hfe] with x h2 h3; rw [h2, h3]⟩
  have hsig : readSigma P (d.Z S) = readSigma P (ZC d S) :=
    le_antisymm (N26_1Fin.readSigma_mono measurable_id he.symm) (N26_1Fin.readSigma_mono measurable_id he)
  obtain ⟨h1, M, h2, h3, h4⟩ := n37_2_corrected d m P hd S hs
  exact ⟨hr h1, M, hr h2, by rw [hsig]; exact h3, h4⟩

end IGBlueprint.Lib.N37_2Fin
