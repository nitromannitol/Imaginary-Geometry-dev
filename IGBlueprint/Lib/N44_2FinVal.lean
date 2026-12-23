import IGBlueprint.Lib.N44_2FinVlr

/-!
# Node 44.2, step `EdgeStep`: the kernel of a first arc and the value on it

`ae_val`: for each seed and each colour, the first arc has a kernel whose mean has the value of `ArcVal` on the arc.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped Real NNReal

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N43_5Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd)

variable {K : ℝ} {w : Word} {z : ℂ}

theorem first_left (h : HField) : N44_1Fin.first K w .left z h = (inp K w z (-h)).first := rfl

theorem first_right (h : HField) : N44_1Fin.first K w .right z h = (inp K w z (-h)).initial .right := rfl

theorem off_mirror (c : Curve) : H \ (c.map mirror).finiteTrace = (fun z => -star z) '' (H \ c.finiteTrace) := by
  ext q
  have hs : ∀ q : ℂ, -star (-star q) = q := fun q => by rw [star_neg, star_star, neg_neg]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨-star q, ⟨nstar_H h1, fun h' => h2 ((mirror_mem rfl q).2 h')⟩, hs q⟩
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    refine ⟨nstar_H h1, fun h' => h2 ?_⟩
    have := (mirror_mem rfl _).1 h'
    rwa [hs] at this

/-- **The first arcs**: the kernel, and the value of the mean on the arc. -/
theorem ae_val (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (s : Side) :
    ∃ (F : HField → RayStd × Curve) (T : HField → HField), Kern (w.field K) F rm T ∧
      (∀ᵐ g ∂w.field K, (F g).2 = N44_1Fin.first K w s z g) ∧
      ∀ᵐ g ∂w.field K, ArcVal K s z (N44_1Fin.leg K w .left z g) (N44_1Fin.leg K w .right z g) (N44_1Fin.first K w s z g) (T g) := by
  have hK0 := K_pos hK
  have hQ := field_unsigned K w
  have : IsProbabilityMeasure (w.field K) := (N11_1FinCap.gff_field w K).1
  have hP := prob_unsigned hK w
  cases s
  · obtain ⟨M, k, hV⟩ := left_val h25 h27 hK hw hz
    refine ⟨arc0 K w z ∘ fun h => -h, _, kern_move mvh_neg hQ k fun y => (image_id _).symm, ae_of_all _ fun g => rfl, ?_⟩
    have h1 := hV.and ((ae_geo h25 h27 hK hw hz).and k.harm)
    filter_upwards [N44_1Fin.ae_signed h1] with g ⟨a1, ⟨q, q', G⟩, a3⟩
    exact arcVal_left hK0 G.first_sub a3 a1
  · have hsw := swap_twoEnded hw
    obtain ⟨M, k, hV⟩ := left_val h25 h27 hK hsw (sigma_H hz)
    have k1 : Kern (w.unsigned K).law (arc0 K w.swap (-star z) ∘ flip) (fun y => (y.2.map mirror).finiteTrace) (fun h => flip (M (flip h))) :=
      kern_move mvh_flip (law_swap hw.1.1) k fun y => off_mirror y.2
    have k2 := kern_move mvh_neg hQ k1 fun y => (image_id _).symm
    have hcm : Measurable fun c : Curve => c.map mirror := by
      rw [show (fun c : Curve => c.map mirror) = N1_1.cmap N1_1.iso_mirror from funext fun c => N1_1.map_eq_cmap N1_1.iso_mirror c]
      exact N1_1.measurable_cmap _
    have hmm : Measurable fun y : RayStd × Curve => (y.1, y.2.map mirror) :=
      measurable_fst.prodMk (hcm.comp measurable_snd)
    have hinv : ∀ y : RayStd × Curve, ((y.2.map mirror).map mirror) = y.2 := fun y => sym_mirror.map_map _
    set F : HField → RayStd × Curve := fun g => (fun y : RayStd × Curve => (y.1, y.2.map mirror)) (arc0 K w.swap (-star z) (flip (-g))) with hF
    have hsig : readSigma (w.field K) F = readSigma (w.field K) ((arc0 K w.swap (-star z) ∘ flip) ∘ fun h => -h) :=
      le_antisymm (N42_1Fin.readSigma_mono_of hmm (ae_of_all _ fun g => rfl))
        (N42_1Fin.readSigma_mono_of hmm (ae_of_all _ fun g => by
          show _ = ((arc0 K w.swap (-star z) (flip (-g))).1, ((arc0 K w.swap (-star z) (flip (-g))).2.map mirror).map mirror)
          rw [hinv]; rfl))
    refine ⟨F, _, ⟨hmm.comp_aemeasurable k2.meas, fun O hO _ => measurable_rm hO, k2.isOpen, ?_, k2.harm⟩, ?_, ?_⟩
    · rw [hsig]; exact k2.green
    · filter_upwards [N44_1Fin.ae_signed (rays_ae hK hw hz)] with g R
      show ((mirrored flip (inp K w z (-g))).first).map mirror = (inp K w z (-g)).initial .right
      rw [R.mir]; exact sym_mirror.map_map _
    · have h1 := ae_pull meas_flip (law_swap hw.1.1) (hV.and ((ae_geo h25 h27 hK hsw (sigma_H hz)).and (k.harm.and (rays_ae hK hsw (sigma_H hz)))))
      filter_upwards [N44_1Fin.ae_signed (h1.and ((rays_ae hK hw hz).and (ae_geo h25 h27 hK hw hz)))] with g ⟨⟨a1, ⟨q, q', G⟩, a3, R'⟩, R, p, p', G'⟩
      have e1 := arm_mirror R G
      have e2 : (arm flip (mirrored flip (inp K w z (-g))) .right).path = (arm flip (inp K w z (-g)) .left).path.map mirror :=
        arm_mirror R' (by rw [show mirrored flip (inp K w.swap (-star z) (flip (-g))) = inp K w z (-g) from mirrored_mirrored (inp K w z (-g))]; exact G')
      have e3 : ((mirrored flip (inp K w z (-g))).first).map mirror = (inp K w z (-g)).initial .right := by
        rw [R.mir]; exact sym_mirror.map_map _
      have e4 : (arm flip (mirrored flip (inp K w z (-g))) .right).path.map mirror = (arm flip (inp K w z (-g)) .left).path := by
        rw [e2]; exact sym_mirror.map_map _
      exact arcVal_right hK0 e4 e1.symm e3 G.first_sub a3 a1

end IGBlueprint.Lib.N44_2Fin
