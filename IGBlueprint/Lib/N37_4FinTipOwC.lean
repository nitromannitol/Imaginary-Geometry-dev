import IGBlueprint.Lib.N37_4FinTipOwK
import IGBlueprint.Lib.N37_4FinTipVwC

/-!
# Node 37.4: the second ray after a rational time is read from the field in the charts of the indices

`own_can`: the statement of `own_joint` for the second ray of the sample, in all stages.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N22_1Fin

variable {p : Seed} {U : Window} {θ : Fin 2 → ℝ} {m : ℂ → ℝ} {Q : Measure (Spc U)}

/-- **The reading does not see an additive constant.** -/
theorem rdAt_move {N : Nest} (hN : N.valid) {χ : ℂ → ℂ} (hd : DifferentiableOn ℂ χ H) (hi : InjOn χ H) (hm : MapsTo χ H (points U))
    {c : ℝ} {h : Fld U} {a : Curve} (hr : RdAt p N χ (moveField (around U 0) 0 c h) a) : RdAt p N χ h a := fun Λ α hb => by
  have hM : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  have hU : around U 0 = U := N25_6Fin.around_zero U
  obtain ⟨h1, h2⟩ := hr Λ α hb
  have hc := (hb.cont (p := p)).mono hM
  have e1 : pullAdd N.middle.inside χ (brn p Λ α) (moveField (around U 0) 0 c h) = shift (pullAdd N.middle.inside χ (brn p Λ α) h) c := by
    rw [hU]
    unfold moveField
    rw [N4_6FieldCompose.pullAdd_comp (U := U) (V := U) (W := N.middle.inside) (f := fun w => w + 0) (g := χ) (a := fun _ => c) (b := brn p Λ α)
      (differentiableOn_id.add_const _) (fun a _ b _ hab => by simpa using hab) (fun z hz => by simpa using hz) continuousOn_const
      (hd.mono hM) (hi.mono hM) (hm.mono_left hM) hc h,
      ← N28_2P3.pullAdd_const (hd.mono hM) (hi.mono hM) (hm.mono_left hM) hc c h]
    exact N4_6FieldRead.pullAdd_congr_on h (fun z _ => by simp) fun z _ => by ring
  have e2 : fldIn p N χ Λ α h = fldIn p N χ Λ α (moveField (around U 0) 0 c h) := by
    unfold fldIn at h1 ⊢
    rw [e1] at h1 ⊢
    have := pin_shift' (rim_cap hN.2.1) h1 (-c)
    rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero] at this
    exact this
  rw [e2]
  exact ⟨h1, h2⟩

/-- The reading of the second ray after a rational time. -/
def OwnR (p : Seed) (U : Window) (y : MaxPair U) : Prop := ∀ (n : ℕ) (i : Chx), i.Ok → (i.s : ℝ) < Ray.endTime U y.1 n →
  Fit p.ρ (y.1 n) (points (exhauster U n)) i → OwnAt p i (y.1 n) y.2 (Ray.endTime U y.1 n)

/-- **The second ray after a rational time is read from the field in the charts of the indices.** -/
theorem own_can (hd : (can U p θ).valid Q m) : ∀ᵐ z ∂Q, OwnR p U z.2 := by
  have hs := N37_2Fin.samples_sv hd
  have hp := hs.1
  have hk : flowing (N37_2Fin.sv (can U p θ) m).p.q := ⟨hp.1, hs.2.1⟩
  have hU := N37_2Fin.ne_top hd
  obtain ⟨hz, h1, h2⟩ := hs.2.2.2.2.2.2.1 1
  have h3 := (ite_eq_right hU ▸ h2 : HasLawOn Q _ _)
  have hD : properData (around (N37_2Fin.sv (can U p θ) m).b.U ((N37_2Fin.sv (can U p θ) m).z 1))
      (fun w => (N37_2Fin.sv (can U p θ) m).b.m (w + (N37_2Fin.sv (can U p θ) m).z 1) + (N37_2Fin.sv (can U p θ) m).θ 1 * (N37_2Fin.sv (can U p θ) m).p.σ) := by
    rcases N25_1Fin.bg_cases hs.2.2.2.1 with ⟨hU', U', m', he, k1, k2, k3⟩ | ⟨h, -⟩
    · have e1 : U = U' := congrArg Background.U he
      subst e1
      have e2 : m = m' := congrArg Background.m he
      subst e2
      exact N30_2Around.properData_around _ k1 hU k3 k2 hz
    · exact absurd h hU
  have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hD
  have hUa : around (N37_2Fin.sv (can U p θ) m).b.U ((N37_2Fin.sv (can U p θ) m).z 1) = U := N37_2Fin.around_z _
  have h4 : ∀ᵐ z ∂Q, ∀ n (i : Chx), i.Ok →
      (i.s : ℝ) < (z.2.1 n).exitTime (exhauster (around (N37_2Fin.sv (can U p θ) m).b.U ((N37_2Fin.sv (can U p θ) m).z 1)) n) →
      Fit (N37_2Fin.sv (can U p θ) m).p.ρ (z.2.1 n) (points (exhauster (around (N37_2Fin.sv (can U p θ) m).b.U ((N37_2Fin.sv (can U p θ) m).z 1)) n)) i →
      OwnAt (N37_2Fin.sv (can U p θ) m).p i (z.2.1 n) (moveField (around (N37_2Fin.sv (can U p θ) m).b.U ((N37_2Fin.sv (can U p θ) m).z 1))
        ((N37_2Fin.sv (can U p θ) m).z 1) ((N37_2Fin.sv (can U p θ) m).θ 1 * (N37_2Fin.sv (can U p θ) m).p.σ) ((can U p θ).h z))
        ((z.2.1 n).exitTime (exhauster (around (N37_2Fin.sv (can U p θ) m).b.U ((N37_2Fin.sv (can U p θ) m).z 1)) n)) := by
    refine ae_all_iff.2 fun n => ?_
    have k1 := own_joint hk hp hD (hE.ex.1 n).1
    rw [← (hE.max.2.2 n).2] at k1
    have k2 := ae_of_ae_map (hE.max.2.2 n).1 k1
    rw [← h3.2] at k2
    exact ae_of_ae_map h3.1 k2
  have hVU : ∀ n, points (exhauster U n) ⊆ points U := fun n => by
    have h5 := (hE.ex.1 n).1
    rw [hUa] at h5
    exact subset_closure.trans h5.2.2.2
  filter_upwards [h4, (N37_2Fin.ae_rg hd).2] with z h5 h6 n i hi hst hf
  obtain ⟨b1, b2⟩ := h5 n i hi (by rw [hUa]; exact hst) (by rw [hUa]; exact hf)
  have hg := ((h6 1).adm n).2.1.1
  have hK := N24_3Fin.hull_trace hg hst.le
  have e1 : (z.2.1 n).exitTime (exhauster (around (N37_2Fin.sv (can U p θ) m).b.U ((N37_2Fin.sv (can U p θ) m).z 1)) n) =
    Ray.endTime U z.2.1 n := by rw [hUa]; rfl
  rw [e1] at b1 b2
  exact ⟨b1, rdAt_move (c := θ 1 * p.σ) hi.valid₀ (hf.χ_diff hi hK) (hf.χ_inj hi hK) (fun z hz => hVU n (hf.maps z (Or.inl hz))) b2⟩

end IGBlueprint.Lib.N37_4Fin
