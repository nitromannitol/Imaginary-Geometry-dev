import IGBlueprint.Lib.N65_4FinC3
import IGBlueprint.Lib.N44_2FinVlr

/-!
# Node 65.4: the contacts of the next level

`contactStep_of`: `ContactStep` from the inputs of 66.3 (35.3, 47.2, 50.2, 63.7) and the strong form of 65.1. A contact with positive lap number is before the foot, or behind the
joint (`bank_split`). Before the foot the fusion is on the side `s'` (`new_lap`), and the stage is the one of the witness of 65.1 (`new_stage`). Behind the joint the point is on
the side `s'.opp` of the root of a comparison (`native_lap`), and the front of the comparison is one flow stage near this time (`walk_stage`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Fusion (rootedArm beforeFoot)
open IGBlueprint.Lib.N65_2Fin (upp)
open IGBlueprint.Lib.N65_3Fin (rest orient_orient)

theorem lap_right (s : Side) (x : Sph) : lapOf (s.toRight x) = s.sign * lapOf x := by
  unfold lapOf
  rw [← N64_4Fin.lap_sign]
  congr 1
  cases s with
  | right => simp [Side.toRight, Side.select, Side.sign]
  | left =>
    show (value (mirror x)).re = _
    rw [N44_2Fin.value_mirror]; simp only [Side.sign]; ring

/-- The side of a contact with positive lap number. -/
theorem side_of_lap {s' σ : Side} {l M : ℝ} (hM : 0 ≤ M) (h : 0 < s'.sign * l) (h' : σ.sign * l ∈ Ioo (-(M + 1)) (-M)) : σ = s'.opp := by
  have h1 : σ.sign * l < 0 := h'.2.trans_le (by linarith)
  cases s' <;> cases σ <;> simp only [Side.sign, Side.opp] at h h1 ⊢ <;> first | rfl | (exfalso; linarith)

/-- The walks of the comparisons, with the strands in `E`. -/
def Walked (E : Set (Word × (Stage × HField))) (C : Set Sample) (d : Fusion) : Prop :=
  ∀ c ∈ radialComparisons d.K d.w d.u, ∀ s : Side, c.available d.K d.w d.g → ∃ o N,
    Wlk (dual d.K) C (clean (d.w.outerSteps d.K)) s c.root o (shift (centeredOut (dual d.K) d.g) (s.θ * chi (dual d.K))) (centeredOut (dual d.K) d.g)
      (c.stem d.K d.w d.g) (c.front d.K d.w d.g s) N ∧ AllIn E (dual d.K) s o

/-- **A contact of the bank of a root word** with positive lap number. -/
theorem LapData.contact {C : Set Sample} {E : Set (Word × (Stage × HField))} {d : Fusion} {D : Set BoundaryTurn} (H : LapData C d D) (hE : Launched E d D)
    (hW : Walked E C d) {s' : Side} (hb : ∀ (s σ : Side) (x : ℝ), x ≠ 0 → -2 < (clean (d.w.outerSteps d.K)).reading (dual d.K) s.θ σ x) (s : Side) {x t y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hl : 0 < lapOf (s'.toRight ((joined d s).run x))) (ht₀ : t ∈ Ioo (0 : ℝ) 1)
    (he : (parentArm d s).part 0 t = ((joined d s).part 0 x).map (coverOut d.u)) (hy : (parentArm d s).run t = realPt y) :
    HasStage E (dual d.K) s s'.opp (centeredOut (dual d.K) d.g) (parentArm d s) t y := by
  have h := H.facts
  obtain ⟨hJ, -, -, -, -⟩ := joined_bank h.pos h.glue h.rooted s
  have hJ0 := bank_ne h.pos h.glue h.rooted s
  have hJc := out_joined h.pos h.glue h.rooted s
  obtain ⟨φ, hφ, hφs⟩ := cover_pic h.pos hJ hJ0 hJc
  obtain rfl : t = φ x := hφ.time (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self ht₀) he
  have hyx : coverOut d.u ((joined d s).run x) = realPt y := (hφ.run x (Ioo_subset_Icc_self hx)).symm.trans hy
  rw [lap_right] at hl
  obtain ⟨p, hp, χ, ψ, k1, k2, hsplit⟩ := bank_split h.pos h.glue h.rooted h.inner s
  rcases hsplit x hx (by rw [hyx]; exact real_not_half y) with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · -- before the foot
    have hrun := k1.run t (Ioo_subset_Icc_self ht)
    rw [hrun] at hyx hl
    obtain ⟨hB, hw, -⟩ := new_contact h H.sheets.1 H.fronts _ ht (by rw [hyx]; exact real_not_half y)
    obtain ⟨m, hm, -⟩ := gap_turn d ((Fusion.side d).orient s) hw (N28_4Fin.chi_pos' H.hk).ne'
    rw [← side_of_lap (Nat.cast_nonneg m) hl (new_lap H.sheets _ hB ⟨y, hyx.symm⟩ hm)]
    exact new_stage H hE s hφ hφs k1 ht hyx
  · -- behind the joint
    have hrun : (joined d s).run (ψ t) = (rest d ((Fusion.side d).orient s)).run t := k2.run t (Ioo_subset_Icc_self ht)
    rw [hrun] at hyx hl
    obtain ⟨-, c, hc, hav, hnat, x, hx, p', hp', hsub⟩ := old_walk h H.sheets.1 H.fronts _ ht
    obtain ⟨hside, hlap⟩ := native_lap (hnat ⟨y, hyx.symm⟩) hyx
    rw [side_of_lap (Nat.cast_nonneg 0) hl hlap] at hside
    rw [show N65_3Fin.col d ((Fusion.side d).orient s) = s from orient_orient _ _] at hsub
    obtain ⟨o, N, hWlk, hAll⟩ := hW c hc s hav
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans ht.2.le⟩
    have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have e1 := trk_map_part k2 continuousOn_id hxI h1I hxI.2
    rw [N1_1.map_id] at e1
    rw [e1] at hsub
    have hlt := (k2.lt_iff hxI h1I).2 (hx.2.trans ht.2)
    obtain ⟨ξ, hξ⟩ := cover_trk h.pos hJ hJ0 hJc hWlk.simple (k2.mem hxI).1 hlt (k2.mem h1I).2 hp'.1 hp'.2 le_rfl hsub
    have hTI : ψ t ∈ Ioo (ψ x) (ψ 1) := ⟨(k2.lt_iff hxI htI).2 hx.2, (k2.lt_iff htI h1I).2 ht.2⟩
    obtain ⟨ρ, hρ, hρe⟩ := trk_quot (pic_trk hφ hφs (k2.mem hxI).1 hlt (k2.mem h1I).2) hξ
    rw [← hρe _ (Ioo_subset_Icc_self hTI)]
    exact walk_stage hWlk hAll (hb s) ((hξ.run _ (Ioo_subset_Icc_self hTI)).trans (by rw [hrun]; exact hyx)) hside hρ (hξ.mapsO hTI)

/-- **`ContactStep`**, from the inputs of 66.3 and the strong form of 65.1. -/
theorem contactStep_of (hi : N66_3Fin.Inp) (hS : N65_1Fin.Strong) : ContactStep := by
  intro K hK E hE hEf s'
  have hw := (N49_2Fin.word_ok (s := s') hK).1
  have hu := N65_2Fin.I_mem
  have hk := N47_2Fin.dual_flowing hK.1
  obtain ⟨C, hC, -⟩ := exists_loaded hk.1
  obtain ⟨D, hD, hDv, hwit⟩ := hS K _ _ hK hw hu
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae hi.h47 hK hw hu
  have hv := hfam.2.1
  filter_upwards [facts_ae hi hK hw hu, N65_2Fin.n65_2_of hi.h35 hi.h47 N59_1Fin.n59_1 hi.h64 (N65_1Fin.open65_1_of_strong hS) K _ _ hK hw hu, hwit,
    ae_ready hK.1 hw hC hfam.1 hv hD hDv, ae_charts hK.1 hw hfam.1 hv hD hDv,
    (ae_ball_iff hfam.1).2 fun c hc => ae_all_iff.2 fun s => ae_front hK.1 hC hw (hv c hc) s,
    ae_witness hK.1 hw hfam.1 hv hD hDv hE hEf,
    (ae_ball_iff hfam.1).2 fun c hc => ae_all_iff.2 fun s => ae_walk hK.1 hC hE hEf hw (hv c hc) s] with h h1 h2 h3 h4 h5 h6 h7 h8
  have H : LapData C (fusedAt K (s'.rootWord K) h Complex.I) D := ⟨hk, h1.1, h2, hv, h3, h4, h5, h6⟩
  exact fun s x hx hl t ht he y hy => H.contact h7 h8 (fun s σ x hx => root_reading hK s' s σ hx) s hx hl ht he hy

end IGBlueprint.Lib.N65_4Fin
