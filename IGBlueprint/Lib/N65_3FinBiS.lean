import IGBlueprint.Lib.N65_3FinBiE
import IGBlueprint.Lib.N65_4FinC4

/-!
# Node 65.3: `SideStep`

The stage at a real point behind the joint, for the bare word, with its side. As `old_stage` (N65_3FinSct), but the comparison comes from `N65_4Fin.old_walk`, which also gives the lap
number of the point, and by `native_lap` the side of the point from the root of the comparison has the sign opposite to the lap number.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (clean exists_loaded)
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N65_4Fin (Facts Split HasStage FrontsOk Walked)
open IGBlueprint.Fusion (parentArm)
open IGBlueprint.Fusion (oldNativeSheets)

/-- The native laps of the old banks. -/
theorem Facts.sheets {d : Fusion} (h : Facts d) : oldNativeSheets d :=
  (N65_2Fin.old_sheets h.good h.good' h.glue.2.2.1.1 h.dense).1

/-- The time of the bank below the cover and in the cover: behind the joint the point is a point of the old part. -/
theorem behind_rest {d : Fusion} (h : Facts d) {s : Side} {p q : ℝ} {χ κ ψ : ℝ → ℝ} (hS : Split d s p q χ κ ψ) {x x' : ℝ} (hx : x ∈ Ioo p 1)
    (hx' : x' ∈ Ioo (0 : ℝ) 1) (he : (parentArm d s).part 0 x = ((joined d s).part 0 x').map (coverOut d.u)) :
    ∃ φ ψ' p', N67_1Fin.Pic (coverOut d.u) (joined d s) φ ∧ StrictMonoOn φ (Icc 0 1) ∧ φ x' = x ∧ p' ∈ Ioo (0 : ℝ) 1 ∧ φ p' = p ∧
      Trk id (rest d ((Fusion.side d).orient s)) 0 1 (joined d s) p' 1 ψ' ∧ ∃ t ∈ Ioo (0 : ℝ) 1, ψ' t = x' := by
  obtain ⟨φ, t₀, hφ, hφs, ht₀, hp, hspot⟩ := hS.mark
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hS.mem.1.trans hx.1, hx.2⟩
  have e1 : x = φ x' := hφ.time (Ioo_subset_Icc_self hx') (Ioo_subset_Icc_self hx1) he
  obtain ⟨p₀, hp₀, χ₀, ψ₀, -, k2, -⟩ := N65_4Fin.bank_split h.pos h.glue h.rooted h.inner s
  have hJ := (N65_4Fin.joined_bank h.pos h.glue h.rooted s).1
  have e2 : t₀ = p₀ := by
    refine hJ (Ioo_subset_Icc_self ht₀) (Ioo_subset_Icc_self hp₀) (hspot.trans ?_)
    have h1 := k2.run 0 k2.mL
    rw [k2.left] at h1
    rw [h1]
    exact (fits h.pos h.glue h.rooted ((Fusion.side d).orient s)).start.symm
  subst e2
  have h3 : t₀ < x' := (hφs.lt_iff_lt (Ioo_subset_Icc_self ht₀) (Ioo_subset_Icc_self hx')).1 (by rw [hp, ← e1]; exact hx.1)
  obtain ⟨t, ht, e3⟩ := k2.surjO (r := x') ⟨h3, hx'.2⟩
  exact ⟨φ, ψ₀, t₀, hφ, hφs, e1.symm, ht₀, hp, k2, t, ht, e3⟩

theorem side_eq {σ τ : Side} {l : ℝ} (h1 : σ.sign * l < 0) (h2 : τ.sign * l < 0) : σ = τ := by
  cases σ <;> cases τ <;> simp only [Side.sign] at h1 h2 ⊢ <;> first | rfl | (exfalso; linarith)

/-- **The stage at a real point behind the joint, with its side** (deterministic). -/
theorem side_stage {C : Set N62_8Fin.Sample} {E : Set (Word × (Stage × HField))} {d : Fusion} (h : Facts d) (hF : FrontsOk d) (hW : Walked E C d)
    (hb : ∀ (s σ : Side) (x : ℝ), x ≠ 0 → -2 < (clean (d.w.outerSteps d.K)).reading (dual d.K) s.θ σ x) {s σ : Side} {x y : ℝ}
    (hB : Behind d s x σ) (hy : (parentArm d s).run x = realPt y) :
    HasStage E (dual d.K) s σ (centeredOut (dual d.K) d.g) (parentArm d s) x y := by
  obtain ⟨⟨p, q, χ, κ, ψ, hS, hx⟩, x', hx', he, hl⟩ := hB
  obtain ⟨φ, ψ', p', hφ, hφs, rfl, hp', -, k2, t, ht, rfl⟩ := behind_rest h hS hx hx' he
  obtain ⟨hJ, -, -, -, -⟩ := N65_4Fin.joined_bank h.pos h.glue h.rooted s
  have hJ0 := N65_4Fin.bank_ne h.pos h.glue h.rooted s
  have hJc := N65_4Fin.out_joined h.pos h.glue h.rooted s
  have hrun : (joined d s).run (ψ' t) = (rest d ((Fusion.side d).orient s)).run t := k2.run t (Ioo_subset_Icc_self ht)
  have hyx : coverOut d.u ((joined d s).run (ψ' t)) = realPt y := (hφ.run _ (Ioo_subset_Icc_self hx')).symm.trans hy
  rw [hrun] at hyx hl
  obtain ⟨-, c, hc, hav, hnat, x, hx, p', hp', hsub⟩ := N65_4Fin.old_walk h (Facts.sheets h) hF _ ht
  obtain ⟨hside, hlap⟩ := N65_4Fin.native_lap (hnat ⟨y, hyx.symm⟩) hyx
  rw [side_eq (hlap.2.trans_le (by simp)) hl] at hside
  rw [show col d ((Fusion.side d).orient s) = s from orient_orient _ _] at hsub
  obtain ⟨o, N, hWlk, hAll⟩ := hW c hc s hav
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans ht.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have e1 := N65_4Fin.trk_map_part k2 continuousOn_id hxI h1I hxI.2
  rw [N1_1.map_id] at e1
  rw [e1] at hsub
  have hlt := (k2.lt_iff hxI h1I).2 (hx.2.trans ht.2)
  obtain ⟨ξ, hξ⟩ := N65_4Fin.cover_trk h.pos hJ hJ0 hJc hWlk.simple (k2.mem hxI).1 hlt (k2.mem h1I).2 hp'.1 hp'.2 le_rfl hsub
  have hTI : ψ' t ∈ Ioo (ψ' x) (ψ' 1) := ⟨(k2.lt_iff hxI htI).2 hx.2, (k2.lt_iff htI h1I).2 ht.2⟩
  obtain ⟨ρ, hρ, hρe⟩ := N65_4Fin.trk_quot (N65_4Fin.pic_trk hφ hφs (k2.mem hxI).1 hlt (k2.mem h1I).2) hξ
  rw [← hρe _ (Ioo_subset_Icc_self hTI)]
  exact N65_4Fin.walk_stage hWlk hAll (hb s) ((hξ.run _ (Ioo_subset_Icc_self hTI)).trans (by rw [hrun]; exact hyx)) hside hρ (hξ.mapsO hTI)

/-- **`SideStep`** from the inputs of 65.3. -/
theorem sideStep_of (hi : N66_3Fin.Inp) : SideStep := by
  intro K hK E hE hEf v hv
  have hw : Word.bare.branching K := N36_2Fin.bare_branching hK.1
  have hk := N47_2Fin.dual_flowing hK.1
  obtain ⟨C, hC, -⟩ := exists_loaded hk.1
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae hi.h47 hK hw hv
  have hval := hfam.2.1
  filter_upwards [N65_4Fin.facts_ae hi hK hw hv, (ae_ball_iff hfam.1).2 fun c hc => ae_all_iff.2 fun s => N65_4Fin.ae_front hK.1 hC hw (hval c hc) s,
    (ae_ball_iff hfam.1).2 fun c hc => ae_all_iff.2 fun s => N65_4Fin.ae_walk hK.1 hC hE hEf hw (hval c hc) s] with h h1 h2 h3
  intro d s σ x y hB hy
  exact side_stage (d := d) h1.1 (fun c hc hav s => ⟨(h2 c hc s hav).1.simple, (h2 c hc s hav).1.finish⟩) (fun c hc s hav => h3 c hc s hav)
    (fun s σ x hx => bare_reading hK s σ hx) hB hy

end IGBlueprint.Lib.N65_3Fin
