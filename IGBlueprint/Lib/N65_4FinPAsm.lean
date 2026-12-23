import IGBlueprint.Lib.N65_4FinPTrk
import IGBlueprint.Lib.N65_4FinPNew
import IGBlueprint.Lib.N65_4FinPNum
import IGBlueprint.Lib.N65_2Fin
import IGBlueprint.Lib.N59_1Fin

/-!
# Node 65.4: the lap rule

`lapRule'_of`: `N67_1Fin.LapRule'` from the inputs of 66.3 (35.3, 47.2, 50.2, 63.7) and the strong form of 65.1.

A time `T` of the bank `J` in the cover whose image is real is a time before the foot, or a time behind the joint (`bank_split`).
* Behind the joint the bank runs along the front of a comparison (`old_walk`). The front is a track of 59.1 (`ae_front`), and the number of turns is `0`.
* Before the foot the bank runs along the walk in the witness of 65.1 (`witness_walk`), with `m = 1 + ⌊w⌋` turns to the side opposite to the fusion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Fusion (rootedArm beforeFoot genuineSheets)
open IGBlueprint.Lib.N65_2Fin (upp)
open IGBlueprint.Lib.N65_3Fin (rest orient_orient before_mem root_arm upp_cont)
open IGBlueprint.Lib.N67_1Fin (Pic LandBoth RealTurn LapRule')

/-- **A real point of the image of `J`** near which it is a piece of the walk `W`. -/
theorem turn_of_walk {C : Set Sample} {K : ℝ} {b : Steps} {s : Side} {g : HField} {J W : Curve} {F : SphereMap} {φ χ : ℝ → ℝ} {a c p q T r y : ℝ} {m : ℕ}
    {σ : Side} (hφ : Pic F J φ) (hs : StrictMonoOn φ (Icc 0 1)) (h : Trk F J a c W p q χ) (hW : W.Simple) (hT : T ∈ Ioo a c)
    (hsp : ∃ (S' A' : Curve) (t' : ℝ), Meet W A' (χ T) t' ∧ Ahead W A' (χ T) t' ∧
      Spot C (dual K) (turnAngle s σ m) b (shift (centeredOut (dual K) g) (turnAngle s σ m * chi (dual K))) r S' A' σ t' y ∧
      (m ≠ 0 → ¬ LineAt A' r t' y) ∧ LandBoth (dual K) (shift (centeredOut (dual K) g) (turnAngle s σ m * chi (dual K))) r σ S' A' t' y) :
    RealTurn C K b s g (J.map F) (φ T) y m σ := by
  obtain ⟨S', A', t', h1, h2, h3, h4, h5⟩ := hsp
  exact ⟨r, S', A', t', meet_trans hφ hs h hW h3.simple hT h3.time.2.le h1, ahead_trans hφ hs h hW h3.simple hT h3.time.1.le h2, h3, h4, fun _ => h5⟩

/-- What is used about one sample. -/
structure LapData (C : Set Sample) (d : Fusion) (D : Set BoundaryTurn) : Prop where
  hk : flowing (dual d.K)
  facts : Facts d
  sheets : genuineSheets d
  valid : ∀ c ∈ radialComparisons d.K d.w d.u, c.valid d.K d.w
  wit : ∀ e : Side, ∀ t ∈ (rootedArm d e).lapContacts ∩ Iio (beforeFoot d e), coverOut d.u (upp d ((rootedArm d e).run t)) ∈ range realPt →
    N65_1Fin.witnessIn D d e t
  ready : ∀ c ∈ radialComparisons d.K d.w d.u, c.available d.K d.w d.g → ∀ τ ∈ D, ∀ i : BoundaryTurn,
    Ready (dual d.K) C (clean (d.w.outerSteps d.K)) (N47_2Fin.Pie.root c) (centeredOut (dual d.K) d.g) (c.slit d.K d.w d.g)
      (N47_3Fin.shiftT (c.slit d.K d.w d.g).log τ) i
  charts : ∀ c ∈ radialComparisons d.K d.w d.u, c.available d.K d.w d.g → ∀ τ ∈ D, ContinuousOn (c.slit d.K d.w d.g).state.chart (closure half) ∧
    ∀ i : BoundaryTurn,
      let o := Outward.atStage (dual d.K) ((c.slit d.K d.w d.g).stepMean (dual d.K)) [N47_3Fin.shiftT (c.slit d.K d.w d.g).log τ, i]
        (c.slit d.K d.w d.g).state.h 1
      o.state.done = false → N42_1Fin.Geo o.state.chart o.state.past
  front : ∀ c ∈ radialComparisons d.K d.w d.u, ∀ s : Side, c.available d.K d.w d.g →
    Front C (dual d.K) s.θ (clean (d.w.outerSteps d.K)) (shift (centeredOut (dual d.K) d.g) (s.θ * chi (dual d.K))) c.root (c.stem d.K d.w d.g)
      (c.front d.K d.w d.g s)

namespace LapData

variable {C : Set Sample} {d : Fusion} {D : Set BoundaryTurn} (H : LapData C d D)
include H

theorem fronts : FrontsOk d := fun c hc hav s => ⟨(H.front c hc s hav).1.simple, (H.front c hc s hav).1.finish⟩

/-- **The rule for one sample.** -/
theorem rule (s : Side) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) : coverOut d.u ((joined d s).run T) ≠ pole ∧
    ∀ t' ∈ Ioo (0 : ℝ) 1, (parentArm d s).part 0 t' = ((joined d s).part 0 T).map (coverOut d.u) → ∀ y : ℝ,
      coverOut d.u ((joined d s).run T) = realPt y → ∃ (m : ℕ) (σ : Side),
        RealTurn C d.K (clean (d.w.outerSteps d.K)) s d.g (parentArm d s) t' y m σ ∧ σ.sign * lapOf ((joined d s).run T) ∈ Ioo (-(m + 1 : ℝ)) (-m) := by
  have h := H.facts
  by_cases hh : coverOut d.u ((joined d s).run T) ∈ half
  · exact ⟨fun e => N42_1Fin.pole_not_half (e ▸ hh), fun _ _ _ y hy => absurd (hy ▸ hh) (real_not_half y)⟩
  obtain ⟨hJ, -, -, -, -⟩ := joined_bank h.pos h.glue h.rooted s
  have hJ0 := bank_ne h.pos h.glue h.rooted s
  have hJc := out_joined h.pos h.glue h.rooted s
  obtain ⟨φ, hφ, hφs⟩ := cover_pic h.pos hJ hJ0 hJc
  obtain ⟨p, hp, χ, ψ, k1, k2, hsplit⟩ := bank_split h.pos h.glue h.rooted h.inner s
  set e := (Fusion.side d).orient s with he
  have hes : (Fusion.side d).orient e = s := orient_orient _ _
  have clock : ∀ t' ∈ Ioo (0 : ℝ) 1, (parentArm d s).part 0 t' = ((joined d s).part 0 T).map (coverOut d.u) → t' = φ T := fun t' ht' e' =>
    hφ.time (Ioo_subset_Icc_self hT) (Ioo_subset_Icc_self ht') e'
  rcases hsplit T hT hh with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · -- before the foot
    have hrun : (joined d s).run (χ t) = upp d ((rootedArm d e).run t) := k1.run t (Ioo_subset_Icc_self ht)
    rw [hrun] at hh ⊢
    obtain ⟨hB, hw, hpole⟩ := new_contact h H.sheets.1 H.fronts e ht hh
    refine ⟨hpole, fun t' ht' e' y hy => ?_⟩
    obtain ⟨hg, -, c, hc, hb, τ, hτ, v, hbody⟩ := H.wit e t hB ⟨y, hy.symm⟩
    have hav : c.available d.K d.w d.g := by obtain ⟨T, -, hrep⟩ := id hb; exact hrep.1
    have hbv := N47_2Fin.outerSteps_valid d.K d.w
    obtain ⟨hc1, hc2⟩ := H.charts c hc hav τ hτ
    obtain ⟨m, hm, hm0, W, hW, ⟨a, ha, l, hl, p', hp', q', hq', hsub⟩, hsp⟩ := witness_walk H.hk (outward_eq (H.valid c hc).1 (H.valid c hc).2.1)
      (clean_valid hbv) (fun y c h5 h6 => clean_jump hbv h6 h5) (H.ready c hc hav τ hτ) hc1 hc2 hw hg hbody hy
    have haI : a ∈ Icc 0 (beforeFoot d e) := ⟨ha.1, ha.2.le.trans ht.2.le⟩
    have hlI : l ∈ Icc 0 (beforeFoot d e) := ⟨ht.1.le.trans hl.1.le, hl.2⟩
    have htI : t ∈ Icc 0 (beforeFoot d e) := Ioo_subset_Icc_self ht
    rw [trk_map_part k1 ((upp_cont h.glue).mono (root_arm h.rooted e).2.2.2) haI hlI (ha.2.trans hl.1).le] at hsub
    obtain ⟨ξ, hξ⟩ := cover_trk h.pos hJ hJ0 hJc hW (k1.mem haI).1 ((k1.lt_iff haI hlI).2 (ha.2.trans hl.1)) (k1.mem hlI).2 hp'.1 hq'.1 hq'.2 hsub.symm
    have hTI : χ t ∈ Ioo (χ a) (χ l) := ⟨(k1.lt_iff haI htI).2 ha.2, (k1.lt_iff htI hlI).2 hl.1⟩
    have hv := hξ.mapsO hTI
    obtain ⟨S', A', t₁, a1, a2, a3, a4, a5⟩ := hsp (ξ (χ t)) ⟨hp'.1.trans_lt hv.1, hv.2.trans_le hq'.2⟩
      ((hξ.run _ (Ioo_subset_Icc_self hTI)).trans (by rw [hrun]; exact hy))
    rw [hes] at a3 a5
    refine ⟨m, (Fusion.side d).opp, ?_, new_lap H.sheets e hB ⟨y, hy.symm⟩ hm⟩
    rw [clock t' ht' e']
    exact turn_of_walk hφ hφs hξ hW hTI ⟨S', A', t₁, a1, a2, a3, fun _ => a4, a5⟩
  · -- behind the joint
    have hrun : (joined d s).run (ψ t) = (rest d e).run t := k2.run t (Ioo_subset_Icc_self ht)
    rw [hrun]
    obtain ⟨hpole, c, hc, hav, hnat, x, hx, p', hp', hsub⟩ := old_walk h H.sheets.1 H.fronts e ht
    refine ⟨hpole, fun t' ht' e' y hy => ?_⟩
    obtain ⟨hside, hlap⟩ := native_lap (hnat ⟨y, hy.symm⟩) hy
    rw [show N65_3Fin.col d e = s from hes] at hsub
    have hfr := H.front c hc s hav
    have hW := hfr.1.simple
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans ht.2.le⟩
    have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have e1 := trk_map_part k2 continuousOn_id hxI h1I hxI.2
    rw [N1_1.map_id] at e1
    rw [e1] at hsub
    obtain ⟨ξ, hξ⟩ := cover_trk h.pos hJ hJ0 hJc hW (k2.mem hxI).1 ((k2.lt_iff hxI h1I).2 (hx.2.trans ht.2)) (k2.mem h1I).2 hp'.1 hp'.2 le_rfl hsub
    have hTI : ψ t ∈ Ioo (ψ x) (ψ 1) := ⟨(k2.lt_iff hxI htI).2 hx.2, (k2.lt_iff htI h1I).2 ht.2⟩
    have hv := hξ.mapsO hTI
    have hv1 : ξ (ψ t) ∈ Ioo (0 : ℝ) 1 := ⟨hp'.1.trans_lt hv.1, hv.2⟩
    have hyW : (c.front d.K d.w d.g s).run (ξ (ψ t)) = realPt y := (hξ.run _ (Ioo_subset_Icc_self hTI)).trans (by rw [hrun]; exact hy)
    refine ⟨0, c.direction (coverOut d.u ((rest d e).run t)), ?_, hlap⟩
    rw [clock t' ht' e']
    refine turn_of_walk (r := c.root) hφ hφs hξ hW hTI ⟨c.stem d.K d.w d.g, _, ξ (ψ t), ⟨0, ⟨le_rfl, hv1.1⟩, 0, ⟨le_rfl, hv1.1⟩, rfl⟩, ⟨1, ⟨hv1.2, le_rfl⟩, 1, ⟨hv1.2, le_rfl⟩, rfl⟩, ?_,
      fun h0 => absurd rfl h0, ?_⟩
    · rw [turn_none]; exact spot_of_track hfr hv1 hyW hside
    · rw [turn_none]; exact hfr.2 _ hv1 y hyW _ hside

end LapData

/-- **The lap rule** of 65.4, from the inputs of 66.3 and the strong form of 65.1. -/
theorem lapRule'_of (hi : N66_3Fin.Inp) (hS : N65_1Fin.Strong) : LapRule' := by
  intro K hK C hC w hw u hu
  obtain ⟨D, hD, hDv, hwit⟩ := hS K w u hK hw hu
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae hi.h47 hK hw hu
  have hv := hfam.2.1
  filter_upwards [facts_ae hi hK hw hu, N65_2Fin.n65_2_of hi.h35 hi.h47 N59_1Fin.n59_1 hi.h64 (N65_1Fin.open65_1_of_strong hS) K w u hK hw hu, hwit,
    ae_ready hK.1 hw hC hfam.1 hv hD hDv, ae_charts hK.1 hw hfam.1 hv hD hDv,
    (ae_ball_iff hfam.1).2 fun c hc => ae_all_iff.2 fun s => ae_front hK.1 hC hw (hv c hc) s] with g h1 h2 h3 h4 h5 h6
  have H : LapData C (fusedAt K w g u) D := ⟨N47_2Fin.dual_flowing hK.1, h1.1, h2, hv, h3, h4, h5, h6⟩
  exact fun s T hT => H.rule s hT

end IGBlueprint.Lib.N65_4Fin
