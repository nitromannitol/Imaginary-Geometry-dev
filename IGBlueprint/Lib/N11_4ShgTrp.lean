import IGBlueprint.Lib.N11_4ShgTrk
import IGBlueprint.Lib.N11_4SdpSet

/-! # Node 11.4, the rule of a walk: the times of the recorded part

`track_up`: for the first walk the flank is the ray, with fixed times. `track_down`: for the second walk the part of the flank between the two times is the record
of the first walk, turned around. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core Ref)
open IGBlueprint.Lib.N12_2Fin (tip)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {y : Curve} {Dm : ℝ}

theorem wnd_dj' (G : Geo Φ) : Disjoint (wnd Φ Φ.a) (wnd Φ Φ.b) := by
  have := G.dj Φ.a; rwa [show oth Φ.a = Φ.b from oth_A _] at this

/-- **The recorded part for the first walk.** -/
theorem track_up (hi : Φ.i = true) (hp : Φ.p.valid) (G : Geo Φ) (ok : Φ.OK Dm) : ∃ θ β, ∀ y, Trk Φ y θ β := by
  have by₀ : Before Φ default := fun h => by rw [hi] at h; cases h
  have F := flk by₀
  have ray : ∀ u ∈ I, fh Φ default u ∈ closure Φ.s.physicalRay := fun u hu => by
    rw [← N11_4Sha.wal_up hi default, ← F.img]; exact mem_image_of_mem _ hu
  have L0 := G.pos
  have fa : fh Φ default 1 ∉ Φ.a.near (Φ.h Φ.a) := by
    rw [F.one]; have := N11_4Ssa.tip_far Φ.b (Φ.h Φ.a); rwa [show oth Φ.b = Φ.a from oth_B _] at this
  have fb : fh Φ default (1 - 1) ∉ Φ.b.near (Φ.h Φ.b) := by
    rw [sub_self, F.zero]; have := N11_4Ssa.tip_far Φ.a (Φ.h Φ.b); rwa [show oth Φ.a = Φ.b from oth_A _] at this
  obtain ⟨θ, E, -⟩ := endAt_flat (e := Φ.a) (h := Φ.h Φ.a) (r := Φ.h Φ.a - 40 * Φ.L) (σ := Φ.s) F.cont F.inj F.zero fa (by linarith) fun u hu _ => ray u hu
  obtain ⟨t, E', -⟩ := endAt_flat (e := Φ.b) (h := Φ.h Φ.b) (r := Φ.h Φ.b - 40 * Φ.L) (σ := Φ.s) (F := fun u => fh Φ default (1 - u)) (flip_cont F.cont)
    (flip_inj F.inj) (by show fh Φ default (1 - 0) = _; rw [sub_zero]; exact F.one) fb (by linarith) fun u hu _ => ray _ (flip_mem hu)
  obtain ⟨-, lt⟩ := cut2_of E E' (wnd_dj' G)
  have t0 : 0 < t := by
    rcases E'.mem.1.eq_or_lt with h | h
    · have h1 : fh Φ default (1 - t) ∈ extendedLevel Φ.b (Φ.h Φ.b) := E'.at_w
      rw [← h, sub_zero, F.one] at h1
      exact absurd h1 (N11_4Ssa.tip_level _ _)
    · exact h
  have mβ : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨E.mem.1.trans_lt lt, by linarith⟩
  have nb : ∀ u ∈ Icc (1 - t) 1, fh Φ default u ∈ wnd Φ Φ.b := fun u hu => by
    have := E'.near (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h2 : fh Φ default (1 - (1 - u)) ∈ wnd Φ Φ.b := this
    rwa [sub_sub_cancel] at h2
  refine ⟨θ, 1 - t, fun y => ?_⟩
  have e : fh Φ y = fh Φ default := by rw [fh_up hi, fh_up hi]
  have by' : Before Φ y := fun h => by rw [hi] at h; cases h
  refine ⟨E.mem.1, lt, mβ.2, ?_, ?_, ?_, fun hb => ⟨θ, ⟨le_rfl, lt.le⟩, ?_, ?_, ?_⟩, fun hb => leave by' hb, fun h => ?_⟩
  · rw [e]; exact E.near
  · rw [e]; exact nb
  · rw [e]
    by_cases hb : N11_4Sde.Boxed Φ.i Φ.b Φ.u
    · obtain ⟨h0, h1⟩ := not_tip F mβ
      exact Or.inr (read_far hp G ok hb (ray _ ⟨mβ.1.le, mβ.2.le⟩) (nb _ ⟨le_rfl, mβ.2.le⟩) h0 h1)
    · have h1 : ¬Φ.b.activePart Φ.u Φ.i := by
        unfold N11_4Sde.Boxed at hb; unfold End.activePart; rw [hi] at hb ⊢; exact hb
      rw [(V_flat h1).1]; exact Or.inl E'.at_v
  · have h1 : ¬Φ.a.activePart Φ.u Φ.i := by
      unfold N11_4Sde.Boxed at hb; unfold End.activePart; rw [hi] at hb ⊢; exact hb
    rw [e, (V_flat h1).2]; exact E.at_w
  · have h1 : ¬Φ.a.activePart Φ.u Φ.i := by
      unfold N11_4Sde.Boxed at hb; unfold End.activePart; rw [hi] at hb ⊢; exact hb
    rw [e, (V_flat h1).2]; exact E.w_off
  · rw [e]; exact E.near
  · have := h.1; rw [hi] at this; cases this

/-- At an end without a box the two walks have the same gates. -/
theorem same_gate (hi : Φ.i = false) {e : End} (h : ¬N11_4Sde.Boxed Φ.i e Φ.u) : (fst₁ Φ).V e = Φ.V e ∧ (fst₁ Φ).W e = Φ.W e := by
  rcases (states Φ.i e Φ.u).resolve_left h with hf | ht
  · have h1 := V_flat (act_flat hf)
    have h0 : e.wallValue Φ.u = 0 := by unfold Flat at hf; rw [hi] at hf; exact hf
    have h2 : ¬e.activePart (fst₁ Φ).u (fst₁ Φ).i := fun h => absurd h0 (act_ne h)
    have h3 := V_flat h2
    exact ⟨h3.1.trans h1.1.symm, h3.2.trans h1.2.symm⟩
  · exact ⟨(V_twin ht).1, (V_twin ht).2.1⟩

/-- **The recorded part for the second walk.** -/
theorem track_down (hi : Φ.i = false) (hp : Φ.p.valid) (G : Geo Φ) (ok : Φ.OK Dm) (hy : Before Φ y) :
    ∃ θ β, Trk Φ y θ β ∧ seg (fh Φ y) θ β = (Φ.seen y).1.rev := by
  have F := flk hy
  have f := hy hi
  obtain ⟨t, w, T, K, lt⟩ := all_times G.first (Φ := fst₁ Φ) first_before (first_test f)
  have ea : Φ.a = .top := by unfold Strand.a; rw [hi]; rfl
  have eb : Φ.b = .bottom := by unfold Strand.b; rw [hi]; rfl
  have cr := N11_3Fin.run_cont y
  have ef : fh Φ y = fun u => y.run (1 - u) := fh_down hi y
  have Ta : EndAt ((fst₁ Φ).V .top) ((fst₁ Φ).W .top) (wnd Φ .top) (fh Φ y) (t .top) (w .top) := by
    rw [ef]; exact (T .top).at_
  have Tb : EndAt ((fst₁ Φ).V .bottom) ((fst₁ Φ).W .bottom) (wnd Φ .bottom) y.run (t .bottom) (w .bottom) := (T .bottom).at_
  have l1 : w .top < 1 - w .bottom := lt .top
  have l2 : t .top ≤ w .top := Ta.le.2
  have l3 : t .bottom ≤ w .bottom := Tb.le.2
  have t0 : 0 < t .bottom := by
    rcases Tb.le.1.eq_or_lt with h | h
    · have h1 := Tb.at_v
      rw [← h, show y.run 0 = tip .bottom from f.2.1.1] at h1
      exact absurd h1 (N11_4Ssa.tip_V G.first _)
    · exact h
  have eβ : fh Φ y (1 - t .bottom) = y.run (t .bottom) := by rw [ef]; show y.run (1 - (1 - _)) = _; rw [sub_sub_cancel]
  obtain ⟨r1, r2⟩ := read_chord (Φ := fst₁ Φ) (g := Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) (fun e => rfl) G.first f.1 K
  have mβ : 1 - t .bottom ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [Ta.mem.1], by linarith⟩
  refine ⟨t .top, 1 - t .bottom, ⟨Ta.le.1, by linarith, by linarith, ?_, ?_, ?_, fun hb => ⟨w .top, ⟨l2, by linarith⟩, ?_, ?_, ?_⟩, leave hy, fun h => ?_⟩, ?_⟩
  · rw [ea]; exact fun u hu => Ta.near u ⟨hu.1, hu.2.trans l2⟩
  · intro u hu
    rw [eb, ef]; exact Tb.near _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · by_cases hb : N11_4Sde.Boxed Φ.i Φ.b Φ.u
    · obtain ⟨h0, h1⟩ := not_tip F mβ
      refine Or.inr (read_far hp G ok hb ?_ ?_ h0 h1)
      · have hf : Flat (fst₁ Φ).i .bottom (fst₁ Φ).u := by
          have := box_wal hb hi; rw [eb] at this; exact this
        rw [eβ]; exact (T .bottom).flat hf _ ⟨Tb.le.1, l3⟩
      · rw [eβ, eb]; exact Tb.near _ ⟨Tb.le.1, l3⟩
    · rw [eβ, ← (same_gate hi hb).1, eb]; exact Or.inl Tb.at_v
  · rw [← (same_gate hi hb).2, ea]; exact Ta.at_w
  · rw [← (same_gate hi hb).2, ea]; exact Ta.w_off
  · rw [ea]; exact Ta.near
  · have e2 : N14_1.cutToRead Φ.b (Φ.V Φ.b) y = seg y.run 0 (t .bottom) := by
      rw [← (V_twin h).1, eb]; exact r2 .bottom
    have e3 : Φ.b.outward y = seg y.run 0 1 := by rw [eb]; exact seg_run y
    have e4 : (fun u => fh Φ y (1 - u)) = y.run := by
      funext u; rw [ef]; show y.run (1 - (1 - u)) = _; rw [sub_sub_cancel]
    rw [e2, e3, e4, sub_sub_cancel]
    exact rest_up cr I0 I1 ⟨Tb.le.1, l3.trans Tb.mem.2⟩
  · have s0 : (Φ.seen y).1 = seg y.run (t .bottom) (1 - t .top) := by
      have : Φ.seen y = read₁ (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) y := by unfold Strand.seen; rw [hi]; rfl
      rw [this]; exact r1
    rw [s0, ef, seg_flip, sub_sub_cancel, seg_rev cr Tb.memθ (flip_mem Ta.memθ)]

end IGBlueprint.Lib.N11_4Shg
