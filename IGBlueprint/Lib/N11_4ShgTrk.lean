import IGBlueprint.Lib.N11_4ShgPar
import IGBlueprint.Lib.N11_4SsaPos

/-! # Node 11.4, the rule of a walk: the recorded part of the flank

`Trk Φ y θ β`: between the times `θ` and `β` the flank is recorded; before and after it is in the windows of the ends; the walk leaves the first end there, and
at `β` it has to stop. `track`: such times exist, and the part of the flank between them is a Borel function of what the reference sees. -/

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

/-- The recorded part of the flank. -/
structure Trk (Φ : Strand A) (y : Curve) (θ β : ℝ) : Prop where
  lo : 0 ≤ θ
  lt : θ < β
  hi : β < 1
  na : ∀ u ∈ Icc 0 θ, fh Φ y u ∈ wnd Φ Φ.a
  nb : ∀ u ∈ Icc β 1, fh Φ y u ∈ wnd Φ Φ.b
  stop : fh Φ y β ∈ Φ.V Φ.b ∨ 0 < rdg Φ (fh Φ y β) + 2
  hit : ¬Boxed Φ.i Φ.a Φ.u → ∃ ω ∈ Icc θ β, fh Φ y ω ∈ Φ.W Φ.a ∧ (∀ u ∈ I, u < ω → fh Φ y u ∉ Φ.W Φ.a) ∧ ∀ u ∈ Icc 0 ω, fh Φ y u ∈ wnd Φ Φ.a
  off : Boxed Φ.i Φ.a Φ.u → ∀ u ∈ I, ∀ v ∈ I, u ≤ v → fh Φ y u ∉ wnd Φ Φ.a → fh Φ y v ∉ wnd Φ Φ.a
  far : Twin Φ.i Φ.b Φ.u → (Φ.b.outward y).after (N14_1.cutToRead Φ.b (Φ.V Φ.b) y) = seg (fun u => fh Φ y (1 - u)) (1 - β) 1

theorem Trk.memθ {θ β : ℝ} (T : Trk Φ y θ β) : θ ∈ I := ⟨T.lo, (T.lt.trans T.hi).le⟩
theorem Trk.memβ {θ β : ℝ} (T : Trk Φ y θ β) : β ∈ I := ⟨T.lo.trans T.lt.le, T.hi.le⟩

theorem box_wal {e : End} (h : Boxed Φ.i e Φ.u) : Φ.i = false → e.wallValue Φ.u ≤ 0 := fun hi => by
  unfold N11_4Sde.Boxed at h; rw [hi] at h; exact le_of_lt h

/-- At a boxed end the flank leaves the window once for all. -/
theorem leave (hy : Before Φ y) (hb : Boxed Φ.i Φ.a Φ.u) : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → fh Φ y u ∉ wnd Φ Φ.a → fh Φ y v ∉ wnd Φ Φ.a := by
  have F := flk hy
  have hE := seg_ends F.cont I0 I1
  have h1 : fh Φ y 1 ∉ wnd Φ Φ.a := by
    rw [F.one]
    have := N11_4Ssa.tip_far Φ.b (Φ.h Φ.a - 40 * Φ.L)
    rwa [show oth Φ.b = Φ.a from oth_B _] at this
  have hc := N11_3Fin.run_cont (seg (fh Φ y) 0 1)
  obtain ⟨t, ht, -, hin, -, hout⟩ := N12_2Fin.on_wall (a := seg (fh Φ y) 0 1) (e := Φ.a) (d := Φ.h Φ.a - 40 * Φ.L) (σ := Φ.s) (simple_seg' F.cont F.inj)
    (hE.1.trans F.zero) (by rw [hE.2]; exact h1) (by
      rintro q ⟨hq, hn⟩
      obtain ⟨u, hu, rfl⟩ := (seg_mem F.cont I0 I1 zero_le_one).1 hq
      have : fh Φ y u ∈ wal Φ y := F.img ▸ mem_image_of_mem _ hu
      exact ((N11_4Sha.ray_wal hy (box_wal hb)).subset ⟨this, hn⟩).1)
  obtain ⟨τ, hτ, -, e1, e2⟩ := seg_move hc F.cont I0 I1 I0 I1 zero_le_one (seg_run (seg (fh Φ y) 0 1)).symm ht
  intro u hu v hv huv hn hz
  have h2 : τ ≤ u := by
    by_contra hlt
    obtain ⟨u', hu', e3, e4, e5⟩ := seg_move F.cont hc I0 hτ I0 ht ht.1 e1.symm ⟨hu.1, (not_le.1 hlt).le⟩
    rcases hu'.2.lt_or_eq with h | h
    · exact hn (by rw [e3]; exact hin u' ⟨hu'.1, h⟩)
    · subst h
      have e6 := (seg_finish hc F.cont I0 ht I0 hτ e1).2
      exact hlt (le_of_eq (F.inj hτ hu (e6.symm.trans e3.symm)))
  obtain ⟨v', hv', e3, -⟩ := seg_move F.cont hc hτ I1 ht I1 ht.2 e2.symm ⟨h2.trans huv, hv.2⟩
  exact hout v' hv' (e3 ▸ hz)

/-- The reading at a point of the ray in the window of the far end, if this end is boxed. -/
theorem read_far (hp : Φ.p.valid) (G : Geo Φ) (ok : Φ.OK Dm) {q : Sph} (hb : Boxed Φ.i Φ.b Φ.u) (h : q ∈ closure Φ.s.physicalRay) (hn : q ∈ wnd Φ Φ.b)
    (h0 : q ≠ pt 0) (h1 : q ≠ pole) : 0 < rdg Φ q + 2 := by
  have e := N11_4Sha.prof_val hp G ok h hn h0 h1
  unfold N11_4Sde.Boxed at hb
  unfold rdg
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · rw [hi] at hb ⊢
    rw [ite_eq_left rfl, e]
    have : 0 < Φ.b.wallValue Φ.u := hb
    linarith
  · rw [hi] at hb ⊢
    rw [ite_eq_right Bool.false_ne_true, ite_eq_left h, e]
    have : Φ.b.wallValue Φ.u < 0 := hb
    rw [max_eq_right (by linarith)]; linarith

theorem not_tip {F : ℝ → Sph} (H : Flk Φ y F) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : F u ≠ pt 0 ∧ F u ≠ pole := by
  have hI : u ∈ I := ⟨hu.1.le, hu.2.le⟩
  have h1 : F u ≠ tip Φ.a := fun e => hu.1.ne' (H.inj hI I0 (e.trans H.zero.symm))
  have h2 : F u ≠ tip Φ.b := fun e => hu.2.ne (H.inj hI I1 (e.trans H.one.symm))
  revert h1 h2
  unfold Strand.a Strand.b endA endB
  cases Φ.i
  · exact fun h1 h2 => ⟨h2, h1⟩
  · exact fun h1 h2 => ⟨h1, h2⟩

end IGBlueprint.Lib.N11_4Shg
