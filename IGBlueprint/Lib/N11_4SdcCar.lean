import IGBlueprint.Lib.N11_4SdcMat
import IGBlueprint.Lib.N11_4SdcDep
import IGBlueprint.Lib.N11_4SdaDefs

/-!
# Node 11.4, the end of a side: `CarryStepW`

`carry_core`: two points of `PlacedW` with the same missing ends, whose records match near the end `b`, have flanks and paths which match there, and
the same key. `carryStepW`: **part 3 of the arrival of a walk**, for both walks, in its words.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sdj (Geo Before Zn oth oth_A oth_B chord lbl act_box V_act end_cases AB)
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {x y x' y' m m' : Curve} {u : Curve × Curve} {d d' : ChordData} {Dm R : ℝ}

theorem rev_run0 (c : Curve) : c.rev.run 0 = c.finish := (seg_ends (N11_3Fin.run_cont c) I1 I0).1
theorem rev_run1 (c : Curve) : c.rev.run 1 = c.start := (seg_ends (N11_3Fin.run_cont c) I1 I0).2

theorem near_off {e : End} {r r' : ℝ} (h : -r' ≤ r) : ∀ z ∈ e.near r, z ∉ (oth e).near r' := fun z h1 h2 => by
  have h3 := near_apart e (-r')
  rw [neg_neg] at h3
  exact disjoint_left.1 h3 (N10_9Fin.near_mono h h1) h2

/-- The head of a point of the arrival. -/
theorem head_placed (G : Geo Φ) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (P : PlacedW Φ x y u m d) : Head Φ u m := by
  obtain ⟨c, h1, h2, -, -, h3, h4, h5⟩ := P.walk
  have := head_of G B₀ (fun h => (P.first h).1) h1 h2 h3
  rwa [h4, h5] at this

/-- The two middles are the same. -/
theorem mid_eq (G : Geo Φ) (hD : 40 * Φ.L < Φ.D) (P : PlacedW Φ x y u m d) (P' : PlacedW Φ x' y' u m' d')
    (he : (Φ.view x y).2 = (Φ.view x' y').2) (h1 : (Φ.view x y).1.1 = (Φ.view x' y').1.1) : x = x' := by
  have r := N11_4.restore_middle G.pos G.val Φ.C hD false
  have e1 := r x P.mid
  have e2 := r x' P'.mid
  have h2 : Φ.C.missing Φ.L Φ.D false x = Φ.C.missing Φ.L Φ.D false x' := congrArg Prod.fst he
  have h3 : Φ.C.middle Φ.L Φ.D false x = Φ.C.middle Φ.L Φ.D false x' := h1
  rw [← e1, ← e2, h2, h3]

/-- The matching of the first walks and of the records of the walk near the end `b`. -/
theorem match_parts {S : ℝ} (H : Head Φ u m) (H' : Head Φ u m')
    (hm : Φ.Match S (Φ.view x y).1 (Φ.view x' y').1 (u.1.join m) (u.1.join m')) :
    (Φ.i = false → OrderedMatch (Φ.b.near (Φ.h Φ.b - S)) (Φ.seen y).1 (Φ.seen y').1) ∧
      OrderedMatch (Φ.b.near (Φ.h Φ.b - S)) (u.1.join m) (u.1.join m') := by
  obtain ⟨-, z, t, hz, h⟩ := hm
  have g := (hz Φ.b).1
  cases hi : Φ.i
  · rw [hi] at h
    obtain ⟨h1, h2, h3, h4⟩ : (Φ.seen y).1 = (WalkSide Φ.s z.1).1 ∧ u.1.join m = (WalkSide Φ.s z.1).2 ∧
      (Φ.seen y').1 = (WalkSide Φ.s t.1).1 ∧ u.1.join m' = (WalkSide Φ.s t.1).2 := h
    refine ⟨fun _ => ?_, ?_⟩
    · rw [h1, h3]; exact g Φ.s true
    · have g2 : OrderedMatch (Φ.b.near (Φ.h Φ.b - S)) (WalkSide Φ.s z.1).2.rev (WalkSide Φ.s t.1).2.rev := g Φ.s false
      rw [← h2, ← h4] at g2
      have g3 := orderedMatch_rev (N14_1.simple_rev H.both) (N14_1.simple_rev H'.both) g2
      rwa [N14_1.rev_rev_curve, N14_1.rev_rev_curve] at g3
  · rw [hi] at h
    obtain ⟨-, h2, h4⟩ : (Φ.seen y).1 = (Φ.seen y').1 ∧ u.1.join m = (WalkSide Φ.s z.1).1 ∧ u.1.join m' = (WalkSide Φ.s t.1).1 := h
    refine ⟨fun h => absurd h (by decide), ?_⟩
    rw [h2, h4]; exact g Φ.s true

/-- The arc seen from the box at `b`: it ends in the box and starts beyond the level. -/
theorem arc_far (G : Geo Φ) (bx : Boxed Φ.i Φ.b Φ.u) (H : Head Φ u m) :
    dilation (Real.exp (-(Φ.b.sign * Φ.h Φ.b))) (m.rev.run 0) ∈ Φ.b.near (-(20 * Φ.L)) ∧
      dilation (Real.exp (-(Φ.b.sign * Φ.h Φ.b))) (m.rev.run 1) ∈ (oth Φ.b).near (-(-(20 * Φ.L))) := by
  have L0 := G.pos
  obtain ⟨h1, h2⟩ := act_box bx
  have O := G.tube Φ.b h2
  constructor
  · rw [rev_run0]
    have h := H.hit
    rw [(V_act h1).1, N11_4Rdn.mem_gate] at h
    have ha : N11_4Rdn.zm Φ.b (Φ.h Φ.b) m.finish ∈ (lbl Φ Φ.b).B.area := image_mono (fun _ h => h.1) h
    exact N10_9Fin.near_mono (by linarith) (N11_4.band_near Φ.b (show Φ.L / 2 < Φ.L by linarith) (O.area ha))
  · have ob : oth Φ.b = Φ.a := oth_B _
    have h : m.start ∈ Zn Φ Φ.a := H.link₁ ▸ H.near₁ ⟨1, I1, rfl⟩
    have es : Φ.b.sign * Φ.h Φ.b = Φ.a.sign * (-Φ.h Φ.b) := by
      have := sign_oth Φ.b
      rw [ob] at this
      rw [this]; ring
    rw [rev_run1, es, ob]
    refine (N11_4.zoom_mem_near Φ.a (-Φ.h Φ.b) _ _).2 (N10_9Fin.near_mono ?_ h)
    linarith [G.deep Φ.a, G.deep Φ.b]

/-- **The carry step at one strand.** -/
theorem carry_core (G : Geo Φ) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) (ok : Φ.OK Dm) (hD : 80 * Φ.L ≤ Dm)
    (bx : Boxed Φ.i Φ.b Φ.u) (hR : 0 ≤ R) (hc : 0 < Φ.D - 2 * (R + 21 * Φ.L)) (P : PlacedW Φ x y u m d) (P' : PlacedW Φ x' y' u m' d')
    (he : (Φ.view x y).2 = (Φ.view x' y').2)
    (hm : Φ.Match (R + 21 * Φ.L) (Φ.view x y).1 (Φ.view x' y').1 (u.1.join m) (u.1.join m')) :
    (∀ t, OrderedMatch (Φ.J₁.e.near (ht Φ - R)) (flk Φ x y t) (flk Φ x' y' t)) ∧
      OrderedMatch (Φ.J₁.e.near (ht Φ - R)) (way u m) (way u m') ∧ keyOf Φ x y m = keyOf Φ x' y' m' := by
  have L0 := G.pos
  have dD := ok.deep
  have eb : Φ.J₁.e = Φ.b := B₁.at_
  have eL : Φ.J₁.L = Φ.L := B₁.len
  have eh : Φ.J₁.deep Φ.D₁ = Φ.h Φ.b := ok.tied₁.deep.symm
  have dp : Φ.D ≤ Φ.h Φ.b := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) L0.le)).trans (le_max_left _ _)
  have H := head_placed G B₀ P
  have H' := head_placed G B₀ P'
  have hx : x = x' := mid_eq G (by linarith) P P' he hm.1
  obtain ⟨g1, g2⟩ := match_parts H H' hm
  have oa : oth Φ.a = Φ.b := oth_A _
  have mono : Φ.b.near (Φ.h Φ.b - R) ⊆ Φ.b.near (Φ.h Φ.b - (R + 21 * Φ.L)) := N10_9Fin.near_mono (by linarith)
  have off : ∀ z ∈ Zn Φ Φ.a, z ∉ Φ.b.near (Φ.h Φ.b - (R + 21 * Φ.L)) := by
    have := near_off (e := Φ.a) (r := Φ.h Φ.a - 40 * Φ.L) (r' := Φ.h Φ.b - (R + 21 * Φ.L)) (by linarith [G.deep Φ.a])
    rwa [oa] at this
  have op : IsOpen (Zn Φ Φ.a) := N10_9Fin.isOpen_near _ _
  have mm := N11_4Rmt.drop_head op off H.arc H'.arc H.near₁ H'.near₁ H.link₁ H'.link₁ g2
  have mw := N11_4Rmt.swap_head op off H.arc H'.arc H.near₁ H'.near₁ H.near₂ H'.near₂ H.link₁ H'.link₁ H.link₂ H'.link₂ g2
  -- the first walks
  have fy : Φ.i = false → OrderedMatch (Φ.b.near (Φ.h Φ.b - (R + 21 * Φ.L))) y y' := fun hi => by
    have e0 : ∀ y, Φ.seen y = read₁ (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) y := fun y => by unfold Strand.seen; rw [hi]; rfl
    have h1 := g1 hi
    have h2 : (Φ.seen y).2 = (Φ.seen y').2 := (Prod.mk.inj he).2
    rw [e0, e0] at h1 h2
    exact first_match G (P.first hi).1 (P'.first hi).1 h2 h1
  have key : ∀ t, flk Φ x y t = flk Φ x' y' t ∨ Φ.i = false ∧ flk Φ x y t = y ∧ flk Φ x' y' t = y' := fun t => by
    unfold flk
    by_cases h : t = Φ.s
    · cases hi : Φ.i
      · right; simp [h]
      · left; simp [h]
    · left; simp [h, hx]
  unfold keyOf ht
  rw [eh, eb]
  refine ⟨fun t => ?_, N11_4Rdd2.ordered_anti mono mw, Prod.ext (funext fun t => ?_) ?_⟩
  · rcases key t with h | ⟨h, h1, h2⟩
    · rw [h]; exact ordered_refl _ _
    · rw [h1, h2]; exact N11_4Rdd2.ordered_anti mono (fy h)
  · show Φ.J₁.nearArc _ _ = Φ.J₁.nearArc _ _
    rcases key t with h | ⟨h, h1, h2⟩
    · rw [h]
    · rw [h1, h2]
      have bb : Φ.b = .bottom := by unfold Strand.b; rw [h]; rfl
      have h3 := fy h
      rw [bb] at h3
      exact N11_4Rdp.nearArc_match (eb.trans bb) (r := Φ.h .bottom - (R + 21 * Φ.L)) (by rw [eL, bb]; linarith)
        ((N11_4Sdj.firstTest_iff y).1 (P.first h).1).2.1 ((N11_4Sdj.firstTest_iff y').1 (P'.first h).1).2.1 h3
  · show Φ.J₁.nearSlit _ _ = Φ.J₁.nearSlit _ _
    unfold Junction.nearSlit
    rw [eb, eL]
    obtain ⟨a1, a2⟩ := arc_far G bx H
    obtain ⟨b1, b2⟩ := arc_far G bx H'
    exact end_through (r := Φ.h Φ.b - (R + 21 * Φ.L)) (by linarith) (orderedMatch_rev H.arc H'.arc mm) a1 b1 a2 b2

/-- **Part 3**: `CarryStepW` for both walks. -/
theorem carryStepW (i : Bool) (k : ℝ) (p : Profile) : CarryStepW i k p := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL A hA J₀ J₁ B₀ B₁ s bx
  refine ⟨80 * L, 21 * L, by linarith, ?_⟩
  intro C D D₀ D₁ Φ ok R hR hc x y x' y' u m m' d d' P P' he hm
  have G : Geo Φ := geo_of (Φ := Φ) hA.used.1.redraw.1 B₀ B₁ le_rfl ok
  exact carry_core G B₀ B₁ ok le_rfl bx hR hc.1 P P' he hm

end IGBlueprint.Lib.N11_4Sdc
