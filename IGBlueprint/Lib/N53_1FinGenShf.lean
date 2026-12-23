import IGBlueprint.Lib.N53_1FinGenVis

/-!
# Node 53.1: a constant added to the field

`up c a`: the ray `a` with the height offset moved by `c`. `meet_up`: what 62.8 uses about two rays of a field holds for the field with the constant `c` added and
the two rays with moved offsets. The unsigned field of a cell is the plane field with half a turn added.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_3Fin (pairLift_mono)
open IGBlueprint.Lib.N28_2Fin (IsPath Twin Push)
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N63_3Fin (Meet)

/-- The ray with another offset. -/
def up (c : ℝ) (a : Passage) : Passage := { a with offset := a.offset + c }

variable {k c s t s' t' : ℝ} {a b A C : Passage} {U : Window} {h : Fld U}

theorem up_push (H : Push a A s s') : Push (up c a) (up c A) s s' := ⟨congrArg (· + c) H.1, H.2⟩

theorem up_path (H : IsPath a) : IsPath (up c a) := ⟨H.ord, fun s hs => H.arc s hs⟩

theorem up_twin (H : Twin a A s s') : Twin (up c a) (up c A) s s' := ⟨up_push H.fwd, up_push H.back, up_path H.pa, up_path H.pb, H.ha, H.hb⟩

theorem up_signed {e : Side} {D : ℝ} : (up c a).signed (up c b) k s t e D ↔ a.signed b k s t e D := by
  have h1 : ∀ f : Flattening, f.gap e (up c a) (up c b) k s t D ↔ f.gap e a b k s t D := fun f => by
    refine exists_congr fun m => exists_congr fun n => and_congr Iff.rfl ?_
    show D = (b.offset + c) - (a.offset + c) + _ ↔ _
    rw [add_sub_add_right_eq_sub]
  exact and_congr Iff.rfl (exists_congr fun f => and_congr Iff.rfl (and_congr Iff.rfl (h1 f)))

theorem up_agrees {u v : ℝ} : (up c a).agreesOn (up c b) k s u t v ↔ a.agreesOn b k s u t v := by
  refine and_congr Iff.rfl (forall₂_congr fun x _ => forall₂_congr fun y _ => forall_congr' fun _ => eventually_congr (Eventually.of_forall fun z => ?_))
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  show a.offset + c + chi k * a.arg _ _ = b.offset + c + chi k * b.arg _ _ ↔ _
  constructor <;> intro h1 <;> linarith

theorem up_rule (H : a.rule b k s t) : (up c a).rule (up c b) k s t := by
  obtain ⟨⟨e, D, h1⟩, h2, h3⟩ := H
  refine ⟨⟨e, D, up_signed.2 h1⟩, fun e D hD => ?_, fun e he => ?_⟩
  · obtain ⟨c1, ⟨j, c2⟩, c3, c4, c5⟩ := h2 e D (up_signed.1 hD)
    refine ⟨c1, ⟨j, ?_⟩, c3, c4.trans ?_, c5⟩
    · show D = (b.offset + c) - (a.offset + c) + _; rw [add_sub_add_right_eq_sub]; exact c2
    · exact exists_congr fun u => and_congr Iff.rfl (exists_congr fun v => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl up_agrees.symm)))
  · obtain ⟨D, h4, h5⟩ := h3 e he
    exact ⟨D, up_signed.2 h4, h5⟩

theorem up_banked {τ : ℝ} (H : Banked k h a τ) : Banked k (shift h c) (up c a) τ := by
  intro σ r Φ L α ρ S hm
  have S' : SideChart a σ τ r Φ L α ρ := ⟨S.pos, S.cont, S.inj, S.diff, S.pair, S.diag, S.at_, S.time, S.mono, S.mem⟩
  obtain ⟨r', hr', h1⟩ := H σ r Φ L α ρ S' hm
  refine ⟨r', hr', fun x hx y hy hxy => ?_⟩
  have h2 := bv_shift (c := c) (h1 x hx y hy hxy)
  have hα : ContinuousOn α (halfDisk r) := diag_cont (half_convex r) (half_open r) (half_nonempty S.pos) S.diff (S.inj.mono half_base)
    (pairLift_mono S.pair half_base) S.diag
  have hH : points (hCap r') ⊆ halfDisk r := by rw [cap_pts]; exact half_mono hr'.2
  rw [coord_sh (S.diff.mono hH) (S.inj.mono (hH.trans half_base)) (hm.mono_left hH) (hα.mono hH)]
  convert h2 using 1
  show σ.sign * lam k + (a.offset + c) + _ = σ.sign * lam k + a.offset + _ + c
  unfold up; ring

theorem up_land {T : GraphTest} (H : LandBankE k T h a b s t) : LandBankE k T (shift h c) (up c a) (up c b) s t := by
  intro e D hD hpos V hV hcl N hN
  obtain ⟨R, i1, i2, i3, i4⟩ := H e D (up_signed.1 hD) hpos V hV hcl N hN
  refine ⟨R, i1, i2, i3, ?_⟩
  have e1 : R.incidentField k (up c b) (restrictField V (shift h c)) = R.incidentField k b (restrictField V h) := by
    unfold RecordCap.incidentField
    congr 1
    rw [N21_2.restrict_shift hV]
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply]
    show _ + -(b.offset + c) * _ = _; ring
  rw [e1]; exact i4

/-- **The data of 62.8 for the field with a constant added.** -/
theorem meet_up {T : GraphTest} (H : Meet k T h a b) (c : ℝ) : Meet k T (shift h c) (up c a) (up c b) := by
  intro s hs t ht hab hns
  obtain ⟨A, C, s', t', O, hO, haO, tA, tC, hfr, hrl, bA, bC, hat⟩ := H s hs t ht hab hns
  refine ⟨up c A, up c C, s', t', O, hO, haO, up_twin tA, up_twin tC, hfr, up_rule hrl, up_banked bA, bC.mono fun r hr => up_banked hr, ?_⟩
  rw [N21_2.restrict_shift hO]; exact up_land hat

end IGBlueprint.Lib.N53_1Fin
