import IGBlueprint.Lib.N63_7FinDefs
import IGBlueprint.Lib.N62_7FinWrd
import IGBlueprint.Lib.N62_8FinDetRdg
import IGBlueprint.Lib.N63_6FinRoom
import IGBlueprint.Lib.N63_6FinHgt
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N21_2Anchor

/-!
# Node 63.7: two arrivals with one stem and one field

`markStep`: the integer of a landing moves with the height. `twinStep`: the completed curve is read from the stem, the field and the heights.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (HydroAt hf hydroAt_of Kf_eq)
open IGBlueprint.Lib.N29_4Fin (Kf Lf)
open IGBlueprint.Lib.N62_7Fin (Slit)

/-- The chart of a landed curve is hydrodynamic; the seam is not used. -/
theorem hydro_of {A : Curve} {z : ℂ} {x : ℝ} (hz : z ∈ H) (hs : A.start = pt z) (hi : A.openTrace ⊆ half) (hf : A.finish = realPt x)
    (hh : A.halfCut.hydro 1 (A.halfCut.cap 1) A.hydroChart) : HydroAt A.halfCut 1 := by
  have h : A.trace ⊆ closure half \ {pole} := by
    rintro _ ⟨s, hsI, rfl⟩
    have key : ∀ w ∈ half, w ∈ closure half \ {pole} := fun w hw => by
      refine ⟨subset_closure hw, ?_⟩
      obtain ⟨v, -, rfl⟩ := hw
      exact OnePoint.coe_ne_infty v
    rcases hsI.1.eq_or_lt with h1 | h1
    · rw [← h1, show A.run 0 = pt z from hs]; exact key _ ⟨z, hz, rfl⟩
    rcases hsI.2.eq_or_lt with h2 | h2
    · rw [h2, show A.run 1 = realPt x from hf]
      exact ⟨N59_2Fin.pt_mem_closure (by simp), OnePoint.coe_ne_infty _⟩
    · exact key _ (hi ⟨s, ⟨h1, h2⟩, rfl⟩)
  have hr : A.rev.trace ⊆ closure half \ {pole} := by rw [N14_1.trace_rev_eq]; exact h
  have h0 : (value A.rev.start).im = 0 := by
    rw [N31_6.start_rev, hf]; show ((x : ℂ)).im = 0; simp
  have hK := (hydroAt_of hr h0).hull
  have e1 : A.rev.finiteTrace = A.finiteTrace := by unfold Curve.finiteTrace; rw [N14_1.trace_rev_eq]
  rw [Kf_eq hr, e1, ← Kf_eq h] at hK
  have hext : A.halfCut.exterior 1 = QuantumZipper.H \ Kf A.halfCut 1 := by
    unfold HalfPath.exterior HalfPath.track
    exact Hydro.diff_epsilon_isFilling (N29_3.isCompact_image (N59_2Fin.continuous_eta h) 1)
  refine ⟨hK, hext, ?_⟩
  have h2 : Hydro.IsHydro (A.halfCut.exterior 1) (A.halfCut.cap 1) (A.halfCut.f 1) := hh
  rwa [hext] at h2

/-- **A constant goes through the slit chart.** -/
theorem hydro_shift {A : Curve} (hy : HydroAt A.halfCut 1) (k : ℝ) (g : HField) (c : ℝ) :
    A.hydroField k (shift g c) = shift (A.hydroField k g) c := by
  have hc := N59_2Fin.conf_at hy
  refine N21_2.pullAdd_shift_window (V := hWin) (U := hWin) ?_ ?_ ?_ ?_ g c
  · exact hc.1
  · exact hc.2.2.1
  · exact fun w hw => (hc.2.1 hw).1
  · refine continuousOn_const.mul (ContinuousOn.neg ?_)
    have h1 : ContinuousOn (fun w => (Lf A.halfCut 1 w).im) (QuantumZipper.H \ Kf A.halfCut 1) :=
      Complex.continuous_im.comp_continuousOn (N59_2Fin.canon_at hy).1.1.continuousOn
    refine (h1.comp hc.1.continuousOn fun w hw => hc.2.1 hw).congr fun w hw => ?_
    exact N59_2Fin.argDeriv_eq_at hy (hc.2.1 hw)

section Geo

variable {m : ℤ} {a b : Arrival} (h : Twin m a b)
include h

theorem Twin.x : a.x = b.x := by unfold Arrival.x; rw [h.stem]
theorem Twin.corners : a.corners = b.corners := by unfold Arrival.corners Arrival.atCorners; rw [h.stem, h.x]
theorem Twin.port (s : Side) : a.port s = b.port s := by unfold Arrival.port; rw [h.corners]
theorem Twin.width : a.width = b.width := by unfold Arrival.width; rw [h.corners]
theorem Twin.seam : a.seam = b.seam := by
  unfold Arrival.seam Arrival.atSeam Arrival.bankArc; rw [h.stem, h.corners, funext h.port]

theorem Twin.c : a.c = b.c + m * period b.k := by
  have h1 := h.data a.x h.hit.2 (h.x ▸ h.hit'.2)
  unfold Arrival.c; rw [h1, h.x]

theorem Twin.unzipped (hy : HydroAt a.stem.halfCut 1) : a.unzipped = shift b.unzipped (m * period b.k) := by
  unfold Arrival.unzipped
  rw [h.field, hydro_shift hy, h.stem, h.k]

end Geo

theorem markStep : MarkStep := fun m a b h n hb => by
  obtain ⟨-, hc, ε, hε, hε', hr⟩ := hb
  have hc' : a.atCorners a.corners.1 a.corners.2 := by
    rw [h.corners]; unfold Arrival.atCorners at hc ⊢; rw [h.stem, h.x]; exact hc
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := h.hit
  have hy := hydro_of h.seed h1.2.2.1 h2 h3 hc'.2.1
  refine ⟨h.hit, hc', ε, hε, by rw [h.corners]; exact hε', fun s => ?_⟩
  obtain ⟨r1, r2⟩ := hr s
  dsimp only
  rw [h.port, h.unzipped hy, h.c]
  have e : arriveHeight a.k (n + m) s = arriveHeight b.k n s + m * period b.k := by
    unfold arriveHeight; rw [h.k]; push_cast; ring
  rw [e]
  exact ⟨N62_8Fin.bv_shift r1, N62_8Fin.bv_shift r2⟩

/-! ### Data which agree off a finite set -/

/-- The values agree off a finite set. -/
def Ef (b b' : Steps) : Prop := ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, b.value y = b'.value y

variable {b b' : Steps}

theorem Ef.height (h : Ef b b') (u : ℝ) : Ef (b.withHeight u) (b'.withHeight u) := by
  obtain ⟨S, hS, h1⟩ := h
  exact ⟨S, hS, fun y hy => by show b.value y + u = b'.value y + u; rw [h1 y hy]⟩

theorem Ef.inter (h : Ef b b') (k : ℝ) {r : ℝ} (hr : 0 < r) : Ef (Arrival.intermediate k r b) (Arrival.intermediate k r b') := by
  obtain ⟨S, hS, h1⟩ := h
  refine ⟨insert r ((fun x => r*x/(x+r)) '' S), (hS.image _).insert r, fun y hy => ?_⟩
  simp only [mem_insert_iff, mem_image, not_or, not_exists, not_and] at hy
  obtain ⟨hy0, hy1⟩ := hy
  have hy2 : r - y ≠ 0 := fun e => hy0 (by linarith)
  set x := r*y/(r-y) with hx
  have hx1 : x + r = r*r/(r-y) := by rw [hx]; field_simp; ring
  have hx2 : x ≠ -r := fun e => by
    have h2 : x + r = 0 := by rw [e]; ring
    rw [hx1] at h2
    exact (div_ne_zero (mul_ne_zero hr.ne' hr.ne') hy2) h2
  have hx3 : r*x/(x+r) = y := by rw [hx1, hx]; field_simp
  have h3 := (N63_6Fin.inter_value k b hr hx2).1
  have h4 := (N63_6Fin.inter_value k b' hr hx2).1
  rw [hx3] at h3 h4
  rw [h3, h4, h1 x fun hxS => hy1 x hxS hx3]

theorem Ef.word (h : Ef b b') (hb : b.valid) (hb' : b'.valid) (k : ℝ) : b.word k 0 0 = b'.word k 0 0 := by
  obtain ⟨S, hS, h1⟩ := h
  exact N63_6Fin.word_congr_ae hb hb' hS h1 k

/-! ### The completed curve -/

section Zero

variable {a b : Arrival} (h : Twin 0 a b) (S : Slit a.stem a.z a.x a.port a.seam) (hi : a.index = b.index)

theorem shift_nul (f : HField) (x : ℝ) : shift f (((0:ℤ):ℝ) * x) = f := by
  rw [Int.cast_zero, zero_mul]; exact N21_2.shift_zero_window f

include h

theorem Twin.unz : a.unzipped = b.unzipped := by
  unfold Arrival.unzipped; rw [h.field, shift_nul, h.stem, h.k]

theorem Twin.place (s : Side) : a.place s = b.place s := by
  unfold Arrival.place Arrival.entry; rw [h.stem, h.port]

theorem Twin.viewed (s : Side) : N62_7Fin.viewed N43_3Fin.flip a s = N62_7Fin.viewed N43_3Fin.flip b s := by
  unfold N62_7Fin.viewed; rw [h.unz, h.port]

include S in
theorem Twin.slit' : Slit b.stem b.z b.x b.port b.seam := by
  rw [← h.stem, ← h.z, ← h.x, ← h.seam, ← funext h.port]; exact S

include S hi

theorem Twin.slitData : Ef a.slitData b.slitData := by
  have hc : (hf a.stem) = hf b.stem := by rw [h.stem]
  let T : Set ℝ := {v | v ∉ Icc (a.port .left) (a.port .right) ∧ (hf a.stem v).re ∈ (a.b.changes ∪ b.b.changes : Finset ℝ)}
  refine ⟨T, ?_, fun v hv => ?_⟩
  · refine Set.Finite.of_injOn (f := fun v : ℝ => (hf a.stem v).re) (t := ((a.b.changes ∪ b.b.changes : Finset ℝ) : Set ℝ)) (fun v hv => hv.2) ?_ (Finset.finite_toSet _)
    exact fun v hv v' hv' e => S.re_inj hv.1 hv'.1 e
  · show (if v < a.corners.1 ∨ a.corners.2 < v then a.angleData.value (value (a.stem.hydroChart (realPt v))).re
        else arriveHeight a.k a.index (if v < a.seam then .left else .right)) =
      if v < b.corners.1 ∨ b.corners.2 < v then b.angleData.value (value (b.stem.hydroChart (realPt v))).re
        else arriveHeight b.k b.index (if v < b.seam then .left else .right)
    rw [← h.corners, ← h.stem, ← h.seam, ← h.k, ← hi]
    split_ifs with h1
    · have h3 : (hf a.stem v).re ∉ (a.b.changes ∪ b.b.changes : Finset ℝ) := fun hn => by
        refine hv ⟨fun hI => ?_, hn⟩
        rcases h1 with h1 | h1
        · exact absurd hI.1 (not_le.2 h1)
        · exact absurd hI.2 (not_le.2 h1)
      rw [Finset.notMem_union] at h3
      have h4 := h.data _ h3.1 h3.2
      rw [Int.cast_zero, zero_mul, add_zero] at h4
      exact h4
    · rfl
    · rfl

omit S in
theorem Twin.same : a.turns = b.turns ∧ a.chosen = b.chosen ∧ a.tilt = b.tilt := by
  have h1 : a.turns = b.turns := by unfold Arrival.turns; rw [hi]
  exact ⟨h1, by unfold Arrival.chosen; rw [hi], by unfold Arrival.tilt; rw [h1, h.k]⟩

theorem Twin.word (j : ℕ) : a.word j = b.word j := by
  obtain ⟨h1, h2, h3⟩ := h.same hi
  have S' := h.slit' S
  have v1 := N62_7Fin.viewed_valid (a := a) (N62_7Fin.slit_valid S h.val) a.chosen (a.tilt j)
  have v2 := N62_7Fin.viewed_valid (a := b) (N62_7Fin.slit_valid S' h.val') b.chosen (b.tilt j)
  have hE : Ef ((a.viewedData a.chosen).withHeight (a.tilt j)) ((b.viewedData b.chosen).withHeight (b.tilt j)) := by
    rw [h3]
    refine Ef.height ?_ _
    obtain ⟨T, hT, h4⟩ := h.slitData S hi
    refine ⟨(fun x => a.port a.chosen + a.chosen.sign * x) ⁻¹' T, hT.preimage fun x _ y _ e => ?_, fun y hy => ?_⟩
    · have : a.chosen.sign ≠ 0 := by cases a.chosen <;> norm_num [Side.sign]
      exact mul_left_cancel₀ this (add_left_cancel e)
    · show a.chosen.sign * a.slitData.value (a.port a.chosen + a.chosen.sign * y) = b.chosen.sign * b.slitData.value (b.port b.chosen + b.chosen.sign * y)
      rw [h4 _ hy, ← h2, h.port]
  have hw := N62_7Fin.width_pos S
  unfold Arrival.word Arrival.data
  dsimp only
  rw [← h1, ← h.k, ← h.width]
  split_ifs with h5
  · exact (hE.inter _ hw).word (N62_7Fin.intermediate_valid v1 _ hw) (N62_7Fin.intermediate_valid v2 _ hw) _
  · exact hE.word v1 v2 _

theorem Twin.cpy (j : ℕ) : N63_6Fin.cpy a j = N63_6Fin.cpy b j := by
  obtain ⟨h1, h2, h3⟩ := h.same hi
  unfold N63_6Fin.cpy N62_7Fin.copy N62_7Fin.inSlit N62_7Fin.chord N62_7Fin.layer
  dsimp only
  rw [h.word S hi, h.k, h1, h2, h3, h.viewed, h.width, h.place]

end Zero

theorem twinStep : TwinStep := fun a b h ha hb S => by
  have hi : a.index = b.index := by
    have h1 := markStep 0 a b h _ hb.1
    rw [add_zero] at h1
    exact (ha.2.1 _ h1).symm
  obtain ⟨h1, h2, h3⟩ := h.same hi
  have hc : completed a = completed b := by
    show ((List.range (a.turns+1)).map (N63_6Fin.cpy a)).foldl Curve.join a.stem = ((List.range (b.turns+1)).map (N63_6Fin.cpy b)).foldl Curve.join b.stem
    rw [h1, h.stem, funext (h.cpy S hi)]
  refine ⟨hc, fun hp => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_⟩
  · have h4 := p1 j (h1 ▸ hj)
    rw [h.word S hi, show N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph a j = N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph b j from h.cpy S hi j,
      h.x, h1] at h4
    exact h4
  · rw [← h1, ← h2, ← hi]; exact p2
  · rw [← h1, ← h2, ← hi]; exact p3
  · rw [← h.z]; exact (congrArg Curve.start hc).symm.trans p4
  · exact (congrArg Curve.finish hc).symm.trans p5

end IGBlueprint.Lib.N63_7Fin
