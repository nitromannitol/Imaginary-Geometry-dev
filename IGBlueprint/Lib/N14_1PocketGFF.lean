import IGBlueprint.Lib.N14_1PocketShift

set_option autoImplicit false
noncomputable section
open scoped Classical
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- A real shift transports a GFF with its boundary data. The centered
zero-boundary field is exactly unchanged. -/
theorem gff_boundary_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → HField} {b : ℝ → ℝ} {S : Set ℝ} (h : InteractingSLE.IsGFFWithBoundaryData P H b S)
    (d : ℝ) :
    InteractingSLE.IsGFFWithBoundaryData P (fun ω => shift (H ω) d) (fun x => b x+d) S := by
  have hs : Measurable (fun H : HField => shift H d) := N25_2.measurable_add_fld _
  refine ⟨hs.comp h.1,fun m hm => ?_⟩
  let m₀ := fun z => m z-d
  have hm₀ : InteractingSLE.IsBoundedHarmonicExtension b S m₀ := by
    obtain ⟨hh,⟨C,hC⟩,hl⟩ := hm
    exact ⟨fun z hz => (hh z hz).sub (InnerProductSpace.harmonicAt_const _),
      ⟨C+|d|,fun z hz => (abs_sub _ _).trans (add_le_add (hC z hz) le_rfl)⟩,
      fun x hx => by simpa only [add_sub_cancel_right] using (hl x hx).sub_const d⟩
  have he : (fun (φ : HTest) ω => shift (H ω) d φ-∫ z, m z*φ z) =
      fun φ ω => H ω φ-∫ z, m₀ z*φ z := by
    funext φ ω
    have hi : Integrable (fun z => m z*φ z) := N25_2.integrable_mul_test hm.1.continuousOn φ
    have hd : Integrable (fun z => d*φ z) := N25_2.integrable_mul_test continuousOn_const φ
    have heq : (fun z => m₀ z*φ z) = fun z => m z*φ z-d*φ z := funext fun z => by dsimp [m₀]; ring
    rw [N25_2Pin.shift_apply,heq,integral_sub hi hd,integral_const_mul,mass]
    ring
  rw [he]
  exact h.2 _ hm₀

/-- On the genuine right pocket of the left marginal path, the field shifted
by minus two lambda has the desired original right-bank data and a bare
left flank. This statement applies also to non-raywise legal words at four. -/
theorem right_pocket_shifted_GFF {k : ℝ} {w : Word} {c : Curve} {P : Measure HField}
    (hP : PocketFields k (w.more 0 2) c P) {p : Pocket} (hp : p.eligible (w.more 0 2) c)
    (hs : p.side = .right) :
    InteractingSLE.IsGFFWithBoundaryData P (fun h => p.inPocket k (shift h (-(2*lam k))))
      (fun x => if x ∈ Side.right.ray then w.heights k (p.atReal x) else -lam k) (p.changes w) := by
  have h := gff_boundary_shift (hP.1 p hp) (-(2*lam k))
  have he : (fun h => p.inPocket k (shift h (-(2*lam k)))) =
      fun h => shift (p.inPocket k h) (-(2*lam k)) := funext fun h => inPocket_shift hp.1 k _ h
  have hb : (fun x => p.pocketHeights (w.more 0 2) k x+ -(2*lam k)) =
      fun x => if x ∈ Side.right.ray then w.heights k (p.atReal x) else -lam k :=
    funext fun x => by rw [← sub_eq_add_neg]; exact pocketHeights_right_shift hp.1 hs k w x
  rw [he,← hb,← pocket_changes_more p w 0 2]
  exact h

/-- In the other sampling order the same pocket calculation adds two lambda
and leaves a bare right flank. -/
theorem left_pocket_shifted_GFF {k : ℝ} {w : Word} {c : Curve} {P : Measure HField}
    (hP : PocketFields k (w.more 2 0) c P) {p : Pocket} (hp : p.eligible (w.more 2 0) c)
    (hs : p.side = .left) :
    InteractingSLE.IsGFFWithBoundaryData P (fun h => p.inPocket k (shift h (2*lam k)))
      (fun x => if x ∈ Side.left.ray then w.heights k (p.atReal x) else lam k) (p.changes w) := by
  have h := gff_boundary_shift (hP.1 p hp) (2*lam k)
  have he : (fun h => p.inPocket k (shift h (2*lam k))) =
      fun h => shift (p.inPocket k h) (2*lam k) := funext fun h => inPocket_shift hp.1 k _ h
  have hb : (fun x => p.pocketHeights (w.more 2 0) k x+2*lam k) =
      fun x => if x ∈ Side.left.ray then w.heights k (p.atReal x) else lam k :=
    funext fun x => pocketHeights_left_shift hp.1 hs k w x
  rw [he,← hb,← pocket_changes_more p w 2 0]
  exact h

end IGBlueprint.Lib.N14_1
