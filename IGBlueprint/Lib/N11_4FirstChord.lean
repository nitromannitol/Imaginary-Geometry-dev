import IGBlueprint.Lib.N11_4Frames
import IGBlueprint.Lib.PocketExist

/-!
# 11.4: the departure chord of the first walk

The first walk of a side starts at stage `0`: its chord is the chart of the pocket beside the middle
with the word of the pass. For a middle this chart is a uniformization of the side of the middle
which runs from `0` to `∞`, with the middle as the bank facing it. These are the clauses `good`
(given a ready word), `launch`, `goal`, `region` and `banks` of `DepChord.OK`; the clauses about the
labels (`flanks`, `meets`, `readings`, `clean`) are not treated here.
-/

noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib.N1_1 IGBlueprint.Lib.ChartChoice

theorem first_chord {M : Curve} (hM : Middle M) (s : Side) (k : ℝ) (u : Wall) (h : HField) :
    let p := incident M s.sign
    let d := strokeData p.chart (Cursor.beginPass k s (u.inSide p) h)
    d.w = passWord k s (u.inSide p) ∧ d.f = p.chart ∧ d.launch = pt 0 ∧ d.goal = pole ∧
      Extended d.f half d.region ∧ d.region ⊆ half ∧
      IsComp (H \ M.finiteTrace) (points p.dom) ∧ d.region = onSphere p.dom ∧
      bank d.f s.opp = M.openTrace ∧ bank d.f s ⊆ s.physicalRay := by
  intro p d
  have hs : IncSpec M s.sign p := Lib.PocketExist.incident_spec_middle hM s
  obtain ⟨hof, hbase, -⟩ := hs
  have hends := ends_of_ofChord hof hM.2.2
  have hof' := hof
  obtain ⟨-, -, -, hcomp, hstrip, hray, -, hbank, -⟩ := hof
  have hside : p.side = s := by
    obtain ⟨x, hx, e⟩ := hray hbase
    have : x = s.sign := Complex.ofReal_injective (OnePoint.coe_injective e)
    subst this
    revert hx
    cases p.side <;> cases s <;> simp [Side.ray, Side.sign] <;> norm_num
  have hf : d.f = p.chart := rfl
  obtain ⟨⟨hext, h0, h1⟩, -⟩ := hstrip
  have hreg : d.region = onSphere p.dom := by
    change p.chart '' half = _
    exact hext.1.2.2.1.image_eq
  have h01 : M.run 0 = pt 0 ∧ M.run 1 = pole := ⟨hM.1.1, hM.1.2.1⟩
  refine ⟨rfl, hf, ?_, ?_, ?_, ?_, hcomp, hreg, ?_, ?_⟩
  · change p.chart (pt 0) = pt 0
    rw [h0, hends.1, h01.1]
  · change p.chart pole = pole
    rw [h1, hends.2, h01.2]
  · rw [hreg]
    exact hext
  · rw [hreg]
    exact image_mono (Lib.PocketExist.dom_subset_H (c := M) hof')
  · rw [hf, ← hside, hbank]
    unfold Pocket.arc
    rw [hends.1, hends.2, part_zero_one]
  · rw [hf, ← hside]
    exact hray

end IGBlueprint.Lib.N11_4
