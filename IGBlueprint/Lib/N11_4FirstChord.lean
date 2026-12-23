import IGBlueprint.Lib.N11_4Frames
import IGBlueprint.Lib.PocketExist
import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_4AmbientWord
import IGBlueprint.Lib.N7_4WallAlgebra

/-!
# 11.4: the departure chord of the first walk

The first walk of a side starts at stage `0`: its chord is the chart of the pocket beside the middle
with the word of the pass. For a middle this chart is a uniformization of the side of the middle
which runs from `0` to `∞`, with the middle as the bank facing it. These are the clauses `good`
(given a ready word), `launch`, `goal`, `region` and `banks` of `DepChord.OK`; the clauses about the
labels (`flanks`, `meets`, `readings`, `clean`) are not treated here.

The word is ready exactly when the wall is positive at the bottom (else the walk first runs along its
ray), and its length and weights are bounded by the wall alone, uniformly in the middle.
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

theorem first_chord_good {M : Curve} (hM : Middle M) (s : Side) {k : ℝ} (hk : ordinary k) {u : Wall}
    (hu : u.valid) (h : HField) (hb : 0 < u.bottom) :
    (strokeData (incident M s.sign).chart
      (Cursor.beginPass k s (u.inSide (incident M s.sign)) h)).good := by
  obtain ⟨hw, -, -, -, he, hsub, -⟩ := first_chord hM s k u h
  refine ⟨?_, he, hsub⟩
  rw [hw]
  exact (N7_4.passWord_ready_iff hk (N7_3.valid_inSide_of_middle hu hM)).2 hb

/-- The bound on the word of the departure chord depends only on the weight `avoid k` and the wall. -/
theorem first_chord_bounded (k : ℝ) (s : Side) (u : Wall) (hu : u.valid) :
    ∃ (N₀ : ℕ) (B₀ : ℝ), ∀ M : Curve, Middle M → ∀ (φ : SphereMap) (h : HField),
      (strokeData φ (Cursor.beginPass k s (u.inSide (incident M s.sign)) h)).bounded N₀ B₀ := by
  refine ⟨u.steps.length + 1, 2 + |u.bottom| + (∑ i, |u.diff i|) + |avoid k|, fun M hM φ h t => ?_⟩
  set v := u.inSide (incident M s.sign) with hv
  have hvv : v.valid := N7_3.valid_inSide_of_middle hu hM
  have hsum : ∀ g : ℝ → ℝ, (∑ i, |v.diff i|) = ∑ i, |u.diff i| := fun _ => by
    have e : ∀ w : Wall, (∑ i, |w.diff i|) = (w.steps.map fun m => |m.2|).sum := fun w => by
      rw [← Fin.sum_univ_fun_getElem w.steps fun m => |m.2|]
      rfl
    rw [e, e, hv]
    simp [Wall.inSide, Function.comp_def]
  have hval : ∀ r, |v.val r| ≤ |u.bottom| + ∑ i, |u.diff i| := fun r => by
    rw [← hsum id]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)))
    split_ifs
    · exact le_rfl
    · simp
  have h0 : 0 ≤ ∑ i, |u.diff i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  change ((passWord k s v).atSide t).length ≤ _ ∧
    ∀ r : ℝ, 0 ≤ r → |(passWord k s v).cum t r| ≤ _
  have ht : t = s ∨ t = s.opp := by cases t <;> cases s <;> simp [Side.opp]
  refine ⟨?_, fun r hr => ?_⟩
  · have hl : v.steps.length = u.steps.length := by simp [hv, Wall.inSide]
    rcases ht with rfl | rfl
    · have : (passWord k t v).atSide t = (v.change fun x => -2 + x).marks t := by
        cases t <;> rfl
      rw [this]
      simp [Wall.marks, Wall.change, hl]
    · have : (passWord k s v).atSide s.opp = [(0, avoid k)] := by cases s <;> rfl
      rw [this]
      simp
  · rcases ht with rfl | rfl
    · rw [N7_4.passWord_cum_side hvv hr]
      refine (abs_add_le _ _).trans ?_
      have := hval r
      have := abs_nonneg (avoid k)
      norm_num
      linarith
    · rw [N7_4.passWord_cum_opp k s v hr]
      have := abs_nonneg u.bottom
      linarith

end IGBlueprint.Lib.N11_4
