import IGBlueprint.Lib.N3_2Extract
import IGBlueprint.Lib.N3_2Product
import IGBlueprint.Lib.N3_2Disintegrate

/-! The passive mark at minus one singles out a branch even in the
presence of many left components. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N3_2
open IGBlueprint

theorem miss_negative {k d : ℝ} (hk : flowing k) (hd : -2 < d) {x : ℝ} (hx : x < 0) :
    ∀ᵐ c ∂adjLaw k d 0, realPt x ∉ c.trace := by
  let w : Word := ⟨[(0,d),(x,0)],[(0,0)]⟩
  have hw : w.ordered := by
    rw [N7_1K.ordered_iff]
    simp [w,hx.le]
  have he (s : Side) (r : ℝ) (hr : 0 ≤ r) :
      w.cum s r = (Word.adjacent d 0).cum s r := by
    rw [cum_adjacent_side _ _ _ hr]
    cases s
    · change (∑ i : Fin 2, if |([(0,d),(x,0)].get i).1| ≤ r then ([(0,d),(x,0)].get i).2 else 0) = d
      simp [Fin.sum_univ_two,hr]
    · change (∑ i : Fin 1, if |([((0:ℝ),(0:ℝ))].get i).1| ≤ r then ([((0:ℝ),(0:ℝ))].get i).2 else 0) = 0
      simp
  let j : Fin w.left.length := ⟨1,by change 1 < 2;decide⟩
  have hj : w.xL j = x := rfl
  have hcum {r : ℝ} (hr : 0 ≤ r) : w.cum .left r = d := by
    rw [he _ _ hr,cum_adjacent_side _ _ _ hr];rfl
  have h := N15_2.novisit_left hk.1 hw j (by rwa [hj])
    (fun r hr _ => by rw [hcum hr];exact hd)
    (by rw [hcum (abs_nonneg _)];unfold crit;linarith [hk.2])
  rw [N14_1.chordal_eq_of_cum hk.1 hw (ordered_adj _ _) he,hj] at h
  filter_upwards [h,good_adjacent ⟨hk.1,hk.2.le⟩ hd (by norm_num : (-2:ℝ) < 0)] with c h' hc
  exact h' hc.2.2.1

theorem marked_left {k d : ℝ} (hk : flowing k) (hd : -2 < d) :
    ∀ᵐ c ∂adjLaw k d 0, Free c ∧ N9_8.ispec c (-1) (incident c (-1)) := by
  filter_upwards [miss_negative hk hd (by norm_num : (-1:ℝ) < 0),
    free_adj ⟨hk.1,hk.2.le⟩ hd le_rfl] with c hm hc
  exact ⟨hc,N9_8.incident_spec
    (N6_6Pocket.exists_ispec hc.1 hc.2.1.1 hc.2.1.2.1 hc.2.1.2.2 hm)⟩

variable {r l y : Curve} {p : Pocket}

theorem branch_inside (hp : N9_8.ispec r (-1) p) (h : Pasted r l .left) :
    Inside l p.chart (p.branch l) := by
  obtain ⟨hs,h₀,h₁,ht,he⟩ := N6_6Branch.branch_geometry hp.1 h.2.1
    (h.2.2.2.1 p hp.1 (N9_8.side_left hp))
  refine ⟨hs,⟨h₀,h₁,ht⟩,?_⟩
  rw [he,Curve.between,N17_2Glue.part_eq]
  apply N17_2Comp.trace_ofRaw_subset (N9_8.isClosed_trace l)
  intro u
  rw [N17_2Glue.partRaw_apply]
  exact N9_8.run_mem_trace _ _

theorem left_star (hr : Free r) (hp : N9_8.ispec r (-1) p) (h : Pasted r l .left) :
    starPath (readLeft (r,l)) = readLeft (starPath r,starPath l) := by
  have hm : realPt (-1) ∉ r.trace :=
    Set.disjoint_left.1 hp.1.2.2.2.2.2.2.1 hp.2.1
  have hm' : realPt (-1) ∉ (starPath r).trace := by
    have e : antiExchange (realPt (-1)) = realPt (-1) := by rw [anti_real (by norm_num)];norm_num
    rw [← e,star_trace_iff];exact hm
  have hq := N9_8.incident_spec (N6_6Pocket.exists_ispec hr.star.1 hr.star.2.1.1
    hr.star.2.1.2.1 hr.star.2.1.2.2 hm')
  have a := branch_inside hp h
  rw [readLeft_eq hp h.2.1 a]
  symm
  refine readLeft_eq hq (star_simple h.2.1) ⟨star_simple a.simple,star_half a.chord,?_⟩
  rw [trace_star,trace_star]
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  rw [conjugate_chart (s := .left) hp hq (mapsTo_antiExchange (a.chord.2.2 hz)),
    Function.comp_apply,Function.comp_apply,anti_invol]
  exact mem_image_of_mem _ (a.image (mem_image_of_mem _ hz))

end IGBlueprint.Lib.N3_2
