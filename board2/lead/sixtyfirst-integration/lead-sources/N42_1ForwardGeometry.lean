import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N15_1Early

/-! Deterministic geometry of an automatic boundary advance: a nearest
positive vertex, a constant forward reading up to it, and the choice of
an actually inadmissible side at a threshold. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N42_1ForwardGeometry

/-- The explicitly labelled finite sites are contained in the word's
finite set of physical marks. -/
theorem finite_sites {w : Word} (hw : w.ordered) (s : Side) : (w.sites s).Finite := by
  refine (N7_1H.finite_marks w).subset ?_
  rintro x ⟨b,hb⟩
  exact (N61_1.entry_props hw hb).1

/-- When the forward ray has any vertices, the first is attained and has
strictly positive finite distance. -/
theorem nearest_vertex {w : Word} (hw : w.ordered) (s : Side)
    (h : (w.sites s ∩ s.ray).Nonempty) :
    ∃ x ∈ w.sites s ∩ s.ray,
      sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray)) = ENNReal.ofReal |x| ∧
      0 < |x| ∧ ∀ y ∈ w.sites s ∩ s.ray, |x| ≤ |y| := by
  obtain ⟨x,hx,hm⟩ := (w.sites s ∩ s.ray).exists_min_image abs
    ((finite_sites hw s).inter_of_left _) h
  have hpos : 0 < |x| := by
    have hx' := hx.2
    unfold Side.ray at hx'
    exact abs_pos.2 (fun h0 => by simp [h0] at hx')
  refine ⟨x,hx,?_,hpos,hm⟩
  refine le_antisymm (sInf_le ⟨x,hx,rfl⟩) (le_sInf ?_)
  rintro _ ⟨y,hy,rfl⟩
  exact ENNReal.ofReal_le_ofReal (hm y hy)

/-- The literal boundary advance distance is infinity precisely when
there is no forward marked vertex. -/
theorem distance_top_iff {w : Word} (hw : w.ordered) (s : Side) :
    sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray)) = ⊤ ↔ w.sites s ∩ s.ray = ∅ := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨x,hx,he,-,-⟩ := nearest_vertex hw s (nonempty_iff_ne_empty.2 hn)
    rw [he] at h
    exact ENNReal.ofReal_ne_top h
  · intro h
    rw [h,image_empty,sInf_empty]

/-- Until the next vertex, every forward interval has exactly the opening
cumulative weight, even if several marks coincide at the opening tip. -/
theorem cum_constant_before_vertex {w : Word} (hw : w.ordered) (s : Side) {r : ℝ}
    (hr : 0 ≤ r) (h : ENNReal.ofReal r < sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray))) :
    w.cum s r = w.cum s 0 := by
  rw [N61_1.cum_eq,N61_1.cum_eq]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hside := (N61_1.entry_props hw hp).2
  by_cases h0 : p.1 = 0
  · simp [h0,hr]
  · have hpositive : 0 < s.sign*p.1 := by
      exact lt_of_le_of_ne hside (fun he => h0 (by cases s <;> simp [Side.sign] at he <;> linarith))
    have hm : p.1 ∈ w.sites s ∩ s.ray := ⟨⟨p.2,by simpa only [Prod.eta] using hp⟩,hpositive⟩
    have he : ENNReal.ofReal r < ENNReal.ofReal |p.1| := h.trans_le (sInf_le ⟨p.1,hm,rfl⟩)
    have hlt : r < |p.1| := (ENNReal.ofReal_lt_ofReal_iff (abs_pos.2 h0)).1 he
    simp [not_le.2 hlt,not_le.2 (abs_pos.2 h0)]

/-- If an ordered word cannot launch, selecting the specified tie side
when it is bad and the other side otherwise selects a bad opening. -/
theorem selected_bad_side {w : Word} (hw : w.ordered) (hn : ¬ w.ready) (tie : Side) :
    w.cum (if w.cum tie 0 ≤ -2 then tie else tie.opp) 0 ≤ -2 := by
  have ht : InteractingSLE.ForceWord.ThresholdCondition w.ρL w.ρR 0 w.xL w.xR :=
    not_not.1 (fun h => hn ⟨hw,h⟩)
  have h := N15_1.threshold_iff_cum w |>.1 ht
  split_ifs with hh
  · exact hh
  · cases tie <;> simp only [Side.opp] <;> tauto

end IGBlueprint.Lib.N42_1ForwardGeometry

#print axioms IGBlueprint.Lib.N42_1ForwardGeometry.finite_sites
#print axioms IGBlueprint.Lib.N42_1ForwardGeometry.nearest_vertex
#print axioms IGBlueprint.Lib.N42_1ForwardGeometry.distance_top_iff
#print axioms IGBlueprint.Lib.N42_1ForwardGeometry.cum_constant_before_vertex
#print axioms IGBlueprint.Lib.N42_1ForwardGeometry.selected_bad_side
