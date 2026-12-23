import IGBlueprint.Lib.S2_N11_4FrVRect
import IGBlueprint.Lib.S2_N11_4LineValues
import IGBlueprint.Lib.S2_N11_4FreDefs

/-!
# Node 11.4, the comparison of the reversed chord: the chord of a rectangle

* `exists_mid`: a chord without marks in the image of an open rectangle, from the middle of the right side to the
  middle of the left side.
* `exists_len`: the part of the line over the right side is an open interval about `0`, with a corner over its end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4FrV

open IGBlueprint.Lib.N14_1FinTrcInn IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.N11_4Fre

variable {E : EndBox} {l r h : ℝ}

theorem compl_bx_locConn (l r h : ℝ) : LocConn (bx l r h)ᶜ := by
  have e : (bx l r h)ᶜ = (({z : ℂ | z.re ≤ l} ∪ {z : ℂ | r ≤ z.re}) ∪ {z : ℂ | h ≤ z.im}) ∪ {z : ℂ | z.im ≤ -h} := by
    ext z
    simp only [bx, mem_compl_iff, mem_ofPred_eq, mem_union, mem_Ioo, abs_lt]
    constructor
    · intro k
      by_contra k'
      push Not at k'
      exact k ⟨⟨k'.1.1.1, k'.1.1.2⟩, k'.2, k'.1.2⟩
    · rintro (((k | k) | k) | k) ⟨⟨a1, a2⟩, a3, a4⟩
      · exact absurd k (not_le.2 a1)
      · exact absurd k (not_le.2 a2)
      · exact absurd k (not_le.2 a4)
      · exact absurd k (not_le.2 a3)
  have c1 : IsClosed {z : ℂ | z.re ≤ l} := isClosed_le continuous_re continuous_const
  have c2 : IsClosed {z : ℂ | r ≤ z.re} := isClosed_le continuous_const continuous_re
  have c3 : IsClosed {z : ℂ | h ≤ z.im} := isClosed_le continuous_const continuous_im
  have c4 : IsClosed {z : ℂ | z.im ≤ -h} := isClosed_le continuous_im continuous_const
  rw [e]
  exact HydroTrack.locConn_union ((c1.union c2).union c3) c4 (HydroTrack.locConn_union (c1.union c2) c3
    (HydroTrack.locConn_union c1 c2 (N25_6Land.locConn_of_convex (convex_halfSpace_re_le _))
      (N25_6Land.locConn_of_convex (convex_halfSpace_re_ge _))) (N25_6Land.locConn_of_convex (convex_halfSpace_im_ge _)))
    (N25_6Land.locConn_of_convex (convex_halfSpace_im_le _))

/-- The complement of the image of an open rectangle is locally connected. -/
theorem rect_locConn (hE : E.valid) (R : Rc l r h) : LocConn (E.F '' bx l r h)ᶜ := by
  intro x hx O hO
  by_cases k : x ∈ E.F '' ins
  · obtain ⟨z, hz, rfl⟩ := k
    have hzb : z ∈ (bx l r h)ᶜ := fun k => hx (mem_image_of_mem _ k)
    have hin : ins ∈ 𝓝 z := ins_open.mem_nhds hz
    have hc : ContinuousAt E.F z := (hE.1 z (ins_sub hz)).continuousAt (mem_of_superset hin ins_sub)
    obtain ⟨V, hV, hVc, hVn⟩ := compl_bx_locConn l r h z hzb (E.F ⁻¹' O ∩ ins) (inter_mem (hc hO) hin)
    refine ⟨E.F '' V, ?_, hVc.image _ (hE.1.mono fun w hw => ins_sub (hV hw).2.2), ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨?_, (hV hw).2.1⟩
      rintro ⟨w', hw', e⟩
      exact (hV hw).1 (hE.2.1 (bx_frame R hw') (ins_sub (hV hw).2.2) e ▸ hw')
    · obtain ⟨W, hWo, hzW, hWV⟩ := mem_nhdsWithin.1 hVn
      have h1 : IsOpen (E.F '' (W ∩ ins)) := box_open_sub hE (hWo.inter ins_open) inter_subset_right
      refine mem_of_superset (inter_mem_nhdsWithin _ (h1.mem_nhds (mem_image_of_mem _ ⟨hzW, hz⟩))) ?_
      rintro _ ⟨hy, w, hw, rfl⟩
      exact mem_image_of_mem _ (hWV ⟨hw.1, fun k => hy (mem_image_of_mem _ k)⟩)
  · have hG : IsOpen (E.F '' cb l r h)ᶜ := (cb_closed hE R).isOpen_compl
    have hxG : x ∈ (E.F '' cb l r h)ᶜ := fun k' => k (image_mono (cb_sub R) k')
    have hn : interior O ∩ (E.F '' cb l r h)ᶜ ∈ 𝓝 x := inter_mem (interior_mem_nhds.2 hO) (hG.mem_nhds hxG)
    have ho : IsOpen (connectedComponentIn (interior O ∩ (E.F '' cb l r h)ᶜ) x) :=
      (isOpen_interior.inter hG).connectedComponentIn
    refine ⟨_, fun y hy => ?_, isPreconnected_connectedComponentIn,
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (mem_connectedComponentIn (mem_of_mem_nhds hn)))⟩
    have h1 := connectedComponentIn_subset _ _ hy
    exact ⟨fun k' => h1.2 (image_mono (bx_sub_cb _ _ _) k'), interior_subset h1.1⟩

theorem right_mem (R : Rc l r h) {y : ℝ} (hy : |y| ≤ h) : (⟨r, y⟩ : ℂ) ∈ cb l r h := ⟨⟨R.lr.le, le_rfl⟩, hy⟩

theorem left_mem (R : Rc l r h) {y : ℝ} (hy : |y| ≤ h) : (⟨l, y⟩ : ℂ) ∈ cb l r h := ⟨⟨le_rfl, R.lr.le⟩, hy⟩

theorem z0 (R : Rc l r h) : |(0 : ℝ)| ≤ h := by rw [abs_zero]; exact R.h0.le

theorem im_notMem (hE : E.valid) (R : Rc l r h) {A : Set ℂ} (hA : A ⊆ EndBox.frame) {z : ℂ} (hz : z ∈ cb l r h)
    (hz' : z ∉ A) : E.F z ∉ E.F '' A := by
  rintro ⟨w, hw, e⟩
  exact hz' (hE.2.1 (hA hw) (cb_frame R hz) e ▸ hw)

theorem bare_ready : Word.bare.ready := by
  refine N11_4.ready_of_cum0 ?_ fun s => ?_
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;> exact i.elim0
  · rw [N11_4.cum_eq]
    cases s <;> norm_num [Word.bare, Word.atSide, Side.select]

/-- **The chord of a rectangle.** -/
theorem exists_mid (hE : E.valid) (R : Rc l r h) : ∃ d : ChordData, d.good ∧ d.w = Word.bare ∧
    d.region = E.F '' bx l r h ∧ d.launch = E.F ⟨r, 0⟩ ∧ d.goal = E.F ⟨l, 0⟩ := by
  have hr := right_mem R (z0 R)
  have hl := left_mem R (z0 R)
  have hr' : (⟨r, 0⟩ : ℂ) ∉ bx l r h := fun k => lt_irrefl _ k.1.2
  have hl' : (⟨l, 0⟩ : ℂ) ∉ bx l r h := fun k => lt_irrefl _ k.1.1
  have hne : E.F ⟨r, 0⟩ ≠ E.F ⟨l, 0⟩ := fun e =>
    R.lr.ne' (congrArg Complex.re (hE.2.1 (cb_frame R hr) (cb_frame R hl) e))
  have hrb := im_notMem hE R (bx_frame R) hr hr'
  have hlb := im_notMem hE R (bx_frame R) hl hl'
  obtain ⟨f, hf, h1, h2⟩ := N77_3Fin.exists_chordChart (F := (E.F '' bx l r h)ᶜ) (U := E.F '' bx l r h)
    (bx_im_open hE R).isClosed_compl.isCompact ⟨⟨_, hrb⟩, cut_conn hE R⟩ ⟨_, hrb, _, hlb, hne⟩ (rect_locConn hE R)
    (isComp_bx hE R) (a := E.F ⟨r, 0⟩) (b := E.F ⟨l, 0⟩)
    ⟨closure_im hE R ▸ mem_image_of_mem _ hr, hrb⟩ ⟨closure_im hE R ▸ mem_image_of_mem _ hl, hlb⟩ hne
  have hreg : f '' half = E.F '' bx l r h := hf.1.2.2.1.image_eq
  refine ⟨⟨Word.bare, f⟩, ⟨bare_ready, ?_, ?_⟩, rfl, hreg, h1, h2⟩
  · show Extended f half (f '' half)
    rwa [hreg]
  · show f '' half ⊆ half
    rw [hreg]
    exact bx_im_half hE R

theorem open_interval {J : Set ℝ} (ho : IsOpen J) (hc : IsPreconnected J) (h0 : (0 : ℝ) ∈ J)
    (hb : Bornology.IsBounded J) : ∃ α β : ℝ, α < 0 ∧ 0 < β ∧ J = Ioo α β := by
  have hne : J.Nonempty := ⟨0, h0⟩
  have hin : ∀ x ∈ J, sInf J < x ∧ x < sSup J := by
    intro x hx
    obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.1 ho x hx
    have m1 : x - ε / 2 ∈ J := hεJ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have m2 : x + ε / 2 ∈ J := hεJ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ⟨by linarith [csInf_le hb.bddBelow m1], by linarith [le_csSup hb.bddAbove m2]⟩
  exact ⟨sInf J, sSup J, (hin 0 h0).1, (hin 0 h0).2,
    Subset.antisymm (fun x hx => hin x hx) (IsConnected.Ioo_csInf_csSup_subset ⟨hne, hc⟩ hb.bddBelow hb.bddAbove)⟩

end Lib.N11_4FrV
end IGBlueprint
