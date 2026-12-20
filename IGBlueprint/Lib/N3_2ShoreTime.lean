import IGBlueprint.Lib.N3_2Mark

/-! A bounded real coordinate on the closed negative shore, increasing
strictly along visits of a simple half-plane chord. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N3_2
open IGBlueprint N4_5D

abbrev negativeShore : Set Sph := closure Side.left.physicalRay

def heightOf (z : Sph) : ℝ := 1 + (Tsph z).im

theorem height_cont : ContinuousOn heightOf (closure half) := fun z hz =>
  (continuousAt_const.add (Complex.continuous_im.continuousAt.comp (continuousAt_Tsph hz))).continuousWithinAt

theorem height_real (x : ℝ) : heightOf (realPt x) = 1 - 1/(x^2+1) := by
  unfold heightOf realPt
  rw [Tsph_pt,Complex.inv_im,Complex.normSq_apply]
  simp [sub_eq_add_neg,sq,neg_div]

theorem height_infty : heightOf pole = 1 := by simp [heightOf,Tsph_pole]

theorem real_height_lt (x : ℝ) : heightOf (realPt x) < 1 := by
  rw [height_real]
  exact sub_lt_self _ (by positivity)

theorem height_order {x y : ℝ} (hx : x ≤ 0) (h : y < x) :
    heightOf (realPt x) < heightOf (realPt y) := by
  rw [height_real,height_real]
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by nlinarith)) _

theorem negative_cases {z : Sph} (hz : z ∈ negativeShore) :
    z = pole ∨ ∃ x : ℝ, x ≤ 0 ∧ z = realPt x := by
  rcases N14_1.closure_physicalRay .left hz with e | ⟨x,hx,rfl⟩
  · exact Or.inl e
  · exact Or.inr ⟨x,by simpa [Side.sign] using hx,rfl⟩

theorem negative_subset : negativeShore ⊆ closure half :=
  closure_minimal (by rintro _ ⟨x,_,rfl⟩; exact N9_8.realPt_mem_closure_half x) isClosed_closure

theorem height_inj : InjOn heightOf negativeShore := by
  intro z hz w hw he
  rcases negative_cases hz with rfl|⟨x,hx,rfl⟩ <;>
    rcases negative_cases hw with rfl|⟨y,hy,rfl⟩
  · rfl
  · exact ((real_height_lt _).ne (he.symm.trans height_infty)).elim
  · exact ((real_height_lt _).ne (he.trans height_infty)).elim
  rcases lt_trichotomy x y with h|h|h
  · exact ((height_order hy h).ne he.symm).elim
  · rw [h]
  · exact ((height_order hx h).ne he).elim

def contacts (c : Curve) := unitInterval ∩ c.run ⁻¹' negativeShore

theorem contacts_compact (c : Curve) : IsCompact (contacts c) :=
  isCompact_Icc.inter_right (isClosed_closure.preimage (N17_2Window.continuous_run c))

theorem end_contacts {c : Curve} (hc : halfChord c) : (0 : ℝ) ∈ contacts c ∧ 1 ∈ contacts c := by
  refine ⟨⟨⟨le_rfl,zero_le_one⟩,?_⟩,⟨⟨zero_le_one,le_rfl⟩,?_⟩⟩
  · change c.start ∈ negativeShore
    rw [hc.1,← show realPt 0 = pt 0 by simp [realPt]]
    exact N14_1.zero_mem_closure_ray _
  · change c.finish ∈ negativeShore
    rw [hc.2.1];exact N14_1.pole_mem_closure_ray _

theorem contact_order {c : Curve} (hc : Free c) :
    StrictMonoOn (heightOf ∘ c.run) (contacts c) := by
  intro u hu v hv huv
  change heightOf (c.run u) < heightOf (c.run v)
  have h1 : c.run 1 = pole := hc.2.1.2.1
  rcases negative_cases hu.2 with e|⟨a,ha,ea⟩
  · have := hc.1 hu.1 (end_contacts hc.2.1).2.1 (e.trans h1.symm)
    exact (huv.not_ge (by rw [this];exact hv.1.2)).elim
  rw [ea]
  rcases negative_cases hv.2 with e|⟨b,hb,eb⟩
  · rw [e,height_infty];exact real_height_lt _
  rw [eb]
  rcases lt_trichotomy b a with h|h|h
  · exact height_order ha h
  · exact (huv.ne (hc.1 hu.1 hv.1 (by rw [ea,eb,h]))).elim
  · have hr := N6_6Rec.rec_of_simple hc.1 hc.2.1.1 h1 hc.2.1.2.2
    have h' := times_lt hc.1 hc.2.1.1 h1 hr hv.1 hu.1 eb ea
      (by rw [abs_of_nonpos hb,abs_of_nonpos ha];linarith) (mul_nonneg_of_nonpos_of_nonpos hb ha)
    exact (huv.not_ge h'.le).elim

end IGBlueprint.Lib.N3_2
