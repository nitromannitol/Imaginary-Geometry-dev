import IGBlueprint.Lib.N3_2Pasted

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2 N4_5D N6_6Region

abbrev sideShore (side : Side) : Set Sph := closure side.physicalRay

def sideContacts (side : Side) (c : Curve) := unitInterval ∩ c.run ⁻¹' sideShore side

def SideThin (side : Side) (c : Curve) : Prop :=
  ∀ x : ℚ, (x : ℝ) ∈ side.ray → realPt x ∉ c.trace

theorem shore_cases {side : Side} {z : Sph} (hz : z ∈ sideShore side) :
    z = pole ∨ ∃ x : ℝ, 0 ≤ side.sign*x ∧ z = realPt x := by
  rcases N14_1.closure_physicalRay side hz with e | ⟨x,hx,rfl⟩
  · exact Or.inl e
  · exact Or.inr ⟨x,hx,rfl⟩

theorem shore_subset (side : Side) : sideShore side ⊆ closure half :=
  closure_minimal (by rintro _ ⟨x,_,rfl⟩; exact N9_8.realPt_mem_closure_half x) isClosed_closure

theorem sign_abs {side : Side} {x : ℝ} (hx : 0 ≤ side.sign*x) : side.sign*x = |x| := by
  cases side
  · simp only [Side.sign,neg_one_mul] at hx ⊢
    exact (abs_of_nonpos (by linarith)).symm
  · simp only [Side.sign,one_mul] at hx ⊢
    exact (abs_of_nonneg hx).symm

theorem height_radius_order {x y : ℝ} (h : |x| < |y|) :
    heightOf (realPt x) < heightOf (realPt y) := by
  rw [height_real,height_real]
  have hsq : x^2 < y^2 := by nlinarith [sq_abs x,sq_abs y,abs_nonneg x,abs_nonneg y]
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by linarith)) _

theorem shore_height_inj {side : Side} : InjOn heightOf (sideShore side) := by
  intro z hz w hw he
  rcases shore_cases hz with rfl|⟨x,hx,rfl⟩ <;>
    rcases shore_cases hw with rfl|⟨y,hy,rfl⟩
  · rfl
  · exact ((real_height_lt _).ne (he.symm.trans height_infty)).elim
  · exact ((real_height_lt _).ne (he.trans height_infty)).elim
  rcases lt_trichotomy |x| |y| with h|h|h
  · exact ((height_radius_order h).ne he).elim
  · rw [←sign_abs hx,←sign_abs hy] at h
    have e : x = y := mul_left_cancel₀ (by cases side <;> norm_num [Side.sign]) h
    rw [e]
  · exact ((height_radius_order h).ne he.symm).elim

theorem sideContacts_compact (side : Side) (c : Curve) : IsCompact (sideContacts side c) :=
  isCompact_Icc.inter_right (isClosed_closure.preimage (N17_2Window.continuous_run c))

theorem side_end_contacts {side : Side} {c : Curve} (hc : halfChord c) :
    (0 : ℝ) ∈ sideContacts side c ∧ 1 ∈ sideContacts side c := by
  refine ⟨⟨⟨le_rfl,zero_le_one⟩,?_⟩,⟨⟨zero_le_one,le_rfl⟩,?_⟩⟩
  · change c.start ∈ sideShore side
    rw [hc.1,← show realPt 0 = pt 0 by simp [realPt]]
    exact N14_1.zero_mem_closure_ray _
  · change c.finish ∈ sideShore side
    rw [hc.2.1]; exact N14_1.pole_mem_closure_ray _

theorem side_contact_order {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) :
    StrictMonoOn (heightOf ∘ c.run) (sideContacts side c) := by
  intro u hu v hv huv
  change heightOf (c.run u) < heightOf (c.run v)
  have h1 : c.run 1 = pole := hc.2.2.1
  rcases shore_cases hu.2 with e|⟨a,ha,ea⟩
  · have := hc.1 hu.1 (side_end_contacts (side := side) hc.2).2.1 (e.trans h1.symm)
    exact (huv.not_ge (by rw [this]; exact hv.1.2)).elim
  rw [ea]
  rcases shore_cases hv.2 with e|⟨b,hb,eb⟩
  · rw [e,height_infty]; exact real_height_lt _
  rw [eb]
  rcases lt_trichotomy |a| |b| with h|h|h
  · exact height_radius_order h
  · rw [←sign_abs ha,←sign_abs hb] at h
    have e : a = b := mul_left_cancel₀ (by cases side <;> norm_num [Side.sign]) h
    exact (huv.ne (hc.1 hu.1 hv.1 (by rw [ea,eb,e]))).elim
  · have hr := N6_6Rec.rec_of_simple hc.1 hc.2.1 h1 hc.2.2.2
    have hsame : 0 ≤ b*a := by
      cases side
      · simp only [Side.sign,neg_one_mul] at ha hb
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · simp only [Side.sign,one_mul] at ha hb
        exact mul_nonneg hb ha
    exact (huv.not_ge (times_lt hc.1 hc.2.1 h1 hr hv.1 hu.1 eb ea h hsame).le).elim

theorem side_ray_preconnected (side : Side) : IsPreconnected side.physicalRay := by
  unfold Side.physicalRay
  exact (N4_5ZE.convex_ray side).isPreconnected.image _
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn

variable {side : Side} {c : Curve} {p : Pocket}

theorem side_limits (hp : p.ofChord c) (hs : p.side = side) :
    c.run p.first ∈ closure p.base ∧ c.run p.last ∈ closure p.base := by
  have hsc := hp.2.2.2.2.1.1
  have hsub : side.physicalRay ⊆ closure half := subset_closure.trans (shore_subset side)
  unfold Pocket.base bank
  rw [hs,← hsc.2.1,← hsc.2.2]
  exact ⟨((hsc.1.2 _ (N9_8.realPt_mem_closure_half 0)).mono hsub).mem_closure_image
    (N14_1.zero_mem_closure_ray _),
    ((hsc.1.2 _ N17_2Chart.pole_mem).mono hsub).mem_closure_image
      (N14_1.pole_mem_closure_ray _)⟩

theorem side_base (hp : p.ofChord c) (hs : p.side = side) : p.base ⊆ sideShore side :=
  (show p.base ⊆ side.physicalRay by rw [← hs]; exact hp.2.2.2.2.2.1).trans subset_closure

theorem side_contacts (hp : p.ofChord c) (hs : p.side = side) :
    p.first ∈ sideContacts side c ∧ p.last ∈ sideContacts side c := by
  have he := side_limits hp hs
  have h := closure_minimal (side_base hp hs) isClosed_closure
  exact ⟨⟨⟨hp.1,hp.2.1.le.trans hp.2.2.1⟩,h he.1⟩,
    ⟨⟨hp.1.trans hp.2.1.le,hp.2.2.1⟩,h he.2⟩⟩

theorem side_height_not_base (hp : p.ofChord c) (hs : p.side = side)
    {t : ℝ} (ht : t ∈ sideContacts side c) : heightOf (c.run t) ∉ heightOf '' p.base := by
  rintro ⟨q,hq,he⟩
  have e := shore_height_inj (side_base hp hs hq) ht.2 he
  exact disjoint_left.1 hp.2.2.2.2.2.2.1 hq (e.symm ▸ N9_8.run_mem_trace c t)

end IGBlueprint.Lib.N5_3
