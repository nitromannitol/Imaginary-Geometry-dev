import IGBlueprint.Lib.N5_2PocketPrefix
import IGBlueprint.Lib.N5_3GeneralPaste

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

/-- Outward shore order is inherited by every positive prefix of a
completed simple half-plane chord. -/
theorem prefix_shore_order {c d : Curve} (hd : d.Simple ∧ halfChord d) {τ : ℝ}
    (hτ : τ∈Ioc (0:ℝ) 1) (he : d.part 0 τ=c) (s : Side) :
    StrictMonoOn (heightOf ∘ c.run) (sideContacts s c) := by
  have hτI : τ∈unitInterval := ⟨hτ.1.le,hτ.2⟩
  intro a ha b hb hab
  have hr (r : ℝ) (hr : r∈sideContacts s c) : τ*r∈sideContacts s d := by
    refine ⟨unitInterval.mul_mem hτI hr.1,?_⟩
    change d.run (τ*r)∈sideShore s
    rw [←normalized_prefix_run hτI hr.1,he]
    exact hr.2
  have h := side_contact_order (side := s) hd (hr a ha) (hr b hb) (mul_lt_mul_of_pos_left hab hτ.1)
  change heightOf (d.run (τ*a))<heightOf (d.run (τ*b)) at h
  rw [←normalized_prefix_run hτI ha.1,←normalized_prefix_run hτI hb.1,he] at h
  exact h

/-- The genuine base occupies exactly the open outward height gap;
this only uses the holder's actual shore order, also for a finite path. -/
theorem height_base_of_order {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (horder : StrictMonoOn (heightOf ∘ c.run) (sideContacts p.side c)) :
    heightOf '' p.base=Ioo (heightOf (c.run p.first)) (heightOf (c.run p.last)) := by
  obtain ⟨hf,hl⟩ := side_contacts hp rfl
  have hsub := (side_base hp rfl).trans (shore_subset p.side)
  have hcont := height_cont.mono hsub
  have hb : IsPreconnected p.base := (side_ray_preconnected p.side).image _
    (hp.2.2.2.2.1.1.1.2.mono (subset_closure.trans (shore_subset p.side)))
  have he := side_limits hp rfl
  exact open_interval_of_ends (hb.image _ hcont) (horder hf hl hp.2.1)
    (((height_cont _ ((shore_subset p.side) hf.2)).mono hsub).mem_closure_image he.1)
    (((height_cont _ ((shore_subset p.side) hl.2)).mono hsub).mem_closure_image he.2)
    (side_height_not_base hp rfl hf) (side_height_not_base hp rfl hl)

/-- The open holder arc of a pocket has no visits on its own shore. -/
theorem gap_side_of_order {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (horder : StrictMonoOn (heightOf ∘ c.run) (sideContacts p.side c)) :
    Disjoint (Ioo p.first p.last) (sideContacts p.side c) := by
  obtain ⟨hf,hl⟩ := side_contacts hp rfl
  refine disjoint_left.2 fun t ht htc=>side_height_not_base hp rfl htc ?_
  rw [height_base_of_order hp horder]
  exact ⟨horder hf htc ht.1,horder htc hl ht.2⟩

/-- In a complete simple chord, a first outward record past the seed
of an incident gap is that gap's closing point. -/
theorem incident_exit_of_first_far {d : Curve} (hd : d.Simple ∧ halfChord d) {p : Pocket} (hp : p.ofChord d)
    {x z τ : ℝ} (hx : realPt x∈p.base) (hτ : τ∈unitInterval) (hz : d.run τ=realPt z)
    (hzray : z∈p.side.ray) (hfar : |x| < |z|)
    (hprev : ∀ r∈Ico 0 τ,∀ w∈p.side.ray,d.run r=realPt w → |w| < |x|) : p.last=τ := by
  obtain ⟨hf,hl⟩ := side_contacts hp rfl
  have hτC : τ∈sideContacts p.side d := by
    refine ⟨hτ,?_⟩
    change d.run τ∈sideShore p.side
    rw [hz]
    exact subset_closure ⟨z,hzray,rfl⟩
  have horder := side_contact_order (side := p.side) hd
  have hxheight : heightOf (realPt x)∈Ioo (heightOf (d.run p.first)) (heightOf (d.run p.last)) := by
    rw [←height_base_of_order hp horder]; exact mem_image_of_mem _ hx
  have hzt := height_radius_order hfar
  have hfirst : p.first<τ := by
    by_contra hn
    have h := (horder.monotoneOn hτC hf (le_of_not_gt hn))
    change heightOf (d.run τ)≤heightOf (d.run p.first) at h
    rw [hz] at h
    exact (hzt.trans_le h).not_ge hxheight.1.le
  have hclos : p.last≤τ := le_of_not_gt fun h=>disjoint_left.1 (gap_side_of_order hp horder) ⟨hfirst,h⟩ hτC
  apply le_antisymm hclos
  by_contra hn
  have hlt : p.last<τ := lt_of_not_ge hn
  rcases shore_cases hl.2 with he|⟨w,hw,he⟩
  · have e := hd.1 hl.1 unitInterval.one_mem (he.trans hd.2.2.1.symm)
    linarith [hτ.2]
  · have hw0 : w≠0 := by
      intro he0
      subst w
      have h := hd.1 hl.1 unitInterval.zero_mem (by rw [he,show realPt 0=pt 0 by simp [realPt],←hd.2.1]; rfl)
      linarith [hp.1,hp.2.1]
    have hw' : w∈p.side.ray := by
      change 0<p.side.sign*w
      refine lt_of_le_of_ne hw ?_
      intro he
      cases hs : p.side <;> simp_all [Side.sign]
    have h := hprev p.last ⟨hl.1.1,hlt⟩ w hw' he
    rw [he] at hxheight
    exact (height_radius_order h).not_ge hxheight.2.le

end IGBlueprint.Lib.N5_2
