import IGBlueprint.OutwardAssertions
import IGBlueprint.Lib.N42_1ForwardFresh
import IGBlueprint.Lib.N42_1InverseOrder
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N4_6PathTip
import IGBlueprint.Lib.N4_5ZE
import IGBlueprint.Lib.N15_6P
import IGBlueprint.Lib.N5_2RayGeometry

/-! The actual old physical trace divides each real chart ray into a
protected initial interval and a free final interval. Its free real
coordinate is strictly ordered beyond all old original real visits.
The profile is preserved by a positive closed flow update. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Topology Complex InteractingSLE QuantumZipper
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1RayProfile

open N42_1InverseOrder N42_1PhysicalMarks N42_1ClosedChart N42_1NewBank

def Profile (c : Cursor) : Prop :=
  MapsTo c.chart half half ∧ c.chart (realPt 0)∈c.past.trace ∧
  (∀ (s : Side) (x : ℝ), x∈s.ray → c.chart (realPt x)∉c.past.trace →
    ∃ y∈s.ray, c.chart (realPt x)=realPt y ∧
      ∀ z∈s.ray, realPt z∈c.past.trace → |z| < |y|) ∧
  ∀ (s : Side) (x x' : ℝ), x∈s.ray → x'∈s.ray → |x| < |x'| →
    c.chart (realPt x)∉c.past.trace →
    c.chart (realPt x')∉c.past.trace ∧
      |(value (c.chart (realPt x))).re| < |(value (c.chart (realPt x'))).re|

private theorem ray_exists {x : ℝ} (hx : x≠0) : ∃ s : Side,x∈s.ray := by
  rcases lt_or_gt_of_ne hx with h|h
  · exact ⟨.left,by simpa [Side.ray,Side.sign] using h⟩
  · exact ⟨.right,by simpa [Side.ray,Side.sign] using h⟩

private theorem same_ray {s t : Side} {x : ℝ} (hs : x∈s.ray) (ht : x∈t.ray) : s=t := by
  cases s <;> cases t <;> simp [Side.ray,Side.sign] at hs ht ⊢ <;> linarith

private theorem ray_inj_abs {s : Side} {x y : ℝ} (hx : x∈s.ray) (hy : y∈s.ray)
    (h : |x|=|y|) : x=y := by
  cases s <;> simp [Side.ray,Side.sign] at hx hy <;> simp [abs_of_neg,abs_of_pos,hx,hy] at h <;> linarith

/-- A free real point has a unique physical fiber on the closed old
half-plane. Interior points and the old trace cannot map to it. -/
theorem free_fiber {c : Cursor} (hc : Profile c) {s : Side} {x : ℝ} (hx : x∈s.ray)
    (hfree : c.chart (realPt x)∉c.past.trace) {z : ℂ} (hz : z∈Hbar)
    (he : c.chart (pt z)=c.chart (realPt x)) : z=(x:ℂ) := by
  obtain ⟨y,hy,hxy,_⟩ := hc.2.2.1 s x hx hfree
  have him : z.im=0 := by
    by_contra h
    have hH : z∈H := lt_of_le_of_ne hz (fun e=>h e.symm)
    have hp := hc.1 (show pt z∈half from ⟨z,hH,rfl⟩)
    rw [he,hxy] at hp
    exact N15_6P.realPt_not_half y hp
  have hzreal : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [him])
  have hz0 : z.re≠0 := by
    intro h
    rw [hzreal,h] at he
    exact hfree (he ▸ hc.2.1)
  obtain ⟨t,ht⟩ := ray_exists hz0
  have hfree' : c.chart (realPt z.re)∉c.past.trace := by rw [←show pt z=realPt z.re by rw [hzreal]; rfl,he]; exact hfree
  obtain ⟨y',hy',hzy',_⟩ := hc.2.2.1 t z.re ht hfree'
  have hyy : y'=y := by
    apply N61_1.realPt_injective
    rw [←hzy',←hxy,←show pt z=realPt z.re by rw [hzreal]; rfl,he]
  have hst : t=s := same_ray (hyy ▸ hy') hy
  rw [hst] at ht
  have hdist : |z.re|=|x| := by
    rcases lt_trichotomy |z.re| |x| with h|h|h
    · have hi := (hc.2.2.2 s z.re x ht hx h hfree').2
      rw [hzy',hxy,hyy] at hi
      exact (lt_irrefl _ hi).elim
    · exact h
    · have hi := (hc.2.2.2 s x z.re hx ht h hfree).2
      rw [hzy',hxy,hyy] at hi
      exact (lt_irrefl _ hi).elim
  rw [hzreal,ray_inj_abs ht hx hdist]

/-- If one real ray is selected for an automatic advance, the whole
ray is fresh in the physical original domain. -/
theorem selected_ray_fresh {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    {c : Outward} {i : BoundaryTurn} (hi : i∈u) (hheight : c.heights k b u)
    (hc : Profile c.state.toCursor) (hw : c.state.w.ordered) (hn : ¬(c.state.turn k i.θ).ready) :
    ∀ x∈(Outward.forward (c.state.turn k i.θ) i.atTie).ray,
      c.state.chart (realPt x)∉c.state.past.trace := by
  let w := c.state.turn k i.θ
  let s := Outward.forward w i.atTie
  let L := Outward.lengthToVertex w s
  have hordered : w.ordered := N42_1Angle.turn_ordered hw _
  have hL : 0<L := N42_1ForwardFresh.length_positive hordered s
  intro x hx
  have hx0 : 0 < |x| := abs_pos.2 (fun h=>by simp [h,Side.ray] at hx)
  have hd : ∃ d : ℝ,0<d ∧ d < |x| ∧ ENNReal.ofReal d<L := by
    by_cases ht : L=⊤
    · exact ⟨|x|/2,by positivity,by linarith,ht.symm ▸ ENNReal.ofReal_lt_top⟩
    · have hLp : 0<L.toReal := ENNReal.toReal_pos hL.ne' ht
      refine ⟨min (|x|/2) (L.toReal/2),lt_min (by positivity) (by positivity),?_,?_⟩
      · exact (min_le_left _ _).trans_lt (by linarith)
      · calc
          _ < ENNReal.ofReal L.toReal := (ENNReal.ofReal_lt_ofReal_iff hLp).2 ((min_le_right _ _).trans_lt (by linarith))
          _ = L := ENNReal.ofReal_toReal ht
  obtain ⟨d,hd0,hdx,hdL⟩ := hd
  let y := s.sign*d
  have hy : y∈s.ray := by
    change 0<s.sign*(s.sign*d)
    rw [←mul_assoc,N6_6.sign_mul_self,one_mul]
    exact hd0
  have hyabs : |y|=d := by rw [abs_mul,N5_2.ray_abs_sign,abs_of_pos hd0,one_mul]
  have hyfresh := N42_1ForwardFresh.connector_open_fresh hk hi hheight hw hn hy (by rwa [hyabs])
  exact (hc.2.2.2 s y x hy hx (by rwa [hyabs]) hyfresh).1

/-- A positive closed flow update has the same strictly ordered free-ray
profile, using the exact chart and the whole transported new trace. -/
theorem flow_profile {c d : Cursor} (hc : Profile c) {a : Stage}
    (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0=0)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life)
    (hchart : d.chart=c.chart∘a.zipChart T)
    (htrace : d.past.trace=c.past.trace∪(c.chart∘pt) '' a.track T) : Profile d := by
  have hz := zipChart_closed hg hW h0 hT hTl
  have hZ (x : ℝ) : a.zipChart T (realPt x)=pt (extendFrom H (a.unzip T) (x:ℂ)) := by
    change a.zipChart T (pt (x:ℂ))=_
    have he := hz.2.2.2.2.2 (N4_5ZE.realPt_mem_cl x)
    change a.zipChart T (pt (x:ℂ))=N6_3Inv.uzChart a.toDrive.realDriver T (pt (x:ℂ)) at he
    rw [he,N4_6Zip.uzChart_coe_of_mem (by simp [Hbar] : (x:ℂ)∈Hbar)]
    try rfl
  have hD (x : ℝ) : d.chart (realPt x)=c.chart (pt (extendFrom H (a.unzip T) (x:ℂ))) := by
      rw [hchart,Function.comp_apply]
      change c.chart (a.zipChart T (realPt x))=_
      rw [hZ]
  have hread (s : Side) (x : ℝ) (hx : x∈s.ray) (hfree : d.chart (realPt x)∉d.past.trace) :
      ∃ y∈s.ray, extendFrom H (a.unzip T) (x:ℂ)=(y:ℂ) ∧
        c.chart (realPt y)∉c.past.trace ∧
        ∃ u,IsForwardSol a.toDrive.realDriver (y:ℂ) T u ∧ u T=(x:ℂ) := by
    have hOff : extendFrom H (a.unzip T) (x:ℂ)∉a.track T := by
      intro h
      apply hfree
      rw [hD,htrace]
      exact Or.inr ⟨_,h,rfl⟩
    obtain ⟨y,hy,hyEq,u,hu,he⟩ := inverse_live hg hW h0 hT hTl hx hOff
    refine ⟨y,hy,hyEq,?_,u,hu,he⟩
    intro h
    apply hfree
    rw [hD,hyEq,htrace]
    exact Or.inl h
  refine ⟨?_,?_,?_,?_⟩
  · rw [hchart]
    apply hc.1.comp
    rintro _ ⟨z,hz',rfl⟩
    rw [hz.2.2.1 z hz']
    exact ⟨_,QuantumZipper.RS.fwdMapInv_mem_H
      (hW.comp continuous_real_toNNReal) (by simpa [Drive.realDriver] using h0) T.coe_nonneg hz',rfl⟩
  · rw [hchart,Function.comp_apply,show realPt 0=pt 0 by rfl,hz.2.2.2.1,htrace]
    exact Or.inr ⟨a.η T,⟨T,⟨bot_le,le_rfl⟩,rfl⟩,rfl⟩
  · intro s x hx hfree
    obtain ⟨y,hy,hyEq,hyfree,u,hu,hux⟩ := hread s x hx hfree
    obtain ⟨p,hp,hyp,hprior⟩ := hc.2.2.1 s y hy hyfree
    refine ⟨p,hp,by rw [hD,hyEq]; exact hyp,?_⟩
    intro z hz hvisit
    rw [htrace] at hvisit
    rcases hvisit with h|⟨v,hv,he⟩
    · exact hprior z hz h
    · by_cases hvpast : c.chart (pt v)∈c.past.trace
      · exact hprior z hz (he ▸ hvpast)
      · have hvH : v∈Hbar := by obtain ⟨r,hr,rfl⟩ := hv; exact N4_6PathTip.eta_mem_Hbar hg r
        have hvim : v.im=0 := by
          by_contra h
          have hp' := hc.1 (show pt v∈half from ⟨v,lt_of_le_of_ne hvH (fun e=>h e.symm),rfl⟩)
          exact N15_6P.realPt_not_half z (he ▸ hp')
        have hvreal : v=(v.re:ℂ) := Complex.ext (by simp) (by simp [hvim])
        have hv0 : v.re≠0 := by intro h; apply hvpast; rw [hvreal,h]; exact hc.2.1
        obtain ⟨s',hs'⟩ := ray_exists hv0
        have hvfree : c.chart (realPt v.re)∉c.past.trace := by rwa [←show pt v=realPt v.re by rw [hvreal];rfl]
        obtain ⟨q,hq,hvq,_⟩ := hc.2.2.1 s' v.re hs' hvfree
        have hqz : q=z := N61_1.realPt_injective (by rw [←hvq,←he,hvreal];rfl)
        have hs : s'=s := same_ray (hqz ▸ hq) hz
        rw [hs] at hs'
        have hlt : |v.re| < |y| := alive_beyond_records hg hW h0 hTl hy hs' hu (hvreal ▸ hv)
        have he' := (hc.2.2.2 s v.re y hs' hy hlt hvfree).2
        rw [hvq,hyp,hqz] at he'
        exact he'
  · intro s x x' hx hx' hlt hfree
    obtain ⟨y,hy,y',hy',hyy',hyEq,hyEq',hoff'⟩ := inverse_live_outward hg hW h0 hT hTl hx hx' hlt
      (fun h=>hfree (by rw [hD,htrace];exact Or.inr ⟨_,h,rfl⟩))
    have hyfree : c.chart (realPt y)∉c.past.trace := fun h=>hfree (by rw [hD,hyEq,htrace];exact Or.inl h)
    obtain ⟨hy'free,horder⟩ := hc.2.2.2 s y y' hy hy' hyy' hyfree
    refine ⟨?_,by rw [hD,hyEq,hD,hyEq'];exact horder⟩
    intro h
    rw [hD,hyEq',htrace] at h
    rcases h with h|⟨z,hz,he⟩
    · exact hy'free h
    · have hz' : z∈Hbar := by obtain ⟨r,hr,rfl⟩ := hz;exact N4_6PathTip.eta_mem_Hbar hg r
      have heq := free_fiber hc hy' hy'free hz' he
      exact hoff' (heq ▸ hz)

end IGBlueprint.Lib.N42_1RayProfile

#print axioms IGBlueprint.Lib.N42_1RayProfile.free_fiber
#print axioms IGBlueprint.Lib.N42_1RayProfile.selected_ray_fresh
#print axioms IGBlueprint.Lib.N42_1RayProfile.flow_profile
