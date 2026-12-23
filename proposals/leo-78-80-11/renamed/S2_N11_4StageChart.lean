import IGBlueprint.Lib.S2_N11_4Frames
import IGBlueprint.Lib.N7_3FinRuns
import IGBlueprint.Lib.KoebeChartUnique
import IGBlueprint.Lib.N7_4TwoWallOrderB
import IGBlueprint.Lib.N7_3FinNext
import IGBlueprint.Lib.N9_3FinMarks
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N7_4FinI
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N10_9MsFin

/-!
# 11.4: the chart of a stroke chord

At a running stage of a walk the chord of the next stroke is read in the chart of the pocket beside
the middle, composed with the chart of the stage.  It is good, it starts at the tip of what has been
drawn and it ends where the chart of the pocket ends.  Its region is a component of the half-plane
off the flanks and the path drawn so far, and its banks lie on the banks of the pocket and on the
path.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib.N7_3Fin

/-- An extended chart of a region of the half-plane, after an embedding of the half-plane into
itself, is an extended chart of the image. -/
theorem extended_emb {f g : SphereMap} {V : Region} (hf : Extended f half V) (hV : V ⊆ half)
    (hg : Emb g) : Extended (f ∘ g) half ((f ∘ g) '' half) ∧ (f ∘ g) '' half ⊆ V := by
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hgm : MapsTo g half half := hg.up
  have hb : BijOn f half V := hf.1.2.2.1
  have hsub : (f ∘ g) '' half ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hb.mapsTo (hgm hx)
  have hinj : InjOn (f ∘ g) half := hb.injOn.comp (hg.inj.mono subset_closure) hgm
  have hcont : ContinuousOn (f ∘ g) (closure half) := hf.2.comp hg.cont hg.maps
  have hfin : ∀ x ∈ half, (f ∘ g) x ≠ pole := fun x hx e => by
    obtain ⟨w, -, hw⟩ := hV (hsub ⟨x, hx, rfl⟩)
    rw [e] at hw
    exact OnePoint.coe_ne_infty w hw
  have hdiff : ∀ z ∈ H, DifferentiableAt ℂ (localCoord (f ∘ g)) z := by
    intro z hz
    have hw : localCoord g z ∈ H := hg.mapsH hz
    have hgd : DifferentiableAt ℂ (localCoord g) z :=
      (hg.diff z hz).differentiableAt (hH.mem_nhds hz)
    have hfd : DifferentiableAt ℂ (localCoord f) (localCoord g z) := by
      refine hf.1.2.2.2.2 _ ⟨_, hw, rfl⟩ fun e => ?_
      obtain ⟨w, -, h1⟩ := hV (hb.mapsTo (show pt (localCoord g z) ∈ half from ⟨_, hw, rfl⟩))
      rw [e] at h1
      exact OnePoint.coe_ne_infty w h1
    refine (hfd.comp z hgd).congr_of_eventuallyEq ?_
    filter_upwards [hH.mem_nhds hz] with y hy
    show value (f (g (pt y))) = value (f (pt (localCoord g y)))
    rw [← hg.pt_eq hy]
  have hptf : ∀ z ∈ H, (f ∘ g) (pt z) = pt (localCoord (f ∘ g) z) := fun z hz =>
    (N17_2Chart.pt_value (hfin _ ⟨z, hz, rfl⟩)).symm
  have himg : (f ∘ g) '' half = pt '' (localCoord (f ∘ g) '' H) := by
    change (f ∘ g) '' (pt '' H) = _
    rw [image_image, image_image]
    exact image_congr hptf
  have hinjH : InjOn (localCoord (f ∘ g)) H := fun a ha b hb' e => by
    have h1 : (f ∘ g) (pt a) = (f ∘ g) (pt b) := by rw [hptf a ha, hptf b hb', e]
    exact OnePoint.coe_injective (hinj ⟨a, ha, rfl⟩ ⟨b, hb', rfl⟩ h1)
  have hopen : IsOpen ((f ∘ g) '' half) := by
    rw [himg]
    refine OnePoint.isOpenMap_coe _ (QuantumZipper.CA.isOpen_image_of_injOn' hH
      (fun z hz => (hdiff z hz).differentiableWithinAt) hinjH)
  have hconn : IsConnected ((f ∘ g) '' half) :=
    hf.1.1.2.image _ (hcont.mono subset_closure)
  refine ⟨⟨⟨hf.1.1, ⟨hopen, hconn⟩, hinj.bijOn_image, hcont.mono subset_closure,
    fun z hz _ => ?_⟩, hcont⟩, hsub⟩
  obtain ⟨w, hw, e⟩ := hz
  obtain rfl := OnePoint.coe_injective e
  exact hdiff w hw

theorem isOpen_H' : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem isConnected_half : IsConnected half :=
  ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩).image pt
    OnePoint.continuous_coe.continuousOn

/-- A finite injective holomorphic map of the half-plane is open. -/
theorem isOpen_image_sub_half {f : SphereMap} (hinj : InjOn f half) (hfin : ∀ x ∈ half, f x ≠ pole)
    (hdiff : ∀ z ∈ H, DifferentiableAt ℂ (localCoord f) z) {U : Set Sph} (hU : U ⊆ half)
    (hUo : IsOpen U) : IsOpen (f '' U) := by
  set W : Set ℂ := pt ⁻¹' U with hWdef
  have hWo : IsOpen W := hUo.preimage OnePoint.continuous_coe
  have hWH : W ⊆ H := fun z hz => N17_2Chart.mem_half.1 (hU hz)
  have hUW : U = pt '' W := by
    refine Subset.antisymm (fun x hx => ?_) (image_subset_iff.2 Subset.rfl)
    obtain ⟨z, -, rfl⟩ := hU hx
    exact ⟨z, hx, rfl⟩
  have hptf : ∀ z ∈ W, f (pt z) = pt (localCoord f z) := fun z hz =>
    (N17_2Chart.pt_value (hfin _ (hU hz))).symm
  have himg : f '' U = pt '' (localCoord f '' W) := by
    conv_lhs => rw [hUW]
    rw [image_image, image_image]
    exact image_congr hptf
  have hinjW : InjOn (localCoord f) W := fun a ha b hb e => by
    have h1 : f (pt a) = f (pt b) := by rw [hptf a ha, hptf b hb, e]
    exact OnePoint.coe_injective (hinj (hU ha) (hU hb) h1)
  rw [himg]
  exact OnePoint.isOpenMap_coe _ (QuantumZipper.CA.isOpen_image_of_injOn' hWo
    (fun z hz => (hdiff z (hWH hz)).differentiableWithinAt) hinjW)

theorem isOpen_image_uniform {f : SphereMap} {V : Region} (hf : Extended f half V) (hV : V ⊆ half)
    {U : Set Sph} (hU : U ⊆ half) (hUo : IsOpen U) : IsOpen (f '' U) := by
  have hb : BijOn f half V := hf.1.2.2.1
  have hfin : ∀ x ∈ half, f x ≠ pole := fun x hx e => by
    obtain ⟨w, -, hw⟩ := hV (hb.mapsTo hx)
    rw [e] at hw
    exact OnePoint.coe_ne_infty w hw
  exact isOpen_image_sub_half hb.injOn hfin
    (fun z hz => hf.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hfin _ ⟨z, hz, rfl⟩)) hU hUo

/-- The boundary does not go into the image of the half-plane. -/
theorem not_mem_image_of_boundary {g : SphereMap} (hgc : ContinuousOn g (closure half))
    (hgi : InjOn g half) (hgo : ∀ U ⊆ half, IsOpen U → IsOpen (g '' U)) {x : Sph}
    (hx : x ∈ closure half) (hx' : x ∉ half) : g x ∉ g '' half := by
  rintro ⟨y, hy, e⟩
  have hne : x ≠ y := fun h => hx' (h ▸ hy)
  obtain ⟨U, N, hUo, hNo, hxU, hyN, hd⟩ := t2_separation hne
  have hHo : IsOpen half := OnePoint.isOpenMap_coe _ isOpen_H'
  have hN : IsOpen (g '' (N ∩ half)) := hgo _ inter_subset_right (hNo.inter hHo)
  have h1 : g ⁻¹' (g '' (N ∩ half)) ∈ 𝓝[closure half] x :=
    hgc x hx (hN.mem_nhds (e ▸ mem_image_of_mem g ⟨hyN, hy⟩))
  have h2 : U ∩ g ⁻¹' (g '' (N ∩ half)) ∈ 𝓝[half] x :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hxU))
      (nhdsWithin_mono x subset_closure h1)
  have : (𝓝[half] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  obtain ⟨z, ⟨hzU, w, ⟨hwN, hw⟩, ew⟩, hz⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem h2 self_mem_nhdsWithin)
  obtain rfl := hgi hw hz ew
  exact disjoint_left.1 hd hzU hwN

/-- The image of the half-plane under the chart of a stage is a component of the half-plane off the
path. -/
theorem isComp_of_trav {s : Side} {f : SphereMap} {P : Curve} (hT : Trav s f P) :
    IsComp (half \ P.trace) (f '' half) := by
  have E := hT.emb
  have hsub : f '' half ⊆ half \ P.trace := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨E.up hx, fun h => ?_⟩
    obtain ⟨w, hw, e⟩ : f x ∈ f '' shut s := by
      rw [hT.left]
      exact Or.inr h
    obtain rfl := E.inj (shut_sub s hw) (subset_closure hx) e
    obtain ⟨y, -, rfl⟩ := hw
    exact realPt_not_half y hx
  have hfin : ∀ x ∈ half, f x ≠ pole := fun x hx e => by
    obtain ⟨w, -, hw⟩ := E.up hx
    rw [e] at hw
    exact OnePoint.coe_ne_infty w hw
  have hopen : IsOpen (f '' half) :=
    isOpen_image_sub_half (E.inj.mono subset_closure) hfin
      (fun z hz => (E.diff z hz).differentiableAt (isOpen_H'.mem_nhds hz)) Subset.rfl
      (OnePoint.isOpenMap_coe _ isOpen_H')
  have hcl : closure (f '' half) ⊆ f '' closure half :=
    closure_minimal (image_mono subset_closure)
      ((isClosed_closure.isCompact.image_of_continuousOn E.cont).isClosed)
  have hp : pt Complex.I ∈ half := ⟨Complex.I, by change (0 : ℝ) < Complex.I.im; simp, rfl⟩
  have hfp : f (pt Complex.I) ∈ f '' half := mem_image_of_mem f hp
  refine ⟨f (pt Complex.I), hsub hfp, Subset.antisymm
    ((isConnected_half.image _ (E.cont.mono subset_closure)).isPreconnected.subset_connectedComponentIn
      hfp hsub) ?_⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (fun x hx => ?_)
    ⟨_, mem_connectedComponentIn (hsub hfp), hfp⟩
  by_cases h : x ∈ closure (f '' half)
  swap
  · exact Or.inr h
  refine Or.inl ?_
  obtain ⟨hxh, hxP⟩ := connectedComponentIn_subset _ _ hx
  obtain ⟨q, hq, rfl⟩ := hcl h
  have hshut : q ∈ shut s → q ∈ half := fun hs => by
    have h1 : f q ∈ s.opp.physicalRay ∪ P.trace := hT.left ▸ mem_image_of_mem f hs
    rcases h1 with ⟨y, -, hy⟩ | h1
    · exact absurd (hy ▸ hxh) (realPt_not_half y)
    · exact absurd h1 hxP
  rcases N7_4.mem_closure_half_cases s hq with h1 | rfl | rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact mem_image_of_mem f h1
  · exact mem_image_of_mem f (hshut ⟨0, by simp, rfl⟩)
  · rw [E.inf] at hxh
    obtain ⟨w, -, hw⟩ := hxh
    exact absurd hw (OnePoint.coe_ne_infty w)
  · obtain ⟨g, hg, -⟩ := hT.real
    rw [hg y (le_of_lt hy)] at hxh
    exact absurd hxh (realPt_not_half _)
  · refine mem_image_of_mem f (hshut ⟨y, ?_, rfl⟩)
    have h1 : 0 < s.opp.sign * y := hy
    rw [sign_opp] at h1
    change s.sign * y ≤ 0
    linarith

/-- Taking a component off a set of the domain of a chart takes it off the image. -/
theorem isComp_comp {g f : SphereMap} {A B : Set Sph} (hgc : ContinuousOn g (closure half))
    (hgi : InjOn g half) (hgo : ∀ U ⊆ half, IsOpen U → IsOpen (g '' U))
    (hA : IsComp (half \ A) (g '' half)) (hfm : MapsTo f half half)
    (hB : IsComp (half \ B) (f '' half)) (hBc : B ⊆ closure half) :
    IsComp (half \ (A ∪ g '' B)) ((g ∘ f) '' half) := by
  have hp : pt Complex.I ∈ half := ⟨Complex.I, by change (0 : ℝ) < Complex.I.im; simp, rfl⟩
  obtain ⟨a, -, ea⟩ := hA
  obtain ⟨b, -, eb⟩ := hB
  have hVsub : g '' half ⊆ half \ A := ea ▸ connectedComponentIn_subset _ _
  have hWsub : f '' half ⊆ half \ B := eb ▸ connectedComponentIn_subset _ _
  have hsub : (g ∘ f) '' half ⊆ half \ (A ∪ g '' B) := by
    rintro _ ⟨x, hx, rfl⟩
    have hv := hVsub (mem_image_of_mem g (hfm hx))
    refine ⟨hv.1, fun h => h.elim hv.2 ?_⟩
    rintro ⟨y, hy, e⟩
    by_cases hyh : y ∈ half
    · obtain rfl := hgi hyh (hfm hx) e
      exact (hWsub (mem_image_of_mem f hx)).2 hy
    · refine not_mem_image_of_boundary hgc hgi hgo (hBc hy) hyh ?_
      rw [e]
      exact mem_image_of_mem g (hfm hx)
  have hq : g (f (pt Complex.I)) ∈ (g ∘ f) '' half := mem_image_of_mem (g ∘ f) hp
  have hW : IsPreconnected (f '' half) := eb ▸ isPreconnected_connectedComponentIn
  have himg : IsPreconnected ((g ∘ f) '' half) := by
    rw [image_comp]
    exact hW.image _ (hgc.mono ((hWsub.trans sdiff_subset).trans subset_closure))
  refine ⟨g (f (pt Complex.I)), hsub hq,
    Subset.antisymm (himg.subset_connectedComponentIn hq hsub) fun c hc => ?_⟩
  set C := connectedComponentIn (half \ (A ∪ g '' B)) (g (f (pt Complex.I))) with hC
  have hCsub : C ⊆ half \ (A ∪ g '' B) := connectedComponentIn_subset _ _
  have hqC : g (f (pt Complex.I)) ∈ C := mem_connectedComponentIn (hsub hq)
  have hCV : C ⊆ g '' half := by
    have h1 : C ⊆ connectedComponentIn (half \ A) (g (f (pt Complex.I))) :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hqC
        (hCsub.trans (sdiff_subset_sdiff_right subset_union_left))
    have h2 : g (f (pt Complex.I)) ∈ connectedComponentIn (half \ A) a :=
      ea ▸ mem_image_of_mem g (hfm hp)
    rwa [← connectedComponentIn_eq h2, ← ea] at h1
  set r := Function.invFunOn g half with hr
  have hrm : ∀ y ∈ g '' half, r y ∈ half ∧ g (r y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hrg : ∀ x ∈ half, r (g x) = x := fun x hx => hgi.leftInvOn_invFunOn hx
  have hrc : ContinuousOn r (g '' half) := by
    rw [continuousOn_iff']
    refine fun t ht => ⟨g '' (t ∩ half), hgo _ inter_subset_right
      (ht.inter (OnePoint.isOpenMap_coe _ isOpen_H')), Subset.antisymm ?_ ?_⟩
    · rintro y ⟨hyt, hy⟩
      exact ⟨⟨r y, ⟨hyt, (hrm y hy).1⟩, (hrm y hy).2⟩, hy⟩
    · rintro _ ⟨⟨x, ⟨hxt, hx⟩, rfl⟩, hy⟩
      refine ⟨?_, hy⟩
      change r (g x) ∈ t
      rwa [hrg x hx]
  have hrC : r '' C ⊆ f '' half := by
    have h1 : r '' C ⊆ connectedComponentIn (half \ B) (f (pt Complex.I)) := by
      refine (isPreconnected_connectedComponentIn.image _ (hrc.mono hCV)).subset_connectedComponentIn
        ⟨_, hqC, hrg _ (hfm hp)⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨h2, h3⟩ := hrm y (hCV hy)
      exact ⟨h2, fun h4 => (hCsub hy).2 (Or.inr ⟨_, h4, h3⟩)⟩
    have h2 : f (pt Complex.I) ∈ connectedComponentIn (half \ B) b := eb ▸ mem_image_of_mem f hp
    rwa [← connectedComponentIn_eq h2, ← eb] at h1
  rw [image_comp]
  exact ⟨r c, hrC (mem_image_of_mem r hc), (hrm c (hCV hc)).2⟩

/-- On the side of the walk the chart of a stage takes the boundary to the physical ray. -/
theorem trav_ray {t : Side} {f : SphereMap} {P : Curve} (hT : Trav t f P) {x : ℝ}
    (hx : x ∈ t.ray) : f (realPt x) ∈ t.physicalRay := by
  have hx' : 0 < t.sign * x := hx
  obtain ⟨r, hr, hmono⟩ := hT.real
  have h0 : (0 : ℝ) ≤ t.sign * 0 := by rw [mul_zero]
  have htip : P.finish = realPt (r 0) := by
    rw [hT.tip, ← hr 0 h0]
    rfl
  have hr0 : 0 ≤ t.sign * r 0 := by
    by_contra hc
    refine disjoint_left.1 hT.walk.off (finish_mem P) ⟨r 0, ?_, htip.symm⟩
    change 0 < t.opp.sign * r 0
    rw [sign_opp]
    linarith [not_le.1 hc]
  have hrx : 0 < t.sign * r x := by
    cases t
    all_goals simp only [Side.sign] at hx' hr0 h0 hmono ⊢
    all_goals have h1 : (0 : ℝ) ≤ _ := hx'.le
    · have h2 := hmono (show x ∈ {y : ℝ | 0 ≤ -1 * y} from h1)
        (show (0 : ℝ) ∈ {y : ℝ | 0 ≤ -1 * y} from h0) (by linarith)
      linarith
    · have h2 := hmono (show (0 : ℝ) ∈ {y : ℝ | 0 ≤ 1 * y} from h0)
        (show x ∈ {y : ℝ | 0 ≤ 1 * y} from h1) (by linarith)
      linarith
  exact ⟨r x, hrx, (hr x hx'.le).symm⟩

/-- The banks of the chart of a stage after a map lie on the banks of the map and on the image of
the path. -/
theorem bank_comp_sub {s : Side} {f g : SphereMap} {P : Curve} (hT : Trav s f P) (t : Side) :
    bank (g ∘ f) t ⊆ bank g t ∪ g '' P.trace := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hx' : 0 < t.sign * x := hx
  by_cases h : t = s
  · subst h
    refine Or.inl ⟨_, trav_ray hT hx, rfl⟩
  · have hts : t = s.opp := by
      cases s <;> cases t <;> first | rfl | exact absurd rfl h
    have hs : realPt x ∈ shut s := by
      refine ⟨x, ?_, rfl⟩
      rw [hts, sign_opp] at hx'
      change s.sign * x ≤ 0
      linarith
    have h1 : f (realPt x) ∈ s.opp.physicalRay ∪ P.trace := hT.left ▸ mem_image_of_mem f hs
    rcases h1 with h1 | h1
    · exact Or.inl ⟨_, hts ▸ h1, rfl⟩
    · exact Or.inr (mem_image_of_mem g h1)

/-- The region and the banks of the chord of a stroke at a running stage. -/
theorem stroke_region {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : St k s u h c) {φ : SphereMap} {V : Region} {A : Set Sph} (hφ : Extended φ half V)
    (hV : V ⊆ half) (hA : IsComp (half \ A) V) :
    IsComp (half \ (A ∪ (strokePath φ c).trace)) (strokeData φ c).region ∧
      ∀ t, bank (strokeData φ c).f t ⊆ bank φ t ∪ (strokePath φ c).trace := by
  have hT := hc.trav
  have e : (strokePath φ c).trace = φ '' c.past.trace := (map_facts hT.walk.sub hφ.2).2.2
  have hVe : φ '' half = V := hφ.1.2.2.1.image_eq
  rw [e]
  refine ⟨?_, bank_comp_sub hT⟩
  exact isComp_comp hφ.2 hφ.1.2.2.1.injOn (fun U => isOpen_image_uniform hφ hV) (hVe ▸ hA)
    hT.emb.up (isComp_of_trav hT) hT.walk.sub

/-- The chord of the stroke at a running stage. -/
theorem stroke_good {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : St k s u h c) (hr : c.w.ready) {φ : SphereMap} {V : Region} (hφ : Extended φ half V)
    (hV : V ⊆ half) (hpole : φ pole = pole) :
    (strokeData φ c).good ∧ (strokeData φ c).region ⊆ V ∧
      (strokeData φ c).launch = (strokePath φ c).finish ∧ (strokeData φ c).goal = pole := by
  have E := hc.trav.emb
  obtain ⟨h1, h2⟩ := extended_emb hφ hV E
  have hsub : c.past.trace ⊆ closure half := hc.trav.walk.sub
  refine ⟨⟨hr, h1, h2.trans hV⟩, h2, ?_, ?_⟩
  · show φ (c.chart (pt 0)) = (c.past.map φ).finish
    rw [(map_facts hsub hφ.2).2.1, hc.trav.tip]
  · show φ (c.chart pole) = pole
    rw [E.inf, hpole]

/-- The value of the word of a running stage, read off the heights just beyond a point. -/
theorem st_value {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor} (hc : St k s u h c)
    (t : Side) {r : ℝ} (hr : 0 ≤ r) {a : ℝ}
    (H : ∀ᶠ z in 𝓝[>] r, (c.chart (realPt (t.sign * z)) ∈ s.opp.physicalRay →
        -(s.sign * lam k * (1 + avoid k)) = t.sign * lam k * (1 + a)) ∧
      (c.chart (realPt (t.sign * z)) ∉ s.opp.physicalRay →
        s.sign * lam k * (seen s u c.chart (t.sign * z) - 1) = t.sign * lam k * (1 + a)))
    (hk : 0 < k) : c.w.cum t r = a := by
  obtain ⟨S, hS, hb⟩ := hc.hgt
  have hlam : 0 < lam k := lam_pos hk
  have htt : t.sign * t.sign = 1 := by cases t <;> simp [Side.sign]
  have hfin : (((t.sign * ·) ⁻¹' (S ∪ ↑(spots c.w t)))).Finite :=
    (hS.union (spots c.w t).finite_toSet).preimage
      (mul_right_injective₀ (by cases t <;> simp [Side.sign])).injOn
  have h5 : ∀ᶠ z in 𝓝[>] r, z ∉ (t.sign * ·) ⁻¹' (S ∪ ↑(spots c.w t)) := by
    have h6 : ∀ᶠ z in 𝓝[≠] r, z ∉ (t.sign * ·) ⁻¹' (S ∪ ↑(spots c.w t)) := by
      have h7 : ((t.sign * ·) ⁻¹' (S ∪ ↑(spots c.w t)) \ {r})ᶜ ∈ 𝓝 r :=
        (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds h7, self_mem_nhdsWithin] with z hz hne hmem
      exact hz ⟨hmem, hne⟩
    exact h6.filter_mono (nhdsWithin_mono _ fun z (hz : r < z) => hz.ne')
  obtain ⟨z, ⟨⟨hz1, hz2⟩, hz3⟩, hz4⟩ :=
    ((((cum_right_cont hc.ord t r).and h5).and H).and self_mem_nhdsWithin).exists
  have hz0 : 0 < z := hr.trans_lt hz4
  rw [mem_preimage, mem_union, not_or] at hz2
  have hx : 0 < t.sign * (t.sign * z) := by rw [← mul_assoc, htt, one_mul]; exact hz0
  have h1 := heights_cum (k := k) hc.ord t hx (not_spot (by simpa using hz2.2))
  rw [← mul_assoc, htt, one_mul] at h1
  have h2 := hb _ hz2.1
  have h3 : c.w.heights k (t.sign * z) = t.sign * lam k * (1 + a) := by
    by_cases hm : c.chart (realPt (t.sign * z)) ∈ s.opp.physicalRay
    · exact (h2.1 hm).trans (hz3.1 hm)
    · exact (h2.2.1 hm).trans (hz3.2 hm)
  rw [h1] at h3
  have hne : t.sign * lam k ≠ 0 := mul_ne_zero (by cases t <;> simp [Side.sign]) hlam.ne'
  rw [← hz1]
  linarith [mul_left_cancel₀ hne h3]

/-- A boundary point is the point at its distance on its side, and the chart of a stage is
continuous along that side. -/
theorem chart_near_ray {f : SphereMap} (E : Emb f) {t : Side} {v : ℝ} (hv : v ∈ t.ray) :
    f (realPt (t.sign * |v|)) = f (realPt v) ∧
      ContinuousAt (fun z : ℝ => f (realPt (t.sign * z))) |v| := by
  have hv' : 0 < t.sign * v := hv
  have habs : |v| = t.sign * v := by
    rw [← abs_of_pos hv', abs_mul]
    cases t <;> simp [Side.sign]
  refine ⟨by rw [habs, ← mul_assoc, sign_sq, one_mul], ?_⟩
  have h1 : Continuous fun z : ℝ => f (realPt (t.sign * z)) :=
    E.cont.comp_continuous (OnePoint.continuous_coe.comp
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
      fun z => realPt_mem _
  exact h1.continuousAt

/-- The reading on the side of the walk: the wall value at the image, less two. -/
theorem st_reading_wall {k : ℝ} (hk : 0 < k) {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : St k s u h c) {φ : SphereMap} (hφ : ContinuousOn φ (closure half)) {N : Set Sph}
    (hN : IsOpen N) {a : ℝ} (hwall : ∀ y ∈ s.ray, φ (realPt y) ∈ N → u.val |y| = a) {v : ℝ}
    (hv : v ∈ s.ray) (hvN : φ (c.chart (realPt v)) ∈ N) : c.w.cum s |v| = a - 2 := by
  have hT := hc.trav
  have hss : s.sign * s.sign = 1 := sign_sq s
  obtain ⟨hzs, hc1⟩ := chart_near_ray hT.emb hv
  refine st_value hc s (abs_nonneg v) ?_ hk
  have hcont : ContinuousAt (fun z : ℝ => φ (c.chart (realPt (s.sign * z)))) |v| := by
    have h1 : Continuous fun z : ℝ => c.chart (realPt (s.sign * z)) :=
      hT.emb.cont.comp_continuous (OnePoint.continuous_coe.comp
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
        fun z => realPt_mem _
    exact (hφ.comp_continuous h1 fun z => hT.emb.maps (realPt_mem _)).continuousAt
  have hev : ∀ᶠ z in 𝓝[>] |v|, φ (c.chart (realPt (s.sign * z))) ∈ N := by
    refine (hcont.eventually (hN.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    show φ (c.chart (realPt (s.sign * |v|))) ∈ N
    rw [hzs]
    exact hvN
  filter_upwards [hev, self_mem_nhdsWithin] with z hz (hzv : |v| < z)
  have hz0 : 0 < z := (abs_nonneg v).trans_lt hzv
  have hzs : s.sign * z ∈ s.ray := by
    change 0 < s.sign * (s.sign * z)
    rw [← mul_assoc, hss, one_mul]
    exact hz0
  have hray := trav_ray hT hzs
  have hopp : c.chart (realPt (s.sign * z)) ∉ s.opp.physicalRay := by
    obtain ⟨y, hy, e⟩ := hray
    rintro ⟨y', hy', e'⟩
    have h1 : y' = y := Complex.ofReal_injective (OnePoint.coe_injective (e'.trans e.symm))
    have h2 : 0 < s.opp.sign * y' := hy'
    have h3 : 0 < s.sign * y := hy
    rw [sign_opp, h1] at h2
    linarith
  have hnear : near s c.chart (s.sign * z) := by
    have hev : ∀ᶠ x in 𝓝 (s.sign * z), x ∈ s.ray :=
      (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hzs
    exact hev.mono fun x hx => trav_ray hT hx
  have hseen : seen s u c.chart (s.sign * z) = a := by
    unfold seen
    rw [ite_eq_left hnear]
    obtain ⟨y, hy, e⟩ := hray
    have h1 : value (c.chart (realPt (s.sign * z))) = (y : ℂ) := by rw [← e]; rfl
    rw [h1, Complex.ofReal_re]
    exact hwall y hy (e ▸ hz)
  refine ⟨fun h => absurd h hopp, fun _ => ?_⟩
  rw [hseen]
  ring

/-- The reading on the boundary which goes to the opposite ray. -/
theorem st_reading_opp {k : ℝ} (hk : 0 < k) {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : St k s u h c) {v : ℝ} (hv : v ∈ s.opp.ray)
    (hm : c.chart (realPt v) ∈ s.opp.physicalRay) : c.w.cum s.opp |v| = avoid k := by
  have hT := hc.trav
  obtain ⟨hzs, hcont⟩ := chart_near_ray hT.emb hv
  refine st_value hc s.opp (abs_nonneg v) ?_ hk
  have hP : IsClosed c.past.trace := (Lib.N19_2.isCompact_trace c.past).isClosed
  have hmP : c.chart (realPt v) ∉ c.past.trace := fun h => disjoint_left.1 hT.walk.off h hm
  have hev : ∀ᶠ z in 𝓝[>] |v|, c.chart (realPt (s.opp.sign * z)) ∉ c.past.trace := by
    refine (hcont.eventually (hP.isOpen_compl.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    show c.chart (realPt (s.opp.sign * |v|)) ∈ c.past.traceᶜ
    rw [hzs]
    exact hmP
  filter_upwards [hev, self_mem_nhdsWithin] with z hz (hzv : |v| < z)
  have hz0 : 0 < z := (abs_nonneg v).trans_lt hzv
  have hsh : realPt (s.opp.sign * z) ∈ shut s := by
    refine ⟨_, ?_, rfl⟩
    change s.sign * (s.opp.sign * z) ≤ 0
    rw [sign_opp, neg_mul, mul_neg, ← mul_assoc, sign_sq, one_mul]
    linarith
  have h1 : c.chart (realPt (s.opp.sign * z)) ∈ s.opp.physicalRay ∪ c.past.trace :=
    hT.left ▸ mem_image_of_mem c.chart hsh
  refine ⟨fun _ => ?_, fun h => absurd (h1.resolve_right hz) h⟩
  rw [sign_opp]
  ring

/-- Nothing is read on the banks of the path inside the half-plane. -/
theorem st_reading_path {k : ℝ} (hk : 0 < k) {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : St k s u h c) {v : ℝ} (hv : v ∈ s.opp.ray) (hm : c.chart (realPt v) ∈ half) :
    c.w.cum s.opp |v| = 0 := by
  obtain ⟨hzs, hcont⟩ := chart_near_ray hc.trav.emb hv
  refine st_value hc s.opp (abs_nonneg v) ?_ hk
  have hHo : IsOpen half := OnePoint.isOpenMap_coe _ isOpen_H'
  have hev : ∀ᶠ z in 𝓝[>] |v|, c.chart (realPt (s.opp.sign * z)) ∈ half := by
    refine (hcont.eventually (hHo.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    show c.chart (realPt (s.opp.sign * |v|)) ∈ half
    rw [hzs]
    exact hm
  filter_upwards [hev] with z hz
  have hnot : ∀ t : Side, c.chart (realPt (s.opp.sign * z)) ∉ t.physicalRay := fun t h => by
    obtain ⟨y, -, e⟩ := h
    exact realPt_not_half y (e ▸ hz)
  refine ⟨fun h => absurd h (hnot _), fun _ => ?_⟩
  have hseen : seen s u c.chart (s.opp.sign * z) = 0 := by
    have hfar : ¬ near s c.chart (s.opp.sign * z) := fun h => by
      have h1 : ∀ᶠ x in 𝓝 (s.opp.sign * z), c.chart (realPt x) ∈ s.physicalRay := h
      exact hnot s h1.self_of_nhds
    unfold seen
    exact ite_eq_right hfar
  rw [hseen, sign_opp]
  ring

/-! ### Dropping the marks of no weight -/

/-- The total weight listed at a position. -/
noncomputable def netAt (l : Marks) (p : ℝ) : ℝ := ((l.filter fun m => m.1 = p).map Prod.snd).sum

/-- The marks at positions of non-zero total weight. -/
noncomputable def tidyMarks (l : Marks) : Marks := l.filter fun m => netAt l m.1 ≠ 0

/-- The word without the marks of no weight. -/
noncomputable def tidy (w : Word) : Word := ⟨tidyMarks w.left, tidyMarks w.right⟩

theorem netAt_cons (a : ℝ × ℝ) (l : Marks) (p : ℝ) :
    netAt (a :: l) p = (if a.1 = p then a.2 else 0) + netAt l p := by
  unfold netAt
  by_cases h : a.1 = p
  · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, ite_eq_left h]
  · rw [List.filter_cons_of_neg (by simpa using h), ite_eq_right h, zero_add]

theorem netAt_eq_zero {l : Marks} {p : ℝ} (h : p ∉ (l.map Prod.fst).toFinset) : netAt l p = 0 := by
  unfold netAt
  rw [List.filter_eq_nil_iff.2 fun m hm e => h (List.mem_toFinset.2
    (List.mem_map.2 ⟨m, hm, of_decide_eq_true e⟩))]
  rfl

/-- A sum over marks, gathered by positions. -/
theorem sum_netAt (F : ℝ → ℝ) (l : Marks) :
    (l.map fun m => F m.1 * m.2).sum = ∑ p ∈ (l.map Prod.fst).toFinset, F p * netAt l p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hsub : (l.map Prod.fst).toFinset ⊆ ((a :: l).map Prod.fst).toFinset := by
      rw [List.map_cons, List.toFinset_cons]
      exact Finset.subset_insert _ _
    have ha : a.1 ∈ ((a :: l).map Prod.fst).toFinset := by simp
    have h1 : ∑ p ∈ ((a :: l).map Prod.fst).toFinset, F p * netAt l p =
        ∑ p ∈ (l.map Prod.fst).toFinset, F p * netAt l p :=
      (Finset.sum_subset hsub fun p _ hp => by rw [netAt_eq_zero hp, mul_zero]).symm
    simp only [netAt_cons, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left ha, h1, ← ih, List.map_cons, List.sum_cons]

theorem sum_tidyMarks (g : ℝ → ℝ) (l : Marks) :
    ((tidyMarks l).map fun m => g m.1 * m.2).sum = (l.map fun m => g m.1 * m.2).sum := by
  have h1 : ∀ (P : ℝ × ℝ → Bool) (t : Marks), ((t.filter P).map fun m => g m.1 * m.2).sum =
      (t.map fun m => (if P m then g m.1 else 0) * m.2).sum := by
    intro P t
    induction t with
    | nil => rfl
    | cons a t ih =>
      by_cases h : P a
      · rw [List.filter_cons_of_pos h, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
          ih, ite_eq_left h]
      · rw [List.filter_cons_of_neg h, List.map_cons, List.sum_cons, ih, ite_eq_right h, zero_mul,
          zero_add]
  unfold tidyMarks
  rw [h1, sum_netAt (fun p => if decide (netAt l p ≠ 0) then g p else 0) l, sum_netAt g l]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : netAt l p = 0
  · simp [h]
  · simp [h]

theorem tidy_atSide (w : Word) (s : Side) : (tidy w).atSide s = tidyMarks (w.atSide s) := by
  cases s <;> rfl

theorem tidy_ordered {w : Word} (hw : w.ordered) : (tidy w).ordered := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have key : ∀ (R : ℝ × ℝ → ℝ × ℝ → Prop) (l : Marks), (∀ a, R a a) →
      (∀ i j : Fin l.length, i ≤ j → R (l.get i) (l.get j)) →
      ∀ i j : Fin (tidyMarks l).length, i ≤ j → R ((tidyMarks l).get i) ((tidyMarks l).get j) := by
    intro R l hR h i j hij
    have hp : l.Pairwise R := List.pairwise_iff_get.2 fun i j hij => h i j hij.le
    have hp' : (tidyMarks l).Pairwise R := hp.filter _
    rcases hij.lt_or_eq with hlt | rfl
    · exact List.pairwise_iff_get.1 hp' i j hlt
    · exact hR _
  have mem : ∀ (l : Marks) (i : Fin (tidyMarks l).length), ∃ j, l.get j = (tidyMarks l).get i :=
    fun l i => List.get_of_mem (List.mem_of_mem_filter (List.get_mem _ _))
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · exact key (fun a b => b.1 ≤ a.1) w.left (fun _ => le_rfl) (fun i j h => h1 h) i j hij
  · obtain ⟨j, e⟩ := mem w.left i
    change ((tidyMarks w.left).get i).1 ≤ 0
    rw [← e]
    exact h2 j
  · exact key (fun a b => a.1 ≤ b.1) w.right (fun _ => le_rfl) (fun i j h => h3 h) i j hij
  · obtain ⟨j, e⟩ := mem w.right i
    change 0 ≤ ((tidyMarks w.right).get i).1
    rw [← e]
    exact h4 j

theorem tidy_cum {w : Word} (hw : w.ordered) (s : Side) (r : ℝ) : (tidy w).cum s r = w.cum s r := by
  rw [N7_3Fin.cum_eq (tidy_ordered hw), N7_3Fin.cum_eq hw, tidy_atSide]
  have e : ∀ l : Marks, (l.map fun m => if s.sign * m.1 ≤ r then m.2 else 0) =
      l.map fun m => (fun p => if s.sign * p ≤ r then (1 : ℝ) else 0) m.1 * m.2 := fun l => by
    refine List.map_congr_left fun m _ => ?_
    simp only [ite_mul, one_mul, zero_mul]
  rw [e, e]
  exact sum_tidyMarks (fun p => if s.sign * p ≤ r then (1 : ℝ) else 0) _

/-- The word without the marks of no weight has the same law, readiness and heights. -/
theorem tidy_same {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    chordal k (tidy w) = chordal k w ∧ ((tidy w).ready ↔ w.ready) ∧
      (tidy w).heights k = w.heights k := by
  have ho := tidy_ordered hw
  have h := N14_1.heights_eq_of_cum (k := k) ho hw fun s r _ => tidy_cum hw s r
  have h1 := N7_4Fin.same_of_heights hk ho hw ⟨∅, finite_empty, fun y _ => congrFun h y⟩
  exact ⟨h1.1, h1.2.1, h⟩

theorem tidy_length (w : Word) (s : Side) : ((tidy w).atSide s).length ≤ (w.atSide s).length := by
  rw [tidy_atSide]
  exact List.length_filter_le _ _

/-- At a mark other than the launch point the cumulative weight jumps. -/
theorem tidy_jump {w : Word} (hw : w.ordered) {v : ℝ} (hv : v ∈ (tidy w).marks) (h0 : v ≠ 0) :
    ∃ t : Side, v ∈ t.ray ∧ ¬ ∀ᶠ z in 𝓝[<] |v|, w.cum t z = w.cum t |v| := by
  have ho := tidy_ordered hw
  have hmem : ∃ (t : Side) (b : ℝ), (v, b) ∈ (tidy w).atSide t ∧ v ∈ t.ray := by
    unfold Word.marks InteractingSLE.forceJumpSet at hv
    rcases hv with h | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact absurd h h0
    · have h1 : v ≤ 0 := hi ▸ ho.2.1 i
      refine ⟨.left, ((tidy w).left.get i).2, ?_, ?_⟩
      · have e : (v, ((tidy w).left.get i).2) = (tidy w).left.get i := by rw [← hi]; rfl
        rw [e]
        exact List.get_mem _ _
      · change 0 < (-1 : ℝ) * v
        have := lt_of_le_of_ne h1 h0
        linarith
    · have h1 : 0 ≤ v := hi ▸ ho.2.2.2 i
      refine ⟨.right, ((tidy w).right.get i).2, ?_, ?_⟩
      · have e : (v, ((tidy w).right.get i).2) = (tidy w).right.get i := by rw [← hi]; rfl
        rw [e]
        exact List.get_mem _ _
      · change 0 < (1 : ℝ) * v
        have := lt_of_le_of_ne h1 (Ne.symm h0)
        linarith
  obtain ⟨t, b, hb, hvt⟩ := hmem
  refine ⟨t, hvt, fun H => ?_⟩
  rw [tidy_atSide] at hb
  have hnet : netAt (w.atSide t) v ≠ 0 := by
    have := (List.mem_filter.1 hb).2
    simpa using this
  have hvt' : 0 < t.sign * v := hvt
  have habs : |v| = t.sign * v := by
    rw [← abs_of_pos hvt', abs_mul]
    cases t <;> simp [Side.sign]
  have hpos : 0 < |v| := abs_pos.2 h0
  have hfar : ∀ᶠ z in 𝓝[<] |v|, ∀ p ∈ ((w.atSide t).map Prod.fst).toFinset,
      t.sign * p < |v| → t.sign * p < z := by
    refine (Finset.eventually_all _).2 fun p _ => ?_
    by_cases h : t.sign * p < |v|
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with z hz _ using hz
    · exact Eventually.of_forall fun z h' => absurd h' h
  obtain ⟨z, ⟨hz1, hz2⟩, hz3 : z < |v|⟩ := ((H.and hfar).and self_mem_nhdsWithin).exists
  refine hnet ?_
  have hsum : ∀ l : Marks, (∀ m ∈ l, t.sign * m.1 < |v| → t.sign * m.1 < z) →
      (l.map fun m => if t.sign * m.1 ≤ |v| then m.2 else 0).sum =
        (l.map fun m => if t.sign * m.1 ≤ z then m.2 else 0).sum + netAt l v := by
    intro l
    induction l with
    | nil => intro _; simp [netAt]
    | cons a l ih =>
      intro hl
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        ih (fun m hm => hl m (List.mem_cons_of_mem _ hm)), netAt_cons]
      have key : (if t.sign * a.1 ≤ |v| then a.2 else 0) =
          (if t.sign * a.1 ≤ z then a.2 else 0) + (if a.1 = v then a.2 else 0) := by
        by_cases h : a.1 = v
        · rw [h, ite_eq_left habs.ge, ite_eq_right (by rw [← habs]; exact not_le.2 hz3), ite_eq_left rfl, zero_add]
        · have hne : t.sign * a.1 ≠ |v| := fun e => h (mul_left_cancel₀
            (by cases t <;> simp [Side.sign]) (e.trans habs))
          rw [ite_eq_right h, add_zero]
          refine if_congr ⟨fun h1 => (hl a List.mem_cons_self (lt_of_le_of_ne h1 hne)).le,
            fun h1 => h1.trans hz3.le⟩ rfl rfl
      rw [key]
      ring
  have h1 := hsum (w.atSide t) fun m hm => hz2 m.1 (List.mem_toFinset.2 (List.mem_map_of_mem hm))
  rw [← N7_3Fin.cum_eq hw, ← N7_3Fin.cum_eq hw, hz1] at h1
  linarith

/-- No mark of the tidied word of a running stage sits where the path drawn so far does not go and
the wall of the walk is constant. -/
theorem st_clean {k : ℝ} (hk : 0 < k) {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : St k s u h c) {φ : SphereMap} (hφ : ContinuousOn φ (closure half)) {N : Set Sph}
    (hN : IsOpen N) {a : ℝ} (hwall : ∀ y ∈ s.ray, φ (realPt y) ∈ N → u.val |y| = a)
    (hpath : ∀ q ∈ c.past.trace, φ q ∉ N) :
    ∀ v ∈ (tidy c.w).marks, v ≠ 0 → φ (c.chart (realPt v)) ∉ N := by
  intro v hv h0 hvN
  have hT := hc.trav
  obtain ⟨t, hvt, hjump⟩ := tidy_jump hc.ord hv h0
  refine hjump ?_
  obtain ⟨hzs, -⟩ := chart_near_ray hT.emb hvt
  have hcont : ContinuousAt (fun z : ℝ => φ (c.chart (realPt (t.sign * z)))) |v| := by
    have h1 : Continuous fun z : ℝ => c.chart (realPt (t.sign * z)) :=
      hT.emb.cont.comp_continuous (OnePoint.continuous_coe.comp
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
        fun z => realPt_mem _
    exact (hφ.comp_continuous h1 fun z => hT.emb.maps (realPt_mem _)).continuousAt
  have hev : ∀ᶠ z in 𝓝[<] |v|, φ (c.chart (realPt (t.sign * z))) ∈ N := by
    refine (hcont.eventually (hN.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    show φ (c.chart (realPt (t.sign * |v|))) ∈ N
    rw [hzs]
    exact hvN
  have hpos : ∀ᶠ z in 𝓝[<] |v|, 0 < z :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (abs_pos.2 h0))
  have htt : t.sign * t.sign = 1 := sign_sq t
  have hray : ∀ z : ℝ, 0 < z → t.sign * z ∈ t.ray := fun z hz => by
    change 0 < t.sign * (t.sign * z)
    rw [← mul_assoc, htt, one_mul]
    exact hz
  have habs : ∀ z : ℝ, 0 < z → |t.sign * z| = z := fun z hz => by
    rw [abs_mul, abs_of_pos hz]
    cases t <;> simp [Side.sign]
  have key : ∃ b : ℝ, ∀ y ∈ t.ray, φ (c.chart (realPt y)) ∈ N → c.w.cum t |y| = b := by
    by_cases hts : t = s
    · subst hts
      exact ⟨a - 2, fun y hy hyN => st_reading_wall hk hc hφ hN hwall hy hyN⟩
    · have hto : t = s.opp := by
        cases s <;> cases t <;> first | rfl | exact absurd rfl hts
      refine ⟨avoid k, fun y hy hyN => ?_⟩
      subst hto
      have hsh : realPt y ∈ shut s := by
        refine ⟨y, ?_, rfl⟩
        have h1 : 0 < s.opp.sign * y := hy
        rw [sign_opp] at h1
        change s.sign * y ≤ 0
        linarith
      have h1 : c.chart (realPt y) ∈ s.opp.physicalRay ∪ c.past.trace :=
        hT.left ▸ mem_image_of_mem c.chart hsh
      exact st_reading_opp hk hc hy (h1.resolve_right fun h2 => hpath _ h2 hyN)
  obtain ⟨b, hb⟩ := key
  have hat : c.w.cum t |v| = b := hb v hvt hvN
  filter_upwards [hev, hpos] with z hz hz0
  have h1 := hb _ (hray z hz0) hz
  rw [habs z hz0] at h1
  rw [h1, hat]

/-- The boundary of the chart of a stage on the side away from the walk goes to the opposite ray
or to the path drawn so far. -/
theorem trav_opp {s : Side} {f : SphereMap} {P : Curve} (hT : Trav s f P) {v : ℝ}
    (hv : v ∈ s.opp.ray) : f (realPt v) ∈ s.opp.physicalRay ∨ f (realPt v) ∈ P.trace := by
  have hv' : 0 < s.opp.sign * v := hv
  rw [sign_opp] at hv'
  have h : f (realPt v) ∈ f '' shut s := mem_image_of_mem _ ⟨v, by show s.sign * v ≤ 0; linarith, rfl⟩
  rwa [hT.left] at h

/-- The chord of the stroke, with the marks of zero net weight dropped. -/
noncomputable def tidyData (φ : SphereMap) (c : Cursor) : ChordData := ⟨tidy c.w, φ ∘ c.chart⟩

theorem tidy_chord {k : ℝ} (hk : 0 < k) {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : St k s u h c) (hr : c.w.ready) {φ : SphereMap} {V : Region} {A : Set Sph}
    (hφ : Extended φ half V) (hV : V ⊆ half) (hpole : φ pole = pole) (hA : IsComp (half \ A) V) :
    (tidyData φ c).good ∧ (tidyData φ c).region ⊆ V ∧
      (tidyData φ c).launch = (strokePath φ c).finish ∧ (tidyData φ c).goal = pole ∧
      IsComp (half \ (A ∪ (strokePath φ c).trace)) (tidyData φ c).region ∧
      (∀ t, bank (tidyData φ c).f t ⊆ bank φ t ∪ (strokePath φ c).trace) ∧
      (tidyData φ c).law k = (strokeData φ c).law k := by
  obtain ⟨g1, g2, g3, g4⟩ := stroke_good hc hr hφ hV hpole
  obtain ⟨g5, g6⟩ := stroke_region hc hφ hV hA
  obtain ⟨t1, t2, -⟩ := tidy_same hk hc.ord
  refine ⟨⟨t2.2 g1.1, g1.2⟩, g2, g3, g4, g5, g6, ?_⟩
  show chordIn (φ ∘ c.chart) k (tidy c.w) = chordIn (φ ∘ c.chart) k c.w
  unfold chordIn
  rw [t1]

theorem tidy_bounded {φ : SphereMap} {c : Cursor} (hw : c.w.ordered) {N : ℕ} {B : ℝ}
    (h : (strokeData φ c).bounded N B) : (tidyData φ c).bounded N B := fun t =>
  ⟨(tidy_length c.w t).trans (h t).1, fun r hr => by
    change |(tidy c.w).cum t r| ≤ B
    rw [tidy_cum hw]
    exact (h t).2 r hr⟩

/-- A closed set which holds the two banks of a chart holds its values on the whole real line. -/
theorem bank_real {φ : SphereMap} (hφ : ContinuousOn φ (closure half)) {F : Set Sph}
    (hFc : IsClosed F) (hF : ∀ t, bank φ t ⊆ F) (y : ℝ) : φ (realPt y) ∈ F := by
  have hc : Continuous fun z : ℝ => φ (realPt z) :=
    hφ.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
      fun z => realPt_mem _
  have h : ∀ t : Side, closure t.ray ⊆ (fun z : ℝ => φ (realPt z)) ⁻¹' F := fun t =>
    closure_minimal (fun z hz => hF t (mem_image_of_mem φ (mem_image_of_mem realPt hz)))
      (hFc.preimage hc)
  rcases le_total 0 y with hy | hy
  · refine h .right ?_
    have e : Side.right.ray = Ioi (0 : ℝ) := by ext z; simp [Side.ray, Side.sign]
    rw [e, closure_Ioi]
    exact hy
  · refine h .left ?_
    have e : Side.left.ray = Iio (0 : ℝ) := by ext z; simp [Side.ray, Side.sign]
    rw [e, closure_Iio]
    exact hy

/-- **The readings of the stroke chord near an end.**  `N` is the window of the end, read after
`Φ`; on it the wall takes one value on the side of the walk, and the flanks cover the banks of the
pocket. -/
theorem tidy_readings {k : ℝ} (hk : 0 < k) {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : St k s u h c) {φ : SphereMap} (hφ : ContinuousOn φ (closure half)) {N : Set Sph}
    (hN : IsOpen N) {r : Side → ℝ} (hwall : ∀ y ∈ s.ray, φ (realPt y) ∈ N → u.val |y| = r s + 2)
    (hopp : r s.opp = avoid k) {F : Set Sph} (hFc : IsClosed F) (hF : ∀ t, bank φ t ⊆ F) :
    ∀ t, ∀ v ∈ t.ray, φ (c.chart (realPt v)) ∈ N →
      (φ (c.chart (realPt v)) ∉ (strokePath φ c).trace → (tidy c.w).cum t |v| = r t) ∧
      (φ (c.chart (realPt v)) ∉ F → (tidy c.w).cum t |v| = 0) := by
  intro t v hv hvN
  have hT := hc.trav
  have e : (strokePath φ c).trace = φ '' c.past.trace := (map_facts hT.walk.sub hφ).2.2
  rw [e, tidy_cum hc.ord]
  have hts : t = s ∨ t = s.opp := by cases t <;> cases s <;> simp [Side.opp]
  rcases hts with rfl | rfl
  · have hmem : φ (c.chart (realPt v)) ∈ F :=
      hF t (mem_image_of_mem φ (trav_ray hT hv))
    refine ⟨fun _ => ?_, fun hn => absurd hmem hn⟩
    rw [st_reading_wall hk hc hφ hN hwall hv hvN]
    ring
  · rcases trav_opp hT hv with hm | hm
    · have hmem : φ (c.chart (realPt v)) ∈ F := hF s.opp (mem_image_of_mem φ hm)
      refine ⟨fun _ => ?_, fun hn => absurd hmem hn⟩
      rw [hopp]
      exact st_reading_opp hk hc hv hm
    · by_cases hH : c.chart (realPt v) ∈ half
      · exact ⟨fun hn => absurd (mem_image_of_mem φ hm) hn, fun _ => st_reading_path hk hc hv hH⟩
      have hmem : φ (c.chart (realPt v)) ∈ F := by
        have hq : c.chart (realPt v) ∈ closure half := hT.emb.maps (realPt_mem v)
        have hqp : c.chart (realPt v) ≠ pole := fun e => by
          have h1 : realPt v = pole :=
            hT.emb.inj (realPt_mem v) Lib.N1_1.pole_mem_closure_half (e.trans hT.emb.inf.symm)
          exact OnePoint.coe_ne_infty _ h1
        obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hqp
        have h1 : z ∈ QuantumZipper.Hbar := Lib.N1_1.mem_closure_half (by rw [show pt z = c.chart (realPt v) from hz]; exact hq)
        have h2 : ¬ 0 < z.im := fun h => hH (hz ▸ ⟨z, h, rfl⟩)
        have h3 : z.im = 0 := le_antisymm (not_lt.1 h2) h1
        have h4 : c.chart (realPt v) = realPt z.re := by
          rw [← hz]
          show pt z = pt (z.re : ℂ)
          congr 1
          exact Complex.ext (by simp) (by simp [h3])
        rw [h4]
        exact bank_real hφ hFc hF _
      exact ⟨fun hn => absurd (mem_image_of_mem φ hm) hn, fun hn => absurd hmem hn⟩

/-- The readings of the stroke chord near an end, in the coordinates of a box at the height `H`. -/
theorem tidy_zoom_readings {k : ℝ} (hk : 0 < k) {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : St k s u h c) {φ : SphereMap} (hφ : ContinuousOn φ (closure half)) (J : Junction)
    (H : ℝ) {r : Side → ℝ}
    (hwall : ∀ y ∈ s.ray, dilation (Real.exp (-(J.e.sign * H))) (φ (realPt y)) ∈
      J.e.near (-(20 * J.L)) → u.val |y| = r s + 2)
    (hopp : r s.opp = avoid k) {F : Set Sph} (hFc : IsClosed F) (hF : ∀ t, bank φ t ⊆ F) :
    ∀ t, ∀ v ∈ t.ray, (zoomData J.e H (tidyData φ c)).f (realPt v) ∈ J.e.near (-(20 * J.L)) →
      ((tidyData φ c).f (realPt v) ∉ (strokePath φ c).trace → (tidyData φ c).w.cum t |v| = r t) ∧
      ((tidyData φ c).f (realPt v) ∉ F → (tidyData φ c).w.cum t |v| = 0) := by
  intro t v hv hn
  have hN : IsOpen (dilation (Real.exp (-(J.e.sign * H))) ⁻¹' J.e.near (-(20 * J.L))) :=
    (N10_9Fin.isOpen_near _ _).preimage (N17_2Rev.continuous_dilation (Real.exp_pos _))
  exact tidy_readings hk hc hφ hN hwall hopp hFc hF t v hv hn

/-- No mark of the stroke chord sits near an end which the path drawn so far has not come to. -/
theorem tidy_clean {k : ℝ} (hk : 0 < k) {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : St k s u h c) {φ : SphereMap} (hφ : ContinuousOn φ (closure half)) (J : Junction)
    (H : ℝ) {a : ℝ}
    (hwall : ∀ y ∈ s.ray, dilation (Real.exp (-(J.e.sign * H))) (φ (realPt y)) ∈
      J.e.near (-(20 * J.L)) → u.val |y| = a)
    (hpath : ∀ q ∈ c.past.trace,
      dilation (Real.exp (-(J.e.sign * H))) (φ q) ∉ J.e.near (-(20 * J.L))) :
    J.Clean (zoomData J.e H (tidyData φ c)) := by
  have hd : Continuous (dilation (Real.exp (-(J.e.sign * H)))) :=
    N17_2Rev.continuous_dilation (Real.exp_pos _)
  exact st_clean hk hc (φ := dilation (Real.exp (-(J.e.sign * H))) ∘ φ)
    (hd.comp_continuousOn hφ) ((N10_9Fin.isOpen_near J.e (-(20 * J.L)))) hwall hpath

end IGBlueprint.Lib.N11_4
