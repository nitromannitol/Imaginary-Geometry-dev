import IGBlueprint.Lib.N11_4TfrSid
import IGBlueprint.Lib.N11_4ChartChange

/-! # Node 11.4, the middle comparison: a gate in the domain of a chart lifts to the half plane

`exists_lift`: a gate `q` whose open rectangle lies in the image of the chart `f` has a continuous lift, also on the rails: near a rail the lifts of small convex
pieces are connected, their limits lie in one fibre of `f`, and connected parts of fibres are points. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfr
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfg

variable {f : SphereMap} {R : Set Sph}

/-- A chart into the half plane is open. -/
theorem chart_open (hf : Extended f half R) (hR : R ⊆ half) {O : Set Sph} (hs : O ⊆ half) (hO : IsOpen O) : IsOpen (f '' O) := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have e : f '' O = (fun z : ℂ => f (pt z)) '' (pt ⁻¹' O) := by
    ext p; constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hs hu
      exact ⟨z, hu, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, hz, rfl⟩
  rw [e]
  exact open_img (hO.preimage hpt) ((hf.2.mono (hs.trans subset_closure)).comp hpt.continuousOn fun z hz => hz)
    (fun z hz w hw h => OnePoint.coe_injective (hf.1.2.2.1.injOn (hs hz) (hs hw) h)) fun z hz => hR (hf.1.2.2.1.mapsTo (hs hz))

/-- The inverse of the chart on its image. -/
def ret (f : SphereMap) : SphereMap := Function.invFunOn f half

theorem ret_mem (hf : Extended f half R) {p : Sph} (hp : p ∈ R) : ret f p ∈ half := Function.invFunOn_mem (hf.1.2.2.1.surjOn hp)

theorem ret_eq (hf : Extended f half R) {p : Sph} (hp : p ∈ R) : f (ret f p) = p := Function.invFunOn_eq (hf.1.2.2.1.surjOn hp)

theorem ret_left (hf : Extended f half R) {u : Sph} (hu : u ∈ half) : ret f (f u) = u := hf.1.2.2.1.injOn.leftInvOn_invFunOn hu

theorem ret_cont (hf : Extended f half R) (hR : R ⊆ half) : ContinuousOn (ret f) R := by
  have hRo : IsOpen R := by
    have := chart_open hf hR Subset.rfl N17_2Far.isOpen_half
    rwa [hf.1.2.2.1.image_eq] at this
  rw [continuousOn_open_iff hRo]
  intro O hO
  have h1 := chart_open hf hR inter_subset_left (N17_2Far.isOpen_half.inter hO)
  convert h1 using 1
  ext p; constructor
  · rintro ⟨h2, h3⟩
    exact ⟨ret f p, ⟨ret_mem hf h2, h3⟩, ret_eq hf h2⟩
  · rintro ⟨u, ⟨h2, h3⟩, rfl⟩
    refine ⟨hf.1.2.2.1.mapsTo h2, ?_⟩
    show ret f (f u) ∈ O
    rwa [ret_left hf h2]

/-- The preimage of a connected part of the domain is connected. -/
theorem ret_conn (hf : Extended f half R) (hR : R ⊆ half) {K : Set Sph} (hK : IsPreconnected K) (hs : K ⊆ R) :
    IsPreconnected (half ∩ f ⁻¹' K) := by
  have e : half ∩ f ⁻¹' K = ret f '' K := by
    ext u; constructor
    · rintro ⟨h1, h2⟩
      exact ⟨f u, h2, ret_left hf h1⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨ret_mem hf (hs hp), by show f (ret f p) ∈ K; rwa [ret_eq hf (hs hp)]⟩
  rw [e]
  exact hK.image _ ((ret_cont hf hR).mono hs)

theorem rails_closure : withRails ⊆ closure rect := by
  intro z hz
  have h1 : ContinuousWithinAt (fun t : ℝ => (z.re : ℂ) + (t : ℂ) * Complex.I) (Ioo 0 1) z.im := by fun_prop
  have h2 : z.im ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hz.2
  have h3 := h1.mem_closure (t := rect) h2 fun t ht => ⟨by simpa using hz.1, by simpa using ht⟩
  simpa using h3

/-- The lift has a limit at each point of the closed frame. -/
theorem lift_lim (hf : Extended f half R) (hR : R ⊆ half) {q : Gate} (qc : ContinuousOn q withRails) (hq : MapsTo q rect R)
    {w : ℂ} (hw : w ∈ withRails) : ∃ y, Tendsto (fun z => ret f (q z)) (𝓝[rect] w) (𝓝 y) := by
  set h : ℂ → Sph := fun z => ret f (q z) with hh
  have hc : ContinuousOn h rect := (ret_cont hf hR).comp (qc.mono rect_sub) hq
  have hm : ∀ z ∈ rect, h z ∈ half := fun z hz => ret_mem hf (hq hz)
  have : (𝓝[rect] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (rails_closure hw)
  let C : {r : ℝ // 0 < r} → Set Sph := fun r => closure (h '' (Metric.ball w r ∩ rect))
  have : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, one_pos⟩⟩
  have hC : ∀ r, C r ∈ map h (𝓝[rect] w) := fun r =>
    mem_of_superset (image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w r.2)) self_mem_nhdsWithin)) subset_closure
  have hK : IsPreconnected (⋂ r, C r) := by
    refine isPreconnected_iInter_directed C (fun r s => ⟨⟨min r.1 s.1, lt_min r.2 s.2⟩, ?_, ?_⟩) (fun _ => isClosed_closure) fun r => ?_
    · exact closure_mono (image_mono (inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_left _ _))))
    · exact closure_mono (image_mono (inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_right _ _))))
    · exact (((convex_ball w r).inter rect_conv).isPreconnected.image _ (hc.mono inter_subset_right)).closure
  have hcl : (⋂ r, C r) ⊆ closure half := fun v hv =>
    closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact hm z hz.2) (mem_iInter.1 hv ⟨1, one_pos⟩)
  have hfib : ∀ v ∈ ⋂ r, C r, f v = q w := by
    intro v hv
    by_contra hne
    obtain ⟨A, B, hA, hB, h1, h2, h3⟩ := t2_separation hne
    obtain ⟨O, hO, hvO, hOs⟩ := mem_nhdsWithin.1 (hf.2 v (hcl hv) (hA.mem_nhds h1))
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.1 (qc w hw (hB.mem_nhds h2))
    obtain ⟨_, h4, z, hz, rfl⟩ := mem_closure_iff.1 (mem_iInter.1 hv ⟨r, hr⟩) O hO hvO
    have h5 : f (h z) ∈ A := hOs ⟨h4, subset_closure (hm z hz.2)⟩
    have h6 : q z ∈ B := hrs ⟨hz.1, rect_sub hz.2⟩
    rw [show f (h z) = q z from ret_eq hf (hq hz.2)] at h5
    exact disjoint_left.1 h3 h5 h6
  have hsub := fibre_subsingleton hf hR hK hcl hfib
  have hcp : ∀ x, ClusterPt x (map h (𝓝[rect] w)) → x ∈ ⋂ r, C r := fun x hx =>
    mem_iInter.2 fun r => by
      have := hx.mono (le_principal_iff.2 (hC r))
      rwa [← mem_closure_iff_clusterPt, isClosed_closure.closure_eq] at this
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map h (𝓝[rect] w))
  exact ⟨y, le_nhds_of_unique_clusterPt fun x hx => hsub (hcp x hx) (hcp y hy)⟩

/-- **A gate whose rectangle lies in the domain of the chart lifts.** -/
theorem exists_lift (hf : Extended f half R) (hR : R ⊆ half) {q : Gate} (qc : ContinuousOn q withRails) (hq : MapsTo q rect R) :
    ∃ g : Gate, Lifts f q g := by
  have hc : ContinuousOn (fun z => ret f (q z)) rect := (ret_cont hf hR).comp (qc.mono rect_sub) hq
  have hm : ∀ z ∈ rect, ret f (q z) ∈ half := fun z hz => ret_mem hf (hq hz)
  have lim := fun w (hw : w ∈ withRails) => lift_lim hf hR qc hq hw
  set g : Gate := extendFrom rect fun z => ret f (q z) with hg
  have gc : ContinuousOn g withRails := continuousOn_extendFrom rails_closure lim
  have ge : ∀ z ∈ rect, g z = ret f (q z) := fun z hz => extendFrom_eq (subset_closure hz) (hc z hz)
  have gm : MapsTo g rect half := fun z hz => by rw [ge z hz]; exact hm z hz
  have gcl : MapsTo g withRails (closure half) := fun z hz =>
    ((gc z hz).mono rect_sub).mem_closure (rails_closure hz) gm
  refine ⟨g, gc, gm, ?_⟩
  refine EqOn.of_subset_closure (s := rect) (fun z hz => ?_) (hf.2.comp gc gcl) qc rect_sub rails_closure
  show f (g z) = q z
  rw [ge z hz]; exact ret_eq hf (hq hz)

/-- A lift stays in the closed half plane. -/
theorem lifts_closure {q g : Gate} (h : Lifts f q g) : MapsTo g withRails (closure half) := fun z hz =>
  ((h.cont z hz).mono rect_sub).mem_closure (rails_closure hz) h.maps

end IGBlueprint.Lib.N11_4Tfr
