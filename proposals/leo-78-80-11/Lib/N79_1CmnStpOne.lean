import IGBlueprint.Lib.N79_1CmnStpRng
import IGBlueprint.Lib.N79_1LwcMen

/-!
# Node 79.1, `StopStep`: one time for one modulus

`comp_off`: the chart does not send a point of the disk off the image of the ring map into the unbounded component off the stub.
`one_time`: along a generated ray at most one stub has a coded ring map of a given modulus.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Cross
  IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1RingCode IGBlueprint.Lib.N79_1Lwc
open scoped Topology Real

namespace IGBlueprint.Lib.N79_1CmnStp

section
variable {X : Type*} [MeasurableSpace X] {a b c : X → Curve} {s : X → ℝ} {x : X} {f : Maps} {κ : Code}

theorem region_eq (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) : region a b x = (fun z => f (clamp z)) '' ball 0 1 := by
  rw [← image_disc hp hf, image_image]
  exact image_congr fun z hz => pt_fval hp hf hz

theorem clamp_coe (w : Ball) : clamp (w : ℂ) = w := Subtype.ext (clamp_of_mem w.2)

/-- The image of an open part of the disk is open. -/
theorem open_image (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) {A : Set ℂ} (hA : IsOpen A) (hAb : A ⊆ ball 0 1) :
    IsOpen ((fun z => f (clamp z)) '' A) := by
  have h : (fun z => f (clamp z)) '' A = pt '' (fval f '' A) := by
    rw [image_image]
    exact image_congr fun z hz => (pt_fval hp hf (hAb hz)).symm
  rw [h]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_image_of_injOn isOpen_ball (differentiableOn_fval hp hf) (injOn_fval hp hf) hA hAb)

/-- A limit of images of a part of the disk is an image of a limit. -/
theorem closure_image {A : Set ℂ} (hAb : A ⊆ ball 0 1) {y : Sph} (hy : y ∈ closure ((fun z => f (clamp z)) '' A)) :
    ∃ w : Ball, (w : ℂ) ∈ closure A ∧ y = f w := by
  have hc : IsCompact ((Subtype.val : Ball → ℂ) ⁻¹' closure A) := (isClosed_closure.preimage continuous_subtype_val).isCompact
  have hsub : (fun z => f (clamp z)) '' A ⊆ (fun w : Ball => f w) '' ((Subtype.val : Ball → ℂ) ⁻¹' closure A) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨clamp z, ?_, rfl⟩
    show ((clamp z : Ball) : ℂ) ∈ closure A
    rw [clamp_of_mem (ball_subset_closedBall (hAb hz))]
    exact subset_closure hz
  obtain ⟨w, hw, h⟩ := closure_minimal hsub (hc.image f.continuous).isClosed hy
  exact ⟨w, hw, h.symm⟩

/-- A curve from the origin which misses the image of the circle stays in the region. -/
theorem trace_in (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) {d : Curve} (h0 : pt 0 ∈ d.trace)
    (hd : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ d.trace) : d.trace ⊆ region a b x := by
  have hre := region_eq hp hf
  have hO : IsOpen (region a b x) := hre ▸ open_image hp hf isOpen_ball Subset.rfl
  have hpre : IsPreconnected d.trace := (isPreconnected_Icc).image _ (N17_2Window.continuous_run d).continuousOn
  refine hpre.subset_of_closure_inter_subset hO ⟨pt 0, h0, ?_⟩ ?_
  · rw [hre]; exact ⟨0, mem_ball_self one_pos, hf.zero⟩
  · rintro y ⟨hy, hyd⟩
    rw [hre] at hy
    obtain ⟨w, -, rfl⟩ := closure_image Subset.rfl hy
    have hw : ‖(w : ℂ)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 w.2) fun h => hd w h hyd
    rw [hre]
    exact ⟨w, mem_ball_zero_iff.2 hw, congrArg f (clamp_coe w)⟩

/-- **The chart does not send a point off the ring image into the unbounded component off the third curve.** -/
theorem comp_off (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) (h : AnnGood c s x f κ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hzV : z ∉ kfun κ (s x) '' ann (Real.exp (-s x))) : f (clamp z) ∉ connectedComponentIn (c x).traceᶜ pole := by
  intro hzU
  obtain ⟨ρ₀, hρ₀, hKρ₀, hr⟩ := ringGood h
  set K := K c x f with hK
  set r := Real.exp (-s x)
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith [h.pos])
  set V := kfun κ (s x) '' ann r with hV
  have hKc : IsClosed K := (isCompact_K c x f).isClosed
  have hρ : max ρ₀ 0 < 1 := max_lt hρ₀ one_pos
  obtain ⟨s1, s2⟩ := image_spec hKc hρ (le_max_right _ _) (fun p hp => (hKρ₀ p hp).trans (le_max_left _ _)) hr1 hr
  have hVo : IsOpen V := isOpen_image_of_injOn (isOpen_ann r) hr.holo hr.inj (isOpen_ann r) Subset.rfl
  set A : Set ℂ := (ball 0 1 \ K) \ closure V with hA
  have hAo : IsOpen A := (isOpen_ball.sdiff hKc).sdiff isClosed_closure
  have hAb : A ⊆ ball 0 1 := fun w hw => hw.1.1
  have hmA : ∀ w : ℂ, w ∈ ball (0 : ℂ) 1 → w ∉ K → w ∉ V → w ∈ A := fun w h1 h2 h3 => ⟨⟨h1, h2⟩, fun h4 => h3 (s1 ⟨h4, h1, h2⟩)⟩
  have hAn : ∀ w ∈ A, ‖w‖ ≤ max ρ₀ 0 := fun w hw => by
    by_contra hn
    exact hw.2 (subset_closure (s2 ⟨not_le.1 hn, mem_ball_zero_iff.1 (hAb hw)⟩))
  have hclA : closure A ⊆ Vᶜ ∩ {w | ‖w‖ ≤ max ρ₀ 0} := closure_minimal
    (fun w hw => ⟨fun h => hw.2 (subset_closure h), hAn w hw⟩) (hVo.isClosed_compl.inter (isClosed_le continuous_norm continuous_const))
  have hWo := open_image hp hf hAo hAb
  have hzc : f (clamp z) ∉ (c x).trace := connectedComponentIn_subset _ _ hzU
  have hzK : z ∉ K := fun h => hzc h.2
  have hpU : pole ∈ connectedComponentIn (c x).traceᶜ pole := by
    by_contra hn
    rw [connectedComponentIn_eq_empty fun h => hn (mem_connectedComponentIn h)] at hzU
    exact hzU
  have hsub : connectedComponentIn (c x).traceᶜ pole ⊆ (fun z => f (clamp z)) '' A := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hWo ⟨_, hzU, z, hmA z hz hzK hzV, rfl⟩ ?_
    rintro y ⟨hy, hyU⟩
    obtain ⟨w, hw, rfl⟩ := closure_image hAb hy
    obtain ⟨h1, h2⟩ := hclA hw
    have hw1 : (w : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (lt_of_le_of_lt h2 hρ)
    refine ⟨w, hmA w hw1 (fun h3 => ?_) h1, congrArg f (clamp_coe w)⟩
    have h4 := h3.2
    rw [clamp_coe] at h4
    exact connectedComponentIn_subset _ _ hyU h4
  obtain ⟨w, hw, h1⟩ := hsub hpU
  have h1 : f (clamp w) = pole := h1
  refine hf.miss (clamp w) ?_ (h1 ▸ hp)
  rw [clamp_of_mem (ball_subset_closedBall (hAb hw))]
  exact mem_ball_zero_iff.1 (hAb hw)

/-- Two nested third curves with one modulus: the longer one adds nothing in the unbounded component off the shorter one. -/
theorem no_new {x' : X} {κ' : Code} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) (h : AnnGood c s x f κ) (h' : AnnGood c s x' f κ')
    (hs : s x' = s x) (hc : (c x).trace ⊆ (c x').trace) (h0 : pt 0 ∈ (c x').trace) :
    connectedComponentIn (c x).traceᶜ pole ⊆ (c x').traceᶜ := by
  intro y hy hy'
  have h1 := trace_in hp hf h0 h'.apart hy'
  rw [region_eq hp hf] at h1
  obtain ⟨z, hz, rfl⟩ := h1
  have hz1 := ball_subset_closedBall hz
  obtain ⟨ρ, hρ, hKρ, hr⟩ := ringGood h
  obtain ⟨ρ', hρ', hKρ', hr'⟩ := ringGood h'
  rw [hs] at hr'
  have hd := nested_image h.pos (isCompact_K c x f).isClosed hρ hKρ (isCompact_K c x' f).isClosed hρ' hKρ'
    (fun w hw => ⟨hw.1, hc hw.2⟩) hr hr'
  exact comp_off hp hf h hz (fun h2 => Set.disjoint_left.1 hd h2 ⟨hz1, hy'⟩) hy

end

/-- **At most one stub on a generated ray has a coded ring map of a given modulus.** -/
theorem one_time {J J' : AnnularCut} {f f' : Maps} {κ κ' : Code} (h : (J, f, κ) ∈ CutGraph) (h' : (J', f', κ') ∈ CutGraph)
    (ho : J'.outer = J.outer) (hm : J'.modulus = J.modulus) {e : PlaneRay} (he : e.generated) {T T' : ℝ}
    (h1 : J.stub = e.prefixTo T) (h2 : J'.stub = e.prefixTo T') : T = T' := by
  wlog hT : T ≤ T' generalizing J J' f f' κ κ' T T'
  · exact (this h' h ho.symm hm.symm h2 h1 (le_of_not_ge hT)).symm
  obtain ⟨o, S, t, m, d, F⟩ := J
  obtain ⟨o', S', t', m', d', F'⟩ := J'
  simp only at ho hm h1 h2
  subst ho hm h1 h2
  obtain ⟨hp, hf, hκ⟩ := h
  obtain ⟨-, hf', hκ'⟩ := h'
  obtain rfl : f = f' := diskGood_unique hp hf ⟨hf'.zero, hf'.miss, hf'.edge, hf'.inj, hf'.holo, hf'.deriv⟩
  have hmono : e.trace T ⊆ e.trace T' := insert_subset_insert (image_mono (Iic_subset_Iic.2 hT))
  have hsub := no_new hp hf hκ hκ' rfl
    (by show (e.prefixTo T).trace ⊆ (e.prefixTo T').trace
        rw [N27_1.PrefixState.trace_prefixTo he, N27_1.PrefixState.trace_prefixTo he]; exact image_mono hmono)
    (by show pt 0 ∈ (e.prefixTo T').trace
        rw [N27_1.PrefixState.trace_prefixTo he]; exact ⟨0, mem_insert _ _, rfl⟩)
  change connectedComponentIn (e.prefixTo T).traceᶜ pole ⊆ (e.prefixTo T').traceᶜ at hsub
  rw [N27_1.PrefixState.trace_prefixTo he, N27_1.PrefixState.trace_prefixTo he] at hsub
  have hpole : pole ∈ connectedComponentIn (pt '' e.trace T)ᶜ pole := mem_connectedComponentIn fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz
  have hdom : unboundedComp (e.trace T) = unboundedComp (e.trace T') :=
    Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn hpole hsub) (N21_3.unboundedComp_anti hmono)
  have r1 := ((he T).2.2.2 T le_rfl).2.1.1
  have r2 := ((he T').2.2.2 T' le_rfl).2.1.1
  unfold reciprocalDisk at r2
  rw [← hdom] at r2
  exact N26_1.reciprocalDisk_time_unique (mem_insert 0 _) r1 r2

end IGBlueprint.Lib.N79_1CmnStp
