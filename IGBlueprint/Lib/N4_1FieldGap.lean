import IGBlueprint.Lib.N4_1FieldMean
import IGBlueprint.Lib.N4_1FieldEdge
import IGBlueprint.Lib.N4_1FieldDecomp

/-! # Node 4.1, fact 7: the gap of the active means vanishes at the boundary near the middle cap

`act N A a S`: the points of the outer cap whose image is not swallowed. The gap tends to zero there at
the swallowed points and at the real points near the closed middle flat, the two corners of the middle
cap included (`Two.exists_nhd`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex TopologicalSpace
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Field

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Gap

/-- The points of the outer cap which are not swallowed. -/
def act (N : Nest) (A : Launch) (a : Stage) (S : ℝ≥0) : Set ℂ :=
  {z | z ∈ points N.outer.inside ∧ localCoord A.embed z ∉ a.toDrive.hull S}

/-- The gap of the active means without the convention on the swallowed points. -/
def gapFn (q : ℝ) (A B : Launch) (a b : Stage) (S u : ℝ≥0) (z : ℂ) : ℝ :=
  pulledMean q B b u z - pulledMean q A a S z

namespace SideAt

variable {N : Nest} {A : Launch} {l r : ℝ} {a : Stage} {S : ℝ≥0} (H : SideAt N A l r a S)

include H

theorem isOpen_hullc : IsOpen (QuantumZipper.H \ a.toDrive.hull S) :=
  QuantumZipper.FwdHolo.isOpen_compl_fwdHull H.cont S.coe_nonneg

theorem contOn : ContinuousOn (localCoord A.embed) (points N.outer.inside) :=
  H.hA.2.2.2.2.2.2.1.continuousOn

theorem isOpen_act : IsOpen (act N A a S) := by
  have h := H.contOn.isOpen_inter_preimage N.outer.inside.isOpen H.isOpen_hullc
  convert h using 1
  ext z
  exact ⟨fun hz => ⟨hz.1, (embed_pt H.hA hz.1).2, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩

theorem act_sub : act N A a S ⊆ QuantumZipper.H := fun _ hz => inside_le_hWin H.hN.2.2.1 hz.1

/-- A swallowed point of the outer cap is in the middle cap. -/
theorem mem_middle {z : ℂ} (hz : z ∈ points N.outer.inside)
    (h : localCoord A.embed z ∈ a.toDrive.hull S) : z ∈ points N.middle.inside := by
  obtain ⟨w, hw, he⟩ := H.hull_sub h
  rwa [← injOn_localCoord H.hA (middle_subset_outer H.hN hw) hz he]

/-- The height tends to zero at a swallowed point. -/
theorem height_hull {z₀ : ℂ} (hz : z₀ ∈ points N.outer.inside)
    (h : localCoord A.embed z₀ ∈ a.toDrive.hull S) :
    Tendsto (fun z => (a.toDrive.centered S (localCoord A.embed z)).im) (𝓝[act N A a S] z₀) (𝓝 0) := by
  refine (QuantumZipper.RS.tendsto_im_fwdMap_hull H.cont S.coe_nonneg (Or.inl h)).comp
    (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact (H.contOn.continuousAt (N.outer.inside.isOpen.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz' using ⟨(embed_pt H.hA hz'.1).2, hz'.2⟩

/-- The height tends to zero at a flat point. -/
theorem height_real {t : ℝ} (ht : t ∈ Ioo N.outer.l N.outer.r) :
    Tendsto (fun z => (a.toDrive.centered S (localCoord A.embed z)).im)
      (𝓝[act N A a S] (t : ℂ)) (𝓝 0) := by
  refine (QuantumZipper.RS.tendsto_im_fwdMap_hull H.cont S.coe_nonneg
    (Or.inr (Complex.ofReal_im (A.wall t)))).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact ((tendsto_local H.hN H.hA ht).mono_right nhdsWithin_le_nhds).mono_left
      (nhdsWithin_mono _ H.act_sub)
  · filter_upwards [self_mem_nhdsWithin] with z hz' using ⟨(embed_pt H.hA hz'.1).2, hz'.2⟩

/-- Near a flat point off the closed hull the half plane is not swallowed. -/
theorem nhds_act {t : ℝ} (ht : t ∈ Ioo N.outer.l N.outer.r)
    (hoff : (A.wall t : ℂ) ∉ closure (a.toDrive.hull S)) :
    𝓝[QuantumZipper.H] (t : ℂ) ≤ 𝓝[act N A a S] (t : ℂ) := by
  obtain ⟨δ, -, hδ, hup, -⟩ := flat_nhd H.hN H.hA ht
  have h1 : ∀ᶠ z in 𝓝[QuantumZipper.H] (t : ℂ), localCoord A.embed z ∉ a.toDrive.hull S :=
    ((tendsto_local H.hN H.hA ht).mono_right nhdsWithin_le_nhds).eventually
      (Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hoff)
        fun z hz h => hz (subset_closure h))
  refine tendsto_id'.1 (tendsto_nhdsWithin_iff.2 ⟨tendsto_id'.2 nhdsWithin_le_nhds, ?_⟩)
  filter_upwards [h1, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ)),
    self_mem_nhdsWithin] with z h2 h3 h4 using ⟨hup z h3 h4, h2⟩

/-- **The chart is regular at a swallowed point.** -/
theorem reg_hull {z₀ : ℂ} (hz : z₀ ∈ points N.outer.inside)
    (h : localCoord A.embed z₀ ∈ a.toDrive.hull S) :
    N4_1Field.Reg (QuantumZipper.H \ a.toDrive.hull S) (act N A a S) (localCoord A.embed) z₀ := by
  refine ⟨_, (H.contOn.continuousAt (N.outer.inside.isOpen.mem_nhds hz)).tendsto.mono_left
    nhdsWithin_le_nhds, ?_, ?_⟩
  · rintro ⟨w, hw, he⟩
    exact hw.2 (he ▸ h)
  · have hO : IsOpen (localCoord A.embed '' points N.outer.inside) :=
      QuantumZipper.CA.Koebe.isOpen_image_of_injOn N.outer.inside.isOpen H.hA.2.2.2.2.2.2.1
        (injOn_localCoord H.hA) subset_rfl N.outer.inside.isOpen
    intro hcl
    obtain ⟨w, ⟨x, hx, rfl⟩, hw⟩ := mem_closure_iff.1 hcl _ hO ⟨z₀, hz, rfl⟩
    exact hw.2 ⟨x, ⟨hx, hw.1.2⟩, rfl⟩

/-- **The chart is regular at a flat point.** -/
theorem reg_real {t : ℝ} (ht : t ∈ Ioo N.outer.l N.outer.r) :
    N4_1Field.Reg (QuantumZipper.H \ a.toDrive.hull S) (act N A a S) (localCoord A.embed) t := by
  refine ⟨(A.wall t : ℂ), ((tendsto_local H.hN H.hA ht).mono_right nhdsWithin_le_nhds).mono_left
    (nhdsWithin_mono _ H.act_sub), ?_, ?_⟩
  · rintro ⟨w, hw, he⟩
    have h1 : 0 < (localCoord A.embed w).im := (embed_pt H.hA hw.1).2
    rw [he] at h1
    simp at h1
  · obtain ⟨ε, hε, hb⟩ := half_ball_image H.hN H.hA ht one_pos
    intro hcl
    obtain ⟨w, hwb, hw⟩ := mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hε)
    obtain ⟨x, -, hx, rfl⟩ := hb w hwb hw.1.1
    exact hw.2 ⟨x, ⟨hx, hw.1.2⟩, rfl⟩

end SideAt

/-- The two sides at their last times. -/
structure Two (q : ℝ) (N : Nest) (A B : Launch) (l r : ℝ) (a b : Stage) (S u : ℝ≥0) (C : ℝ) : Prop where
  sa : SideAt N A l r a S
  sb : SideAt N B l r b u
  hull : ∀ z ∈ points N.outer.inside,
    localCoord A.embed z ∈ a.toDrive.hull S ↔ localCoord B.embed z ∈ b.toDrive.hull u
  lin : ∀ z ∈ points N.middle.inside, localCoord A.embed z ∉ a.toDrive.hull S →
    |gapFn q A B a b S u z| ≤ C * (a.toDrive.centered S (localCoord A.embed z)).im

/-- A boundary point at which the two charts are regular and the gap vanishes. -/
def Good (q : ℝ) (N : Nest) (A B : Launch) (a b : Stage) (S u : ℝ≥0) (z : ℂ) : Prop :=
  (z ∈ points N.outer.inside ∧ localCoord A.embed z ∈ a.toDrive.hull S) ∨
    ∃ t : ℝ, z = t ∧ t ∈ Ioo N.outer.l N.outer.r ∧
      Tendsto (gapFn q A B a b S u) (𝓝[act N A a S] (t : ℂ)) (𝓝 0)

namespace Two

variable {q : ℝ} {N : Nest} {A B : Launch} {l r : ℝ} {a b : Stage} {S u : ℝ≥0} {C : ℝ}
  (T : Two q N A B l r a b S u C)

include T

theorem act_eq : act N B b u = act N A a S := by
  ext z
  exact ⟨fun h => ⟨h.1, fun h' => h.2 ((T.hull z h.1).1 h')⟩,
    fun h => ⟨h.1, fun h' => h.2 ((T.hull z h.1).2 h')⟩⟩

theorem harmonic : InnerProductSpace.HarmonicOnNhd (gapFn q A B a b S u) (act N A a S) := by
  intro z hz
  have h2 := T.sb.harmonic_mean q z (show z ∈ act N B b u by rwa [T.act_eq])
  exact h2.sub (T.sa.harmonic_mean q z hz)

theorem cont_gap : ContinuousOn (gapFn q A B a b S u) (act N A a S) := fun z hz =>
  (T.harmonic z hz).1.continuousAt.continuousWithinAt

/-- Smallness of the gap from smallness of the height, near a point where the middle cap fills `act`. -/
theorem small {p : ℂ} (hm : ∀ᶠ z in 𝓝[act N A a S] p, z ∈ points N.middle.inside)
    (hh : Tendsto (fun z => (a.toDrive.centered S (localCoord A.embed z)).im) (𝓝[act N A a S] p) (𝓝 0)) :
    Tendsto (gapFn q A B a b S u) (𝓝[act N A a S] p) (𝓝 0) := by
  have h1 := hh.const_mul C
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hm, self_mem_nhdsWithin] with z h2 h3 using T.lin z h2 h3.2

theorem gap_hull {z₀ : ℂ} (hz : z₀ ∈ points N.outer.inside)
    (h : localCoord A.embed z₀ ∈ a.toDrive.hull S) :
    Tendsto (gapFn q A B a b S u) (𝓝[act N A a S] z₀) (𝓝 0) :=
  T.small (mem_nhdsWithin_of_mem_nhds (N.middle.inside.isOpen.mem_nhds (T.sa.mem_middle hz h)))
    (T.sa.height_hull hz h)

/-- The gap vanishes on the open middle flat. -/
theorem gap_flat {t : ℝ} (ht : t ∈ Ioo N.middle.l N.middle.r) :
    Tendsto (gapFn q A B a b S u) (𝓝[act N A a S] (t : ℂ)) (𝓝 0) := by
  refine T.small ?_ (T.sa.height_real (middle_flat T.sa.hN (Ioo_subset_Icc_self ht)))
  obtain ⟨ε, hε, hup, -⟩ := nhd_inside T.sa.hN.2.1 (Ioo_subset_Icc_self ht) fun h => by
    rcases realPt_edge T.sa.hN.2.1 h with h | h
    · exact ht.1.ne' h
    · exact ht.2.ne h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hε)),
    self_mem_nhdsWithin] with z h1 h2
  obtain ⟨w, hw, he⟩ := hup z h1 (T.sa.act_sub h2)
  rwa [← pt_inj he]

/-- The linear bound at the points of the edge which are not swallowed. -/
theorem edge_bound {p : ℂ} (hp : pt p ∈ N.middle.edge.trace) (hpa : p ∈ act N A a S) :
    |gapFn q A B a b S u p| ≤ C * (a.toDrive.centered S (localCoord A.embed p)).im := by
  have hcl : p ∈ closure (points N.middle.inside) := by
    have h1 : pt p ∈ closure (onSphere N.middle.inside) := by
      apply frontier_subset_closure
      rw [frontier_of_valid T.sa.hN.2.1]
      exact Or.inl hp
    have h2 := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.closure_eq_preimage_closure_image
      (points N.middle.inside)
    rw [h2]
    exact h1
  have hO := T.sa.isOpen_act.mem_nhds hpa
  have hne : (𝓝[points N.middle.inside] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Tendsto (fun z => |gapFn q A B a b S u z|) (𝓝[points N.middle.inside] p)
      (𝓝 |gapFn q A B a b S u p|) :=
    ((T.cont_gap.continuousAt hO).tendsto.mono_left nhdsWithin_le_nhds).abs
  have h2 : ContinuousAt (fun z => (a.toDrive.centered S (localCoord A.embed z)).im) p := by
    have h3 : DifferentiableAt ℂ (a.toDrive.centered S) (localCoord A.embed p) :=
      (QuantumZipper.FwdHolo.differentiableOn_fwdMap T.sa.cont S.coe_nonneg).differentiableAt
        (T.sa.isOpen_hullc.mem_nhds ⟨(embed_pt T.sa.hA hpa.1).2, hpa.2⟩)
    exact Complex.continuous_im.continuousAt.comp (h3.continuousAt.comp
      (T.sa.contOn.continuousAt (N.outer.inside.isOpen.mem_nhds hpa.1)))
  refine le_of_tendsto_of_tendsto h1 ((h2.tendsto.mono_left nhdsWithin_le_nhds).const_mul C) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with z h3 h4 using T.lin z h3 h4.2

/-- The gap is small along the edge at a corner off the hull. -/
theorem smallPath {c : ℝ} (hc : c ∈ Ioo N.outer.l N.outer.r)
    (hoff : (A.wall c : ℂ) ∉ closure (a.toDrive.hull S)) (he : EdgePath N.middle c) :
    SmallPath (gapFn q A B a b S u) c := by
  obtain ⟨L, p, θ, hL, hθ, h1, h2, h3⟩ := he
  have h4 : Tendsto p L (𝓝[act N A a S] (c : ℂ)) := h1.mono_right (T.sa.nhds_act hc hoff)
  refine ⟨L, p, θ, hL, hθ, h1, h2, ?_⟩
  have h5 := ((T.sa.height_real hc).comp h4).const_mul C
  rw [mul_zero] at h5
  refine squeeze_zero_norm' ?_ h5
  filter_upwards [h3, h4 self_mem_nhdsWithin] with v h6 h7 using T.edge_bound h6 h7

/-- **The gap vanishes at every real point near the closed middle flat.** -/
theorem gap_real {x : ℝ} (hx : x ∈ Icc N.middle.l N.middle.r) :
    ∀ᶠ t : ℝ in 𝓝 x, Tendsto (gapFn q A B a b S u) (𝓝[act N A a S] (t : ℂ)) (𝓝 0) := by
  have hO := middle_flat T.sa.hN hx
  have hlr : N.middle.l < N.middle.r := T.sa.hN.2.1.1.trans T.sa.hN.2.1.2.1
  have hcorner : ∀ {c : ℝ}, c ∈ Ioo N.outer.l N.outer.r → c ≠ 0 →
      (c ∈ Icc l N.middle.l ∨ c ∈ Icc N.middle.r r) → HasSect (gapFn q A B a b S u) c := by
    intro c hc hc0 hcl
    have h1 := T.sa.sect_mean q hc hc0 (T.sa.off hcl)
    have h2 := T.sb.sect_mean q hc hc0 (T.sb.off hcl)
    refine (h2.add (h1.affine 0 (-1))).congr (Eventually.of_forall fun z => ?_)
    simp only [gapFn]
    ring
  have hnear : ∀ {c : ℝ}, c ∈ Ioo N.outer.l N.outer.r → (A.wall c : ℂ) ∉ closure (a.toDrive.hull S) →
      ∀ᶠ t : ℝ in 𝓝 c, 𝓝[QuantumZipper.H] (t : ℂ) ≤ 𝓝[act N A a S] (t : ℂ) := by
    intro c hc hoff
    have h1 : ∀ᶠ t : ℝ in 𝓝 c, (A.wall t : ℂ) ∉ closure (a.toDrive.hull S) :=
      (Complex.continuous_ofReal.continuousAt.comp (wall_continuous T.sa.hN T.sa.hA hc)).preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hoff)
    filter_upwards [h1, isOpen_Ioo.mem_nhds hc] with t h2 h3 using T.sa.nhds_act h3 h2
  have hmono : ∀ t : ℂ, 𝓝[act N A a S] t ≤ 𝓝[QuantumZipper.H] t := fun t =>
    nhdsWithin_mono t T.sa.act_sub
  rcases hx.1.eq_or_lt with rfl | h1
  · have hcl : N.middle.l ∈ Icc l N.middle.l ∨ N.middle.l ∈ Icc N.middle.r r :=
      Or.inl ⟨T.sa.out.1.2.le, le_rfl⟩
    obtain ⟨J, k, h⟩ := hcorner hO T.sa.hN.2.1.1.ne hcl
    have h2 := h.vanish_right (T.smallPath hO (T.sa.off hcl) (edge_left T.sa.hN.2.1))
      (Eventually.frequently ?_)
    · exact h2.mono fun t ht => ht.mono_left (hmono _)
    · filter_upwards [(hnear hO (T.sa.off hcl)).filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT hlr]
        with t h3 h4 using (T.gap_flat h4).mono_left h3
  rcases hx.2.eq_or_lt with rfl | h2
  · have hcl : N.middle.r ∈ Icc l N.middle.l ∨ N.middle.r ∈ Icc N.middle.r r :=
      Or.inr ⟨le_rfl, T.sa.out.2.1.le⟩
    obtain ⟨J, k, h⟩ := hcorner hO T.sa.hN.2.1.2.1.ne' hcl
    have h2 := h.vanish_left (T.smallPath hO (T.sa.off hcl) (edge_right T.sa.hN.2.1))
      (Eventually.frequently ?_)
    · exact h2.mono fun t ht => ht.mono_left (hmono _)
    · filter_upwards [(hnear hO (T.sa.off hcl)).filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsLT hlr]
        with t h3 h4 using (T.gap_flat h4).mono_left h3
  · filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with t ht using T.gap_flat ht

/-- **All boundary points of `act` near the closed middle cap are good.** -/
theorem exists_nhd : ∃ U : Set ℂ, IsOpen U ∧ closure (points N.middle.inside) ⊆ U ∧
    ∀ z ∈ frontier (act N A a S) ∩ U, Good q N A B a b S u z := by
  have hin : ∀ z ∈ points N.outer.inside, z ∈ frontier (act N A a S) → Good q N A B a b S u z := by
    intro z hz hf
    refine Or.inl ⟨hz, ?_⟩
    by_contra h
    rw [T.sa.isOpen_act.frontier_eq] at hf
    exact hf.2 ⟨hz, h⟩
  refine ⟨interior {z | z ∈ frontier (act N A a S) → Good q N A B a b S u z}, isOpen_interior, fun p hp => ?_,
    fun z hz => interior_subset hz.2 hz.1⟩
  rw [mem_interior_iff_mem_nhds]
  rcases mem_closure_middle T.sa.hN hp with h | ⟨x, hx, rfl⟩
  · exact mem_of_superset (N.outer.inside.isOpen.mem_nhds h) hin
  · have hO := middle_flat T.sa.hN hx
    obtain ⟨δ, -, hδ, hup, -⟩ := flat_nhd T.sa.hN T.sa.hA hO
    have h1 := (Complex.continuous_re.tendsto (x : ℂ)).eventually
      ((T.gap_real hx).and (isOpen_Ioo.mem_nhds hO))
    filter_upwards [h1, isOpen_ball.mem_nhds (mem_ball_self hδ)] with z h2 h3 hf
    have h4 : 0 ≤ z.im := by
      have h5 : closure (act N A a S) ⊆ {w | 0 ≤ w.im} :=
        closure_minimal (fun w hw => (show 0 < w.im from T.sa.act_sub hw).le)
          (isClosed_le continuous_const Complex.continuous_im)
      exact h5 (frontier_subset_closure hf)
    rcases h4.eq_or_lt with h5 | h5
    · exact Or.inr ⟨z.re, Complex.ext (by simp) (by simpa using h5.symm), h2.2, h2.1⟩
    · exact hin z (hup z h3 h5) hf

theorem good_gap {z : ℂ} (h : Good q N A B a b S u z) :
    Tendsto (gapFn q A B a b S u) (𝓝[act N A a S] z) (𝓝 0) := by
  rcases h with ⟨h1, h2⟩ | ⟨t, rfl, -, h⟩
  · exact T.gap_hull h1 h2
  · exact h

theorem good_regA {z : ℂ} (h : Good q N A B a b S u z) :
    N4_1Field.Reg (QuantumZipper.H \ a.toDrive.hull S) (act N A a S) (localCoord A.embed) z := by
  rcases h with ⟨h1, h2⟩ | ⟨t, rfl, ht, -⟩
  · exact T.sa.reg_hull h1 h2
  · exact T.sa.reg_real ht

theorem good_regB {z : ℂ} (h : Good q N A B a b S u z) :
    N4_1Field.Reg (QuantumZipper.H \ b.toDrive.hull u) (act N A a S) (localCoord B.embed) z := by
  rw [← T.act_eq]
  rcases h with ⟨h1, h2⟩ | ⟨t, rfl, ht, -⟩
  · exact T.sb.reg_hull h1 ((T.hull z h1).1 h2)
  · exact T.sb.reg_real ht

end Two

end IGBlueprint.Lib.N4_1Field
