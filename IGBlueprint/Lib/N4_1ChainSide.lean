import IGBlueprint.Lib.N4_1ChainGeo

/-!
# Two launches form a `Duo`

For the image chain (`N4_1Chain`): `side` (the picture of one launch) and `duo` (the transition map between the pictures
of two launches of the same nest).
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology
open scoped ComplexConjugate
open InteractingSLE (fillH)
open QuantumZipper (H)
open IGBlueprint.Lib.N4_1
open IGBlueprint.Lib.N4_1Parts (Outside)

namespace IGBlueprint.Lib.N4_1Chain

section One

variable {N : Nest} (hN : N.valid) {T : Launch} (hT : T.valid N)
include hN hT

theorem isCompact_cor : IsCompact (cor N T) :=
  (isCompact_clos hN.1).image_of_continuousOn ((continuousOn_coord hT).mono (clos_inner_sub hN))

theorem isCompact_all : IsCompact (localCoord T.embed '' clos N.outer) :=
  (isCompact_clos hN.2.2.1).image_of_continuousOn (continuousOn_coord hT)

omit hT in
theorem cor_sub_dom : cor N T ⊆ dom N T := image_mono (clos_inner_base hN)

/-- Real points of the image of the closed inner cap. -/
theorem real_of_cor {z : ℂ} (hz : z ∈ clos N.inner) (h0 : (localCoord T.embed z).im = 0) :
    ∃ x ∈ N.inner.flat, z = x ∧ localCoord T.embed z = (T.wall x : ℂ) := by
  obtain ⟨x, _, rfl, h⟩ := real_of_coord hT (clos_inner_base hN hz) h0
  exact ⟨x, (mem_clos_iff hN.1).1 hz, rfl, h⟩

omit hT in
theorem inner_flat_sub {x : ℝ} (hx : x ∈ N.inner.flat) : x ∈ N.middle.flat :=
  ⟨hN.2.2.2.1.1.le.trans hx.1, hx.2.trans hN.2.2.2.1.2.1.le⟩

theorem full_cor : fillH (cor N T) = cor N T ∩ H := by
  have h0 : ∀ z ∈ cor N T, 0 ≤ z.im := by
    rintro _ ⟨z, hz, rfl⟩
    rcases clos_inner_base hN hz with h | ⟨x, hx, rfl⟩
    · exact (coord_im_pos hT h).le
    · rw [coord_real hT (Ioo_subset_Icc_self hx), Complex.ofReal_im]
  refine fillH_eq_inter (isCompact_cor hN hT) h0 ?_ (isPreconnected_compl_image hN hT)
  have e : {z ∈ cor N T | z.im = 0} = localCoord T.embed '' (Complex.ofReal '' N.inner.flat) := by
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      obtain ⟨x, hx, rfl, -⟩ := real_of_cor hN hT hw hz
      exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨⟨x, flat_sub_clos hN.1 ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rw [coord_real hT (Ioo_subset_Icc_self (middle_flat_sub hN (inner_flat_sub hN hx))), Complex.ofReal_im]
  rw [e]
  refine (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).image _ ?_
  exact (continuousOn_coord hT).mono ((flat_sub_clos hN.1).trans (clos_inner_sub hN))

/-- **The picture of one launch.** -/
theorem side {l r : ℝ} (ho : Outside N l r) :
    Side (dom N T) (cor N T) (T.wall N.outer.l) (T.wall l) (T.wall r) (T.wall N.outer.r) := by
  have hmono : StrictMonoOn T.wall N.outer.flat := hT.2.2.2.2.2.2.2.2.1
  have hO := hN.2.2.1
  have hlr : N.outer.l < N.outer.r := hO.1.trans hO.2.1
  have hle : N.outer.l ∈ N.outer.flat := left_mem_Icc.2 hlr.le
  have hre : N.outer.r ∈ N.outer.flat := right_mem_Icc.2 hlr.le
  have hM := hN.2.1
  have hmlr : N.middle.l < N.middle.r := hM.1.trans hM.2.1
  have hli : l ∈ Ioo N.outer.l N.outer.r :=
    ⟨ho.1.1, ho.1.2.trans (hmlr.trans (middle_flat_sub hN (right_mem_Icc.2 hmlr.le)).2)⟩
  have hri : r ∈ Ioo N.outer.l N.outer.r :=
    ⟨((middle_flat_sub hN (left_mem_Icc.2 hmlr.le)).1.trans hmlr).trans ho.2.1, ho.2.2⟩
  have hl := Ioo_subset_Icc_self hli
  have hr := Ioo_subset_Icc_self hri
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ dom N T → ∃ y ∈ Ioo N.outer.l N.outer.r, x = T.wall y := by
    rintro x ⟨z, hz, hzx⟩
    obtain ⟨y, hy, -, h⟩ := real_of_coord hT hz (by rw [hzx, Complex.ofReal_im])
    exact ⟨y, hy, Complex.ofReal_injective (hzx.symm.trans h)⟩
  refine
    { nonneg := ?_, rel := ?_, mem := ?_, real := ?_
      bdd := (isCompact_all hN hT).isBounded.subset (image_mono (base_sub_clos hN))
      comp := isCompact_cor hN hT, sub := cor_sub_dom hN, flat := ?_
      conn := (isPreconnected_clos_inner hN).image _ ((continuousOn_coord hT).mono (clos_inner_sub hN))
      zero := ⟨0, zero_mem_inner hN, coord_zero hT (clos_inner_sub hN (zero_mem_inner hN))⟩
      full := full_cor hN hT
      pL := hmono hle hl hli.1, Rq := hmono hr hre hri.2 }
  · rintro _ ⟨z, h | ⟨x, hx, rfl⟩, rfl⟩
    · exact (coord_im_pos hT h).le
    · rw [coord_real hT (Ioo_subset_Icc_self hx), Complex.ofReal_im]
  · rintro _ ⟨z, h | ⟨x, hx, rfl⟩, rfl⟩
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_coord_image hT) _ (mem_image_of_mem (localCoord T.embed) h)
      exact ⟨ε, hε, fun w hw _ => image_mono subset_union_left (hb hw)⟩
    · rw [coord_real hT (Ioo_subset_Icc_self hx)]
      exact base_nhd_outer hN hT hx
  · intro x h1 h2
    have hc : ContinuousOn T.wall (Icc N.outer.l N.outer.r) := by
      have h3 : ContinuousOn (fun x : ℝ => (localCoord T.embed x).re) (Icc N.outer.l N.outer.r) :=
        Complex.continuous_re.comp_continuousOn ((continuousOn_coord hT).comp Complex.continuous_ofReal.continuousOn
          fun x hx => flat_sub_clos hO ⟨x, hx, rfl⟩)
      exact h3
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Ioo hlr.le hc ⟨h1, h2⟩
    exact ⟨y, Or.inr ⟨y, hy, rfl⟩, coord_real hT (Ioo_subset_Icc_self hy)⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hreal x hx
    exact ⟨hmono hle (Ioo_subset_Icc_self hy) hy.1, hmono (Ioo_subset_Icc_self hy) hre hy.2⟩
  · rintro x ⟨z, hz, hzx⟩
    obtain ⟨y, hy, -, h⟩ := real_of_cor hN hT hz (by rw [hzx, Complex.ofReal_im])
    have hym := inner_flat_sub hN hy
    have hyo := Ioo_subset_Icc_self (middle_flat_sub hN hym)
    have : x = T.wall y := Complex.ofReal_injective (hzx.symm.trans h)
    rw [this]
    exact ⟨hmono hl hyo (ho.1.2.trans_le hym.1), hmono hyo hr (hym.2.trans_lt ho.2.1)⟩

/-- The start of the path is a limit of points of the core above the real line. -/
theorem zero_mem_closure_cor : (0 : ℂ) ∈ closure (cor N T ∩ H) := by
  have h0 := zero_mem_inner hN
  have h1 : (0 : ℂ) ∈ closure (points N.inner.inside) := by
    have h2 := OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image (points N.inner.inside)
    rw [h2]; exact h0
  have hc : ContinuousWithinAt (localCoord T.embed) (points N.inner.inside) 0 :=
    ((continuousOn_coord hT) 0 (clos_inner_sub hN h0)).mono ((points_sub_clos _).trans (clos_inner_sub hN))
  have := hc.mem_closure h1 (t := cor N T ∩ H) fun z hz =>
    ⟨⟨z, points_sub_clos _ hz, rfl⟩, coord_im_pos hT (inner_subset_outer hN hz)⟩
  rwa [coord_zero hT (clos_inner_sub hN h0)] at this

end One

/-- The inverse of an injective continuous map on a compact set is continuous on the image. -/
theorem continuousOn_invFunOn {e : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (he : ContinuousOn e K) (hi : InjOn e K) :
    ContinuousOn (Function.invFunOn e K) (e '' K) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨e '' (t ∩ K),
    ((hK.inter_left ht).image_of_continuousOn (he.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, ⟨x, hx, rfl⟩⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx] at hy
    exact ⟨⟨x, ⟨hy, hx⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
  · rintro ⟨⟨x, ⟨hxt, hx⟩, rfl⟩, -⟩
    refine ⟨?_, ⟨x, hx, rfl⟩⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx]
    exact hxt

/-- The transition map between the pictures of two launches. -/
def trans (N : Nest) (A B : Launch) (z : ℂ) : ℂ :=
  localCoord B.embed (Function.invFunOn (localCoord A.embed) (clos N.outer) z)

section Two

variable {N : Nest} (hN : N.valid) {A B : Launch} (hA : A.valid N) (hB : B.valid N)

include hA in
theorem trans_coord {z : ℂ} (hz : z ∈ clos N.outer) :
    trans N A B (localCoord A.embed z) = localCoord B.embed z := by
  rw [trans, (injOn_coord hA).leftInvOn_invFunOn hz]

include hN hA hB

theorem continuousOn_trans : ContinuousOn (trans N A B) (dom N A) := by
  refine (continuousOn_coord hB).comp ((continuousOn_invFunOn (isCompact_clos hN.2.2.1) (continuousOn_coord hA)
    (injOn_coord hA)).mono (image_mono (base_sub_clos hN))) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [(injOn_coord hA).leftInvOn_invFunOn (base_sub_clos hN hz)]
  exact base_sub_clos hN hz

omit hN hB in
theorem dom_inter_H : dom N A ∩ H = localCoord A.embed '' points N.outer.inside := by
  ext z
  constructor
  · rintro ⟨⟨w, h | ⟨x, hx, rfl⟩, rfl⟩, hz⟩
    · exact ⟨w, h, rfl⟩
    · rw [coord_real hA (Ioo_subset_Icc_self hx)] at hz
      exact absurd (show (0 : ℝ) < _ from hz) (by rw [Complex.ofReal_im]; exact lt_irrefl 0)
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, Or.inl hw, rfl⟩, coord_im_pos hA hw⟩

omit hN in
theorem differentiableOn_trans : DifferentiableOn ℂ (trans N A B) (dom N A ∩ H) := by
  rw [dom_inter_H hA]
  have hU : IsOpen (points N.outer.inside) := N.outer.inside.2
  have hd := hA.2.2.2.2.2.2.1
  have hi := injOn_localCoord hA
  rintro _ ⟨z, hz, rfl⟩
  have h1 : DifferentiableAt ℂ (Function.invFunOn (localCoord A.embed) (points N.outer.inside))
      (localCoord A.embed z) := (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn hU hd hi hz).differentiableAt
  have h2 : DifferentiableAt ℂ (localCoord B.embed)
      (Function.invFunOn (localCoord A.embed) (points N.outer.inside) (localCoord A.embed z)) := by
    rw [hi.leftInvOn_invFunOn hz]
    exact hB.2.2.2.2.2.2.1.differentiableAt (hU.mem_nhds hz)
  refine (h2.comp _ h1).differentiableWithinAt.congr ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    rw [trans_coord hA (points_sub_clos _ hw), Function.comp_apply, hi.leftInvOn_invFunOn hw]
  · rw [trans_coord hA (points_sub_clos _ hz), Function.comp_apply, hi.leftInvOn_invFunOn hz]

/-- **Two launches of the same nest form a `Duo`.** -/
theorem duo {l r : ℝ} (ho : Outside N l r) :
    Duo (dom N A) (cor N A) (A.wall N.outer.l) (A.wall l) (A.wall r) (A.wall N.outer.r)
      (dom N B) (cor N B) (B.wall N.outer.l) (B.wall l) (B.wall r) (B.wall N.outer.r) (trans N A B) (trans N B A) := by
  have hM := hN.2.1
  have hmlr : N.middle.l < N.middle.r := hM.1.trans hM.2.1
  have hl : l ∈ Ioo N.outer.l N.outer.r :=
    ⟨ho.1.1, ho.1.2.trans (hmlr.trans (middle_flat_sub hN (right_mem_Icc.2 hmlr.le)).2)⟩
  have hr : r ∈ Ioo N.outer.l N.outer.r :=
    ⟨((middle_flat_sub hN (left_mem_Icc.2 hmlr.le)).1.trans hmlr).trans ho.2.1, ho.2.2⟩
  have hbase := base_sub_clos hN
  have hreal : ∀ {T : Launch}, T.valid N → ∀ z ∈ base N, (localCoord T.embed z).im = 0 ↔ z.im = 0 := fun hT z hz => by
    rcases hz with h | ⟨x, hx, rfl⟩
    · exact iff_of_false (coord_im_pos hT h).ne' (im_pos_of_mem hN.2.2.1 h).ne'
    · rw [coord_real hT (Ioo_subset_Icc_self hx)]; simp
  have hcore : ∀ {T : Launch}, T.valid N → ∀ z ∈ base N, localCoord T.embed z ∈ cor N T ↔ z ∈ clos N.inner :=
    fun hT z hz => (injOn_coord hT).mem_image_iff (clos_inner_sub hN) (hbase hz)
  have hwall : ∀ x ∈ Ioo N.outer.l N.outer.r, trans N A B (A.wall x) = B.wall x := fun x hx => by
    have hx' := Ioo_subset_Icc_self hx
    rw [← coord_real hA hx', ← coord_real hB hx', trans_coord hA (flat_sub_clos hN.2.2.1 ⟨x, hx', rfl⟩)]
  exact
    { A := side hN hA ho
      B := side hN hB ho
      maps := by
        rintro _ ⟨z, hz, rfl⟩
        rw [trans_coord hA (hbase hz)]; exact ⟨z, hz, rfl⟩
      maps' := by
        rintro _ ⟨z, hz, rfl⟩
        rw [trans_coord hB (hbase hz)]; exact ⟨z, hz, rfl⟩
      left := by
        rintro _ ⟨z, hz, rfl⟩
        rw [trans_coord hA (hbase hz), trans_coord hB (hbase hz)]
      right := by
        rintro _ ⟨z, hz, rfl⟩
        rw [trans_coord hB (hbase hz), trans_coord hA (hbase hz)]
      cont := continuousOn_trans hN hA hB
      cont' := continuousOn_trans hN hB hA
      diff := differentiableOn_trans hA hB
      diff' := differentiableOn_trans hB hA
      real := by
        rintro _ ⟨z, hz, rfl⟩
        rw [trans_coord hA (hbase hz), hreal hA z hz, hreal hB z hz]
      core := by
        rintro _ ⟨z, hz, rfl⟩
        rw [trans_coord hA (hbase hz), hcore hA z hz, hcore hB z hz]
      atL := hwall l hl
      atR := hwall r hr
      atZero := by
        have h0 := clos_inner_sub hN (zero_mem_inner hN)
        have h1 := trans_coord (B := B) hA h0
        rwa [coord_zero hA h0, coord_zero hB h0] at h1 }

end Two

end IGBlueprint.Lib.N4_1Chain
