import IGBlueprint.Lib.N63_6FinDefs
import IGBlueprint.Lib.N4_5U
import IGBlueprint.Lib.N4_1Refl
import IGBlueprint.Lib.N27_6FinSec
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N5_4Mirror

/-!
# Node 63.6: the window

`Win E G`: the reflected chart of a window. `exists_win`: every valid shared end has one. `room_open`: the image of the observed
region is relatively open in the closed half-plane. `Rm`: what is used about the observed region.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib

/-- The reflected chart of a window. -/
structure Win (E : SharedEnd) (G : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ G (ball 0 2)
  inj : InjOn G (ball 0 2)
  eq : ∀ z ∈ ball (0:ℂ) 2, 0 ≤ z.im → E.f (pt z) = pt (G z)
  up : ∀ z ∈ ball (0:ℂ) 2, 0 < z.im → 0 < (G z).im
  re : ∀ z ∈ ball (0:ℂ) 2, z.im = 0 → (G z).im = 0
  cj : ∀ z ∈ ball (0:ℂ) 2, G (conj z) = conj (G z)

theorem Win.dn {E : SharedEnd} {G : ℂ → ℂ} (h : Win E G) {z : ℂ} (hz : z ∈ ball (0:ℂ) 2) (hi : z.im < 0) : (G z).im < 0 := by
  have h1 : conj z ∈ ball (0:ℂ) 2 := by rw [mem_ball_zero_iff, norm_conj]; exact mem_ball_zero_iff.1 hz
  have h2 := h.up _ h1 (by rw [conj_im]; linarith)
  rw [h.cj z hz, conj_im] at h2
  linarith

theorem mem_base {z : ℂ} (h : 0 ≤ z.im) (hz : z ∈ ball (0:ℂ) 2) : pt z ∈ EndChart.base 2 :=
  ⟨z, N27_6Fin.mem_clHalf h (mem_ball_zero_iff.1 hz), rfl⟩

theorem base_sub : EndChart.base 2 ⊆ closure half := by
  rintro _ ⟨z, hz, rfl⟩
  exact N1_1.pt_mem_cl (N27_6Fin.clHalf_sub hz).1

theorem base_compact : IsCompact (EndChart.base 2) := by
  have h : IsCompact (closure (halfDisk 2)) :=
    isCompact_of_isClosed_isBounded isClosed_closure ((isBounded_ball.subset inter_subset_right).closure)
  exact h.image OnePoint.continuous_coe

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem cap_points (r : ℝ) : points (hCap r) = halfDisk r :=
  (QuantumZipper.isOpen_H.inter isOpen_ball).interior_eq

theorem exists_win {E : SharedEnd} (h : E.valid) : ∃ G, Win E G := by
  obtain ⟨hc, hi, hd, hm, -, -, hr, -⟩ := h
  have e0 : ∀ z : ℂ, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun z hz => Complex.ext rfl (by simp [hz])
  have hreal : ∀ z ∈ ball (0:ℂ) 2, z.im = 0 → ∃ y : ℝ, E.f (pt z) = realPt y := fun z hz h0 => by
    have h1 : z.re ∈ Ioo (-2:ℝ) 2 := abs_lt.1 ((abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))
    obtain ⟨y, hy⟩ := (hr _ h1).1
    exact ⟨y, by rw [hy]; exact congrArg (fun w => E.f (pt w)) (e0 z h0)⟩
  have hhalf : ∀ z ∈ ball (0:ℂ) 2, 0 < z.im → ∃ y : ℂ, 0 < y.im ∧ E.f (pt z) = pt y := fun z hz h0 => by
    obtain ⟨y, hy, he⟩ := hm (show pt z ∈ onSphere (hCap 2) from ⟨z, by rw [cap_points]; exact ⟨h0, hz⟩, rfl⟩)
    exact ⟨y, hy, he.symm⟩
  have hfin : ∀ z ∈ ball (0:ℂ) 2, 0 ≤ z.im → E.f (pt z) = pt (localCoord E.f z) := fun z hz h0 => by
    rcases h0.eq_or_lt with h1 | h1
    · obtain ⟨y, hy⟩ := hreal z hz h1.symm
      show _ = pt (value (E.f (pt z)))
      rw [hy]; rfl
    · obtain ⟨y, -, hy⟩ := hhalf z hz h1
      show _ = pt (value (E.f (pt z)))
      rw [hy]; rfl
  have hset : QuantumZipper.H ∩ ball (0:ℂ) 2 = halfDisk 2 := rfl
  have hcc : ContinuousOn (localCoord E.f) (QuantumZipper.Hbar ∩ ball 0 2) := by
    have h1 : ContinuousOn (E.f ∘ pt) (QuantumZipper.Hbar ∩ ball 0 2) :=
      hc.comp OnePoint.continuous_coe.continuousOn fun z hz => mem_base hz.1 hz.2
    intro z hz
    have h2 := h1 z hz
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.continuousWithinAt_iff]
    refine ContinuousWithinAt.congr h2 (fun w hw => (hfin w hw.2 hw.1).symm) (hfin z hz.2 hz.1).symm
  have hii : InjOn (localCoord E.f) (QuantumZipper.Hbar ∩ ball 0 2) := fun z hz w hw e => by
    have h1 := (hfin z hz.2 hz.1).trans ((congrArg pt e).trans (hfin w hw.2 hw.1).symm)
    exact OnePoint.coe_injective (hi (mem_base hz.1 hz.2) (mem_base hw.1 hw.2) h1)
  have hup : ∀ z ∈ ball (0:ℂ) 2, 0 < z.im → 0 < (localCoord E.f z).im := fun z hz h0 => by
    obtain ⟨y, h1, h2⟩ := hhalf z hz h0
    show 0 < (value (E.f (pt z))).im
    rw [h2]; exact h1
  have hre : ∀ z ∈ ball (0:ℂ) 2, z.im = 0 → (localCoord E.f z).im = 0 := fun z hz h0 => by
    obtain ⟨y, h2⟩ := hreal z hz h0
    show (value (E.f (pt z))).im = 0
    rw [h2]; exact ofReal_im y
  have z0 : ((0:ℝ):ℂ) = 0 := ofReal_zero
  obtain ⟨g, g1, g2, g3⟩ := N4_1.reflection_conj (localCoord E.f) 0 2 two_pos
    (hcc.mono fun z hz => ⟨hz.2, by rw [← z0]; exact hz.1⟩) (hd.mono fun z hz => ⟨hz.2, by rw [← z0]; exact hz.1⟩)
    (fun z hz => hre z (by rwa [z0] at hz))
  have hii' : InjOn (localCoord E.f) (ball ((0:ℝ):ℂ) 2 ∩ {z | 0 ≤ z.im}) := hii.mono (by
    rw [z0]; intro z hz; exact ⟨hz.2, hz.1⟩)
  have g4 := N4_1.injOn_reflection (f := localCoord E.f) (g := g) (x := 0) (δ := 2) (fun z hz => hup z (by rwa [z0] at hz))
    (fun z hz => hre z (by rwa [z0] at hz)) hii' g2 g3
  rw [z0] at g1 g2 g3 g4
  refine ⟨g, g1, g4, fun z hz h0 => by rw [g2 z hz h0]; exact hfin z hz h0, fun z hz h0 => by rw [g2 z hz h0.le]; exact hup z hz h0,
    fun z hz h0 => by rw [g2 z hz h0.ge]; exact hre z hz h0, fun z hz => ?_⟩
  have hz' : conj z ∈ ball (0:ℂ) 2 := by rw [mem_ball_zero_iff, norm_conj]; exact mem_ball_zero_iff.1 hz
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [g3 z hz h, conj_conj, g2 _ hz' (by rw [conj_im]; linarith)]
  · have : conj z = z := conj_eq_iff_im.2 h
    rw [this]
    exact (conj_eq_iff_im.2 (by rw [g2 z hz h.ge]; exact hre z hz h)).symm
  · rw [g3 _ hz' (by rw [conj_im]; linarith), conj_conj, g2 z hz h.le]

theorem cont_toRight (s : Side) : Continuous s.toRight := by
  cases s
  · exact N3_2.continuous_mirror
  · exact continuous_id

theorem toRight_half (s : Side) (x : Sph) : s.toRight x ∈ half ↔ x ∈ half := by
  cases s
  · exact N5_4.mirror_mem_half_iff x
  · exact Iff.rfl

theorem toRight_cl (s : Side) {x : Sph} (h : x ∈ closure half) : s.toRight x ∈ closure half :=
  (map_mem_closure (cont_toRight s) h fun y hy => (toRight_half s y).2 hy)

theorem place_cl {E : SharedEnd} (h : E.valid) {x : Sph} (hx : x ∈ EndChart.base 2) : E.place x ∈ closure half := by
  refine toRight_cl _ ?_
  have h1 : ContinuousOn E.f (closure (onSphere (hCap 2))) := by
    refine h.1.mono ?_
    have : onSphere (hCap 2) ⊆ EndChart.base 2 := by
      rintro _ ⟨z, hz, rfl⟩; rw [cap_points] at hz; exact ⟨z, subset_closure hz, rfl⟩
    exact closure_minimal this base_compact.isClosed
  obtain ⟨z, hz, rfl⟩ := hx
  have h2 : pt z ∈ closure (onSphere (hCap 2)) := by
    rw [onSphere, cap_points]
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩
  exact MapsTo.closure_of_continuousOn (fun y hy => h.2.2.2.1 hy) h1 h2

/-- What is used about the observed region. -/
structure Rm (E : SharedEnd) (O : Region) : Prop where
  val : E.valid
  opn : ∃ W : Set Sph, IsOpen W ∧ E.room O = W ∩ closure half
  cts : ContinuousOn E.place (EndChart.base 2)
  inj : InjOn E.place (EndChart.base 2)

theorem rm_of {E : SharedEnd} (h : E.valid) {O : Region} (hO : IsOpen O)
    (hb : O ∩ closure half ⊆ pt '' ball (0:ℂ) 2) : Rm E O := by
  have hc : ContinuousOn E.place (EndChart.base 2) := (cont_toRight _).comp_continuousOn h.1
  have hi : InjOn E.place (EndChart.base 2) := fun x hx y hy e => by
    have h1 := congrArg E.ori.toRight e
    refine h.2.1 hx hy ?_
    have h2 : ∀ x, E.ori.toRight (E.place x) = E.f x := fun x => N1_1.toRight_invol E.ori _
    rwa [h2, h2] at h1
  refine ⟨h, ?_, hc, hi⟩
  obtain ⟨G, w⟩ := exists_win h
  let V : Set ℂ := ball 0 2 ∩ pt ⁻¹' O
  have hV : IsOpen V := isOpen_ball.inter (hO.preimage OnePoint.continuous_coe)
  have hG : IsOpen (G '' V) := SmallGammaGeodesics.CC.isOpen_image_conf hV (w.hol.mono inter_subset_left) (w.inj.mono inter_subset_left)
  refine ⟨E.ori.toRight ⁻¹' (pt '' (G '' V)), (OnePoint.isOpenEmbedding_coe.isOpenMap _ hG).preimage (cont_toRight _), ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨hxO, hx⟩, rfl⟩
    refine ⟨?_, place_cl h hx⟩
    obtain ⟨u, hu, rfl⟩ := hb ⟨hxO, base_sub hx⟩
    have h0 : 0 ≤ u.im := by
      obtain ⟨v, hv, e⟩ := hx
      rw [← OnePoint.coe_injective e]; exact (N27_6Fin.clHalf_sub hv).1
    show E.ori.toRight (E.ori.toRight (E.f (pt u))) ∈ pt '' (G '' V)
    rw [N1_1.toRight_invol, w.eq u hu h0]
    exact ⟨_, ⟨u, ⟨hu, hxO⟩, rfl⟩, rfl⟩
  · rintro ⟨⟨_, ⟨u, ⟨hu, huO⟩, rfl⟩, e⟩, hy⟩
    have h1 : pt (G u) ∈ closure half := by rw [e]; exact toRight_cl _ hy
    have h2 : 0 ≤ u.im := by
      by_contra hn
      exact absurd (N6_3Fin.closure_half_coe h1) (not_le.2 (w.dn hu (not_le.1 hn)))
    refine ⟨pt u, ⟨huO, mem_base h2 hu⟩, ?_⟩
    show E.ori.toRight (E.f (pt u)) = y
    rw [w.eq u hu h2, e, N1_1.toRight_invol]

namespace Rm

variable {E : SharedEnd} {O : Region} (h : Rm E O)
include h

theorem sub : E.room O ⊆ closure half := by
  obtain ⟨W, -, e⟩ := h.opn; rw [e]; exact inter_subset_right

omit h in
theorem sub_img : E.room O ⊆ E.place '' EndChart.base 2 := image_mono inter_subset_right

theorem img_compact : IsCompact (E.place '' EndChart.base 2) := base_compact.image_of_continuousOn h.cts

theorem closed : IsClosed (closure half \ E.room O) := by
  obtain ⟨W, hW, e⟩ := h.opn
  have : closure half \ E.room O = closure half ∩ Wᶜ := by rw [e]; ext x; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]; tauto
  rw [this]; exact isClosed_closure.inter hW.isClosed_compl

theorem inv_cont : ContinuousOn E.inv (E.place '' EndChart.base 2) := N14_1.continuousOn_inverseOn base_compact h.cts h.inj

theorem inv_place {x : Sph} (hx : x ∈ EndChart.base 2) : E.inv (E.place x) = x := N6_4Fin.inverseOn_eq h.inj hx

end Rm

theorem Comp_rm {E E' : SharedEnd} {O : Region} {a b : Arrival} (h : Comp E E' O a b) : Rm E O ∧ Rm E' O := by
  obtain ⟨h1, h2, -, h3, h4, -⟩ := h
  have h5 : O ∩ closure half ⊆ pt '' ball (0:ℂ) 2 := (inter_subset_inter_left _ subset_closure).trans h4
  exact ⟨rm_of h1 h3 h5, rm_of h2 h3 h5⟩

end IGBlueprint.Lib.N63_6Fin
