import IGBlueprint.Lib.N50_2FinCll
import IGBlueprint.Lib.N50_2FinCon
import IGBlueprint.Lib.N50_2FinSte

/-!
# Node 50.2: the late band near the target

`lam_deep`: points of the late band near `0` have large imaginary part in the logarithmic coordinate. `lens_win`: the point of the plane under
a point of a late lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (pk pk_re strictMono_squeeze abs_squeeze_lt)
open IGBlueprint.Lib.N62_7Fin (up up_ne)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N57_2Fin (wc_wp wp_up wp)

variable {d : Host} {Λ : ℂ → ℂ}

/-- Open sets with their boundary in a closed set. -/
theorem fam_closed {R : Set Sph} {A : Set (Set Sph)} (hR : IsClosed R) (ho : ∀ U ∈ A, IsOpen U) (hf : ∀ U ∈ A, closure U ⊆ U ∪ R) :
    IsClosed (R ∪ ⋃₀ A) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hxR : x ∈ Rᶜ := fun h => hx (.inl h)
  refine Filter.mem_of_superset (hR.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxR)) fun y hy => ?_
  rintro (h | ⟨U, hU, h⟩)
  · exact connectedComponentIn_subset _ _ hy h
  · refine hx (.inr ⟨U, hU, ?_⟩)
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (ho U hU) ⟨y, hy, h⟩ (fun w hw => ?_) (mem_connectedComponentIn hxR)
    exact (hf U hU hw.1).resolve_right (connectedComponentIn_subset _ _ hw.2)

theorem lateK_cpt {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {Z : Side → Set ℝ} {u w : Side → Lens → ℝ}
    {P : Side → ℝ → ℝ} (H : Wls a c T B φ S Z u w P) {V : Lens} (hV : V ∈ T) : IsCompact (H.lateK V) := by
  have h1 : IsClosed (⋃ s, (fun y => pt (N29_5Fin.lineArc (wl a c s).pos y)) '' Icc 0 (u s V)) :=
    isClosed_iUnion_of_finite fun s => (isCompact_Icc.image_of_continuousOn (OnePoint.continuous_coe.comp_continuousOn
      ((N29_5Fin.lineArc_continuousOn (H.wal s).line).mono (Icc_subset_Icc_right (H.uI hV s).2)))).isClosed
  have h2 := fam_closed (A := Lens.room '' {l ∈ T | φ V 1 ≤ φ l 0}) h1 ?_ ?_
  · rw [sUnion_image] at h2; exact h2.isCompact
  · rintro _ ⟨l, hl, rfl⟩
    have e : l.room = pt '' (pk '' points l.dom) := by
      rw [image_image]; exact image_congr fun v _ => N29_5Fin.packed_eq v
    rw [e]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (N29_5Fin.isOpenMap_pk _ l.dom.isOpen)
  · rintro _ ⟨l, hl, rfl⟩ p hp
    rcases H.front hl.1 hp with h | ⟨s, y, hy, rfl⟩
    · exact .inl h
    · exact .inr (mem_iUnion.2 ⟨s, y, ⟨(H.uI hl.1 s).1.trans hy.1, hy.2.trans ((H.late_iff hV hl.1 s).1 hl.2)⟩, rfl⟩)

theorem wc_up (t : ℂ) : wc (up t) = -Complex.I * t := by
  have h : up t = wp (-Complex.I * t) := by
    rw [wp_up, show Complex.I * (-Complex.I * t) = t by linear_combination (-t) * Complex.I_sq]
  rw [h, wc_wp]

/-- **Near the target the late band is deep in the half-plane.** -/
theorem lam_deep (hc : d.clean) (S : Site d) (h : Lam (Mh d) Λ) (j : ℤ) {K : Set Sph} (hK : OverD (Mh d) K) (hcpt : IsCompact K)
    (hcont : ContinuousOn (lamMap h j) K) (N : ℝ) :
    ∃ O, IsOpen O ∧ pt 0 ∈ O ∧ ∀ x ∈ lamMap h j '' K, x ∈ O → x ≠ pt 0 → N < (wc x).im := by
  obtain ⟨C, hC⟩ := h.bd
  set s := squeeze (-(N + C)) with hs
  have hs1 : -1 < s := (abs_lt.1 (abs_squeeze_lt _)).1
  have hA : IsOpen (pt '' {z : ℂ | z.re < s}) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_re continuous_const)
  have hc1 : IsClosed (lamMap h j '' (K \ pt '' {z : ℂ | z.re < s})) :=
    ((hcpt.diff hA).image_of_continuousOn (hcont.mono sdiff_subset)).isClosed
  refine ⟨_, hc1.isOpen_compl, ?_, ?_⟩
  · rintro ⟨p, ⟨hp, hn⟩, e⟩
    rcases hK p hp with rfl | ⟨w, rfl, -⟩
    · exact hn ⟨-1, by simpa using hs1, rfl⟩
    · rw [lamMap_pk] at e; exact up_ne _ e
  · rintro _ ⟨p, hp, rfl⟩ hO h0
    have hp' : p ∈ pt '' {z : ℂ | z.re < s} := by
      by_contra hn; exact hO ⟨p, ⟨hp, hn⟩, rfl⟩
    rcases hK p hp with rfl | ⟨w, rfl, hw⟩
    · exact absurd (lamMap_end h j) h0
    · obtain ⟨z, hz, e⟩ := hp'
      have hz : z.re < s := hz
      rw [OnePoint.coe_injective e, pk_re, hs, strictMono_squeeze.lt_iff_lt] at hz
      obtain ⟨h1, h2⟩ := h.ri_mem (over_img h (Mh_zero hc S) hw j)
      rw [lamMap_pk, wc_up]
      set t := h.ri (w + j * (2 * π * Complex.I)) with ht
      have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (hC t h1))).1
      rw [h2] at h3
      have h4 : (w + j * (2 * π * Complex.I) - t).re = w.re - t.re := by simp
      have h5 : (-Complex.I * t).im = -t.re := by simp
      rw [h4] at h3; rw [h5]; linarith

/-- The point of the plane under a point of a late lens. -/
theorem lens_win (hc : d.clean) (S : Site d) (h : Lam (Mh d) Λ) (j : ℤ) {l : Lens} (hin : ∀ w ∈ points l.dom, Complex.exp w ∈ Mh d '' ball 0 1)
    {x : Sph} (hx : x ∈ lamMap h j '' l.room) : ∃ w ∈ points l.dom, d.inC (coverIn d.q x) = pt (Complex.exp w + d.u) := by
  obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hx
  refine ⟨w, hw, ?_⟩
  rw [N29_5Fin.packed_eq]
  exact (lam_cover hc S h j (image_mono ball_subset_closedBall (hin w hw))).1

end IGBlueprint.Lib.N50_2Fin
