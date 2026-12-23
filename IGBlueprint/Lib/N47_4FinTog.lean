import IGBlueprint.Lib.N47_4FinIns
import IGBlueprint.Lib.N47_3FinJoi

/-!
# Node 47.4: a mark joined with the target, read from the two walks

`Jo u a`: a measurable set of pairs of walks. `Rnd.jo_iff`: for a band which is filled by its path, the pair is in `Jo u a` if and only if the mark with
outward coordinate `a` and the target lie on the closure of one component of the disc without the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_5ZQ (Kc cb isCompact_Kc exists_Kc exists_cb)
open IGBlueprint.Lib.N47_3Fin (out_centre neg_inv_H)
open IGBlueprint.Lib.N61_4Fin (cont_out)

variable {K : ℝ} {u : ℂ} {Z : BankPair} {X : Curve} {t : Sph}

theorem out_back (hu : u ∈ H) {x : Sph} (hx : x ∈ closure disc) : roundOut u (toOut u x) = x := by
  show roundIn u (exchange (exchange (diskToHalf u x))) = x
  rw [N3_2.exchange_exchange, N47_2Fin.roundIn_dth hu hx]

theorem back_out (hu : u ∈ H) {y : Sph} (hy : y ∈ closure half) : toOut u (roundOut u y) = y := by
  show exchange (diskToHalf u (roundIn u (exchange y))) = y
  rw [(N47_2Fin.dth_roundIn hu (N17_2Raw.mapsTo_exchange hy)).2, N3_2.exchange_exchange]

theorem back_half (hu : u ∈ H) {y : Sph} (hy : y ∈ half) : roundOut u y ∈ disc :=
  (N47_2Fin.bijOn_roundIn hu).mapsTo (N17_2Raw.mapsTo_exchange_half hy)

theorem out_zero (hu : u ∈ H) : toOut u (pt 0) = pt (-u⁻¹) := by
  rw [← out_centre hu, back_out hu (subset_closure ⟨_, neg_inv_H hu, rfl⟩)]

/-- The finite unions of balls which join the target with the mark. -/
def Lnk (u a : ℂ) (p : Finset (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ)) : Prop :=
  -u⁻¹ ∈ Kc p.1 ∧ IsPreconnected (Kc p.1) ∧ Kc p.1 ⊆ H ∧ (Kc p.1 ∩ cb p.2).Nonempty ∧ cb p.2 ∈ 𝓝 a

/-- **The pairs for which the mark is joined with the target.** -/
def Jo (u a : ℂ) : Set BankPair := (⋃ p : {p // Lnk u a p}, Mis (bk u (Kc p.1.1)) ∩ Mis (bk u (cb p.1.2))) \ Sub u {-u⁻¹}

theorem meas_Jo (hu : u ∈ H) (a : ℂ) : MeasurableSet (Jo u a) := by
  have h1 : MeasurableSet (⋃ p : {p // Lnk u a p}, Mis (bk u (Kc p.1.1)) ∩ Mis (bk u (cb p.1.2))) :=
    MeasurableSet.iUnion fun p => MeasurableSet.inter (meas_mis (closed_bk hu (isCompact_Kc p.1.1)))
      (meas_mis (closed_bk hu (M := cb p.1.2) (isCompact_closedBall _ _)))
  exact MeasurableSet.diff h1 (meas_Sub hu _)

theorem comp_zero {S A : Set Sph} (hA : IsComp S A) {x : Sph} (hx : x ∈ S) (hc : x ∈ closure A) : A = connectedComponentIn S x := by
  obtain ⟨z, hz, rfl⟩ := hA
  have h1 : IsPreconnected (insert x (connectedComponentIn S z)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hc subset_closure)
  have h2 := h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hz))
    (insert_subset hx (connectedComponentIn_subset _ _))
  exact connectedComponentIn_eq (h2 (mem_insert _ _))

theorem Rnd.jo_iff (h : Rnd K u Z X t) (hX : X.trace = Z.closed) {b : Sph} (hb : b ∈ closure disc) (hbd : b ∉ disc) {a : ℂ} (ha : toOut u b = pt a) :
    Z ∈ Jo u a ↔ availableTogether disc b (pt 0) X 1 := by
  have hu := h.hu
  have hinj := N64_6Fin.out_injective hu
  have htr : (X.part 0 1).trace = X.trace := by rw [N47_3Fin.trace_part _ le_rfl zero_le_one le_rfl]; rfl
  have h0d : pt 0 ∈ disc := ⟨0, by simp [IGBlueprint.D], rfl⟩
  have hcd : closure disc ∩ closure disc = closure disc := inter_self _
  unfold availableTogether
  simp only [htr, hX]
  have hZc := h.band.1.2.2.2.2.2.2.2.2.2.2.1
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨⟨s, q⟩, p1, p2, p3, ⟨p, p4, p4'⟩, p5⟩, m1, m2⟩ := mem_iUnion.1 h1
    set M : Set ℂ := Kc s ∪ (cb q ∩ H) with eM
    have hMc : IsPreconnected M := p2.union p p4 ⟨p4', p3 p4⟩ ((convex_closedBall _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hMH : M ⊆ H := union_subset p3 inter_subset_right
    have hM0 : -u⁻¹ ∈ M := Or.inl p1
    have hMm : Z ∈ Mis (bk u M) := (mis_iff _).2 fun ξ hξ x hx => by
      rcases hξ with hξ | hξ
      exacts [(mis_iff _).1 m1 ξ hξ x hx, (mis_iff _).1 m2 ξ hξ.1 x hx]
    have hoff : ∀ ξ ∈ M, ξ ∉ Ot u Z := fun ξ hξ hh =>
      h2 ((h.sub_iff isCompact_singleton).2 (singleton_subset_iff.2 (h.conn_in hMc hMm hξ hh hM0)))
    set N : Set Sph := (fun ξ => roundOut u (pt ξ)) '' M with eN
    have hNd : N ⊆ disc \ Z.closed := by
      rintro _ ⟨ξ, hξ, rfl⟩
      have h3 : toOut u (roundOut u (pt ξ)) = pt ξ := back_out hu (subset_closure ⟨ξ, hMH hξ, rfl⟩)
      refine ⟨back_half hu ⟨ξ, hMH hξ, rfl⟩, ?_⟩
      rintro (h4 | h4)
      · exact hoff ξ hξ ⟨_, h4, h3⟩
      · exact (mis_iff _).1 hMm ξ hξ _ h4 h3
    have hfc : ContinuousOn (fun ξ : ℂ => roundOut u (pt ξ)) (closure H) :=
      (cont_out hu).comp OnePoint.continuous_coe.continuousOn fun ξ hξ => N47_2FinLaw.pt_cl hξ
    have hNc : IsPreconnected N := hMc.image _ (hfc.mono (hMH.trans subset_closure))
    have hN0 : pt 0 ∈ N := ⟨_, hM0, out_centre hu⟩
    have hNA := hNc.subset_connectedComponentIn hN0 hNd
    have haH : a ∈ closure H := by
      have h5 := out_cl hu hb
      rw [ha] at h5
      exact clH.2 (N47_2Fin.mem_chalf.1 h5)
    have hbN : b ∈ closure N := by
      have h6 : a ∈ closure (cb q ∩ H) := by
        rw [mem_closure_iff_nhds] at haH ⊢
        intro W hW
        obtain ⟨z, h7, h8⟩ := haH (W ∩ cb q) (inter_mem hW p5)
        exact ⟨z, h7.1, h7.2, h8⟩
      have h7 : ContinuousWithinAt (fun ξ : ℂ => roundOut u (pt ξ)) (cb q ∩ H) a := (hfc a haH).mono (inter_subset_right.trans subset_closure)
      have h8 := h7.mem_closure_image h6
      rw [show roundOut u (pt a) = b by rw [← ha]; exact out_back hu hb] at h8
      exact closure_mono (image_mono subset_union_right) h8
    refine ⟨?_, (hNd hN0).2, _, ⟨pt 0, hNd hN0, rfl⟩, closure_mono hNA hbN, subset_closure (hNA hN0)⟩
    rintro (h4 | h4)
    · obtain ⟨C, hC, h5⟩ := mem_iUnion₂.1 h4
      exact hbd (h.disk hC h5)
    · exact (mis_iff _).1 m2 a (mem_of_mem_nhds p5) _ h4 ha
  · rintro ⟨h1, h2, A, hA, h3, h4⟩
    have hAe := comp_zero hA ⟨h0d, h2⟩ h4
    have hop : IsOpen (disc \ Z.closed) := disc_open.sdiff hZc
    have : LocallyConnectedSpace Sph := inferInstance
    have hAo : IsOpen A := hAe ▸ hop.connectedComponentIn
    have hAs : A ⊆ disc \ Z.closed := hAe ▸ connectedComponentIn_subset _ _
    have hAc : IsPreconnected A := hAe ▸ isPreconnected_connectedComponentIn
    have hA0 : pt 0 ∈ A := hAe ▸ mem_connectedComponentIn ⟨h0d, h2⟩
    set V : Set ℂ := {ξ | pt ξ ∈ toOut u '' A} with eV
    have hVo : IsOpen V := by
      have h5 : V = ((fun ξ : ℂ => pt ξ) ⁻¹' half) ∩ (fun ξ : ℂ => pt ξ) ⁻¹' (toOut u '' A) := by
        ext ξ
        refine ⟨fun hh => ⟨?_, hh⟩, fun hh => hh.2⟩
        obtain ⟨x, hx, e⟩ := hh
        show pt ξ ∈ half
        rw [← e]; exact N64_6Fin.out_half hu (hAs hx).1
      have h6 : toOut u '' A = (toOut u '' Aᶜ)ᶜ := by rw [image_compl_eq ⟨hinj, out_surj hu⟩, compl_compl]
      show IsOpen ((fun ξ : ℂ => pt ξ) ⁻¹' (toOut u '' A))
      rw [h6]
      exact ((hAo.isClosed_compl.isCompact.image (N64_6Fin.out_cont hu)).isClosed.isOpen_compl).preimage OnePoint.continuous_coe
    have hVH : V ⊆ H := by
      rintro ξ ⟨x, hx, e⟩
      obtain ⟨y, hy, e'⟩ := N64_6Fin.out_half hu (hAs hx).1
      exact OnePoint.coe_injective (e'.trans e) ▸ hy
    have hVe : V = value '' (toOut u '' A) := by
      ext ξ
      constructor
      · intro hξ; exact ⟨_, hξ, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨y, hy, e'⟩ := N64_6Fin.out_half hu (hAs hx).1
        show pt (value (toOut u x)) ∈ toOut u '' A
        rw [← e']; exact ⟨x, hx, e'.symm⟩
    have hVc : IsPreconnected V := by
      rw [hVe]
      refine (hAc.image _ (N64_6Fin.out_cont hu).continuousOn).image _ fun y hy => ?_
      refine (N46_2Fin.contAt_value ?_).continuousWithinAt
      rintro rfl
      obtain ⟨x, hx, e⟩ := hy
      obtain ⟨y, hy, e'⟩ := N64_6Fin.out_half hu (hAs hx).1
      exact OnePoint.coe_ne_infty y (e'.trans e)
    have hV0 : -u⁻¹ ∈ V := ⟨_, hA0, out_zero hu⟩
    have hTo : IsOpen {ξ : ℂ | pt ξ ∉ toOut u '' Z.closed} :=
      (hZc.isCompact.image (N64_6Fin.out_cont hu)).isClosed.isOpen_compl.preimage OnePoint.continuous_coe
    have haT : a ∈ {ξ : ℂ | pt ξ ∉ toOut u '' Z.closed} := by
      rintro ⟨x, hx, e⟩
      exact h1 (hinj (e.trans ha.symm) ▸ hx)
    obtain ⟨q, hq, hqT⟩ := exists_cb hTo haT
    have haV : a ∈ closure V := by
      rw [show closure V = (fun ξ : ℂ => pt ξ) ⁻¹' closure ((fun ξ : ℂ => pt ξ) '' V) from
        OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image V]
      refine mem_preimage.2 ?_
      show pt a ∈ _
      rw [← ha]
      have h5 : toOut u '' A ⊆ (fun ξ : ℂ => pt ξ) '' V := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, e'⟩ := N64_6Fin.out_half hu (hAs hx).1
        exact ⟨y, ⟨x, hx, e'.symm⟩, e'⟩
      exact closure_mono h5 (image_closure_subset_closure_image (N64_6Fin.out_cont hu) (mem_image_of_mem _ h3))
    obtain ⟨p, hpq, hpV⟩ := mem_closure_iff_nhds.1 haV _ hq
    obtain ⟨s, s1, s2, s3, s4⟩ := exists_Kc hVo hVc hV0 (K := {p}) isCompact_singleton (singleton_subset_iff.2 hpV)
    refine ⟨mem_iUnion.2 ⟨⟨(s, q), s4, s3, s2.trans hVH, ⟨p, s1 rfl, hpq⟩, hq⟩, (mis_iff _).2 fun ξ hξ x hx e => ?_, (mis_iff _).2 fun ξ hξ x hx e => ?_⟩, ?_⟩
    · obtain ⟨y, hy, e'⟩ := s2 hξ
      exact (hAs (hinj (e.trans e'.symm) ▸ hy)).2 (Or.inr hx)
    · exact hqT hξ ⟨x, Or.inr hx, e⟩
    · intro h5
      obtain ⟨x, hx, e⟩ := (h.sub_iff isCompact_singleton).1 h5 rfl
      exact h2 (hinj ((out_zero hu).trans e.symm) ▸ Or.inl hx)

end IGBlueprint.Lib.N47_4Fin
