import IGBlueprint.Lib.N43_5FinOdd
import IGBlueprint.Lib.N25_5Fin
import IGBlueprint.Lib.N27_5FinHRChart

/-!
# Node 43.5, the banks: measurable uniformizations of the components

`Cod W`: the closed set which the disk coordinate of the half-plane leaves out for the open set `W`. If the complement of `W` in the
sphere is connected, then so is `Cod W` (`conn_cod`), and the cell maps of node 30.2 uniformize the components of `W`
(`disk_of_cell`, `cover_cells`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib.N30_2Fin
open InteractingSLE (ratDiscCenter ratDiscRadius exists_ratDisc)

/-- The part of the disk which corresponds to `W`. -/
def dsk (W : Set ℂ) : Set ℂ := ball 0 1 ∩ cayInv ⁻¹' W

/-- Its complement. -/
def Cod (W : Set ℂ) : Set ℂ := (dsk W)ᶜ

theorem continuousOn_cayInv : ContinuousOn cayInv (ball 0 1) := fun z hz => by
  have h : 1 + z ≠ 0 := one_add_ne (mem_ball_zero_iff.1 hz)
  unfold cayInv
  exact ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
    (continuousAt_const.add continuousAt_id) h).continuousWithinAt

theorem differentiableOn_cayInv : DifferentiableOn ℂ cayInv (ball 0 1) := fun z hz => by
  have h : 1 + z ≠ 0 := one_add_ne (mem_ball_zero_iff.1 hz)
  unfold cayInv
  exact (((differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_id)).div
    ((differentiableAt_const _).add differentiableAt_id) h).differentiableWithinAt

theorem injOn_cayInv : InjOn cayInv (ball 0 1) := fun x hx y hy h => by
  rw [← cay_cayInv (one_add_ne (mem_ball_zero_iff.1 hx)), h, cay_cayInv (one_add_ne (mem_ball_zero_iff.1 hy))]

theorem isOpen_dsk {W : Set ℂ} (hW : IsOpen W) : IsOpen (dsk W) :=
  continuousOn_cayInv.isOpen_inter_preimage isOpen_ball hW

theorem cay_mem_dsk {W : Set ℂ} (hWH : W ⊆ H) {z : ℂ} (hz : z ∈ W) : cay z ∈ dsk W := by
  refine ⟨mem_ball_zero_iff.2 (norm_cay_lt (hWH hz)), ?_⟩
  rw [mem_preimage, cayInv_cay (le_of_lt (show 0 < z.im from hWH hz))]
  exact hz

theorem image_cay {W : Set ℂ} (hWH : W ⊆ H) : cay '' W = dsk W := by
  refine Subset.antisymm (image_subset_iff.2 fun z hz => cay_mem_dsk hWH hz) fun w hw => ?_
  exact ⟨cayInv w, hw.2, cay_cayInv (one_add_ne (mem_ball_zero_iff.1 hw.1))⟩

theorem I_mem_H : Complex.I ∈ H := show 0 < Complex.I.im by simp

/-- The disk coordinate, on the sphere. -/
def disco : Sph ≃ₜ Sph := N34_5Fin.rmob Complex.I (-1) I_mem_H (neg_ne_zero.2 one_ne_zero)

theorem disco_pt {z : ℂ} (hz : z ∈ H) : disco (pt z) = pt (cay z) := by
  rw [disco, N34_5Fin.rmob_pt _ _ (le_of_lt hz)]
  congr 1
  have h1 := cay_den (le_of_lt (show 0 < z.im from hz))
  have h2 : z + Complex.I ≠ 0 := fun h => h1 (by linear_combination (-Complex.I) * h + Complex.I_sq)
  unfold N34_5FinDsk.mob cay
  rw [Complex.conj_I, sub_neg_eq_add]
  rw [← mul_div_assoc, div_eq_div_iff h2 h1]
  linear_combination (-2 * z) * Complex.I_sq

theorem conn_cod {W : Set ℂ} (hWo : IsOpen W) (hWH : W ⊆ H) (hc : IsConnected (pt '' W)ᶜ) : IsPreconnected (Cod W) := by
  have h1 : IsConnected (pt '' dsk W)ᶜ := by
    have := hc.image disco disco.continuous.continuousOn
    rw [image_compl_eq disco.bijective, ← image_comp] at this
    rwa [show (disco ∘ pt) '' W = pt '' dsk W by
      rw [← image_cay hWH, ← image_comp]; exact image_congr fun z hz => disco_pt (hWH hz)] at this
  have hcl : IsClosed (Cod W) := (isOpen_dsk hWo).isClosed_compl
  have hout : (ball (0 : ℂ) 1)ᶜ ⊆ Cod W := compl_subset_compl.2 inter_subset_left
  have hmem : ∀ {z : ℂ}, (z : Sph) ∈ (pt '' dsk W)ᶜ ↔ z ∈ Cod W := fun {z} =>
    not_congr (OnePoint.coe_injective.mem_set_image (s := dsk W))
  -- it suffices to treat the part which contains the outside of the disk
  have key : ∀ u v : Set ℂ, IsClosed u → IsClosed v → Cod W ⊆ u ∪ v → Disjoint u v → (ball (0 : ℂ) 1)ᶜ ⊆ u → Cod W ⊆ u := by
    intro u v hu hv huv hd hb
    have hvc : IsCompact (Cod W ∩ v) := by
      refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (hcl.inter hv) fun z hz => ?_
      by_contra hcon
      exact Set.disjoint_left.1 hd (hb fun h => hcon (ball_subset_closedBall h)) hz.2
    have o1 : IsOpen (pt '' (Cod W ∩ v))ᶜ := (hvc.image OnePoint.continuous_coe).isClosed.isOpen_compl
    have o2 : IsOpen (pt '' (Cod W ∩ u)ᶜ) := OnePoint.isOpenMap_coe _ (hcl.inter hu).isOpen_compl
    by_contra hcon
    obtain ⟨z, hz, hzu⟩ := not_subset.1 hcon
    have hzv : z ∈ v := (huv hz).resolve_left hzu
    obtain ⟨p, hp, hp1, hp2⟩ := h1.isPreconnected _ _ o1 o2 (fun p hp => by
        by_cases h : p ∈ pt '' (Cod W ∩ v)
        · obtain ⟨y, hy, rfl⟩ := h
          exact Or.inr ⟨y, fun hy' => Set.disjoint_left.1 hd hy'.2 hy.2, rfl⟩
        · exact Or.inl h)
      ⟨pole, by rintro ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty _ hx,
        by rintro ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty _ hx⟩
      ⟨pt z, hmem.2 hz, z, fun h => hzu h.2, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hp2
    have hyc := hmem.1 hp
    exact hp1 ⟨y, ⟨hyc, (huv hyc).resolve_left fun h => hy ⟨hyc, h⟩⟩, rfl⟩
  refine (isPreconnected_iff_subset_of_fully_disjoint_closed hcl).2 fun u v hu hv huv hd => ?_
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isOpen_ball.isClosed_compl).1
    (N27_5FinHR.compl_ball 0 1) u v hu hv (hout.trans huv) hd with h | h
  · exact Or.inl (key u v hu hv huv hd h)
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) hd.symm h)

/-- **The cell maps uniformize the components.** -/
theorem disk_of_cell {W : Set ℂ} (hWo : IsOpen W) (hWH : W ⊆ H) {c : ℂ} {G : ℂ → ℂ}
    (hG : IsConformalBijection G (ball 0 1) (cell 0 1 c (Cod W))) : Disk W (cayInv ∘ G) := by
  have hcl : IsClosed (Cod W) := (isOpen_dsk hWo).isClosed_compl
  have hsub : ∀ w ∈ ball (0 : ℂ) 1, G w ∈ dsk W := fun w hw => by
    have := (cell_subset _ _ _ _ (hG.2.mapsTo hw)).2
    exact not_not.1 this
  refine ⟨differentiableOn_cayInv.comp hG.1 fun w hw => (hsub w hw).1,
    injOn_cayInv.comp hG.2.injOn fun w hw => (hsub w hw).1, fun w hw => (hsub w hw).2, fun L hL hLc => ?_⟩
  set V := cell 0 1 c (Cod W) with hV
  have hc1 : IsCompact (cay '' L) := hLc.image_of_continuousOn fun z hz =>
    (differentiableAt_cay (le_of_lt (show 0 < z.im from hWH (hL hz)))).continuousAt.continuousWithinAt
  have hc2 : IsCompact (cay '' L ∩ closure V) := hc1.inter_right isClosed_closure
  have hc2V : cay '' L ∩ closure V ⊆ V := by
    rintro _ ⟨⟨z, hz, rfl⟩, hz2⟩
    have := cay_mem_dsk hWH (hL hz)
    exact mem_cell_of_mem_closure hcl hz2 ⟨this.1, fun h => h this⟩
  have hinv := InteractingSLE.isConformalBijection_invFunOn isOpen_ball hG
  have hC : IsCompact (invFunOn G (ball 0 1) '' (cay '' L ∩ closure V)) :=
    hc2.image_of_continuousOn (hinv.1.continuousOn.mono hc2V)
  have hCb : invFunOn G (ball 0 1) '' (cay '' L ∩ closure V) ⊆ ball 0 1 := image_subset_iff.2 fun z hz =>
    hinv.2.mapsTo (hc2V hz)
  obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ < 1, invFunOn G (ball 0 1) '' (cay '' L ∩ closure V) ⊆ closedBall 0 ρ := by
    rcases (invFunOn G (ball 0 1) '' (cay '' L ∩ closure V)).eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, by rw [h]; exact empty_subset _⟩
    · obtain ⟨x, hx, hm⟩ := hC.exists_isMaxOn h continuous_norm.continuousOn
      exact ⟨‖x‖, mem_ball_zero_iff.1 (hCb hx), fun y hy => mem_closedBall_zero_iff.2 (hm hy)⟩
  refine ⟨ρ, hρ, fun w hw hwL => mem_closedBall_zero_iff.1 (hρ' ⟨G w, ⟨⟨_, hwL, ?_⟩, subset_closure (hG.2.mapsTo hw)⟩, ?_⟩)⟩
  · exact cay_cayInv (one_add_ne (mem_ball_zero_iff.1 (hsub w hw).1))
  · exact hG.2.injOn.leftInvOn_invFunOn hw

/-- Every connected open part of `W` lies in one of the components. -/
theorem cover_cells {W : Set ℂ} (hWH : W ⊆ H) {Gs : ℕ → ℂ → ℂ}
    (hG : ∀ n, ratDiscCenter n ∈ ball 0 1 \ Cod W →
      IsConformalBijection (Gs n) (ball 0 1) (cell 0 1 (ratDiscCenter n) (Cod W)))
    {J : Set ℂ} (hJW : J ⊆ W) (hJc : IsPreconnected J) (hJo : IsOpen J) (hJn : J.Nonempty) :
    ∃ n, ratDiscCenter n ∈ ball 0 1 \ Cod W ∧ J ⊆ (cayInv ∘ Gs n) '' ball 0 1 := by
  have hd : DifferentiableOn ℂ cay J := fun z hz =>
    (differentiableAt_cay (le_of_lt (show 0 < z.im from hWH (hJW hz)))).differentiableWithinAt
  have hi : InjOn cay J := injOn_cay.mono (hJW.trans hWH)
  obtain ⟨x, hx⟩ := hJn.image cay
  obtain ⟨c, hcx, hc⟩ := exists_ratDisc (SmallGammaGeodesics.CC.isOpen_image_conf hJo hd hi) hx
  have hcJ : ratDiscCenter c ∈ cay '' J := hc (mem_closedBall_self (ratDisc_radius_pos hcx).le)
  have hsub : cay '' J ⊆ ball 0 1 \ Cod W := image_subset_iff.2 fun z hz =>
    ⟨(cay_mem_dsk hWH (hJW hz)).1, fun h => h (cay_mem_dsk hWH (hJW hz))⟩
  have hin : cay '' J ⊆ cell 0 1 (ratDiscCenter c) (Cod W) :=
    (hJc.image _ hd.continuousOn).subset_connectedComponentIn hcJ hsub
  refine ⟨c, hsub hcJ, fun z hz => ?_⟩
  obtain ⟨w, hw, he⟩ := (hG c (hsub hcJ)).2.surjOn (hin ⟨z, hz, rfl⟩)
  refine ⟨w, hw, ?_⟩
  show cayInv (Gs c w) = z
  rw [he, cayInv_cay (le_of_lt (show 0 < z.im from hWH (hJW hz)))]

/-- Disjointness of a compact disk from `Cod W`. -/
theorem disjoint_cod {W C : Set ℂ} : Disjoint C (Cod W) ↔ C ⊆ ball 0 1 ∧ cayInv '' C ⊆ W := by
  rw [Cod, disjoint_compl_right_iff_subset, dsk, subset_inter_iff, image_subset_iff]

end IGBlueprint.Lib.N43_5Fin
