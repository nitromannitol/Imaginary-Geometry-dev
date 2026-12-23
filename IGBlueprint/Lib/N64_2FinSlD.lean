import IGBlueprint.Lib.N64_2FinSlB
import IGBlueprint.Lib.N47_2FinLawDrw

/-!
# Node 64.2: the cells of the two walks without a slit
The field and the piece of the path in a cell (the proofs of `Lib/N47_2FinLawFld.lean`, `Lib/N47_2FinLawDrw.lean` for `Stq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie IGBlueprint.Lib.N47_2FinLaw
open InteractingSLE
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)

variable {d : Candidate} {u : ℂ} {f : SphereMap} {q : Curve} {Z : BankPair} {Y : Curve} {l : ℂ → ℝ} {L : ℂ → ℂ → ℝ}
  {K : ℝ} {p : Word × ℝ} {n : ℕ} {c : Cod} {ρ : ℝ} {b : Steps} {D : Chamber} {w : Word} {l' : ℂ → ℝ}

namespace Stq

variable (h : Stq d u f q Z Y l) (hc : Rel K p (Z .left) (Z .right) n c)
include h hc

/-- **The field of the cell.** -/
theorem cell_field (hK : 4 < K) (hL : Wide (Gx d f) l L) (hρ : 0 < ρ) {g h' : HField} {f' : ℂ → ℂ} (hl : Far f' l')
    (e : EqOn f' (localCoord f) H) (hg : h' = coordField hWin f' (l') (chi (dual K)) (slitField d K g)) :
    c.act K h' = dilField (inv_pos.2 hρ) ((cellAt d u f L c ρ b).field K u g) := by
  set k := dual K with hk
  have hle : EqOn l' l H := far_unique h.far hl e
  have c1 : Conf (Gx d f) := ⟨h.farx.hol, h.farx.inj, h.farx.up⟩
  have c2 : Conf c.f := ⟨hc.hol, hc.geom.ginj.mono subset_closure, hc.up⟩
  have c0 : Conf (localCoord f) := ⟨h.hol, h.far.inj, h.far.up⟩
  have a1 : ContinuousOn (fun z => -chi k * l z) H := continuousOn_const.mul h.far.lift.1
  have a2 : ContinuousOn (fun z => -chi k * c.ar z) H := continuousOn_const.mul hc.diag.1.1
  have e1 : h' = coordField hWin (Gx d f) l (chi k) (centeredOut k g) := by
    rw [hg, slit_pull (by linarith) h.e h.e0]
    have h3 : coordField hWin f' l' (chi k) (pullAdd hWin (fun z => z + (root d : ℂ)) (fun _ => 0) (centeredOut k g)) =
        pullAdd hWin (localCoord f) (fun z => -chi k * l z) (pullAdd hWin (fun z => z + (root d : ℂ)) (fun _ => 0) (centeredOut k g)) :=
      pullAdd_congr e (fun z hz => by show -chi k * l' z = -chi k * l z; rw [hle hz]) _
    rw [h3, (conf_shift _).pullAdd_comp c0 continuousOn_const a1]
    exact pullAdd_congr (fun z _ => rfl) (fun z _ => zero_add _) _
  have e2 : coordField hWin c.f c.ar (chi k) h' = coordField hWin (Gx d f ∘ c.f) (fun z => l (c.f z) + c.ar z) (chi k) (centeredOut k g) := by
    rw [e1]
    unfold coordField
    rw [c1.pullAdd_comp c2 a1 a2]
    exact pullAdd_congr (fun z _ => rfl) (fun z _ => by show _ = -chi k * _; ring) _
  have c3 : Conf (Gx d f ∘ c.f) := ⟨c1.hol.comp c2.hol c2.maps, c1.inj.comp c2.inj c2.maps, c1.maps.comp c2.maps⟩
  have a3 : ContinuousOn (fun z => l (c.f z) + c.ar z) H := (h.far.lift.1.comp c2.hol.continuousOn c2.maps).add hc.diag.1.1
  show signedIn k (coordField hWin c.f c.ar (chi k) h') = _
  rw [e2, act_dil c3 a3 hρ]
  congr 2
  refine pullAdd_congr (fun z hz => ?_) (fun z hz => ?_) _
  · exact (h.cell_loc hc hρ (subset_closure hz)).symm
  · show -chi k * _ = -chi k * _
    rw [cell_arg hc hL hρ hz]

end Stq

namespace Stq

variable (h : Stq d u f q Z Y l) (hc : Rel K p (Z .left) (Z .right) n c)
include h hc

/-- **The piece of the cut in a cell of the disc.** -/
theorem cell_piece (hD : c.cham ∈ gaps Z) (hρ : 0 < ρ) {X J J₁ : Curve} (hX : X = Y.map (d.place u ∘ f))
    (h1 : c.cham.piece Y = J₁.map (c.sp ∘ exchange)) (h2 : J.trace ⊆ closure half) (h3 : J₁ = J.map (dilation ρ⁻¹)) :
    (c.cham.image (d.place u ∘ f)).piece X = J.map ((cellAt d u f L c ρ b).f ∘ exchange) ∧
      ((c.cham.image (d.place u ∘ f)).piece X).map (exchange ∘ InverseOn (cellAt d u f L c ρ b).f (closure half)) = J := by
  set Φ := d.place u ∘ f with hΦ
  have hpre := h.pre
  have hE := h.emb
  have hYs : Y.trace ⊆ Z.closed := trace_closed hpre
  obtain ⟨σ, hσ⟩ := exists_seen (hE.cont.mono hYs) (hE.inj.mono hYs)
  have hcov := (hpre.tiled.1 _ hD).2
  have hprec : Y.precedes c.cham.enter c.cham.leave := ⟨hcov.1, hcov.2.1, hcov.2.2.1.le⟩
  have hpc : (c.cham.image Φ).piece X = (c.cham.piece Y).map Φ := by
    rw [hX]; exact hσ.between hprec
  have hs := h.cell_strip (L := L) (b := b) hc hD hρ
  have hci := N17_2Rev.continuous_exchange
  have hcd := N17_2Rev.continuous_dilation (inv_pos.2 hρ)
  have hcs := sp_cont c
  have hsc : MapsTo c.sp (closure half) (closure c.cham.U) := fun x hx => by
    have := (N38_1Fin.frontier_strip hc.geom.strip).2.1
    show c.sp x ∈ closure (pt '' (c.f '' H))
    rw [this]; exact mem_image_of_mem _ hx
  have hcl : closure c.cham.U ⊆ Z.closed := disk_closed (h.disks ▸ hD)
  have hmx : MapsTo exchange (closure half) (closure half) := N17_2Raw.mapsTo_exchange
  have hmd : MapsTo (dilation ρ⁻¹) (closure half) (closure half) := dil_half (inv_pos.2 hρ)
  have e1 : (c.cham.image Φ).piece X = J.map ((cellAt d u f L c ρ b).f ∘ exchange) := by
    rw [hpc, h1, h3, N17_2Chart.map_map (L := closure half) isClosed_closure.isCompact isClosed_closure.isCompact h2 hcd.continuousOn hmd
      (hcs.comp hci.continuousOn hmx), N17_2Chart.map_map (L := closure c.cham.U) isClosed_closure.isCompact isClosed_closure.isCompact h2
      ((hcs.comp hci.continuousOn hmx).comp hcd.continuousOn hmd) (fun x hx => hsc (hmx (hmd hx))) (hE.cont.mono hcl)]
    refine N17_2Chart.map_congr h2 fun x _ => ?_
    show Φ (c.sp (exchange (dilation ρ⁻¹ x))) = Φ (c.sp (dilation ρ (exchange x)))
    rw [exch_dil hρ]
  refine ⟨e1, ?_⟩
  rw [e1]
  set F := (cellAt d u f L c ρ b).f with hF
  have hFc : ContinuousOn F (closure half) := hs.1.1.2
  have hFi : InjOn F (closure half) := hs.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hL : IsCompact (F '' closure half) := hK.image_of_continuousOn hFc
  rw [N17_2Chart.map_map hK hL h2 (hFc.comp hci.continuousOn hmx) (fun x hx => mem_image_of_mem _ (hmx hx))
    (hci.comp_continuousOn (N14_1.continuousOn_inverseOn hK hFc hFi))]
  refine (N17_2Chart.map_congr h2 fun x hx => ?_).trans (N1_1.map_id J)
  show exchange (InverseOn F (closure half) (F (exchange x))) = x
  rw [N6_4Fin.inverseOn_eq hFi (hmx hx), N3_2.exchange_exchange]

/-- **For `8 ≤ K` the piece fills the closed cell.** -/
theorem cell_full (hD : c.cham ∈ gaps Z) {X : Curve} (hX : X = Y.map (d.place u ∘ f)) (hfull : closure c.cham.U ⊆ Y.trace) :
    ((c.cham.image (d.place u ∘ f)).piece X).trace = closure (c.cham.image (d.place u ∘ f)).U := by
  set Φ := d.place u ∘ f with hΦ
  have hpre := h.pre
  have hE := h.emb
  have hYs : Y.trace ⊆ Z.closed := trace_closed hpre
  obtain ⟨σ, hσ⟩ := exists_seen (hE.cont.mono hYs) (hE.inj.mono hYs)
  have hcov := (hpre.tiled.1 _ hD).2
  have hprec : Y.precedes c.cham.enter c.cham.leave := ⟨hcov.1, hcov.2.1, hcov.2.2.1.le⟩
  have hpc : (c.cham.image Φ).piece X = (c.cham.piece Y).map Φ := by
    rw [hX]; exact hσ.between hprec
  have hsub : (c.cham.piece Y).trace ⊆ closure c.cham.U := hcov.2.2.2.1
  have hcl : closure c.cham.U ⊆ Z.closed := disk_closed (h.disks ▸ hD)
  have hUo : IsOpen c.cham.U := hc.geom.strip.1.1.1.2.1.1
  have key : (c.cham.piece Y).trace = closure c.cham.U := by
    refine hsub.antisymm (closure_minimal (fun z hz => ?_) (N9_8.isClosed_trace _))
    have hzY : z ∈ Y.trace := hfull (subset_closure hz)
    have hzc : z ∉ Z.contacts := fun h1 => disjoint_left.1 (gap_sub hD).2 hz (Or.inl h1.1)
    obtain ⟨C', ⟨hC', h1, h2⟩, -⟩ := hpre.inside z ⟨hzY, hzc⟩
    have h3 : C' = c.cham := by
      by_contra hne
      obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.1 h1 _ hUo hz
      exact disjoint_left.1 (hpre.apart _ hC' _ hD hne) hy' hy
    subst h3
    obtain ⟨t, ht, rfl⟩ := hzY
    have h4 := h2 ⟨ht, rfl⟩
    show _ ∈ (Y.between _ _).trace
    unfold Curve.between
    have h5 : Y.firstTime {c.cham.enter} ≤ Y.firstTime {c.cham.leave} := hcov.2.2.1.le
    rw [N15_1.trace_part Y (N4_1.firstTime_mem _ _).1 h5 (N4_1.firstTime_mem _ _).2]
    exact mem_image_of_mem _ h4
  obtain ⟨σ', hσ'⟩ := exists_seen (hE.cont.mono (hsub.trans hcl)) (hE.inj.mono (hsub.trans hcl))
  rw [hpc, hσ'.trace, key, (close_img hpre hE hD).1]

end Stq

end IGBlueprint.Lib.N64_2Fin
