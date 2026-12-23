import IGBlueprint.Lib.N47_2FinLawFld
import IGBlueprint.Lib.N47_2FinLawMix
import IGBlueprint.Lib.N47_2FinLawOut

/-!
# Node 47.2, step `LawStep`: the piece of the chord in a cell of the disc

`graph_dil`: the graph of a dilated field is the dilated graph. `cell_piece`: **the piece of the cut in the image of a cell is drawn in the
chart of the cell**. `cell_full`: for `8 ≤ K` it fills the closed cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField dilField_apply)

variable {d : Candidate} {u : ℂ} {f : SphereMap} {q : Curve} {Z : BankPair} {Y : Curve} {l : ℂ → ℝ} {L : ℂ → ℂ → ℝ}
  {K : ℝ} {p : Word × ℝ} {n : ℕ} {c : Cod} {ρ : ℝ} {b : Steps} {D : Chamber} {w : Word}

/-! ### Dilations -/

theorem dilField_one (h : (0 : ℝ) < 1) (g : HField) : dilField h g = g := by
  ext φ
  rw [dilField_apply]
  congr 1
  ext z
  rw [InteractingSLE.Sec7.Lemma725RefFull.pushTest_dilation_apply h]
  simp

theorem dil_back (hρ : 0 < ρ) (g : HField) : dilField hρ (dilField (inv_pos.2 hρ) g) = g := by
  have h : 0 < ρ * ρ⁻¹ := by rw [mul_inv_cancel₀ hρ.ne']; exact one_pos
  rw [ExtWangWuLevel.dilField_dilField hρ (inv_pos.2 hρ) h]
  have e : ∀ {a : ℝ} (ha : 0 < a), a = 1 → dilField ha g = g := fun ha h1 => by subst h1; exact dilField_one ha g
  exact e h (mul_inv_cancel₀ hρ.ne')

/-- **The graph of a dilated field is the dilated graph.** The data are those of the cell and of its dilation. -/
theorem graph_dil (hK : 4 < K) (hb : b.valid) {v : Word} (hv : v.ordered) (hl : (b.innerWord K).legal) (hρ : 0 < ρ)
    (h : ∀ x, x ≠ 0 → x ∉ b.changes → ρ * x ∉ (v.outerSteps K).changes → (v.outerSteps K).value (ρ * x) = b.value x)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {A F : Ω → HField} (hA : HasLawOn ν A (v.field K))
    (hF : ∀ᵐ g ∂ν, A g = dilField (inv_pos.2 hρ) (F g)) :
    HasLawOn ν F ((b.innerWord K).field K) ∧
      HasLawOn ν (fun g => (jointGraph ((K, b.innerWord K), F g), F g)) (paired K (b.innerWord K)) ∧
      ∀ᵐ g ∂ν, (jointGraph ((K, b.innerWord K), F g)).trace ⊆ closure half ∧
      jointGraph ((K, v), A g) = (jointGraph ((K, b.innerWord K), F g)).map (dilation ρ⁻¹) := by
  have hK0 : 0 < K := by linarith
  set v' := b.innerWord K with hv'
  have hS := paired_same hK hb hv hρ h
  have hmd := measurable_dilField (inv_pos.2 hρ)
  have hmd' := measurable_dilField hρ
  have hmc : Measurable fun c : Curve => c.map (dilation ρ⁻¹) := N61_1.measurable_cmap (N17_2Rev.continuous_dilation (inv_pos.2 hρ))
  have hm2 : Measurable fun p : Curve × HField => (p.1.map (dilation ρ⁻¹), dilField (inv_pos.2 hρ) p.2) :=
    (hmc.comp measurable_fst).prodMk (hmd.comp measurable_snd)
  have hsv := N37_3.paired_snd hK0 hv
  have hsv' := N37_3.paired_snd hK0 hl.1
  have hJ := (N47_2Fin.Wal.jointGraph_spec.2 K v hK0 hv)
  have hJ' := (N47_2Fin.Wal.jointGraph_spec.2 K v' hK0 hl.1)
  have mJ : Measurable fun g : HField => jointGraph ((K, v), g) := hJ.1
  have mJ' : Measurable fun g : HField => jointGraph ((K, v'), g) := hJ'.1
  -- the field
  have hfld : (v'.field K).map (dilField (inv_pos.2 hρ)) = v.field K := by
    rw [← hsv', ← hsv, ← hS, Measure.map_map hmd measurable_snd, Measure.map_map measurable_snd hm2]; rfl
  have hFe : F =ᵐ[ν] fun g => dilField hρ (A g) := hF.mono fun g hg => by
    show F g = dilField hρ (A g)
    rw [hg, dil_back hρ]
  have hFm : AEMeasurable F ν := (hmd'.comp_aemeasurable hA.1).congr hFe.symm
  have hFl : ν.map F = v'.field K := by
    rw [Measure.map_congr hFe]
    have h1 : ν.map (fun g => dilField hρ (A g)) = (ν.map A).map (dilField hρ) :=
      (AEMeasurable.map_map_of_aemeasurable hmd'.aemeasurable hA.1).symm
    rw [h1, hA.2, ← hfld, Measure.map_map hmd' hmd]
    have h2 : (dilField hρ ∘ dilField (inv_pos.2 hρ)) = id := funext fun g => dil_back hρ g
    rw [h2, Measure.map_id]
  -- the pair
  have hpair : (v'.field K).map (fun g => (jointGraph ((K, v'), g), g)) = paired K v' := by
    have mP : Measurable fun g : HField => (jointGraph ((K, v'), g), g) := mJ'.prodMk measurable_id
    rw [← hsv', Measure.map_map mP measurable_snd]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hJ'.2] with p h1
    show (jointGraph ((K, v'), p.2), p.2) = p
    rw [show jointGraph ((K, v'), p.2) = p.1 from h1]
  have hmap : ∀ᵐ g ∂v'.field K, jointGraph ((K, v), dilField (inv_pos.2 hρ) g) = (jointGraph ((K, v'), g)).map (dilation ρ⁻¹) := by
    have hE : MeasurableSet {g : HField | jointGraph ((K, v), dilField (inv_pos.2 hρ) g) = (jointGraph ((K, v'), g)).map (dilation ρ⁻¹)} :=
      measurableSet_eq_fun (mJ.comp hmd) (hmc.comp mJ')
    rw [← hsv']
    refine (ae_map_iff measurable_snd.aemeasurable hE).2 ?_
    have h1 := hJ.2
    rw [← hS] at h1
    filter_upwards [ae_of_ae_map hm2.aemeasurable h1, hJ'.2] with p h2 h3
    show jointGraph ((K, v), dilField (inv_pos.2 hρ) p.2) = (jointGraph ((K, v'), p.2)).map (dilation ρ⁻¹)
    rw [show jointGraph ((K, v'), p.2) = p.1 from h3]; exact h2
  refine ⟨⟨hFm, hFl⟩, ⟨(mJ'.prodMk measurable_id).comp_aemeasurable hFm, ?_⟩, ?_⟩
  · rw [← hpair, ← hFl]
    exact (AEMeasurable.map_map_of_aemeasurable (mJ'.prodMk measurable_id).aemeasurable hFm).symm
  · have h1 := graph_half hK0 hl
    rw [← hFl] at h1 hmap
    filter_upwards [ae_of_ae_map hFm h1, ae_of_ae_map hFm hmap, hF] with g h2 h3 h4
    exact ⟨h2, by rw [h4]; exact h3⟩

/-! ### The piece -/

theorem exch_dil (hρ : 0 < ρ) (x : Sph) : exchange (dilation ρ⁻¹ x) = dilation ρ (exchange x) := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  induction x using OnePoint.rec with
  | infty =>
    show exchange pole = dilation ρ (exchange pole)
    rw [N59_2Fin.exchange_pole]
    show pt 0 = pt ((ρ : ℂ) * 0)
    rw [mul_zero]
  | coe z =>
    show exchange (pt (((ρ⁻¹ : ℝ) : ℂ) * z)) = dilation ρ (exchange (pt z))
    by_cases hz : z = 0
    · rw [hz, mul_zero, N59_2Fin.exchange_zero]; rfl
    · have h1 : ((ρ⁻¹ : ℝ) : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero hρ.ne')) hz
      rw [N59_2Fin.exchange_of_ne h1, N59_2Fin.exchange_of_ne hz]
      show pt _ = pt _
      congr 1
      push_cast
      field_simp

namespace Stp

variable (h : Stp d u f q Z Y l) (hc : Rel K p (Z .left) (Z .right) n c)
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

end Stp

end IGBlueprint.Lib.N47_2FinLaw
