import IGBlueprint.Lib.N6_4Transfer
import IGBlueprint.Lib.N6_4Paste
import IGBlueprint.Lib.N6_4Product

/-! Node 6.4, reduction of the common part to the changed pocket. Two holders
with the same end arcs share every pocket except the one containing their
middle portions. A law on physical arcs absolutely continuous with respect to
both changed pocket laws, adjoined independently to the common pockets, gives
a common part of the two holder laws. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N6_4
open IGBlueprint IGBlueprint.Lib N3_2 N5_3

namespace EndsData
variable {s : Side} {c d : Curve}

theorem shore_sub (E : EndsData s c d) : d.trace ∩ sideShore s ⊆ c.trace := by
  rintro x ⟨hx, hs⟩
  rcases E.cov hx with h | h
  · exact h
  · exact (disjoint_left.1 E.midd h hs).elim

end EndsData

theorem shore_eq {s : Side} {c d : Curve} (E : EndsData s c d) (E' : EndsData s d c) :
    c.trace ∩ sideShore s = d.trace ∩ sideShore s :=
  Subset.antisymm (fun _ hx => ⟨E'.shore_sub hx, hx.2⟩) (fun _ hx => ⟨E.shore_sub hx, hx.2⟩)

/-- **Reduction of the common part.** A common part of the two changed pocket
laws gives a common part of the two holder laws. -/
theorem commonPart_of_local {k b : ℝ} (hk : flowing k) {s : Side} {w : Word} (hw : w.ordered)
    (hl : ∀ r, 0 ≤ r → -2 < w.cum s r) (hb : -2 < b) {c d : Curve} (hc : Holder c s w)
    (hd : Holder d s w) (E : EndsData s c d) (E' : EndsData s d c) (h1 : E'.a = E.u)
    (h2 : E'.b = E.v) (h3 : E'.u = E.a) (h4 : E'.v = E.b)
    (hloc : ∀ (C : SideDisks s c) (D : SideDisks s d),
      (sideRepresentative C).first < E.a → E.b < (sideRepresentative C).last →
      (sideRepresentative D).first < E.u → E.v < (sideRepresentative D).last →
      ∃ ν : Measure Curve, IsProbabilityMeasure ν ∧
        ν ≪ sideDiskLaw k (sideWord w s) b C ∧ ν ≪ sideDiskLaw k (sideWord w s) b D) :
    CommonPart (holderDraw k w s b c) (holderDraw k w s b d) := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hw' := sideWord_legal hw hl
  have hc' : c.Simple ∧ halfChord c := ⟨hc.1, hc.2.1⟩
  have hd' : d.Simple ∧ halfChord d := ⟨hd.1, hd.2.1⟩
  obtain ⟨C, D, e, heC, hCa, hCb, hDu, hDv, hcorr⟩ :=
    disk_correspondence hc' hd' E E' h1 h2 h3 h4
  obtain ⟨ν, hν, hνC, hνD⟩ := hloc C D hCa hCb hDu hDv
  have hHc : HolderLaw k (sideWord w s) s b c (holderDraw k w s b c) :=
    holderLaw_sideWord_iff.2 (holderLaw_holderDraw hk hw hl hb hc)
  have hHd : HolderLaw k (sideWord w s) s b d (holderDraw k w s b d) :=
    holderLaw_sideWord_iff.2 (holderLaw_holderDraw hk hw hl hb hd)
  obtain ⟨F, hF, hFa, hQc⟩ := holder_eq_map hk' hw' hb hc' hc.2.2.1 hHc
  obtain ⟨G, hG, hGa, hQd⟩ := holder_eq_map hk' hw' hb hd' hd.2.2.1 hHd
  set L := sideDiskLaw (side := s) (c := c) k (sideWord w s) b with hL
  set L' := sideDiskLaw (side := s) (c := d) k (sideWord w s) b with hL'
  haveI : ∀ i, IsProbabilityMeasure (L i) := sideDisk_prob hk' hw' hb
  haveI : ∀ j, IsProbabilityMeasure (L' j) := sideDisk_prob hk' hw' hb
  have hPc : Measure.infinitePi (modLaw L C ν) ≪ Measure.infinitePi L :=
    infinitePi_modLaw_ac L C hνC
  have hPd : Measure.infinitePi (modLaw L' D ν) ≪ Measure.infinitePi L' :=
    infinitePi_modLaw_ac L' D hνD
  let π := MeasurableEquiv.piCongrLeft (fun _ : SideDisks s d => Curve) e
  have hlaw : ∀ i, modLaw L C ν i = modLaw L' D ν (e i) := by
    intro i
    by_cases h : i = C
    · rw [h, heC, modLaw_self, modLaw_self]
    · have hne : e i ≠ D := fun he => h (e.injective (he.trans heC.symm))
      rw [modLaw_ne L ν h, modLaw_ne L' ν hne]
      obtain ⟨hval, q, hq, hqs, hqd, hqc⟩ := hcorr i h
      exact sideDiskLaw_transfer hk.1 hw' hb hd' hval hq hqs hqd hqc
  have hmap : (Measure.infinitePi (modLaw L C ν)).map π = Measure.infinitePi (modLaw L' D ν) := by
    rw [infinitePi_congr hlaw]
    exact Measure.infinitePi_map_piCongrLeft (modLaw L' D ν) e
  have hπY : ∀ (Y : SideDisks s c → Curve) (i : SideDisks s c), π Y (e i) = Y i := fun Y i => by
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : SideDisks s d => Curve) e Y i
  have hgoodc : ∀ᵐ (Y : SideDisks s c → Curve) ∂Measure.infinitePi (modLaw L C ν),
      ∃ h : ∀ i, SidePiece s c i (Y i), F Y = pastedPath hc' h := hPc.ae_le hFa
  have hgoodd : ∀ᵐ (Y : SideDisks s c → Curve) ∂Measure.infinitePi (modLaw L C ν),
      ∃ h : ∀ j, SidePiece s d j (π Y j), G (π Y) = pastedPath hd' h := by
    have h := hPd.ae_le hGa
    rw [← hmap] at h
    exact ae_of_ae_map π.measurable.aemeasurable h
  have heq : F =ᵐ[Measure.infinitePi (modLaw L C ν)] G ∘ π := by
    filter_upwards [hgoodc, hgoodd] with Y hY hY'
    obtain ⟨hYc, hFY⟩ := hY
    obtain ⟨hYd, hGY⟩ := hY'
    rw [Function.comp_apply, hFY, hGY]
    refine pasted_eq_of hc' hd' hYc hYd (shore_eq E E') ?_
    rw [← e.surjective.iUnion_comp (fun j => (π Y j).trace)]
    exact iUnion_congr fun i => (congrArg Curve.trace (hπY Y i)).symm
  refine ⟨(Measure.infinitePi (modLaw L C ν)).map F, inferInstance, ?_, ?_⟩
  · rw [hQc]
    exact hPc.map hF
  · rw [hQd, Measure.map_congr heq, ← Measure.map_map hG π.measurable, hmap]
    exact hPd.map hG

/-- **Reduction of the common part, from the frozen hypothesis.** For two
holders with the same end arcs and middle portions off the closed shore, a
common part of the laws of the two changed pockets gives a common part of the
two holder laws. -/
theorem commonPart_of_sameEnds {k b : ℝ} (hk : flowing k) {s : Side} {w : Word}
    (hw : w.ordered) (hl : ∀ r, 0 ≤ r → -2 < w.cum s r) (hb : -2 < b) {c d : Curve}
    (hc : Holder c s w) (hd : Holder d s w) (hm : SameEndsOff s c d)
    (hloc : ∀ (E : EndsData s c d) (C : SideDisks s c) (D : SideDisks s d),
      (sideRepresentative C).first < E.a → E.b < (sideRepresentative C).last →
      (sideRepresentative D).first < E.u → E.v < (sideRepresentative D).last →
      ∃ ν : Measure Curve, IsProbabilityMeasure ν ∧
        ν ≪ sideDiskLaw k (sideWord w s) b C ∧ ν ≪ sideDiskLaw k (sideWord w s) b D) :
    CommonPart (holderDraw k w s b c) (holderDraw k w s b d) := by
  obtain ⟨a, b', u, v, ha, hab, hb', hu, huv, hv, hpre, hsuf, hmid⟩ := hm
  obtain ⟨E, hEa, hEb, hEu, hEv⟩ := exists_endsData hc.1 hd.1 ha hab hb' hu huv hv hpre hsuf hmid
  have hmid' : Disjoint ((d.part u v).trace ∪ (c.part a b').trace) (closure s.physicalRay) := by
    rwa [union_comm]
  obtain ⟨E', hE'a, hE'b, hE'u, hE'v⟩ :=
    exists_endsData hd.1 hc.1 hu huv hv ha hab hb' hpre.symm hsuf.symm hmid'
  exact commonPart_of_local hk hw hl hb hc hd E E' (hE'a.trans hEu.symm) (hE'b.trans hEv.symm)
    (hE'u.trans hEa.symm) (hE'v.trans hEb.symm) (hloc E)

end IGBlueprint.Lib.N6_4
