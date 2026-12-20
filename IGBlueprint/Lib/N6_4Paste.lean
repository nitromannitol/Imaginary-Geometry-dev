import IGBlueprint.Lib.N6_4Holder
import IGBlueprint.Lib.N6_4Retime

/-! Node 6.4: a pasted path is determined by its shore contacts and its
pieces, and the holder law is the image of the product law of its pieces,
for a holder whose real trace has empty interior on the designated side. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N6_4
open IGBlueprint IGBlueprint.Lib N3_2 N5_3

local notation "I" => unitInterval

section
variable {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) {Y : SideDisks side c → Curve}
  (hY : ∀ i, SidePiece side c i (Y i))

include hY in
/-- The trace of a pasted path: the shore contacts and the pieces. -/
theorem pasted_trace_eq :
    (pastedPath hc hY).trace = (c.trace ∩ sideShore side) ∪ ⋃ i, (Y i).trace := by
  rw [N5_3.pasted_trace]
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    by_cases h : x ∈ sideContacts side c
    · left
      rw [paste_contact hc h]
      exact ⟨⟨x, hx, rfl⟩, h.2⟩
    · obtain ⟨p, hp, hs, hu⟩ := interval_exists hc hx h
      right
      refine mem_iUnion.2 ⟨sideDiskOf hp hs, ?_⟩
      rw [in_pasted hc hY hp hs]
      exact ⟨x, Ioo_subset_Icc_self hu, rfl⟩
  · rintro z (⟨⟨x, hx, rfl⟩, hz⟩ | hz)
    · exact ⟨x, hx, paste_contact hc ⟨hx, hz⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      obtain ⟨hq, hs, hd⟩ := side_rep_info i
      have he : sideDiskOf hq hs = i := Subtype.ext hd
      rw [← he, in_pasted hc hY hq hs] at hi
      obtain ⟨x, hx, rfl⟩ := hi
      exact ⟨x, Icc_subset_Icc hq.1 hq.2.2.1 hx, rfl⟩

end

/-- **Pasting identity.** Two chords with the same shore contacts and pieces
with the same traces paste to the same path. -/
theorem pasted_eq_of {side : Side} {c d : Curve} (hc : c.Simple ∧ halfChord c)
    (hd : d.Simple ∧ halfChord d) {Y : SideDisks side c → Curve} {Y' : SideDisks side d → Curve}
    (hY : ∀ i, SidePiece side c i (Y i)) (hY' : ∀ j, SidePiece side d j (Y' j))
    (hshore : c.trace ∩ sideShore side = d.trace ∩ sideShore side)
    (hU : ⋃ i, (Y i).trace = ⋃ j, (Y' j).trace) :
    pastedPath hc hY = pastedPath hd hY' := by
  refine eq_of_trace (pasted_simple hc hY) (pasted_simple hd hY') ?_
    ((pasted_chord hc hY).1.trans (pasted_chord hd hY').1.symm)
    ((pasted_chord hc hY).2.1.trans (pasted_chord hd hY').2.1.symm)
  rw [pasted_trace_eq hc hY, pasted_trace_eq hd hY', hshore, hU]

/-- Pasting the physical segments of an already pasted curve returns that
same directed curve, for a holder whose real trace has empty interior. -/
theorem paste_read_eq_of_noRealInterval {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c)
    (hn : noRealInterval c side) (hy : Pasted c y side) :
    pastedPath hc (sideReadPieces_good hy) = y := by
  let z := pastedPath hc (sideReadPieces_good hy)
  have hz : Pasted c z side := pasted_of_noRealInterval hc (sideReadPieces_good hy) hn
  have ht : z.trace = y.trace := by
    rw [pasted_trace_components hz, pasted_trace_components hy]
    congr 1
    apply Set.iUnion_congr
    intro p
    apply Set.iUnion_congr
    intro hp
    change (z.between p.entry p.exit).trace = (y.between p.entry p.exit).trace
    rw [show z = pastedPath hc (sideReadPieces_good hy) from rfl,
      between_pasted hc (sideReadPieces_good hy) hp.1 hp.2]
    let i := sideDiskOf hp.1 hp.2
    obtain ⟨hq, hs, hd⟩ := side_rep_info i
    obtain ⟨hf, hl⟩ := times_of_dom hc hq hp.1 (show (sideRepresentative i).dom = p.dom from hd)
    have he : (sideRepresentative i).entry = p.entry :=
      hq.2.2.2.2.1.1.2.1.trans (by rw [hf]; exact hp.1.2.2.2.2.1.1.2.1.symm)
    have hx : (sideRepresentative i).exit = p.exit :=
      hq.2.2.2.2.1.1.2.2.trans (by rw [hl]; exact hp.1.2.2.2.2.1.1.2.2.symm)
    change ((sideRepresentative i).branch y |>.map (sideRepresentative i).chart).trace = _
    rw [pasted_chart_trace hy hq hs, he, hx]
  exact eq_of_trace hz.2.1 hy.2.1 ht (hz.1.1.trans hy.1.1.symm) (hz.1.2.1.trans hy.1.2.1.symm)

/-- **A holder law is the image of the product law of its pieces** under one
measurable pasting map. -/
theorem holder_eq_map {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) (hb : -2 < b)
    {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) (hn : noRealInterval c side)
    {M : Measure Curve} (hM : HolderLaw k w side b c M) :
    ∃ F : (SideDisks side c → Curve) → Curve, Measurable F ∧
      (∀ᵐ (Y : SideDisks side c → Curve) ∂(Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b)),
        ∃ h : ∀ i, SidePiece side c i (Y i), F Y = N5_3.pastedPath hc h) ∧
      M = (Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b)).map F := by
  haveI := countable_disks (side := side) hc
  haveI := hM.1
  generalize hR : Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b) = R
  have hM' : HasLawOn M (sideReadPieces (side := side) (c := c)) R := by
    rw [← hR]
    exact holder_read_product hk hw hb hc hM
  have hgood : ∀ᵐ (Y : SideDisks side c → Curve) ∂R, ∀ i, SidePiece side c i (Y i) := by
    rw [← hM'.2, Measure.map_congr hM'.1.ae_eq_mk]
    apply AeFactor.ae_map_of_ae hM'.1.measurable_mk
    filter_upwards [hM.2.1, hM'.1.ae_eq_mk] with y hy he
    rw [← he]
    exact sideReadPieces_good hy
  obtain ⟨F, hF, hFa⟩ := N5_3.sample_map hc R hgood
  have hFa' : ∀ᵐ (Y : SideDisks side c → Curve) ∂(M.map (sideReadPieces (side := side) (c := c))),
      ∃ h : ∀ i, SidePiece side c i (Y i), F Y = N5_3.pastedPath hc h := by
    rw [hM'.2]
    exact hFa
  have hpull : ∀ᵐ y ∂M, ∃ h : ∀ i, SidePiece side c i (sideReadPieces y i),
      F (sideReadPieces y) = N5_3.pastedPath hc h :=
    ae_of_ae_map (p := fun Y => ∃ h : ∀ i, SidePiece side c i (Y i),
      F Y = N5_3.pastedPath hc h) hM'.1 hFa'
  have he : ∀ᵐ y ∂M, F (sideReadPieces y) = y := by
    filter_upwards [hpull, hM.2.1] with y hY hy
    obtain ⟨hY', hFY⟩ := hY
    exact hFY.trans (paste_read_eq_of_noRealInterval hc hn hy)
  have hMF : M = R.map F := by
    rw [← hM'.2, AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hM'.1,
      Measure.map_congr (f := F ∘ sideReadPieces) (g := id) he, Measure.map_id]
  exact ⟨F, hF, hFa, hMF⟩

end IGBlueprint.Lib.N6_4
