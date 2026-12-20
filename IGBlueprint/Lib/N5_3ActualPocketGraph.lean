import IGBlueprint.Lib.N5_3PocketFieldDilation
import IGBlueprint.Lib.N5_3GraphDilation
import IGBlueprint.Lib.N5_3PocketField
import IGBlueprint.Lib.N5_3HolderUnique
import IGBlueprint.Lib.N4_5ZT

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib N3_2
open InteractingSLE.Sec7.Lemma725RefFull

def secondPocketWord (k d b : ℝ) (w : Word) (p : Pocket) :=
  pocketWord p (w.more (d/lam k) (-(d/lam k))) b

def secondPocketPath (k d b : ℝ) (w : Word) (p : Pocket) (H : HField) :=
  graphPath k (secondPocketWord k d b w p) (p.inPocket k (shift H (-d)))

/-- In any normalized charts of the same physical pocket, the actual
graphs from the conditional field give the same physical curve, almost surely. -/
theorem actual_pocket_graph_chart {k d b : ℝ} (hk : 0 < k)
    {w v : Word} (hw : w.legal) (hv : v.legal) (h : DiffBy k d w v)
    {c : Curve} (hc : c.Simple ∧ halfChord c) {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord c)
    (hd : p.dom = q.dom) (hs : p.side = q.side) (hb : -2 < b)
    (hsep : p.side.sign*lam k-d = -p.side.sign*lam k*(1+b))
    {P : Measure HField} [IsProbabilityMeasure P] (hP : PocketFields k w c P) :
    ∀ᵐ H ∂P, (secondPocketPath k d b w p H).map p.chart = (secondPocketPath k d b w q H).map q.chart := by
  obtain ⟨hf,hl⟩ := times_of_dom hc hp hq hd
  have hsc := hp.2.2.2.2.1
  have htc := hq.2.2.2.2.1
  rw [←hd,←hf,←hl] at htc
  obtain ⟨a,ha,hfg⟩ := N17_2Chart.stripChart_unique
    (fun h => N17_2Comp.pole_not_mem_half (N6_6Region.dom_in hp h).1) hsc htc
  let u := secondPocketWord k d b w p
  have he : secondPocketWord k d b w q = N61_1.wdil a u := pocketWord_dilation hp hq ha hs hfg _ _
  obtain ⟨hu,hread,hfield⟩ := shifted_pocket_fieldLaw_fixed hk hw hv h hp hb hsep hP
  have hgraph := graphPath_dilation hk hu.1 ha
  change ∀ᵐ H ∂u.field k, graphPath k (N61_1.wdil a u) (dilField ha H) = (graphPath k u H).map (dilation a) at hgraph
  have hfield' : HasLawOn P (fun H => p.inPocket k (shift H (-d))) (u.field k) := hfield
  rw [←hfield'.2] at hgraph
  have hgraph' := ae_of_ae_map hfield'.1 hgraph
  have hpath : PathOf k u P (fun H => p.inPocket k (shift H (-d))) (secondPocketPath k d b w p) := pathOf_graphPath hk hu.1 hfield'
  have hpathLaw : HasLawOn P (secondPocketPath k d b w p) (chordal k u) := by
    have hm := measurable_fst.comp_aemeasurable hpath.1
    have h : (paired k u).map Prod.fst = chordal k u := N4_5ZT.paired_fst hk hu.1
    refine ⟨hm,?_⟩
    rw [←h,←hpath.2,AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpath.1]
    rfl
  have htr : ∀ᵐ c ∂chordal k u, c.trace ⊆ closure half := ae_trace hk hu.1
  rw [←hpathLaw.2] at htr
  have htr' := ae_of_ae_map hpathLaw.1 htr
  filter_upwards [hgraph',htr'] with H hg ht
  have hqpath : secondPocketPath k d b w q H =
      (secondPocketPath k d b w p H).map (dilation a) := by
    unfold secondPocketPath
    rw [he,pocket_field_dilation hp hq ha hs hfg k (shift H (-d))]
    exact hg
  rw [hqpath,N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact ht
    (by rw [N17_2Chart.dilation_eq]; exact (N17_2Chart.continuous_aff ha 0).continuousOn)
    (by rw [N17_2Chart.dilation_eq]; exact N17_2Chart.mapsTo_aff ha 0) hq.2.2.2.2.1.1.1.2]
  exact N17_2Chart.map_congr ht hfg

end IGBlueprint.Lib.N5_3
