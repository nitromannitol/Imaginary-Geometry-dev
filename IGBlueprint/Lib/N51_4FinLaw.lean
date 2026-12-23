import IGBlueprint.Lib.N51_4FinStp

/-!
# Node 51.4: the law after the cut, for the pair of a path and its field

At the stop `hit` all marks are at the angle `π`. So the third clause of 21.1 (`cut_pack`) with `law_mid` and `path_mid` gives: the field after the
cut is the plain field given the record of the cut (`given_cut`), and the plain path read from it is the turned rest (`path_cut`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_4Fin

open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N36_2Fin (Open35_3)
open IGBlueprint.Lib.N51_1Fin (Ctx Rcd cut_pack cut_gaps cut_offs)
open IGBlueprint.Lib.N21_1Pair (decodeRadial)
open IGBlueprint.Lib.N24_2Fin (cod wd_cod ae_pair)
open IGBlueprint.Lib.N36_2Fin.Rad (ds cw tc cis_half)
open IGBlueprint.Lib.N49_1Fin (hF hFm meas_hFm nf nfm meas_nfm sn_eq cq)

variable {K ε : ℝ} {a : CircleWord} {M : Radial → ℝ≥0 → DiskField} {k : a.Idx}

/-- The target after the cut. -/
def vI : ℂ := cis (π/2)

theorem vI_spec : vI ∈ H ∧ vI.arg = π/2 := cis_half ⟨by have := Real.pi_pos; linarith, by have := Real.pi_pos; linarith⟩

/-- The driver at the cut, read from the record. -/
def wZ (a : CircleWord) (z : Rcd) : ℝ := ((decodeRadial z.2).atCut a z.1).w

theorem meas_wZ (a : CircleWord) : Measurable (wZ a) :=
  RMk.measurable_cw.comp ((N21_1Pair.measurable_cutWord_eval a).comp (measurable_snd.prodMk measurable_fst))

/-- The turned field of the rest. -/
def nZ (K : ℝ) (a : CircleWord) (p : Rcd × DiskPair) : DiskField := nfm K (p.2.2, 2*π - (wZ a p.1 + π))

theorem meas_nZ (K : ℝ) (a : CircleWord) : Measurable (nZ K a) :=
  (meas_nfm K).comp (measurable_snd.snd.prodMk (measurable_const.sub (((meas_wZ a).comp measurable_fst).add_const _)))

/-- The field after the cut. -/
def gZ (K : ℝ) (a : CircleWord) (p : Rcd × DiskPair) : HField := hF K vI (nZ K a p)

theorem meas_gZ (K : ℝ) (a : CircleWord) : Measurable (gZ K a) := by
  have h1 := (meas_hFm K).comp ((meas_nZ K a).prodMk (measurable_const (a := vI)))
  have : gZ K a = hFm K ∘ fun p => (nZ K a p, vI) := by funext p; show _ = hF K (N49_1Fin.sn vI) _; rw [sn_eq vI_spec.1]; rfl
  rw [this]; exact h1

/-- The plain path of the field after the cut. -/
def uZ (K : ℝ) (a : CircleWord) (p : Rcd × DiskPair) : Radial := IGBlueprint.jointDisk K 0 ((tc K (π/2), cw (π/2) K), nZ K a p)

theorem meas_uZ (hK : 0 < K) (a : CircleWord) : Measurable (uZ K a) :=
  (IGBlueprint.Lib.jointDisk_spec (K := K) (b := 0) hK).1.comp (measurable_const.prodMk (meas_nZ K a))

/-- The plain path is the turned rest. -/
def Trn (K : ℝ) (a : CircleWord) : Set (Rcd × DiskPair) := {p | uZ K a p ∈ Cset ∧ p.2.1 ∈ Cset ∧
  ∀ n, (uZ K a p).W (ds n) = p.2.1.W (ds n) + (2*π - (wZ a p.1 + π))}

theorem meas_trn (hK : 0 < K) (a : CircleWord) : MeasurableSet (Trn K a) := by
  have h1 := meas_uZ hK a
  have h2 : Measurable fun p : Rcd × DiskPair => p.2.1 := measurable_snd.fst
  have h3 : Measurable fun p : Rcd × DiskPair => 2*π - (wZ a p.1 + π) := measurable_const.sub (((meas_wZ a).comp measurable_fst).add_const _)
  have e : Trn K a = uZ K a ⁻¹' Cset ∩ ((fun p : Rcd × DiskPair => p.2.1) ⁻¹' Cset ∩
      ⋂ n, {p | (uZ K a p).W (ds n) = p.2.1.W (ds n) + (2*π - (wZ a p.1 + π))}) := by
    ext p; simp only [Trn, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
  rw [e]
  exact (h1 measurableSet_Cset).inter ((h2 measurableSet_Cset).inter (MeasurableSet.iInter fun n =>
    measurableSet_eq_fun ((N35_2Fin.measurable_W _).comp h1) (((N35_2Fin.measurable_W _).comp h2).add h3)))

/-- The rest of the pair at the cut. -/
def rst2 (K : ℝ) (a : CircleWord) (k : a.Idx) (x : DiskPair) : DiskPair :=
  (x.1.rest (hit a k x.1), x.1.rechart 0 (chi K) 0 (hit a k x.1) x.2)

/-- **The law after the cut.** -/
theorem given_cut (h35 : Open35_3) (hK : narrow K) (h : Ctx K (cq K) a ε M) (k : a.Idx) : ∃ Z : DiskPair → Rcd, Measurable Z ∧
    (∀ᵐ x ∂diskK K 0 (cq K) a, Z x = (hit a k x.1, cod (hit a k x.1) x.1)) ∧
    Given (diskK K 0 (cq K) a) Z (fun x => gZ K a (Z x, rst2 K a k x)) (fun _ => Word.bare.field K) ∧
    ∀ᵐ x ∂diskK K 0 (cq K) a, (Z x, rst2 K a k x) ∈ Trn K a := by
  have hK0 : 0 < K := h.pos
  have hP := h.data.prob
  have hJ : IsProbabilityMeasure (Word.bare.field K) := N15_8Fin.isProb_field K .bare
  have hA := after_ae hK h k
  have hA' : ∀ᵐ r ∂radial K (0 / √K) a, Aft a k r := by
    have h1 := h.data.fst
    have h2 := N24_2Fin.stdAe_pair (h.pair.mono fun x hx => hx.1.cset)
    have h3 : ∀ᵐ r ∂radial K (0 / √K) a, r ∈ Cset := h.good.mono fun r hr => hr.1.cset
    rw [← h1] at h3 ⊢
    exact N22_1Fin.ae_map_of_ae' measurable_fst h2 (N24_2Fin.stdAe_radial h3) hA
  obtain ⟨Z, hZ, hZe, -, hG⟩ := cut_pack h.pos h.data h.legal h.strength h.life (stop_hit (k := k) h.stop hA')
  have hw : ∀ᵐ x ∂diskK K 0 (cq K) a, ∃ d, (decodeRadial (Z x).2).atCut a (Z x).1 = d ∧ wZ a (Z x) = d.w ∧ Mid K π d ∧ Nonempty d.Idx := by
    filter_upwards [h.pair, hZe, hA] with x h2 h3 h4
    obtain ⟨ht, hr, hgd⟩ := h2
    have hcut := hgd.cut (hit a k x.1)
    have e1 : (decodeRadial (Z x).2).atCut a (Z x).1 = x.1.atCut a (hit a k x.1) := by rw [h3]; exact wd_cod ht.cset ht.life a _
    have hp := Real.pi_pos
    refine ⟨_, rfl, rfl, ?_, ?_⟩
    · rw [e1]
      exact ⟨⟨by linarith, by linarith⟩, cut_offs hcut h.off, by rw [hcut.sib.total_eq, h.total],
        fun i => cut_gaps hcut (fun j => (h4.same j k _ h4.hit_mem.1.le).trans h4.hit_mem.2) i⟩
    · rw [e1]; exact ⟨hcut.sib.lab k⟩
  have hpi : π ∈ Ioo 0 (2*π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hhalf : ∀ x : ℝ, (x + (2*π - (x + π))) / 2 = π/2 := fun x => by ring
  have hker : ∀ᵐ x ∂diskK K 0 (cq K) a, Z x ∈ (univ : Set Rcd) →
      (diskK K 0 (cq K) ((decodeRadial (Z x).2).atCut a (Z x).1)).map (fun y => gZ K a (Z x, y)) = Word.bare.field K := by
    filter_upwards [hw] with x ⟨d, e, e2, hm, ⟨i⟩⟩ _
    rw [e]
    have h5 := law_mid h35 hK hm hpi i vI_spec.1 (by rw [vI_spec.2, hhalf])
    have e3 : (fun y : DiskPair => gZ K a (Z x, y)) = fun y => hF K vI (nf K (2*π - (d.w + π)) y.2) := by
      funext y; show hF K vI (nf K (2*π - (wZ a (Z x) + π)) y.2) = _; rw [e2]
    rw [e3]; exact h5
  refine ⟨Z, hZ, hZe, ⟨hZ.aemeasurable, ?_, aemeasurable_const, ae_of_all _ fun _ => hJ, fun A B hAm hB => ?_⟩, ?_⟩
  · exact (meas_gZ K a).comp_aemeasurable (hZ.aemeasurable.prodMk hG.2.1)
  · rw [setLIntegral_const]
    exact N49_1Fin.giv_law hG hZ (meas_gZ K a) hker hAm (subset_univ _) hB
  · have h6 := N49_1Fin.giv_ae hG hZ (S := univ) MeasurableSet.univ (meas_trn hK0 a) (by
      filter_upwards [hw] with x ⟨d, e, e2, hm, ⟨i⟩⟩ _
      rw [e]
      filter_upwards [path_mid hK hm hpi i] with y hy
      have e3 : uZ K a (Z x, y) = IGBlueprint.jointDisk K 0 ((tc K ((d.w + (2*π - (d.w + π))) / 2), cw ((d.w + (2*π - (d.w + π))) / 2) K),
          nf K (2*π - (d.w + π)) y.2) := by
        rw [hhalf]
        show IGBlueprint.jointDisk K 0 ((tc K (π/2), cw (π/2) K), nf K (2*π - (wZ a (Z x) + π)) y.2) = _
        rw [e2]
      refine ⟨e3 ▸ hy.1, hy.2.1, fun n => ?_⟩
      show (uZ K a (Z x, y)).W _ = y.1.W _ + (2*π - (wZ a (Z x) + π))
      rw [e3, e2]; exact hy.2.2 _)
    exact h6.mono fun x hx => hx trivial

end IGBlueprint.Lib.N51_4Fin
