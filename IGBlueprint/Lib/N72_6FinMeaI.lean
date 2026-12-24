import IGBlueprint.Lib.N72_6FinMeaB
import IGBlueprint.Lib.N72_6FinMeaH

/-!
# Node 72.6, `MeanStep`

`meanStep`: on a fibre of the banks the field of a cell has the force means of the path at the observed times. The kernels are those of `CFib.ker`, read in the chart of
the cell; their means are the force means by `Gdc.frm` and `Frm.fe`, and the integer at the edges is read from the code by `Frm.num`. As `cellStep` of 66.3.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Mea
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_6Fin.Gra IGBlueprint.Lib.N72_6Fin.Fib
open IGBlueprint.Lib.N43_5Fin (word)
open IGBlueprint.Lib.N29_8Fin (Fi bR)
open IGBlueprint.Lib.N24_2Fin (cod)
open IGBlueprint.Lib.N66_3Fin (rh rh_conf Lm Ta Knl Knh drv_det track_of lr_cod)

/-- Equal codes of the turned paths: the same driver and the same marks. -/
theorem cod_tr {r r' : Radial} (h : r ∈ N21_3.Cset) (hl : r.life = ⊤) (h' : r' ∈ N21_3.Cset) (hl' : r'.life = ⊤) {s : ℝ≥0} (e : cod s (tr r) = cod s (tr r'))
    (a : CircleWord) : (∀ t ≤ s, r.W t = r'.W t) ∧ r.atCut a s = r'.atCut a s := by
  have hc : ∀ {r : Radial}, r ∈ N21_3.Cset → tr r ∈ N21_3.Cset := fun h => ⟨continuous_const.add h.1, fun i => continuous_const.add (h.2 i)⟩
  have h1 := congrArg N21_1Pair.decodeRadial e
  rw [N24_2Fin.decode_cod (hc h) hl, N24_2Fin.decode_cod (hc h') hl'] at h1
  have h2 : ∀ t ≤ s, r.W t = r'.W t := fun t ht => by
    have h4 := (lr_cod (hc h) hl (hc h') hl' e).1 t ht
    exact add_left_cancel (show π + r.W t = π + r'.W t from h4)
  have h3 : ∀ i, r.V i s = r'.V i s := fun i => by
    have h4 := congrFun (congrFun (congrArg Radial.V h1) i) s
    have h5 : π + r.V i s = π + r'.V i s := by simpa [N24_2Fin.stp, tr] using h4
    exact add_left_cancel h5
  refine ⟨h2, ?_⟩
  unfold Radial.atCut
  rw [h2 s le_rfl]; congr 2; funext i; rw [h3]

theorem eh_meas (K : ℝ) : Measurable (Eh K) := (N66_3Fin.ed_meas I_H).comp (N36_2Fin.Rad.meas_rot π 0)

theorem chi_ne {K : ℝ} (hK : 4 < K) : chi K ≠ 0 := fun h => by
  have h1 := N66_3Fin.chi_lam (K := K) (by linarith)
  rw [h] at h1
  have h2 : 0 < (K - 4) * lam K := mul_pos (by linarith) (N9_5Fin.lam_pos (by linarith))
  linarith

/-- **The means in a cell.** -/
theorem meanStep : MeanStep := by
  intro p hp ha Ω mΩ _ r g T₀ N s ℋ M Z J hs hsd f C hC d hd hL
  have hJ := f.prob
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hK4 : 4 < p.K := hp.1
  have hK0 : 0 < p.K := by linarith
  have hχ := chi_ne hK4
  obtain ⟨x, hx⟩ := f.shp
  have hf := hd.fits
  have hg : Lift H (localCoord d.f) d.arg := hd.ground.2.1
  have hcht := cell_cht hx hC hf
  have hconf := rh_conf I_H hcht
  have hlift := al_lift hx hC hf hg
  have hang : Ang (rh d Complex.I) (aa p d) := ⟨fun z hz => (hlift.2 z hz).1, (N43_3Fin.Rst.lift_harm hconf.hol hlift).add (ae_harm hx hC hf)⟩
  have hcomp := ao_comp hx hC hf
  have hF := N15_7Fin.chart_exchange hf.1
  have hfun : (fun ω => cellField p d (r ω, g ω)) = fun ω => coordField hWin (rh d Complex.I) (aa p d) (chi p.K) (Eh p.K (g ω)) :=
    funext fun ω => cell_chart hχ hx hC hf hg _
  obtain ⟨E, hE⟩ := tgtA p.K hconf hang
  intro j Ev Tm v
  let W : Ω → ℝ≥0 → ℝ := fun ω => Classical.epsilon fun W => Grd (tr (r ω)) (j ω) W
  let G : Set Ω := {ω | ω ∈ Gr (fun ω => tr (r ω)) j C (d.f ∘ exchange) ∧ Gdc p Z C d (r ω) (W ω) (T₀ ω) N s fun i => M i ω}
  -- the good set
  have hhgt : ∀ᵐ ω ∂J, coordField hWin (rh d Complex.I) (aa p d) (chi p.K) (T₀ ω) = regular hWin (v.mean p.K) := by
    have hban : ∃ 𝒢 : Unit → MeasurableSpace Ω, 𝒢 () ≤ mΩ ∧ AEMeasurable T₀ J ∧ ∀ φ : HTest, ∀ᵐ ω ∂J,
        condExp (𝒢 ()) J (fun ω => cis (Eh p.K (g ω) φ)) ω = charGaussian (T₀ ω φ) (greenCov (Ao Z) φ φ) := by
      obtain ⟨m, h⟩ := f.ban; exact ⟨fun _ => m, h⟩
    obtain ⟨𝒢, h1, h2, h3⟩ := hban
    refine bank_mean (h := fun ω => Eh p.K (g ω)) (A := fun _ => Ao Z) (𝒢 := 𝒢) hconf hang h2 h1 h3
      (ae_of_all _ fun _ => ⟨ao_open hx, SphereTopology.isComp_subset hcomp, hcomp⟩) ?_
    rw [← hfun]; exact hL
  have hG : ∀ᵐ ω ∂J, ω ∈ G := by
    filter_upwards [hhgt, f.trav, f.rad, ae_all_iff.2 f.gap, f.banH, ae_all_iff.2 f.kerH] with ω h1 h2 h3 h4 h5 h6
    have h7 := h2 C hC _ hF
    have h8 : Grd (tr (r ω)) (j ω) (W ω) := Classical.epsilon_spec (p := fun W => Grd (tr (r ω)) (j ω) W) (h7.grd I_H)
    exact ⟨⟨h7, ⟨continuous_const.add h3.tame.cset.1, fun i => continuous_const.add (h3.tame.cset.2 i)⟩, h3.tame.life, rfl, rfl⟩,
      ⟨⟨x, hx⟩, hC, hf, hg, h7, h8⟩, h3, h4, h5, h1, h6⟩
  have hO := (oba_of f.path (hG.mono fun _ h => h.1) hF hs hsd).mono (G' := G) (fun g hg => hg.1) hG
  have hW : ∀ ω ∈ G, Grd (tr (r ω)) (j ω) (W ω) := fun ω h => h.2.tvs.grd
  -- the frames
  have hfrm : ∀ i, ∀ ω ∈ G, ω ∈ Ev i → 0 < Tm i ω ∧ ∃ S : Set ℂ, H \ S = Ao Z ∩ Gra.Or (r ω) (s i) ∧ Frm p.K v Complex.I (rh d Complex.I) (aa p d) (aL d) (ae p d) (Ao Z)
      (Gra.Or (r ω) (s i)) S (Qv p (r ω) (s i)) (tr (r ω)).W (s i) (T₀ ω) (Eh p.K (N (r ω) (s i))) (M i ω) (hatX (j ω)) (Tm i ω) (Gi (j ω) (Tm i ω)) (W ω (Tm i ω)) :=
    fun i ω h ⟨t, ht, h1⟩ => by
      have e : Tm i ω = t := by
        show Function.invFun (globalTime (j ω)) (s i) = t
        rw [← h1]; exact Function.leftInverse_invFun (hW ω h).loc.clock.injective t
      rw [e]
      exact ⟨ht, h.2.frm hK0 hχ hd.legal ht h1⟩
  -- the number at the edges
  let P : ℕ → Ω → ℤ → Prop := fun i ω => Lm p.K (word (rh d Complex.I ∘ Fi (hatX (j ω)) (Tm i ω)) (Ta (hatX (j ω)) (Tm i ω) (aa p d)) (chi p.K) (Eh p.K (N (r ω) (s i))))
    ((hatX (j ω)).edge .left (Tm i ω)) ((hatX (j ω)).edge .right (Tm i ω)) (W ω (Tm i ω))
  have hP : ∀ i, ∀ ω ∈ G, ω ∈ Ev i → P i ω (Classical.epsilon (P i ω)) := fun i ω h hE => by
    obtain ⟨-, S, -, F⟩ := hfrm i ω h hE
    exact Classical.epsilon_spec F.lim
  have hmeas : Measurable fun ω => cellField p d (r ω, g ω) := by
    rw [hfun]; exact hE.meas.comp ((eh_meas p.K).comp f.fld)
  have hloc := N7_1F.locInt_mean p.K v
  have hgff : GFF J (fun ω => cellField p d (r ω, g ω)) (v.mean p.K) := by
    have h1 := N25_2.gff_gffLaw N7_1F.hWin_adm hloc
    refine N22_1Fin.gff_map (h := id) (P := gffLaw hWin (v.mean p.K)) hloc h1 hJ hmeas ?_
    rw [Measure.map_id]; exact hL.2
  refine ⟨G, W, fun i ω => -Classical.epsilon (P i ω), ℋ, fun i ω => coordField hWin (rh d Complex.I) (aa p d) (chi p.K) (M i ω),
    fun i ω => H ∩ rh d Complex.I ⁻¹' (Ao Z ∩ Gra.Or (r ω) (s i)), hG, fun _ h => h.1, ?_, ?_⟩
  · refine
      { legal := hd.legal, pos := hK0, gff := ⟨_, hgff⟩, strict := fun ω h => h.1.1.hstrict, drv := fun ω h => (hW ω h).drv,
        cont := fun ω h => (hW ω h).loc.driver, zero := fun ω h => (hW ω h).loc.start.1, num := ?_, fine := f.code, le := f.le, mM := fun i => hE.meas.comp (f.meas i),
        char := fun i φ => ?_, mean := fun i ω h hEi φ hφ => ?_ }
    · intro i ω h ω' h' hEi e _
      obtain ⟨hEi', hT, hη⟩ := hO.det i ω h ω' h' hEi e
      obtain ⟨-, S, -, F1⟩ := hfrm i ω h hEi
      obtain ⟨-, S', -, F2⟩ := hfrm i ω' h' hEi'
      obtain ⟨c1, c2⟩ := cod_tr h.2.past.tame.cset h.2.past.tame.life h'.2.past.tame.cset h'.2.past.tame.life e (markedWord p)
      rw [← qv_congr c1 c2] at F2
      have hWW : W ω (Tm i ω) = W ω' (Tm i ω') := by
        have h1 : W ω (Tm i ω) = W ω' (Tm i ω) := drv_det h.1.1.hstrict h'.1.1.hstrict (hW ω h).drv (hW ω' h').drv (hW ω h).loc.driver (hW ω' h').loc.driver
          ((hW ω h).loc.start.1.trans (hW ω' h').loc.start.1.symm) hη
        rw [h1]; exact congrArg (W ω') hT
      have htr : (hatX (j ω)).track (Tm i ω) = (hatX (j ω')).track (Tm i ω') := by
        rw [track_of hη]; exact congrArg (hatX (j ω')).track hT
      have hnum := F1.num F2 htr hWW fun t ht => congrArg (π + ·) (c1 t ht)
      show -Classical.epsilon (P i ω) = -Classical.epsilon (P i ω')
      rw [show P i ω = P i ω' from funext fun n => propext (hnum n)]
    · have h1 := char_chart (K := p.K) hconf hang (h := fun ω => Eh p.K (g ω)) (𝒢 := ℋ i) (M := M i) (A₀ := fun _ => Ao Z) (A := fun ω => Ao Z ∩ Gra.Or (r ω) (s i))
        (ae_of_all _ fun _ => ⟨ao_open hx, hcomp⟩) ((f.kerH i).mono fun _ h => h.1) (fun _ => inter_subset_left) (f.ker i) φ
      have h2 : (fun ω => cis (cellField p d (r ω, g ω) φ)) = fun ω => cis (coordField hWin (rh d Complex.I) (aa p d) (chi p.K) (Eh p.K (g ω)) φ) :=
        funext fun ω => by rw [congrFun hfun ω]
      rw [h2]; exact h1
    · obtain ⟨-, S, e, F1⟩ := hfrm i ω h hEi
      refine ⟨?_, ?_⟩
      · have h1 := F1.fe (hP i ω h hEi) hφ
        exact_mod_cast h1
      · have h1 := F1.cov hφ
        rwa [e] at h1
  · refine ⟨fun ω h => ⟨W ω, (hW ω h).loc.driver.continuousOn, funext fun t => ?_⟩, fun i ω => inter_subset_left, fun i => ?_, fun i => ?_, fun i ω h hEi => ?_⟩
    · show W ω t = W ω ((hatX (j ω)).cap t)
      rw [h.1.1.hcap]
    · filter_upwards [f.kerH i] with ω h using hconf.hol.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H h.1
    · filter_upwards [f.kerH i] with ω h using hE.harm _ h.1 (inter_subset_left.trans sdiff_subset) _ h.2.1
    · obtain ⟨-, S, e, F1⟩ := hfrm i ω h hEi
      rw [N29_4Fin.ext_eq F1.val, ← e]
      exact fun z hz => ⟨hz.1, F1.subV ⟨z, hz, rfl⟩⟩

end IGBlueprint.Lib.N72_6Fin.Mea
