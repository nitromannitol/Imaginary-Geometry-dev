import IGBlueprint.Lib.N7_4FinYCI

/-!
# Node 7.4: the restart of the second line of a pair

`y_cut`: the pair (kernel for the first line given the second one, second line) is the following: run the second
line to its first visit of the closed set `F`, then take a fresh pair in the chart of the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Emb Fit Facts)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_2Fin (Pre Cuts)
open IGBlueprint.Lib.N4_6ClosedHit (closedHit)
open IGBlueprint.Lib.N10_6Fin (ES Tm)
open IGBlueprint.Lib.StrongMarkov (cutM rpathAt)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ} {F : Set Sph}

/-- The mean over the first line given the second one. -/
def Gm (e : ℝ) (J₂ : Curve → Measure Curve) (Ψ : Curve × Curve → ℝ≥0∞) (Y : Curve) : ℝ≥0∞ :=
  ∫⁻ c, Ψ (c, Y.map (aff 1 e)) ∂J₂ Y

theorem measurable_gm {J₂ : Curve → Measure Curve} (hm : Measurable J₂) (h1 : ∀ Y, J₂ Y univ ≤ 1)
    {Ψ : Curve × Curve → ℝ≥0∞} (hΨ : Measurable Ψ) : Measurable (Gm e J₂ Ψ) := by
  set κ : Kernel Curve Curve := ⟨J₂, hm⟩ with hκ
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, h1⟩⟩
  have h2 : Measurable fun p : Curve × Curve => Ψ (p.2, p.1.map (aff 1 e)) :=
    hΨ.comp (measurable_snd.prodMk
      ((N61_1.measurable_cmap (N17_2Chart.continuous_aff one_pos e)).comp measurable_fst))
  exact h2.lintegral_kernel_prod_right' (κ := κ)

/-- The rest of a stage after its first visit of `F`. -/
theorem nic_rest {J₂ : Curve → Measure Curve} {a : Stage} (ha : Nic k s w e F J₂ a) :
    ∃ d, Cuts a (cT F a) d ∧ rpathAt (oword k s w e) (Tm (closedHit F)) a = d.path := by
  obtain ⟨d, hd⟩ := (Pre.of_facts ha.facts).exists_cuts ha.pos ha.lt
  refine ⟨d, hd, ?_⟩
  have h1 : a ∈ StrongMarkov.ContStage := ⟨ha.facts.frozen.1, ha.facts.frozen.2.1⟩
  have h2 := StrongMarkov.rpathAt_congr (oword k s w e) (T := Tm (closedHit F)) (T' := fun _ => cT F a) (a := a) rfl
  rw [h2, StrongMarkov.rpathAt_eq_rpath _ _ h1]
  exact N8_2Fin.rpath_cuts ha.facts hd

/-- The whole path from the cut and the rest. -/
theorem nic_join (hF : IsClosed F) {J₂ : Curve → Measure Curve} {a d : Stage} (ha : Nic k s w e F J₂ a)
    (hd : Cuts a (cT F a) d) : (cutM (closedHit F) a).join (d.path.map (N10_7Fin.cz (cutM (closedHit F) a))) = a.path := by
  have h1 : cutM (closedHit F) a = a.segment (cT F a) := by
    rw [N10_6Fin.cutM_eq ha.mem.1]
    exact (N10_6Fin.ES_spec (N4_6ClosedHit.closedHit_valid hF) ha.mem).2.2.1.symm
  rw [h1, N17_2Chart.map_congr hd.tail.1 (N10_7Fin.cz_eq (N10_6Fin.Gd.gst ha.mem.1) ha.pos ha.lt), ← hd.path]

/-- **The restart of the second line at its first visit of a closed set.** -/
theorem y_cut (hk : ordinary k) (h41 : N5_2Fin.Local41 k) (he : 0 ≤ s.sign * e) (h : St k s w e) (hF : IsClosed F)
    (h0 : pt 0 ∉ F) (hc : ∀ᵐ b ∂stageLaw k (oword k s w e), Cl F s.opp b)
    {J₂ : Curve → Measure Curve} (hJ : ExtF k s w e J₂) {Ψ : Curve × Curve → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ Y, ∫⁻ c, Ψ (c, Y.map (aff 1 e)) ∂J₂ Y ∂chordal k (oword k s w e) =
      ∫⁻ b, ∫⁻ z, Ψ (z.1.map (yC s e b (cT F b)),
          ((b.segment (cT F b)).map (aff 1 e)).join (z.2.map (yC s e b (cT F b))))
        ∂Jw k s (yW k s w e b (cT F b)) (yE s e b (cT F b)) ∂stageLaw k (oword k s w e) := by
  set v := oword k s w e with hv
  have hS := N4_6ClosedHit.closedHit_valid hF
  have hpos : ∀ a ∈ ES (closedHit F), 0 < Tm (closedHit F) a := fun a ha => (N10_8Fin.hit_spec hF h0 ha).1
  have hGm : Measurable (Gm e J₂ Ψ) := measurable_gm hJ.1 hJ.2.1 hΨ
  have hpm := PathMeasurable.aemeasurable_path hk.1 h.out.1
  have hN := nic_ae hk h.out hF h0 hc hJ
  rw [← hv] at hN hpm
  have hres : (stageLaw k v).restrict (ES (closedHit F)) = stageLaw k v :=
    Measure.restrict_eq_self_of_ae_mem (hN.mono fun a ha => ha.mem)
  -- the cut and the restarted path
  have hψ : ∀ᵐ a ∂stageLaw k v, a ∈ ES (closedHit F) → Gm e J₂ Ψ a.path =
      (fun x : Curve × Curve => Gm e J₂ Ψ (x.1.join (x.2.map (N10_7Fin.cz x.1)))) (cpr v (closedHit F) a) := by
    filter_upwards [hN] with a ha _
    obtain ⟨d, hd, h1⟩ := nic_rest ha
    show _ = Gm e J₂ Ψ ((cutM (closedHit F) a).join
      ((rpathAt v (Tm (closedHit F)) a).map (N10_7Fin.cz (cutM (closedHit F) a))))
    rw [h1, nic_join hF ha hd]
  have hP := restart_ae hk.1 h.out.1 hS hpos (P := fun x => ∃ a, Nic k s w e F J₂ a ∧ cutM (closedHit F) a = x.1 ∧
    ∃ d, Cuts a (cT F a) d ∧ d.path = x.2) (by
      filter_upwards [hN] with a ha _
      obtain ⟨d, hd, h1⟩ := nic_rest ha
      exact ⟨a, ha, rfl, d, hd, h1.symm⟩)
  have h1 : ∫⁻ Y, Gm e J₂ Ψ Y ∂chordal k v = ∫⁻ a, Gm e J₂ Ψ a.path ∂stageLaw k v :=
    lintegral_map' hGm.aemeasurable hpm
  have h2 := restart_lint hk.1 h.out.1 hS hpos (Φ := fun a => Gm e J₂ Ψ a.path)
    (ψ := fun x : Curve × Curve => Gm e J₂ Ψ (x.1.join (x.2.map (N10_7Fin.cz x.1))))
    (hGm.comp_aemeasurable hpm) hψ
  rw [hres] at h2
  refine h1.trans (h2.trans (lintegral_congr_ae ?_))
  filter_upwards [hN, hP] with b hb hPb
  have hPb := hPb hb.mem
  -- the data after the cut
  obtain ⟨A, hA⟩ := op_iso hb.reg hb.pos hb.lt.le hb.off
  obtain ⟨hE, hSt⟩ := cut_state hk he h hb.rew hb.rdy hA
  have hlaw : chordal k (b.reword v (Tm (closedHit F) b)) =
      chordal k (oword k s (yW k s w e b (cT F b)) (yE s e b (cT F b))) :=
    (same_of_heights hk.1 (N5_2.word_ordered _ _ _ _) hb.rdy.1 (oword_cut hk.1 b (cT F b))).1.symm
  rw [hlaw] at hPb ⊢
  obtain ⟨J', hJ'⟩ := ext_kernelF hk hE.le hSt
  -- a measurable form of the chart
  obtain ⟨d₁, hd₁, -⟩ := nic_rest hb
  obtain ⟨m, hm, hmc⟩ := exists_mmap (yC_cont (s := s) (e := e) hd₁)
  set P₀ := (b.segment (cT F b)).map (aff 1 e) with hP₀
  have hΨ' : Measurable fun z : Curve × Curve => Ψ (m z.1, P₀.join (m z.2)) :=
    hΨ.comp ((hm.comp measurable_fst).prodMk
      (CurveMeas.measurable_join.comp (measurable_const.prodMk (hm.comp measurable_snd))))
  have h3 : ∫⁻ z, Ψ (z.1.map (yC s e b (cT F b)), P₀.join (z.2.map (yC s e b (cT F b))))
      ∂Jw k s (yW k s w e b (cT F b)) (yE s e b (cT F b)) =
      ∫⁻ z, Ψ (m z.1, P₀.join (m z.2)) ∂Jw k s (yW k s w e b (cT F b)) (yE s e b (cT F b)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [jw_sub hk h41 hE hSt hJ'] with z hz
    rw [hmc _ hz.1, hmc _ hz.2]
  rw [h3, jw_ext hk h41 hE hSt hJ' hΨ']
  refine lintegral_congr_ae ?_
  filter_upwards [hPb, ker_ae hk hSt.out hJ'] with Y hY hY'
  obtain ⟨a, ha, hab, d₀, hd₀, rfl⟩ := hY
  obtain ⟨d, hdp, hdF, -, -, hdL, hdf, hdK⟩ := hY'
  obtain ⟨g1, g2, g3, g4⟩ := cut_same hF ha hb hab
  have hd := cuts_of_same hd₀ (Pre.of_facts hdF) hdp.symm
  rw [← hdp] at hdL hdK ⊢
  rw [← g2, ← g3] at hdf hdK
  have hK := ker_cut hk he ha.reg (Pre.of_facts ha.facts) ha.pos ha.lt hd ha.rew ha.rdy.1 ha.off ha.line hdL
    ha.fit hdf ha.ker hdK
  have hsub := ker_sub hk hdK
  have hE' := Emb.aff one_pos (yE s e a (cT F a))
  have h4 : (d.path.map (aff 1 (yE s e a (cT F a)))).trace ⊆ closure half := by
    rw [(N7_3Fin.map_facts hdL.sub hE'.cont).2.2]
    exact (hE'.maps.mono_left hdL.sub).image_subset
  show Gm e J₂ Ψ ((cutM (closedHit F) b).join (d.path.map (N10_7Fin.cz (cutM (closedHit F) b)))) = _
  rw [← hab, nic_join hF ha hd]
  unfold Gm
  rw [hK]
  have hΨa : Measurable fun c : Curve => Ψ (c, a.path.map (aff 1 e)) := hΨ.comp measurable_prodMk_right
  refine (lintegral_map' hΨa.aemeasurable
    (N17_2Chart.aemeasurable_map compactH (yC_cont hd) hsub)).trans (lintegral_congr_ae ?_)
  filter_upwards [hsub] with c hcs
  rw [path_cut hd, ← g2, hmc _ hcs, hmc _ h4, hP₀, ← g1, ← g4]

end IGBlueprint.Lib.N7_4Fin
