import IGBlueprint.Lib.N42_1FinFine
import IGBlueprint.Lib.N11_4CupDisc
import IGBlueprint.Lib.N10_7FinZip
import IGBlueprint.Lib.N11_4SdmRed

/-! # Node 11.4, seen twins: the domain after a cut is a component

`exists_long`: up to a finite time `t`, possibly the lifetime, a fine stage has the driver, the path, the chart, the segment and the word of a good stage of
infinite life. (`N42_1Fin.Reg.exists_fine` without the injectivity at the lifetime, which a fine stage need not have.) `pieceStep`: the statement `PieceStep`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_4Sdm

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N6_4Fin IGBlueprint.Lib.StrongMarkov InteractingSLE MartChar.RealFlow
open IGBlueprint.Lib.N42_1Fin (right_img left_img eq_upto)
open IGBlueprint.Lib.N11_4 (Cut)
open QuantumZipper (fwdHull)

variable {w : Word} {a : Stage} {t : ℝ≥0}

/-- A fine stage up to a finite time, inside a good stage of infinite life. -/
theorem exists_long (h : N11_1FinDefs.Fine w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) :
    ∃ b : Stage, N6_4Fin.Fine w b ∧ b.W = a.W ∧ (∀ u ≤ t, b.η u = a.η u) ∧
      b.zipChart t = a.zipChart t ∧ b.segment t = a.segment t ∧ b.reword w t = a.reword w t := by
  have fr := h.traced.frozen
  have gen := h.traced.generated
  have zero := h.traced.zero
  have tr := h.traced.transports
  have hη : ∃ η : ℝ≥0 → ℂ, (∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ a.life → η u = a.η u) ∧ N6_4Fin.Fine w (longer w a η) := by
    by_cases hl : a.life = ⊤
    · refine ⟨a.η, fun _ _ => rfl, ⟨⟨⟨?_, fun u _ => ?_, fun u hu => ?_, fun _ => ?_⟩, rfl,
        ⟨fr.1, fun s i => continuous_points' w fr.1 s i⟩, zero⟩, fun j u => ?_, fun i u => ?_⟩⟩
      · have := gen.1
        rwa [hl] at this
      · exact gen.2.1 u (by rw [hl]; exact le_top)
      · exact absurd hu (not_le.2 ENNReal.coe_lt_top)
      · exact gen.2.2.2 hl
      · exact dite_eq_left j.2
      · exact dite_eq_left i.2
    · obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hl
      obtain ⟨η, h1, h2⟩ := exists_ext w fr.1 zero gen hT.symm fun u hu => by
        have := (fr.2.2.2 u (by rw [← hT]; exact ENNReal.coe_le_coe.2 hu)).1
        have h5 : a.life.toNNReal = T := by rw [← hT]; rfl
        rwa [h5] at this
      exact ⟨η, fun u hu => h1 u (by rw [← hT] at hu; exact ENNReal.coe_le_coe.1 hu), h2⟩
  obtain ⟨η, h1, h2⟩ := hη
  have h3 : ∀ u ≤ t, η u = a.η u := fun u hu => h1 u ((ENNReal.coe_le_coe.2 hu).trans ht)
  refine ⟨longer w a η, h2, rfl, h3, rfl, ?_, ?_⟩
  · refine N17_2Chart.ofFun_congr fun u => ?_
    show pt (η _) = pt (a.η _)
    rw [h3]
    refine Real.toNNReal_le_iff_le_coe.2 ?_
    exact mul_le_of_le_one_right t.coe_nonneg u.2.2
  · refine longer_reword (fun j => ?_) fun i => ?_
    · have hc : Continuous fun s : ℝ≥0 => rightImg a.toDrive.realDriver (w.xR j) s :=
        (continuousOn_rightImg (fr.1.comp continuous_real_toNNReal) _).comp_continuous
          NNReal.continuous_coe fun s => s.coe_nonneg
      exact eq_upto (fr.2.1 .right j) hc (fun s hs => right_img fr.1 zero tr hs j) ht0 ht
    · have hc : Continuous fun s : ℝ≥0 => -rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) s :=
        ((continuousOn_rightImg (fr.1.comp continuous_real_toNNReal).neg _).comp_continuous
          NNReal.continuous_coe fun s => s.coe_nonneg).neg
      exact eq_upto (fr.2.1 .left i) hc (fun s hs => left_img fr.1 tr hs i) ht0 ht

/-- The path and what is left of the half plane, as sets of the plane. -/
theorem cut_data (h : N11_1FinDefs.Fine w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) : ∃ S Ω : Set ℂ, Cut S Ω ∧ (a.segment t).trace = pt '' S ∧
    a.zipChart t '' half = pt '' Ω := by
  obtain ⟨b, hb, -, -, hZ, hs, -⟩ := exists_long h ht0 ht
  have hbg := hb.good.1
  have hbt : (t : ℝ≥0∞) < b.life := by rw [hb.good.2.1]; exact ENNReal.coe_lt_top
  obtain ⟨-, -, -, -, hZim, -⟩ := N10_7Fin.zp_stage (a := b) ⟨hbg, hb.good.2.2.1.1, hb.good.2.2.2⟩ ht0 hbt
  refine ⟨b.η '' Icc 0 t, QuantumZipper.H \ fwdHull b.toDrive.realDriver t, ⟨isCompact_Icc.image_of_continuousOn
    (hbg.1.2.1.mono fun s hs => (ENNReal.coe_le_coe.2 hs.2).trans hbt.le), ?_, (hbg.1.2.2 t hbt).1, (hbg.1.2.2 t hbt).2⟩, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hbg.2.1 s ((ENNReal.coe_le_coe.2 hs.2).trans hbt.le)
  · rw [← hs, trace_segment hb.good ht0]
  · rw [← hZ]; exact hZim

/-- **The domain after a cut is a component of the rest.** -/
theorem pieceStep : Wid.N11_4Sdm.PieceStep := by
  intro d a t hd ha ht0 ht
  obtain ⟨S, Ω, h, e1, e⟩ := cut_data ha ht0 ht
  have hcl : (a.segment t).trace ⊆ closure half := by
    rw [e1]; rintro _ ⟨z, hz, rfl⟩; exact N4_5.pt_mem_closure_half (h.im z hz)
  have ht' : ((a.segment t).map d.f).trace = d.f '' (pt '' S) := by rw [N19_2.trace_map_eq hcl hd.2.1.2, e1]
  have he : (d.f ∘ a.zipChart t) '' half = d.f '' (pt '' Ω) := by rw [image_comp, e]
  rw [he, ht']
  have hH : ∀ z ∈ Ω, z ∈ H := fun z hz => (h.subset hz).1
  -- a point of the cut over a point of the half plane
  have key : ∀ z ∈ H, d.f (pt z) ∈ d.f '' (pt '' S) → z ∈ S := by
    rintro z hz ⟨_, ⟨w, hw, rfl⟩, e2⟩
    have hzr : d.f (pt z) ∈ d.region := mem_image_of_mem _ (mem_image_of_mem _ hz)
    have hwh : pt w ∈ half := N11_4Rno.bd_region hd (N4_5.pt_mem_closure_half (h.im w hw)) (e2 ▸ hzr)
    exact N11_1FinGeo.pt_inj (hd.2.1.1.2.2.1.injOn hwh (mem_image_of_mem _ hz) e2) ▸ hw
  refine ⟨image_mono (image_mono hH), disjoint_left.2 ?_, fun A hA hAr hAc hm => ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ h2
    exact (h.subset hz).2 (key z (hH z hz) h2)
  · have hAp : ∀ p ∈ A, ∃ z ∈ N11_1FinGeo.dm d, p = pt z := fun p hp => by
      have := hAr hp
      rw [← N11_1FinGeo.pt_dm hd] at this
      obtain ⟨z, hz, e2⟩ := this
      exact ⟨z, hz, e2.symm⟩
    set q : Sph → ℂ := fun p => N11_1FinGeo.nc d (value p) with hq
    have hqs : ∀ p ∈ A, q p ∈ H ∧ d.f (pt (q p)) = p := fun p hp => by
      obtain ⟨z, hz, rfl⟩ := hAp p hp
      have h3 := N11_1FinGeo.nc_mem hz
      exact ⟨h3, by
        show d.f (pt (N11_1FinGeo.nc d z)) = _
        rw [(N11_1FinGeo.fc_pt hd h3).1]; exact congrArg pt (N11_1FinGeo.fc_nc hz)⟩
    have hqc : ContinuousOn q A := fun p hp => by
      obtain ⟨z, hz, rfl⟩ := hAp p hp
      have h3 : ContinuousAt (N11_1FinGeo.nc d) (value (pt z)) :=
        ((N11_1FinGeo.nc_cht hd).diff.differentiableAt ((N11_1FinGeo.dm_open hd).mem_nhds hz)).continuousAt
      exact (ContinuousAt.comp (x := pt z) h3 (N4_5.continuousAt_value (OnePoint.coe_ne_infty z))).continuousWithinAt
    have hCΩ : q '' A ⊆ Ω := by
      refine h.absorb (hA.image q hqc) ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        obtain ⟨h3, h4⟩ := hqs p hp
        exact ⟨h3, fun h5 => disjoint_left.1 hAc hp ⟨_, ⟨_, h5, rfl⟩, h4⟩⟩
      · obtain ⟨p, hp, _, ⟨z, hz, rfl⟩, e2⟩ := hm
        obtain ⟨h3, h4⟩ := hqs p hp
        have h5 : z = q p := N11_1FinGeo.pt_inj (hd.2.1.1.2.2.1.injOn (mem_image_of_mem _ (hH z hz)) (mem_image_of_mem _ h3) (e2.trans h4.symm))
        exact ⟨q p, mem_image_of_mem _ hp, h5 ▸ hz⟩
    exact fun p hp => ⟨_, ⟨_, hCΩ (mem_image_of_mem _ hp), rfl⟩, (hqs p hp).2⟩

end IGBlueprint.Lib.N11_4Sdm
