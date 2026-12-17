import IGBlueprint.Lib.N15_3Once
import IGBlueprint.Lib.N15_3Sole
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.N6_3Inv
import QuantumZipper.Proofs.Complex.UniformizerLimits
import InteractingSLE.Foundations.Loewner.YuanTrace

/-!
# Node 15.3: no later visit (`FirstReturn`)

IG.tex 7228-7230, read on the restarted path. Let `t₀` be the first visit of the positive point
`x` by the trace `η` of a generated stage, and suppose that `η` is at `x` again at `u > t₀`.

* **The chart** (`extended_disc`). The unzipping chart `uzChart W t₀` (the boundary extension of
  `fwdMapInv W t₀`) after the inverse Cayley map is an `Extended` disc chart of
  `pt '' (ℍ \ K_{t₀})`. That set is a component of `half \ pt '' η[0, t₀]` (`isComp_fill`).
* **One access** (`tip_only`). `x` is a single access of that component, since
  `(halfᶜ ∪ η[0, t₀]) \ {x}` is connected (`SectorSeparation.accesses_le`). So `0` is the only
  point of `ℍ̄` that the chart sends to `x`. The restarted tip at `u - t₀` is sent to `η u = x`
  (`extendFrom_shift_tip`), so it is `0`.
* **The return.** Between `t₀` and `u` the trace enters `ℍ` (`exists_mem_diff`), so the restarted
  path leaves `0` before `u - t₀`. Its clock is therefore positive at the raw time of `u - t₀`,
  where the restarted path is back at `pt 0`. This contradicts `NoReturn`.

* **`firstReturn`**: `N15_3O.FirstReturn`.
* **`n15_3_of_band`**: the frozen conclusion of node 15.3 from Lemma bandcontacts.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_3Ret

open IGBlueprint
open QuantumZipper (fwdMapInv fwdHull)
open QuantumZipper.CA (cayley cayleyInv)
open QuantumZipper.RS (shiftDrive)

local notation "HH" => QuantumZipper.H

/-! ### The unzipping chart as a disc chart -/

section Chart

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {t : ℝ}

/-- The unzipping chart is an `Extended` chart of the half-plane onto the exterior of the hull. -/
theorem extended_half (hη : InteractingSLE.IsLoewnerTrace W η) (hW : Continuous W)
    (hW0 : W 0 = 0) (ht : 0 < t) :
    Extended (N6_3Inv.uzChart W t) half (pt '' (HH \ fwdHull W t)) := by
  set G := N6_3Inv.uzChart W t with hG
  have hGc : Continuous G := N6_3Inv.continuous_uzChart hη hW hW0 ht
  have hGpt : ∀ z ∈ HH, G (pt z) = pt (fwdMapInv W t z) := fun z hz =>
    N6_3Inv.uzChart_pt hW hW0 ht.le hz
  have himg := QuantumZipper.RS.image_fwdMapInv_H hW hW0 ht.le
  have hconn : IsConnected (HH \ fwdHull W t) := by
    rw [← himg]
    refine IsConnected.image ?_ _ (QuantumZipper.E6.continuousOn_fwdMapInv_H hW hW0 ht.le)
    exact InteractingSLE.convex_H.isConnected ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩
  have hopen : IsOpen (HH \ fwdHull W t) := (InteractingSLE.isHPHull_fwdHull hW ht.le).isOpen
  refine ⟨⟨HydroBdry.isRegion_half', ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ hopen,
    hconn.image _ OnePoint.continuous_coe.continuousOn⟩, ⟨?_, ?_, ?_⟩, hGc.continuousOn, ?_⟩,
    hGc.continuousOn⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hGpt z hz]
    exact ⟨_, himg ▸ mem_image_of_mem _ hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ he
    rw [hGpt z hz, hGpt z' hz'] at he
    rw [QuantumZipper.RS.injOn_fwdMapInv_H hW hW0 ht.le hz hz' (OnePoint.coe_injective he)]
  · rintro _ ⟨y, hy, rfl⟩
    rw [← himg] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨pt z, ⟨z, hz, rfl⟩, hGpt z hz⟩
  · intro z hz _
    have hzH : z ∈ HH := by
      obtain ⟨z', hz', e⟩ := hz
      rwa [← OnePoint.coe_injective e]
    have hev : localCoord G =ᶠ[𝓝 z] fwdMapInv W t := by
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hzH] with y hy
      exact Hydro.localCoord_pt (hGpt y hy)
    exact (QuantumZipper.RS.differentiableAt_fwdMapInv hW hW0 ht.le hzH).congr_of_eventuallyEq hev

theorem ne_one_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : z ≠ 1 := by
  rintro rfl
  simp at hz

theorem T_symm_pt {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HydroBdry.T.symm (pt z) = pt (cayleyInv z) := by
  rw [Homeomorph.symm_apply_eq,
    HydroBdry.T_pt (HydroBdry.mem_H_ne (HydroBdry.bijOn_cayleyInv.mapsTo hz)),
    QuantumZipper.CA.cayley_cayleyInv (ne_one_of_mem_ball hz)]

/-- **The unzipping chart as a disc chart.** -/
theorem extended_disc (hη : InteractingSLE.IsLoewnerTrace W η) (hW : Continuous W)
    (hW0 : W 0 = 0) (ht : 0 < t) :
    Extended (N6_3Inv.uzChart W t ∘ HydroBdry.T.symm) disc (pt '' (HH \ fwdHull W t)) := by
  refine HydroBdry.extended_comp (extended_half hη hW hW0 ht) ?_ SphereRiemann.isRegion_disc ?_
  · rw [← HydroBdry.T_image_half]
    exact HydroBdry.T.toEquiv.symm_image_image half
  · intro z hz
    have hzb : z ∈ ball (0 : ℂ) 1 := by
      obtain ⟨z', hz', e⟩ := hz
      rw [← OnePoint.coe_injective e]
      exact hz'
    refine ⟨cayleyInv z, T_symm_pt hzb, ?_⟩
    have hev : (value ∘ HydroBdry.T.symm ∘ pt) =ᶠ[𝓝 z] cayleyInv := by
      filter_upwards [isOpen_ball.mem_nhds hzb] with y hy
      simp only [Function.comp_apply, T_symm_pt hy]
      rfl
    exact (QuantumZipper.CA.differentiableAt_cayleyInv (ne_one_of_mem_ball hzb)).congr_of_eventuallyEq
      hev

end Chart

/-! ### The exterior of the hull is a component -/

theorem isComp_fill {K S : Set ℂ} (hfill : InteractingSLE.IsFilling K S) :
    IsComp (half \ pt '' S) (pt '' (HH \ K)) := by
  obtain ⟨⟨z0, hz0, hcc⟩, -⟩ := hfill
  have hVS : HH \ K ⊆ HH \ S := by rw [← hcc]; exact connectedComponentIn_subset _ _
  have hpt : ∀ y, pt y ∈ half \ pt '' S ↔ y ∈ HH \ S := fun y => by
    constructor
    · rintro ⟨⟨y', hy', e⟩, hS⟩
      rw [OnePoint.coe_injective e] at hy'
      exact ⟨hy', fun h => hS ⟨y, h, rfl⟩⟩
    · rintro ⟨hy, hS⟩
      exact ⟨⟨y, hy, rfl⟩, fun ⟨y', hy', e⟩ => hS (OnePoint.coe_injective e ▸ hy')⟩
  have hz0' : pt z0 ∈ half \ pt '' S := (hpt z0).2 (hVS hz0)
  refine ⟨pt z0, hz0', subset_antisymm ?_ ?_⟩
  · have hVc : IsPreconnected (pt '' (HH \ K)) := by
      have : IsPreconnected (HH \ K) := by rw [← hcc]; exact isPreconnected_connectedComponentIn
      exact this.image _ OnePoint.continuous_coe.continuousOn
    exact hVc.subset_connectedComponentIn ⟨z0, hz0, rfl⟩
      (by rintro _ ⟨y, hy, rfl⟩; exact (hpt y).2 (hVS hy))
  · intro q hq
    set C := connectedComponentIn (half \ pt '' S) (pt z0) with hC
    have hCsub : C ⊆ half \ pt '' S := connectedComponentIn_subset _ _
    have hCr : C ⊆ range pt := fun q hq => by
      obtain ⟨⟨y, -, rfl⟩, -⟩ := hCsub hq
      exact ⟨y, rfl⟩
    have hpre : IsPreconnected (pt ⁻¹' C) :=
      isPreconnected_connectedComponentIn.preimage_of_isOpenMap OnePoint.coe_injective
        OnePoint.isOpenEmbedding_coe.isOpenMap hCr
    have hsub : pt ⁻¹' C ⊆ HH \ K := by
      rw [← hcc]
      exact hpre.subset_connectedComponentIn (show pt z0 ∈ C from mem_connectedComponentIn hz0')
        (fun y hy => (hpt y).1 (hCsub hy))
    obtain ⟨y, rfl⟩ := hCr hq
    exact ⟨y, hsub hq, rfl⟩

/-! ### One access -/

theorem accesses_le_one {S : Set ℂ} (hSc : IsCompact S) {U : Set Sph}
    (hU : IsComp (half \ pt '' S) U) {f : SphereMap} (hf : Extended f disc U) {x : ℝ}
    (hx : IsConnected (pt '' S \ {realPt x})) (hp0 : ∃ p ∈ pt '' S \ {realPt x}, p ∉ half) :
    (accesses f (realPt x)).encard ≤ 1 := by
  set F := halfᶜ ∪ pt '' S with hFdef
  have hTc : IsCompact (pt '' S) := hSc.image OnePoint.continuous_coe
  have hFcl : IsClosed F := N15_3Acc.isClosed_compl_half.union hTc.isClosed
  have hcompl : Fᶜ = half \ pt '' S := by
    ext p
    simp only [hFdef, mem_compl_iff, mem_union, not_or, not_not, Set.mem_sdiff]
  have hUF : IsComp Fᶜ U := by rw [hcompl]; exact hU
  obtain ⟨p0, hp0, hp0h⟩ := hp0
  have hFz : IsConnected (F \ {realPt x}) := by
    have e : F \ {realPt x} = (halfᶜ \ {realPt x}) ∪ (pt '' S \ {realPt x}) := by
      rw [hFdef, union_sdiff_distrib]
    rw [e]
    exact (N15_3Acc.isConnected_compl_half_diff x).union ⟨p0, ⟨hp0h, hp0.2⟩, hp0⟩ hx
  have h := SectorSeparation.accesses_le hFcl hUF hf (realPt x)
    (by rw [N15_3Acc.componentsOf_eq hFz]; exact finite_singleton _)
  rwa [N15_3Acc.componentsOf_eq hFz, encard_singleton] at h

/-- **Only the tip is sent to the first visited point.** -/
theorem tip_only {W : ℝ → ℝ} {η : ℝ → ℂ} {t : ℝ} (hη : InteractingSLE.IsLoewnerTrace W η)
    (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 < t) {S : Set ℂ} (hSc : IsCompact S)
    (hfill : InteractingSLE.IsFilling (fwdHull W t) S) {x : ℝ}
    (hx : IsConnected (pt '' S \ {realPt x})) (hp0 : ∃ p ∈ pt '' S \ {realPt x}, p ∉ half)
    (h0 : extendFrom HH (fwdMapInv W t) 0 = x) {p : ℂ} (hp : p ∈ QuantumZipper.Hbar)
    (hpx : extendFrom HH (fwdMapInv W t) p = x) : p = 0 := by
  set f := N6_3Inv.uzChart W t ∘ HydroBdry.T.symm with hf
  have hle := accesses_le_one hSc (isComp_fill hfill) (extended_disc hη hW hW0 ht) hx hp0
  have hpr : p.im = 0 := by
    rcases (show (0 : ℝ) ≤ p.im from hp).lt_or_eq with h | h
    · exfalso
      have hpH : p ∈ HH := h
      have e1 : N6_3Inv.uzChart W t (pt p) = pt (fwdMapInv W t p) :=
        N6_3Inv.uzChart_pt hW hW0 ht.le hpH
      have e2 : N6_3Inv.uzChart W t (pt p) = pt (extendFrom HH (fwdMapInv W t) p) := by
        show pt (extendFrom HH (fwdMapInv W t) (N6_3Inv.foldI p)) = _
        rw [N6_3Inv.foldI_of_pos h]
      have e3 := OnePoint.coe_injective (e1.symm.trans e2)
      rw [hpx] at e3
      have hm : fwdMapInv W t p ∈ HH \ fwdHull W t :=
        QuantumZipper.RS.image_fwdMapInv_H hW hW0 ht.le ▸ mem_image_of_mem _ hpH
      have him : (0 : ℝ) < ((x : ℂ)).im := e3 ▸ hm.1
      simp at him
    · exact h.symm
  have hacc : ∀ r : ℝ, extendFrom HH (fwdMapInv W t) r = x →
      HydroBdry.T (pt r) ∈ accesses f (realPt x) := by
    intro r hr
    have hr' : (r : ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
    refine ⟨?_, ?_⟩
    · rw [HydroBdry.T_pt hr']
      exact ⟨_, mem_sphere_zero_iff_norm.2 (QuantumZipper.CA.Uniformizer.norm_cayley_ofReal r), rfl⟩
    · show N6_3Inv.uzChart W t (HydroBdry.T.symm (HydroBdry.T (pt r))) = realPt x
      rw [Homeomorph.symm_apply_apply]
      show pt (extendFrom HH (fwdMapInv W t) (N6_3Inv.foldI r)) = realPt x
      have e : N6_3Inv.foldI (r : ℂ) = r := Complex.ext rfl (by simp [N6_3Inv.foldI])
      rw [e, hr]
      rfl
  by_contra hne
  have hpre : p = (p.re : ℂ) := Complex.ext rfl (by simp [hpr])
  have hne' : HydroBdry.T (pt (p.re : ℂ)) ≠ HydroBdry.T (pt ((0 : ℝ) : ℂ)) := by
    intro h
    have e := OnePoint.coe_injective (HydroBdry.T.injective h)
    exact hne (by rw [hpre, e]; simp)
  have hsub : ({HydroBdry.T (pt (p.re : ℂ)), HydroBdry.T (pt ((0 : ℝ) : ℂ))} : Set Sph) ⊆
      accesses f (realPt x) := by
    rintro _ (rfl | rfl)
    · exact hacc _ (by rw [← hpre]; exact hpx)
    · exact hacc _ (by simpa using h0)
  have h2 := (encard_le_encard hsub).trans hle
  rw [encard_pair hne'] at h2
  norm_num at h2

/-! ### The raw restarted path -/

theorem rpath_raw {w : Word} {t : ℝ≥0} {a : Stage} (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hw0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = ⊤) :
    ∃ p : RawCurve, StageMarkov.rpath w t a = Curve.ofRaw p ∧
      ∀ (s : ℝ≥0) (hs : (s : ℝ) / (1 + s) ∈ unitInterval),
        p ⟨_, hs⟩ = pt (InteractingSLE.loewnerTip (shiftDrive a.toDrive.realDriver t) s) := by
  set b := N2_1.Ψ w (StageMarkov.stSh w t a) with hbdef
  set η₀ : ℝ≥0 → ℂ := fun s => InteractingSLE.loewnerTip (shiftDrive a.toDrive.realDriver t) s
    with hη₀
  have hbW := N15_3.psi_W (w := w) (t := t) hl hW hV
  have hbl := N15_3.psi_life w t hl
  obtain ⟨hgen, hinf⟩ := N15_3.gen_shift hW hw0 hg hl t
  have hgen' : InteractingSLE.IsGeneratingTrace b.W b.life η₀ := by
    rw [hbW, hbl]
    exact hgen
  have hbWc : Continuous b.W := by
    rw [hbW]
    exact (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hb0 : b.W 0 = 0 := by
    rw [hbW]
    simp
  have hG : Stage.generated (N61_1.mkStage b) :=
    StageLaw.generated_ctrace hgen' hbWc hb0 fun _ => hinf
  have hη₀c : Continuous η₀ :=
    continuousOn_univ.1 (hgen.2.1.mono fun t _ => show (t : ℝ≥0∞) ≤ ⊤ from le_top)
  have hct : StageLaw.ctrace b = η₀ := by
    unfold StageLaw.ctrace
    rw [InteractingSLE.LP.drivingTrace_eq hgen' hbWc.continuousOn hb0 fun _ _ => rfl]
    have e : (fun t : ℝ≥0 => η₀ (min (t : ℝ≥0∞) b.life).toNNReal) = η₀ := by
      funext u
      rw [hbl, min_eq_left le_top, ENNReal.toNNReal_coe]
    rw [e]
    exact StageLaw.creg_eq hη₀c
  refine ⟨PathMeasurable.raw (N61_1.mkStage b), by unfold StageMarkov.rpath N61_1.pathOf; rfl,
    fun s hu => ?_⟩
  rw [PathMeasurable.raw_apply, if_pos (PathMeasurable.good_of_generated hG)]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hu1 : (s : ℝ) / (1 + s) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hq : (s : ℝ) / (1 + s) / (1 - (s : ℝ) / (1 + s)) = s := by
    field_simp
    ring
  show (if (s : ℝ) / (1 + s) < 1 then pt ((N61_1.mkStage b).η
      ((s : ℝ) / (1 + s) / (1 - (s : ℝ) / (1 + s))).toNNReal) else _) = _
  rw [if_pos hu1, hq, Real.toNNReal_coe]
  show pt (StageLaw.ctrace b s) = _
  rw [hct]

/-- The raw time of the restarted time `s`. -/
def rawT (s : ℝ≥0) : unitInterval :=
  ⟨(s : ℝ) / (1 + s), by positivity, (div_le_one (by positivity)).2 (by linarith [s.2])⟩

theorem rawT_mono {s s' : ℝ≥0} (h : s ≤ s') : rawT s ≤ rawT s' := by
  show (s : ℝ) / (1 + s) ≤ (s' : ℝ) / (1 + s')
  have h' : (s : ℝ) ≤ s' := h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem rawT_zero : rawT 0 = 0 := Subtype.ext (by simp [rawT])

/-! ### No later visit -/

/-- **`FirstReturn`**: a restarted path that never returns to its start forbids a later visit. -/
theorem firstReturn : N15_3O.FirstReturn := by
  intro w a hg hfr hw0 hl x t0 hx ht0 hmin hNR u hu
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hmin u hlt hu
  have hW : Continuous a.W := hfr.1
  have hV : ∀ s i, Continuous (a.V s i) := hfr.2.1
  set Wr := a.toDrive.realDriver with hWr
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1
    rwa [hl] at h
  have hcW : Continuous Wr := hW.comp continuous_real_toNNReal
  have hW0 : Wr 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hw0]
  have hLT : InteractingSLE.IsLoewnerTrace Wr (fun s : ℝ => a.η s.toNNReal) :=
    InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ
  have hηc : Continuous a.η :=
    continuousOn_univ.1 (hγ.2.1.mono fun t _ => show (t : ℝ≥0∞) ≤ ⊤ from le_top)
  have ht0pos : 0 < t0 := by
    refine lt_of_le_of_ne bot_le fun h => ?_
    have : (x : ℂ) = 0 := by rw [← ht0, ← h]; exact hγ.1
    exact hx.ne' (by exact_mod_cast this)
  have htr : (0 : ℝ) < t0 := ht0pos
  set η₀ : ℝ≥0 → ℂ := fun s => InteractingSLE.loewnerTip (shiftDrive Wr t0) s with hη₀
  have hshift : ∀ s : ℝ≥0, η₀ s ∈ QuantumZipper.Hbar ∧
      extendFrom HH (fwdMapInv Wr t0) (η₀ s) = a.η (t0 + s) := fun s => by
    obtain ⟨h1, h2, -⟩ := hLT.extendFrom_shift_tip hcW hW0 t0.2 s.2
    refine ⟨h1, ?_⟩
    refine h2.trans ?_
    show a.η ((t0 : ℝ) + s).toNNReal = _
    rw [← NNReal.coe_add, Real.toNNReal_coe]
  have hgen := (N15_3.gen_shift hW hw0 hg hl t0).1
  have hη00 : η₀ 0 = 0 := hgen.1
  have h0 : extendFrom HH (fwdMapInv Wr t0) 0 = x := by
    have e := (hshift 0).2
    rw [hη00, add_zero, ht0] at e
    exact e
  -- the filling at the first visit
  set S : Set ℂ := a.η '' Icc 0 t0 with hS
  have hfill : InteractingSLE.IsFilling (fwdHull Wr t0) S :=
    (N15_3P.tip_stage hW hw0 hg hl t0).1
  have hSc : IsCompact S := isCompact_Icc.image hηc
  have hdiff : pt '' S \ {realPt x} = pt '' (a.η '' Ico 0 t0) := by
    ext q
    constructor
    · rintro ⟨⟨_, ⟨s, hs, rfl⟩, rfl⟩, hne⟩
      refine ⟨a.η s, ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun h => hne ?_⟩, rfl⟩, rfl⟩
      rw [h, ht0]
      rfl
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨⟨a.η s, ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩, rfl⟩, fun h => hmin s hs.2 ?_⟩
      exact OnePoint.coe_injective h
  have hxc : IsConnected (pt '' S \ {realPt x}) := by
    rw [hdiff, image_image]
    exact (isConnected_Ico ht0pos).image _ (OnePoint.continuous_coe.comp hηc).continuousOn
  have hp0 : ∃ p ∈ pt '' S \ {realPt x}, p ∉ half := by
    refine ⟨pt 0, ⟨⟨0, ⟨0, ⟨le_rfl, ht0pos.le⟩, hγ.1⟩, rfl⟩, fun h => ?_⟩, ?_⟩
    · have e : (0 : ℂ) = x := OnePoint.coe_injective h
      exact hx.ne (by exact_mod_cast e)
    · rw [N1_1.pt_mem_half_iff]
      simp
  -- the restarted tip at `u - t₀` is `0`
  have hut : t0 + (u - t0) = u := add_tsub_cancel_of_le hlt.le
  have hz : η₀ (u - t0) = 0 := by
    refine tip_only hLT hcW hW0 htr hSc hfill hxc hp0 h0 (hshift _).1 ?_
    rw [(hshift _).2, hut, hu]
  -- the trace enters `ℍ` between `t₀` and `u`
  obtain ⟨v, hv, hvK⟩ := hLT.exists_mem_diff hcW hW0 t0.2 (show (t0 : ℝ) < u from hlt)
  have hvH : 0 < (a.η v.toNNReal).im := hvK.1.1
  have hvt : (t0 : ℝ) < v := hv.1
  have hvu : v ≤ (u : ℝ) := hv.2
  have hvt' : 0 ≤ v - t0 := by linarith
  have hv0 : 0 ≤ v := by linarith [t0.2]
  set s' : ℝ≥0 := (v - t0).toNNReal with hs'
  have hs'v : t0 + s' = v.toNNReal := by
    rw [← NNReal.coe_inj, NNReal.coe_add, hs', Real.coe_toNNReal (v - t0) hvt',
      Real.coe_toNNReal v hv0]
    ring
  have hs'0 : 0 < s' := Real.toNNReal_pos.2 (by linarith)
  have hs'u : s' ≤ u - t0 := by
    rw [← NNReal.coe_le_coe, hs', Real.coe_toNNReal (v - t0) hvt', NNReal.coe_sub hlt.le]
    linarith
  have hz' : η₀ s' ≠ 0 := by
    intro h
    have e := (hshift s').2
    rw [h, h0, hs'v] at e
    rw [← e] at hvH
    simp at hvH
  -- the raw restarted path
  obtain ⟨p, hrp, hp⟩ := rpath_raw (w := w) (t := t0) hW hV hw0 hg hl
  have hpT : ∀ s, p (rawT s) = pt (η₀ s) := fun s => hp s _
  have hp0' : p 0 = pt 0 := by
    rw [← rawT_zero, hpT, hη00]
  have hpos : ∀ s, p (rawT s) ≠ p 0 → 0 < Curve.clock p (rawT s) := fun s hs => by
    rcases (N4_3Rep.clock_nonneg p (rawT s)).lt_or_eq with h | h
    · exact h
    · exact absurd (N4_3Rep.eq_of_clock_eq p unitInterval.nonneg'
        (by rw [N4_3Rep.clock_zero]; exact h)).symm hs
  have hc' : 0 < Curve.clock p (rawT s') := hpos s' (by
    rw [hpT, hp0']
    exact fun h => hz' (OnePoint.coe_injective h))
  have hc1 : 0 < Curve.clock p (rawT (u - t0)) :=
    hc'.trans_le (N4_3Rep.clock_mono p (rawT_mono hs'u))
  have hL : 0 < Curve.clock p 1 := hc1.trans_le (N4_3Rep.clock_mono p unitInterval.le_one')
  set v1 := N4_3Rep.Phi p (rawT (u - t0)) with hv1
  have hv1pos : (0 : ℝ) < v1 := by
    rw [hv1, N4_3Rep.Phi_coe p hL]
    exact div_pos hc1 hL
  apply hNR v1 v1.2 hv1pos
  rw [hrp, N15_3P.run_ofRaw_eq hL v1.2 rfl, hpT, hz]

/-- **Node 15.3 from Lemma bandcontacts.** -/
theorem n15_3_of_band (K : ℝ) (hK : narrow K) (w : Word) (hw : w.ready)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) (s : Side) (J : Set ℝ)
    (hs : J ⊆ s.ray) (hf : ∀ᵐ c ∂chordal K w, J ⊆ c.realTrace)
    (hband : ∀ w' : Word, w'.ready → (∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w', c.times (pt 0) = {0}) :
    ∀ I ⊆ J, IsOpen I → IsConnected I → Disjoint I w.marks → ∀ x ∈ I,
      w.cum s |x| ∈ Ioc (-2) (crit K) ∧
      ∀ᵐ c ∂chordal K w,
        c.visits (realPt x) = 1 ∧ N15_3Acc.SoleAt (c.through {realPt x}).trace (realPt x) :=
  N15_3O.n15_3_of_firstReturn K hK w hw hc s J hs hf hband firstReturn

end IGBlueprint.Lib.N15_3Ret
