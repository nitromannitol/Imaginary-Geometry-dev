import IGBlueprint.Lib.N64_6FinTim
import IGBlueprint.Lib.N60_4Fin

/-!
# Node 64.6, step `OldGraphStep`: the disks of the past are disks of the late comparisons

`late_disk`: a disk of the old band which is left before the end of the past is a disk of each late lifted band, with the same traversal.
`push_disk`: its image under the covering map is a disk of the band of the comparison, and its traversal is that of the cut.
`dense_ae`: there are late comparisons in the list of the node.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Candidate (represents)
open IGBlueprint.Lib.N47_2Fin (Emb pre_map disks_eq disk_closed trace_closed exists_seen run_mem mem0 mem1 prefix_first first_run prec_iff pre_of_ordered)
open IGBlueprint.Lib.N60_4Fin (Bk ft ft_mem disk_same Good Mod exists_mod late_band Lifted lifted part_tr i0 i1 Stops stopStep)
open IGBlueprint.Lib.N60_3Fin (Late)

variable {d : Fusion} {Z W : BankPair} {X : Curve} {C : Chamber} {σ : ℝ} {t : ℝ≥0} {c : Candidate}

/-- A part of a beginning. -/
theorem part_prefix (X : Curve) (hσ : σ ∈ unitInterval) {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
    (X.part 0 σ).part a b = X.part (σ * a) (σ * b) := by
  refine N1_2.ofFun_congr fun s hs => ?_
  have h1 : a + (b - a) * s ∈ unitInterval := ⟨by nlinarith [ha.1, hb.1, hs.1, hs.2, mul_nonneg hb.1 hs.1, mul_nonneg ha.1 (sub_nonneg.2 hs.2)],
    by nlinarith [ha.2, hb.2, hs.1, hs.2, mul_nonneg (sub_nonneg.2 hb.2) hs.1, mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 hs.2)]⟩
  show (X.part 0 σ).run (a + (b - a) * s) = X.run _
  rw [N17_1Fin.part_run X hσ h1]
  congr 1; ring

/-- The band of a beginning runs backwards on the whole path. -/
theorem prefix_bk (hσ : σ ∈ unitInterval) (hσ0 : 0 < σ) (hW : W.ordered (X.part 0 σ)) : Bk X W := by
  have hb := hW.2.2.2.2.2.2.1
  refine ⟨fun s => (hW.1 s).1, fun s => ⟨fun z hz => (prefix_first hσ ((hb s).1 hz)).1, fun x hx y hy => ?_⟩⟩
  have h2 := prefix_first hσ ((hb s).1 hx)
  have h3 := prefix_first hσ ((hb s).1 hy)
  rw [(hb s).2 x hx y hy]
  unfold Curve.precedes
  rw [h2.2, h3.2, mul_le_mul_iff_right₀ hσ0]
  exact ⟨fun h => ⟨h3.1, h2.1, h.2.2⟩, fun h => ⟨(hb s).1 hy, (hb s).1 hx, h.2.2⟩⟩

/-- **A disk of the old band is a disk of each late lifted band.** -/
theorem late_disk (h : Good d) (hZ : oldShape d Z) (hC : C ∈ Z.disks) (hl : C.leave ≠ rPlus d) :
    ∃ t₀ < Fusion.time d, ∀ t ∈ Ioo t₀ (Fusion.time d), ∀ c W, represents c d.K d.w d.u d.g t → Lifted d c t W →
      C ∈ W.disks ∧ C.piece (coverTrace d.u ((Fusion.r d).arc t)) = C.piece (old d) := by
  obtain ⟨χ, S⟩ := stopStep d h.fused
  have hZo := hZ.2.1.1
  have hbZ : Bk (old d) Z := ⟨fun s => (hZo.1 s).1, hZo.2.2.2.2.2.2.1⟩
  have hfin : (old d).finish = rPlus d := ((hZo.1 .left).2.1).symm.trans (hZ.2.2.1 .left).1
  have honce : (old d).times (old d).finish = {1} := h.turn.2.2.2.2.2.1
  have hlt1 : ∀ z ∈ (old d).trace, z ≠ (old d).finish → ft (old d) z < 1 := fun z hz hne => by
    refine lt_of_le_of_ne (ft_mem _ z).2 fun e => hne ?_
    rw [← first_run hz]; exact congrArg (old d).run e
  have hlX := hbZ.sub hC.2.1.1
  have h1 : ft (old d) C.leave < 1 := hlt1 _ hlX (by rw [hfin]; exact hl)
  set τ := ft (old d) C.leave with hτ
  -- a place on each bank which is visited after the exit
  have hθ : ∀ s, ∃ θ ∈ Ioo (0 : ℝ) 1, τ < ft (old d) ((Z s).run θ) := fun s => by
    have hcl : IsClosed ((old d).run '' Icc 0 τ) := (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed
    have hs : (Z s).run 0 = (old d).finish := (hZo.1 s).2.1
    have hno : (Z s).run 0 ∉ (old d).run '' Icc 0 τ := by
      rintro ⟨r, hr, e⟩
      have : r ∈ (old d).times (old d).finish := ⟨⟨hr.1, hr.2.trans h1.le⟩, e.trans hs⟩
      rw [honce] at this
      rw [show r = 1 from this] at hr
      exact absurd hr.2 (not_le.2 h1)
    have h2 := (N17_2Window.continuous_run (Z s)).continuousAt.eventually (hcl.isOpen_compl.mem_nhds hno)
    have h2' : ∀ᶠ θ in 𝓝[>] (0 : ℝ), (Z s).run θ ∈ ((old d).run '' Icc 0 τ)ᶜ := nhdsWithin_le_nhds h2
    obtain ⟨θ, h3, h4⟩ := (h2'.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    refine ⟨θ, h4, not_le.1 fun h5 => h3 ⟨_, ⟨(ft_mem _ _).1, h5⟩, first_run (hbZ.sub (run_mem _ (Ioo_subset_Icc_self h4)))⟩⟩
  choose θ hθ1 hθ2 using hθ
  obtain ⟨a, ha, h2⟩ := late_band h hZ .left (hθ1 .left)
  obtain ⟨b, hb, h3⟩ := late_band h hZ .right (hθ1 .right)
  -- the clock is past the exit
  obtain ⟨m, hm, h4⟩ : ∃ m < Fusion.time d, ∀ t ∈ Ioo m (Fusion.time d), τ < χ t := by
    have h5 := (S.cont.continuousAt (x := Fusion.time d)).eventually (isOpen_Ioi.mem_nhds (show τ < χ (Fusion.time d) by rw [S.one]; exact h1))
    obtain ⟨m, hm, h6⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' h.fused.time).1 (nhdsWithin_le_nhds (s := Iic (Fusion.time d)) h5)
    exact ⟨m, hm, fun t ht => h6 ⟨ht.1, ht.2.le⟩⟩
  refine ⟨max (max a b) m, max_lt (max_lt ha hb) hm, fun t ht c W hr hW => ?_⟩
  have ht1 : a < t := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt ht.1
  have ht2 : b < t := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt ht.1
  have hχ : τ < χ t := h4 t ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩
  have hτ0 : 0 ≤ τ := (ft_mem _ _).1
  have hσ : χ t ∈ unitInterval := ⟨hτ0.trans hχ.le, (S.lt t ht.2).le⟩
  have hσ0 := hτ0.trans_lt hχ
  have hWo := hW.enc.1
  rw [S.stop t ht.2.le] at hWo
  have hbW := prefix_bk hσ hσ0 hWo
  have hsuf : ∀ s, ((Z s).part (θ s) 1).suffixOf (W s) := fun s => by
    cases s
    · exact (h2 t ⟨ht1, ht.2⟩ c W hr hW).1
    · exact (h3 t ⟨ht2, ht.2⟩ c W hr hW).1
  have hD : C ∈ W.disks := by
    refine disk_same hbZ hbW (t := τ) (fun s z hz hzt hzZ => ?_) (fun s z hz hzt hzW => ?_) hC le_rfl
    · obtain ⟨p, hp, e⟩ := hsuf s
      have h5 : z ∈ ((Z s).part (θ s) 1).trace := by
        rw [part_tr _ (hθ1 s).1.le (hθ1 s).2.le le_rfl]
        obtain ⟨r, hr, rfl⟩ := hzZ
        refine ⟨r, ⟨?_, hr.2⟩, rfl⟩
        have hθI := Ioo_subset_Icc_self (hθ1 s)
        exact (prec_iff (hbZ.simple s) hθI hr).1 ((hbZ.prec (run_mem _ hθI) (run_mem _ hr)).2 (hzt.trans (hθ2 s).le))
      rw [← e, part_tr _ hp.1 hp.2 le_rfl] at h5
      exact image_mono (Icc_subset_Icc_left hp.1) h5
    · obtain ⟨p, hp, e⟩ := hsuf s
      have hst : (Z s).run (θ s) = (W s).run p := by
        have e1 : ((Z s).part (θ s) 1).start = (Z s).run (θ s) := N60_4Fin.part_start _ _ _
        rw [← e1, ← e]; exact N60_4Fin.part_start _ _ _
      obtain ⟨r, hr, rfl⟩ := hzW
      have h5 : p ≤ r := (prec_iff (hbW.simple s) hp hr).1 ((hbW.prec (run_mem _ hp) (run_mem _ hr)).2 (hzt.trans (by rw [← hst]; exact (hθ2 s).le)))
      have h6 : (W s).run r ∈ ((W s).part p 1).trace := by rw [part_tr _ hp.1 hp.2 le_rfl]; exact ⟨r, ⟨h5, hr.2⟩, rfl⟩
      rw [e, part_tr _ (hθ1 s).1.le (hθ1 s).2.le le_rfl] at h6
      exact image_mono (Icc_subset_Icc_left (hθ1 s).1.le) h6
  refine ⟨hD, ?_⟩
  rw [S.stop t ht.2.le]
  have hsub := fun s => (hWo.2.2.2.2.2.2.1 s).1
  have e1 := prefix_first hσ (hsub .left hD.1.1)
  have e2 := prefix_first hσ (hsub .left hD.2.1.1)
  show ((old d).part 0 (χ t)).part _ _ = (old d).part _ _
  rw [part_prefix _ hσ (N4_1.firstTime_mem _ _) (N4_1.firstTime_mem _ _), ← e1.2, ← e2.2]

theorem cov_diff (u : ℂ) {z : ℂ} (hz : z ≠ 0) : coverDisk u (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord (coverDisk u)) z := by
  have h1 : ∀ v : ℂ, v ≠ 0 → coverDisk u (pt v) = pt (cis (2 * u.arg) * Complex.exp (-Complex.I / v)) := fun v hv => by
    have h0 : pt v ≠ pt 0 := fun e => hv (OnePoint.coe_injective e)
    unfold coverDisk
    rw [ite_eq_right h0]; rfl
  refine ⟨by rw [h1 z hz]; exact OnePoint.coe_ne_infty _, ?_⟩
  have h2 : DifferentiableAt ℂ (fun v : ℂ => cis (2 * u.arg) * Complex.exp (-Complex.I / v)) z := by fun_prop (disch := assumption)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with v hv
  show value (coverDisk u (pt v)) = _
  rw [h1 v hv]; rfl

/-- **The image of a disk of a lifted band is a disk of the band of the comparison.** -/
theorem push_disk (h : Good d) (ht : t < Fusion.time d) (hr : represents c d.K d.w d.u d.g t) (hW : Lifted d c t W) (hC : C ∈ W.disks) :
    C.image (coverDisk d.u) ∈ (c.banks d.K d.w d.u d.g).disks ∧
      (C.piece (coverTrace d.u ((Fusion.r d).arc t))).map (coverDisk d.u) = (C.image (coverDisk d.u)).piece (cut c d.K d.w d.u d.g) := by
  obtain ⟨χ, S⟩ := stopStep d h.fused
  obtain ⟨χ', σ, M⟩ := exists_mod h
  have hl := S.lift t ht.le
  have h0 : pt 0 ∉ W.closed := by
    rw [hW.enc.2.1]; exact N60_4Fin.zero_out hl.2.2.1 (N60_4Fin.stop_ne h M ht.le)
  have hE : Emb (coverDisk d.u) W W.disks := by
    refine ⟨fun x hx => (N60_4Fin.cover_cont _ fun e => h0 (e ▸ hx)).continuousWithinAt, hW.inj, fun C hC hp => N17_2Comp.pole_not_mem_half (hW.enc.2.2.2 C hC hp),
      fun C hC z hz => cov_diff _ fun e => ?_⟩
    obtain ⟨z', hz', e'⟩ := hW.enc.2.2.2 C hC hz
    rw [OnePoint.coe_injective e', e] at hz'
    exact absurd hz' (lt_irrefl (0 : ℝ))
  have hP := pre_of_ordered hW.enc.1
  have hcut : (coverTrace d.u ((Fusion.r d).arc t)).map (coverDisk d.u) = cut c d.K d.w d.u d.g := hl.2.2.2.2.2.trans hr.2
  constructor
  · rw [← hW.proj, disks_eq (pre_map hP hE)]; exact mem_image_of_mem _ hC
  · obtain ⟨τ, hτ⟩ := exists_seen (hE.cont.mono (trace_closed hP)) (hE.inj.mono (trace_closed hP))
    have h1 := (hP.tiled.1 _ hC).2
    rw [← hcut]
    exact (hτ.between ⟨h1.1, h1.2.1, h1.2.2.1.le⟩).symm

/-- **There are late comparisons in the list.** -/
theorem dense_ae (h35 : Open35_3) (h47 : N47_2Fin.Statement) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      Good d ∧ (∀ c ∈ radialComparisons K w u, ∀ t < Fusion.time d, represents c K w u g t → Late d c t) ∧
      ∀ a < Fusion.time d, ∃ t ∈ Ioo a (Fusion.time d), ∃ c ∈ radialComparisons K w u, represents c K w u g t := by
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae h47 hK hw hu
  filter_upwards [N60_4Fin.good_ae h35 h47 (L := ∅) hK hw hu countable_empty (fun c hc => absurd hc (notMem_empty c)),
    N51_1Fin.Tre.cut_ae h35 hK hw hu, hfam.2.2] with g ⟨hG, hL⟩ ⟨_, hV, _⟩ hcm
  refine ⟨hG, fun c hc => hL c (Or.inr hc), fun a ha => ?_⟩
  obtain ⟨m, h1, h2⟩ := exists_between ha
  obtain ⟨v, hv, c, h3, hrep⟩ := hcm a m h1 (fun s hs h => absurd (hV.2.1.2 h) (not_le.2 (hs.trans_lt h2)))
  exact ⟨v, ⟨hv.1, hv.2.trans h2⟩, c, h3, hrep⟩

/-- **The step `OldGraphStep` from the cells of the comparisons.** -/
theorem old_of_cells (h35 : Open35_3) (h47 : N47_2Fin.Statement) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H)
    (hc : ∀ c : Candidate, c.valid K w → ∀ᵐ g ∂w.field K, c.available K w g → ∀ B ∈ (c.banks K w u g).disks,
      ∃ R : RoundCell, R.valid K w u (c.banks K w u g) B ∧ drawn R K u B (cut c K w u g) g) :
    ∀ᵐ g ∂w.field K, OldGraphs (fusedAt K w g u) := by
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae h47 hK hw hu
  filter_upwards [dense_ae h35 h47 hK hw hu, (ae_ball_iff hfam.1).2 fun c h => hc c (hfam.2.1 c h)] with g ⟨hG, hL, hD⟩ hR C hC hl
  have hZ : oldShape (fusedAt K w g u) (oldBanks (fusedAt K w g u)) := Classical.epsilon_spec (N60_4Fin.exists_shape hG)
  obtain ⟨t₀, ht₀, h1⟩ := late_disk hG hZ hC hl
  obtain ⟨t, ht, c, hcB, hr⟩ := hD t₀ ht₀
  obtain ⟨W, hW⟩ := lifted hG.fused (hL c hcB t ht.2 hr)
  obtain ⟨h2, h3⟩ := h1 t ht c W hr hW
  obtain ⟨h4, h5⟩ := push_disk hG ht.2 hr hW h2
  refine ⟨c, hcB, ⟨t, ht.2, hr⟩, h4, by rw [← h3]; exact h5, hR c hcB hr.1 _ h4⟩

end IGBlueprint.Lib.N64_6Fin
