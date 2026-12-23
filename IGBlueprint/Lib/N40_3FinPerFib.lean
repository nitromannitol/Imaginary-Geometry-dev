import IGBlueprint.Lib.N40_3FinPerWin
import IGBlueprint.Lib.N28_2P3Joint

/-!
# Node 40.3: the reading after a landing, at a fixed state

`fibre_land`: at a fixed state with the weight `v` at the tip, for almost every disk pair, every ray which continues the state
by the pair is read from its field in all inlays with a given base point, if the other marks are not seen in the region.
`fibre_read`: hence the ray is read from the field after a landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2
open IGBlueprint.Lib.N28_2P3
open IGBlueprint.Lib.N22_1Fin (Leaves SamePast Adm)
open IGBlueprint.Lib.N27_1Fin (phys)
open IGBlueprint.Lib.N24_3Fin (F)
open IGBlueprint.Lib.N24_1Fin (geo_of_valid surv_of_kernels)

/-- A mark is not at the pole of the opening. -/
theorem mark_pole {a : CircleWord} {ρ r : ℝ} {E : Side} {e : PlaneRay} {τ : ℝ} (haw : a.w = -e.U τ)
    (hl : a.ordered) (hr : r ∈ Ioo 0 fullTurn) (hB : ∀ i, a.gap i ≠ r) (i : a.Idx) :
    cis (a.v i) ≠ cis a.w * star (seat r) / seat r := fun h => by
  have h0 : cis a.w * star (seat r) / seat r = cis (-e.U τ + r) := by
    rw [haw]; exact pole_opn ρ hr E e τ
  rw [h0, ← haw] at h
  unfold cis at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h3 : a.v i = a.w + r + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have h4 : a.gap i = r + (n + a.turns i : ℤ) * (2 * π) := by
    unfold CircleWord.gap CircleWord.offset; rw [h3]; push_cast; ring
  have h5 := hl.2 i
  have h6 := hB i
  rw [h4] at h5 h6
  have hπ := Real.pi_pos
  have hr2 : r < 2 * π := hr.2
  have h7 : (-1 : ℝ) < ((n + a.turns i : ℤ) : ℝ) := by
    by_contra h8; nlinarith [h5.1, not_lt.1 h8]
  have h8 : ((n + a.turns i : ℤ) : ℝ) < 1 := by
    by_contra h9; nlinarith [h5.2, not_lt.1 h9, hr.1]
  have h9 : -1 < n + a.turns i := by exact_mod_cast h7
  have h10 : n + a.turns i < 1 := by exact_mod_cast h8
  have h11 : n + a.turns i = 0 := by omega
  rw [h11] at h6
  exact h6 (by simp)

/-- The curve in the half-plane does not look at the ray after the exit. -/
theorem tail_exit {o : Opening} {b : PlaneRay} {V : Window} {τ : ℝ} (hτ : τ ≤ b.exitTime V) :
    tail o (b.exitRay V) τ (b.exitTime V) = tail o b τ (b.exitTime V) := by
  refine N23_1Fin.ofFun_congr fun u => ?_
  have hb : 0 ≤ b.exitTime V - τ := sub_nonneg.2 hτ
  have h4 := N25_6Fin.tip_stopped (a := b) 0 (s := τ) (T := b.exitTime V) (t := ((b.exitTime V - τ) * (u : ℝ)).toNNReal) (by
    rw [Real.coe_toNNReal _ (mul_nonneg hb u.2.1)]
    nlinarith [u.2.2])
  have h5 : b.addIndex 0 = b := by
    show (⟨fun s => b.U s + (0 : ℤ) * fullTurn, b.X, b.η⟩ : PlaneRay) = b
    simp
  rw [h5] at h4
  show sinv o _ = sinv o _
  rw [h4]; rfl

variable {p : Seed} {a : CircleWord} {e : PlaneRay} {τ : ℝ} {E : Side} {v : ℝ} {V : Window} {l : Sheet} {D : Set ℂ}
  {L : CircleWord → Measure DiskPair}

/-- What the state gives: the word `a` at the tip of the ray `e` at the time `τ`, and marks which are not seen in `D`. -/
structure Seen (p : Seed) (a : CircleWord) (e : PlaneRay) (τ : ℝ) (E : Side) (v : ℝ) (D : Set ℂ) : Prop where
  sums : Sums p a
  geo : e.geometricTo τ
  w : a.w = -e.U τ
  tip : TipW a E v
  X : e.X τ = E.select 0 fullTurn
  off : ∀ i, a.gap i ∈ Ioo 0 (2 * π) → F (e.trace τ) (cis (a.v i)) ∉ D

/-- **The reading at a fixed state in all inlays with a given base point.** -/
theorem fibre_land (hp : p.good) (hk : flowing p.q) (hS : Seen p a e τ E v D) (hz : l.z = 0) (hD : IsOpen D)
    (hDV : D ⊆ points V) (hl : l.over (win D)) (u : ℂ) {N : Nest} (hN : N.valid) {r : ℝ} (hr : r ∈ Ioo 0 fullTurn)
    (hrB : ∀ i, a.gap i ≠ r) (hL : DiskKernels p.q p.b p.C L) :
    ∀ᵐ y ∂L a, ∀ (b : PlaneRay) (h : PlaneField), Cnt p e τ y b h → Leaves V b → Adm p V (b.exitRay V) → τ < b.exitTime V →
      ∀ (G : ℂ → ℂ) (β : ℂ → ℝ) (χ : ℂ → ℂ) (α : ℂ → ℝ), Inlay N (seen D (e.trace τ) (opn p.ρ r E e τ)) (G Complex.I) G β →
        phys (e.trace τ) (opn p.ρ r E e τ) (G Complex.I) = u →
        (∀ z ∈ Hb N.outer, G z ≠ seat r ∧ phys (e.trace τ) (opn p.ρ r E e τ) (G z) = χ z ∧ χ z ∈ D) → Lift H χ α →
          ReadsIn p.q v E N G χ α (tail (opn p.ρ r E e τ) b τ (b.exitTime V)) (l.field (win D) p h) := by
  set o := opn p.ρ r E e τ with ho
  have hK := N24_3Fin.hull_trace hS.geo le_rfl
  have hoz : 0 < o.z.im := one_pos
  have hop : IsOpen (seen D (e.trace τ) o) := (phys_cont hK hoz).isOpen_inter_preimage (isOpen_Hp _) hD
  have hsub : seen D (e.trace τ) o ⊆ H := fun w hw => hw.1.1
  have hHb : H ⊆ Hb N.outer := subset_union_left
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hpD : points (win D) = D := hD.interior_eq
  by_cases hex : ∃ (G : ℂ → ℂ) (β : ℂ → ℝ) (χ : ℂ → ℂ) (α : ℂ → ℝ), Inlay N (seen D (e.trace τ) o) (G Complex.I) G β ∧
      phys (e.trace τ) o (G Complex.I) = u ∧
      (∀ z ∈ Hb N.outer, G z ≠ seat r ∧ phys (e.trace τ) o (G z) = χ z ∧ χ z ∈ D) ∧ Lift H χ α
  swap
  · exact ae_of_all _ fun y b h _ _ _ _ G β χ α h1 h2 h3 h4 => absurd ⟨G, β, χ, α, h1, h2, h3, h4⟩ hex
  obtain ⟨G, β, χ, α, hG, hu, hχ, hα⟩ := hex
  have hv := hS.tip.gt hS.sums.legal
  have hready := N4_6.ready_one E hv
  obtain ⟨N', hN', hN1, hN2, hN3⟩ := nest_goal N _ _ G β hN hsub hG
  -- the two openings
  obtain ⟨o1, o2, o3⟩ := open_goal p.ρ r E e τ hp.2 hr hS.X
  have hmk := mark_pole (ρ := p.ρ) (E := E) hS.w hS.sums.legal.1 hr hrB
  have hsz : (seat r).im = 1 := rfl
  obtain ⟨x₁, -, t2, t3⟩ := exists_anchor _ (finite_marks (⟨a, seat r, 1 / 16, 0⟩ : Opening).word) 1 (Or.inl rfl)
  set o' : Opening := ⟨a, seat r, 1 / 16, x₁⟩ with ho'
  have hv' : o'.valid := valid_of hS.sums.legal hsz hmk t2 t3
  have hw' : o'.a.w = o.a.w := hS.w
  have hz' : o'.z = o.z := rfl
  have hsum : (∑ i, o.a.ρ i = p.ρ) ∧ ∑ i, o.a.ρ i * o.a.offset i = p.ρ * (2 * π) := sums_one _ _ _
  have hπ := Real.pi_pos
  have hX : e.X τ ∈ Icc 0 fullTurn := by
    rw [hS.X]; cases E
    · exact ⟨le_rfl, by show 0 ≤ fullTurn; unfold fullTurn; positivity⟩
    · exact ⟨by show 0 ≤ fullTurn; unfold fullTurn; positivity, le_rfl⟩
  have hcal : o'.calibration p.q p.b p.C = 0 := by
    refine calib_zero hw' hz' hv' o1 ?_ (by rw [hsum.1]; exact hS.sums.tot) (by rw [hsum.2]; exact hS.sums.off)
    exact N24_1Fin.calibration_zero hp o1 o2 (U := e.U τ) (X := e.X τ) hX rfl
  have hstr : o'.a.strength p.q = o.a.strength p.q := by
    unfold CircleWord.strength CircleWord.total
    rw [hsum.1, show ∑ i, o'.a.ρ i = p.ρ from hS.sums.tot]
  have hne : o.z ∉ closure (points N'.outer.inside) := fun h => by
    obtain ⟨w, hw, he⟩ := hN1 h
    exact (hχ w hw).1 he
  have hus : o.usable N' := ⟨o1, hN', hne⟩
  have hus' : o'.usable N' := ⟨hv', hN', hne⟩
  -- the other marks
  have hoff : ∀ i, o'.a.gap i ∈ Ioo 0 (2 * π) → o'.location i ∉ N'.outer.flat := fun i hi h1 => by
    obtain ⟨w, hw, he⟩ := hN1 (N37_3.mem_closure_points hN'.2.2.1 h1)
    have h2 := N27_1Fin.f_location hoz (o := o') hmk i
    refine hS.off i hi ?_
    have h3 : o'.f = o.f := f_eq hw' hz'
    rw [show cis (a.v i) = cis (o'.a.v i) from rfl, ← h2, ← he, h3]
    have h4 := (hχ w hw).2
    show phys (e.trace τ) o (G w) ∈ D
    rw [h4.1]; exact h4.2
  have hmap : MapsTo (phys (e.trace τ) o) (closure (points N'.outer.inside)) (points (win D) ∩ points V) := fun z hz' => by
    obtain ⟨y, hy, rfl⟩ := hN1 hz'
    obtain ⟨-, h1, h2⟩ := hχ y hy
    rw [h1, hpD]; exact ⟨h2, hDV h2⟩
  have hBv : (launchOf (.one E 0 v) G β).valid N := hG.valid hN hsub hready
  have hexp := N4_1.experiment_aemeasurable hN' (N37_3.idLaunch_valid hN' hready) hp.1
  have hpr : IsProbabilityMeasure (paired p.q (.one E 0 v)) := N4_1.isProbabilityMeasure_paired hp.1 hready.1
  have hpr' : IsFiniteMeasure (paired p.q (N37_3.idLaunch (.one E 0 v)).word) := by
    show IsFiniteMeasure (paired p.q (.one E 0 v)); infer_instance
  -- the good chords
  have hgood : ∀ᵐ w ∂paired p.q (.one E 0 v), (w.1.Simple ∧ halfChord w.1) ∧
      landG p.q v E N ((launchOf (.one E 0 v) G β).localField N p.q w.2) = (launchOf (.one E 0 v) G β).segment N w.1 ∧
      ∀ i : Side, BankVal N i ((launchOf (.one E 0 v) G β).localField N p.q w.2) ((Word.one E 0 v).heights p.q i.sign) := by
    have h1 := N5_3Fin.legal_good ⟨hk.1, hk.2.le⟩ (N27_4Fin.one_legal (s := E) hv)
    rw [← N15_6.paired_fst hk.1 hready.1] at h1
    have h2 : ∀ᵐ w ∂paired p.q (.one E 0 v), N5_3Fin.Good w.1 := ae_of_ae_map measurable_fst.aemeasurable h1
    exact h2.and (N28_2P1.landG_launch hk hv E hN hBv (hG.matches hN p.q v E))
  have h1 : ∀ᵐ u ∂(N37_3.idLaunch (.one E 0 v)).experiment N' p.q, ∃ w : Curve × HField,
      ((w.1.Simple ∧ halfChord w.1) ∧
        landG p.q v E N ((launchOf (.one E 0 v) G β).localField N p.q w.2) = (launchOf (.one E 0 v) G β).segment N w.1 ∧
        ∀ i : Side, BankVal N i ((launchOf (.one E 0 v) G β).localField N p.q w.2) ((Word.one E 0 v).heights p.q i.sign)) ∧
      u = ((N37_3.idLaunch (.one E 0 v)).segment N' w.1, (N37_3.idLaunch (.one E 0 v)).localField N' p.q w.2) :=
    ae_map_ae hexp (hgood.mono fun w hw => ⟨w, hw, rfl⟩)
  have hSv := surv_of_kernels hp.1 (geo_of_valid hus'.1) hv'.1 hL
  obtain ⟨-, -, hAE, hEq⟩ := N25_6Fin.window_law hp.1 hus' hSv
  have h2 := hEq.1.ae_le ((window_one hp.1 hus' hS.tip hoff).1.ae_le h1)
  filter_upwards [ae_of_ae_map hAE h2, window_exit hp hL hus hus' hw' hz' hstr hcal hS.geo le_rfl fun z hz' => (hmap hz').2]
    with y ⟨w, ⟨⟨hs, hc⟩, hLw, hb⟩, he⟩ hx b h hC hlv hA hlt G' β' χ' α' hG' hu' hχ' hα'
  rw [N37_3.segment_id hN' _ hc.1 hc.2.2, N37_3.localField_id hN'] at he
  have hsp : SamePast b (b.exitRay V) (b.exitTime V) := SamePast.absolute b _
  have hexit : (b.exitRay V).exitTime V = b.exitTime V := N22_1Fin.exitTime_congr hsp hlv le_rfl
  have hx1 : (b.exitRay V).absolute τ = e.absolute τ := by
    rw [← absolute_congr hC.past]; exact (absolute_congr (hsp.mono hlt.le)).symm
  have h5 := reads_weight hv hp hz hl (le_top : win D ≤ (⊤ : Window)) hS.geo le_rfl rfl hus hN (fun z hz => hz.1) hG
    (fun z hz => (hχ z (hHb hz)).2.1) hα (fun z hz => by rw [hpD]; exact (hχ z (hHb hz)).2.2) hmap hN2 hN3 hx1 hA
    (by rw [hexit]; exact hlt) hs hc hLw hb ((hx b h hC hlv hlt.le).trans he)
  rw [hexit, tail_exit hlt.le] at h5
  -- another inlay
  have hGm : MapsTo G H (seen D (e.trace τ) o) := fun w hw => connectedComponentIn_subset _ _ (hG.bij.mapsTo hw)
  have hGm' : MapsTo G' H (seen D (e.trace τ) o) := fun w hw => connectedComponentIn_subset _ _ (hG'.bij.mapsTo hw)
  have hzz : G' Complex.I = G Complex.I := phys_injOn hK hoz (hGm' hI).1 (hGm hI).1 (hu'.trans hu.symm)
  rw [hzz] at hG'
  obtain ⟨b1, b2⟩ := inlay_unique hN hop hsub hG hG'
  refine ReadsIn.congr hN b2 (fun w hw => ?_) ?_ ?_ (fun w hw => by rw [hpD]; exact (hχ w (hHb hw)).2.2) hα hα' h5
  · rw [← (hχ w (hHb hw)).2.1, ← (hχ' w (hHb hw)).2.1, b1 hw]
  · exact ((phys_diff hK hoz).comp hG.holo fun w hw => (hGm hw).1).congr fun w hw => ((hχ w (hHb hw)).2.1).symm
  · intro x hx' y' hy' hxy
    refine hG.bij.injOn hx' hy' (phys_injOn hK hoz (hGm hx').1 (hGm hy').1 ?_)
    rw [(hχ x (hHb hx')).2.1, (hχ y' (hHb hy')).2.1]; exact hxy

/-- **The reading after a landing at a fixed state.** -/
theorem fibre_read (hp : p.good) (hk : flowing p.q) (hS : Seen p a e τ E v D) (hz : l.z = 0) (hD : IsOpen D)
    (hDV : D ⊆ points V) (hl : l.over (win D)) (u : ℂ) {N : Nest} (hN : N.valid) (hL : DiskKernels p.q p.b p.C L) :
    ∀ᵐ y ∂L a, ∀ (b : PlaneRay) (h : PlaneField), Cnt p e τ y b h → Leaves V b → Adm p V (b.exitRay V) → τ < b.exitTime V →
      N28_1Fin.GoodPlane b → (∃ q < τ, b.η τ ∈ b.trace q ∧ ∀ v ∈ Ioo q τ, b.η v ∉ b.trace q) →
      ∀ (E' : Side) (χ : ℂ → ℂ) (α : ℂ → ℝ), Lands D (b.trace τ) u N E' b.η τ χ → Lift H χ α →
        ∃ τ' ∈ Ioc τ (b.exitTime V), LandRead p.q N E' χ α (l.field (win D) p h) b.η τ τ' := by
  obtain ⟨A, hA, hAN⟩ := shrink_goal N hN
  have h1 : ∀ᵐ y ∂L a, ∀ r : ℚ, (r : ℝ) ∈ Ioo 0 fullTurn → (∀ i, a.gap i ≠ r) → ∀ (b : PlaneRay) (h : PlaneField),
      Cnt p e τ y b h → Leaves V b → Adm p V (b.exitRay V) → τ < b.exitTime V →
      ∀ (G : ℂ → ℂ) (β : ℂ → ℝ) (χ : ℂ → ℂ) (α : ℂ → ℝ),
        Inlay (reouter N A) (seen D (e.trace τ) (opn p.ρ r E e τ)) (G Complex.I) G β →
        phys (e.trace τ) (opn p.ρ r E e τ) (G Complex.I) = u →
        (∀ z ∈ Hb (reouter N A).outer, G z ≠ seat r ∧ phys (e.trace τ) (opn p.ρ r E e τ) (G z) = χ z ∧ χ z ∈ D) → Lift H χ α →
          ReadsIn p.q v E (reouter N A) G χ α (tail (opn p.ρ r E e τ) b τ (b.exitTime V)) (l.field (win D) p h) := by
    refine ae_all_iff.2 fun r => ?_
    by_cases hr : (r : ℝ) ∈ Ioo 0 fullTurn
    swap
    · exact ae_of_all _ fun _ h => absurd h hr
    by_cases hB : ∀ i, a.gap i ≠ r
    swap
    · exact ae_of_all _ fun _ _ h => absurd h hB
    exact (fibre_land hp hk hS hz hD hDV hl u hA hr hB hL).mono fun y hy _ _ => hy
  filter_upwards [h1] with y hy b h hC hlv hadm hlt hgp hret E' χ α hLa hα
  have hg : b.geometricTo (b.exitTime V) := hC.gen _
  have hXb : b.X τ = e.X τ := hC.past.X (mem_Iic.2 le_rfl)
  have hEE : E' = E := by
    have h2 := side_goal b τ D u N E' χ hgp hret hD hN hLa
    rw [hXb, hS.X] at h2
    have hπ : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
    cases E <;> cases E' <;> first | rfl | (simp [Side.select] at h2; exact absurd h2 (by linarith))
  subst hEE
  obtain ⟨r, hr, hrB, G, β, hI, hG⟩ := chart_off p.ρ E' hg hlt hN hA hAN hLa (B := range a.gap) (finite_range _)
  have htr : b.trace τ = e.trace τ := hC.past.trace le_rfl
  have hoe : opn p.ρ r E' b τ = opn p.ρ r E' e τ := opn_past (absolute_congr hC.past) _ _ _
  have hAO : A.valid := hA.2.2.1
  have hχD : ∀ w ∈ Hb A, χ w ∈ D := by
    rintro w (hw | ⟨t, ht, rfl⟩)
    · exact (connectedComponentIn_subset _ _ (hLa.bij.mapsTo hw)).1
    · rcases hAN (N28_2P2.flat_mem_closure hAO (Ioo_subset_Icc_self ht)) with h4 | ⟨t', ht', h4⟩
      · exact absurd (show 0 < ((t : ℝ) : ℂ).im from h4) (by simp)
      · rw [← h4]
        exact hLa.maps (N28_2P2.flat_mem_closure hN.2.2.1 (Ioo_subset_Icc_self ht'))
  have hphI : phys (b.trace τ) (opn p.ρ r E' b τ) (G Complex.I) = u := by
    rw [(hG _ (Or.inl (by show 0 < Complex.I.im; simp))).2]; exact hLa.base
  have h6 := hy r hr (fun i hi => hrB ⟨i, hi⟩) b h hC hlv hadm hlt G β χ α (by rw [← hoe, ← htr]; exact hI)
    (by rw [← hoe, ← htr]; exact hphI) (fun z hz' => by rw [← hoe, ← htr]; exact ⟨(hG z hz').1, (hG z hz').2, hχD z hz'⟩) hα
  rw [← hoe] at h6
  obtain ⟨τ', h7, h8⟩ := rides_tail (N := reouter N A) hg le_rfl hlt hr hA (hS.tip.gt hS.sums.legal) hI hG h6
  exact ⟨τ', h7, landRead_reouter h8⟩

end IGBlueprint.Lib.N40_3Fin
