import IGBlueprint.Lib.N50_2FinGbn

/-!
# Node 50.2, `LaterStep`: the right wall of the lower disk along the walk of the band

`exists_clk`: the clock of a simple curve on an arc which begins where the curve begins. `Wlk`: the right wall up to the entry of the lower disk, lifted by the
map of the band, runs along the right walk up to the leaving point of the common disk. `wlk_of`: it does.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (clH_half)
open IGBlueprint.Lib.N47_2FinLaw (Path01 path01_of)
open IGBlueprint.Lib.N29_5Fin (pk lt lineArc)

/-- **The clock of an arc of a simple curve from its first point.** -/
theorem exists_clk {Y : Curve} (hY : Y.Simple) {y₀ : ℝ} (h0 : 0 ≤ y₀) {g : ℝ → Sph} (hc : ContinuousOn g (Icc 0 y₀)) (hi : InjOn g (Icc 0 y₀))
    (hs : ∀ y ∈ Icc 0 y₀, g y ∈ Y.trace) (he : g 0 = Y.run 0) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Icc 0 y₀) ∧ StrictMonoOn ψ (Icc 0 y₀) ∧ (∀ y ∈ Icc 0 y₀, ψ y ∈ Icc (0:ℝ) 1) ∧ (∀ y ∈ Icc 0 y₀, Y.run (ψ y) = g y) ∧
      ψ 0 = 0 := by
  set ψ : ℝ → ℝ := fun y => Y.firstTime {g y} with hψ
  have hm : ∀ y ∈ Icc 0 y₀, ψ y ∈ Icc (0:ℝ) 1 := fun y _ => N4_1.firstTime_mem Y _
  have hr : ∀ y ∈ Icc 0 y₀, Y.run (ψ y) = g y := fun y hy => N47_2Fin.first_run (hs y hy)
  have z0 : (0:ℝ) ∈ Icc 0 y₀ := ⟨le_rfl, h0⟩
  have h1 : ψ 0 = 0 := hY (hm 0 z0) ⟨le_rfl, zero_le_one⟩ ((hr 0 z0).trans he)
  have hcψ : ContinuousOn ψ (Icc 0 y₀) := by
    have hl : Function.Injective Y.rep := N7_1C.injective_rep hY
    rw [continuousOn_iff_continuous_domRestrict]
    let G : Icc (0 : ℝ) y₀ → unitInterval := fun t => ⟨ψ t, hm t t.2⟩
    have hG : Continuous G := by
      rw [(Y.rep.continuous.isClosedEmbedding hl).isEmbedding.continuous_iff]
      refine (continuousOn_iff_continuous_domRestrict.1 hc).congr fun t => ?_
      show g t = Y.rep (G t)
      rw [← N17_2Chart.run_coe]; exact (hr t t.2).symm
    exact continuous_subtype_val.comp hG
  have hiψ : InjOn ψ (Icc 0 y₀) := fun x hx y hy e => hi hx hy (by rw [← hr x hx, ← hr y hy, e])
  exact ⟨ψ, hcψ, ContinuousOn.strictMonoOn_of_injOn_Icc h0 (by rw [h1]; exact (hm y₀ ⟨h0, le_rfl⟩).1) hcψ hiψ, hm, hr, h1⟩

/-- **The right wall along the right walk.** -/
structure Wlk (d : Host) (F Φ : SphereMap) (ζ : ℂ → ℂ) (j : ℤ) (W : ℝ → ℂ) (t₀ s₀ : ℝ) (v : ℝ → ℂ) (tt : ℝ → ℝ) : Prop where
  path : Path01 W
  mem01 : ∀ s ∈ Iic s₀, tt s ∈ Ico (0:ℝ) 1
  cont : ContinuousOn tt (Iic s₀)
  mono : StrictMonoOn tt (Iic s₀)
  last : tt s₀ = t₀
  run : ∀ s ∈ Iic s₀, W (tt s) = v s
  mem : ∀ s ∈ Iic s₀, v s ∈ closure H \ {0}
  log : ∀ s ∈ Iic s₀, ζ (v s) = (wal d .right).pos s + j * (2 * π * Complex.I)
  val : ∀ s ∈ Iic s₀, Φ (pt (pk ((wal d .right).pos s))) = pt (v s)
  vc : ContinuousOn v (Iic s₀)
  ent : d.V.entry = pt (pk ((wal d .right).pos s₀))
  base : v s₀ = Rch F 0
  off : ∀ r ∈ Icc 0 t₀, ∀ z ∈ closure H, z ≠ 0 → W r ≠ Rch F z

variable {d : Host} {F : SphereMap} {C : Chamber} {Z : BankPair} {Φ : SphereMap} {ζ : ℂ → ℂ} {j : ℤ}

theorem ent_fin (S : Site d) : ∃ w, d.V.entry = pt (pk w) := by
  obtain ⟨h1, -⟩ := N48_4Fin.lens_point S.walls.1.1 S.cpt (StrongMarkov.pt_mem_closure_half' le_rfl : pt 0 ∈ closure half)
  exact ⟨_, h1.symm⟩

/-- **The right wall runs along the right walk.** -/
theorem wlk_of (hc : d.clean) (S : Site d) (hT : Tame d) (hF : Fra d F C) (hZ : BandEq d F C Z) (hL : Lat d F C Z Φ ζ j)
    (hW : Wpa (wal d .right)) {t₀ : ℝ} (ht : t₀ ∈ Ico (0:ℝ) 1) (hr₀ : (Z .right).run t₀ = C.leave) :
    ∃ s₀ v tt, Wlk d F Φ ζ j (wk Z .right) t₀ s₀ v tt := by
  set a := wal d .right with ha
  obtain ⟨hA, hfin⟩ := band_arc hZ .right
  obtain ⟨hP, -, -, -⟩ := path01_of hA.simple ⟨hA.zero, hfin, hA.half⟩
  have hla := hW.line
  -- the point of time of the entry
  obtain ⟨w₀, hw₀⟩ := ent_fin S
  obtain ⟨y₀, y₁, h0, h1, h2, e1, e2⟩ := hL.lft.mem .right
  have hy : y₀ ∈ Ioo (0:ℝ) 1 := by
    rcases N29_5Fin.Icc_cases ⟨h0, h1.trans h2⟩ with rfl | rfl | h
    · rw [N29_5Fin.lineArc_zero, hw₀] at e1; exact absurd e1 (pk_ne _)
    · rw [N29_5Fin.lineArc_one, hw₀] at e1
      have h3 := N29_5Fin.pk_mem w₀
      rw [OnePoint.coe_injective e1] at h3
      exact absurd h3 N29_5Fin.one_notMem_Diam
    · exact h
  set s₀ := lt y₀ with hs₀
  have hent : d.V.entry = pt (pk (a.pos s₀)) := by rw [e1, N29_5Fin.lineArc_mid hy]
  have hwt : ∀ y ∈ Icc 0 y₀, pt (lineArc a.pos y) ∈ wallTo d .right := fun y hy' => ⟨y, y₀, hy'.1, hy'.2, hy.2.le, rfl, e1.symm⟩
  have hwt' : ∀ p ∈ wallTo d .right, ∃ y ∈ Icc 0 y₀, p = pt (lineArc a.pos y) := by
    rintro p ⟨y, y', g0, g1, g2, rfl, g3⟩
    have : y' = y₀ := N29_5Fin.lineArc_injOn hla ⟨g0.trans g1, g2⟩ ⟨hy.1.le, hy.2.le⟩ (OnePoint.coe_injective (g3.trans e1))
    exact ⟨y, ⟨g0, this ▸ g1⟩, rfl⟩
  have hsig : ∀ s ∈ Iic s₀, Real.sigmoid s ∈ Icc 0 y₀ := fun s hs => ⟨(Real.sigmoid_pos s).le, by
    rw [← N48_4Fin.sig_lt hy]; exact Real.sigmoid_monotone hs⟩
  have hsa : ∀ s, lineArc a.pos (Real.sigmoid s) = pk (a.pos s) := fun s => by
    rw [N29_5Fin.lineArc_mid (N48_4Fin.sig_mem s), N48_4Fin.lt_sig]
  -- the lifted wall
  set g : ℝ → Sph := fun y => Φ (pt (lineArc a.pos y)) with hg
  have hgw : ∀ s ∈ Iic s₀, ∃ v ∈ closure H \ {0}, g (Real.sigmoid s) = pt v ∧ ζ v = a.pos s + j * (2 * π * Complex.I) := fun s hs => by
    have h3 := hwt _ (hsig s hs)
    rw [hsa] at h3
    obtain ⟨v, k1, k2, k3⟩ := hL.wll .right _ h3
    exact ⟨v, k1, by show Φ (pt (lineArc a.pos (Real.sigmoid s))) = _; rw [hsa, k2], k3⟩
  have hg0 : g 0 = pt 0 := by
    have h3 := hwt 0 ⟨le_rfl, hy.1.le⟩
    refine over_target hc S (hL.lft.maps .right h3) ?_
    show (d.inC ∘ coverIn d.q) (Φ (pt (lineArc a.pos 0))) = _
    rw [hL.lft.eq .right _ h3, N29_5Fin.lineArc_zero, show expPacked (pt (-1)) = pt 0 from ite_eq_left rfl]
    show pt (0 + d.u) = _; rw [zero_add]
  have hgc : ContinuousOn g (Icc 0 y₀) := (hL.lft.cont .right).comp (OnePoint.continuous_coe.comp_continuousOn
    ((N29_5Fin.lineArc_continuousOn hla).mono (Icc_subset_Icc_right hy.2.le))) hwt
  have hcase : ∀ y ∈ Icc 0 y₀, y = 0 ∨ ∃ s ∈ Iic s₀, y = Real.sigmoid s := fun y hy' => by
    rcases hy'.1.eq_or_lt with h3 | h3
    · exact .inl h3.symm
    · have h4 : y ∈ Ioo (0:ℝ) 1 := ⟨h3, hy'.2.trans_lt hy.2⟩
      exact .inr ⟨lt y, (N29_5Fin.lt_strictMono.le_iff_le h4 hy).2 hy'.2, (N48_4Fin.sig_lt h4).symm⟩
  have hgi : InjOn g (Icc 0 y₀) := by
    intro x hx y hy' e
    rcases hcase x hx with rfl | ⟨s, hs, rfl⟩ <;> rcases hcase y hy' with rfl | ⟨s', hs', rfl⟩
    · rfl
    · obtain ⟨v, k1, k2, -⟩ := hgw s' hs'
      rw [hg0, k2] at e; exact absurd (OnePoint.coe_injective e).symm k1.2
    · obtain ⟨v, k1, k2, -⟩ := hgw s hs
      rw [hg0, k2] at e; exact absurd (OnePoint.coe_injective e) k1.2
    · obtain ⟨v, -, k2, k3⟩ := hgw s hs
      obtain ⟨v', -, k2', k3'⟩ := hgw s' hs'
      rw [k2, k2'] at e
      rw [OnePoint.coe_injective e, k3'] at k3
      rw [hla.inj (add_right_cancel k3)]
  have hgZ : ∀ y ∈ Icc 0 y₀, g y ∈ (Z .right).trace := fun y hy' => by
    obtain ⟨Φ', k1, k2⟩ := hZ.tr
    rw [k2 .right]
    exact .inr ⟨_, hwt y hy', lft_uniq hc S hT.lin hL.lft k1 .right (hwt y hy')⟩
  have hge : g y₀ = C.leave := by show Φ (pt (lineArc a.pos y₀)) = _; rw [← e1]; exact hL.lft.entry
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := exists_clk hA.simple hy.1.le hgc hgi hgZ (hg0.trans hA.zero.symm)
  have y0m : y₀ ∈ Icc 0 y₀ := ⟨hy.1.le, le_rfl⟩
  have hψ : ψ y₀ = t₀ := hA.simple (p3 _ y0m) (Ico_subset_Icc_self ht) ((p4 _ y0m).trans (hge.trans hr₀.symm))
  have hψI : ∀ y ∈ Icc 0 y₀, ψ y ∈ Ico (0:ℝ) 1 := fun y hy' => ⟨(p3 y hy').1, (p2.monotoneOn hy' y0m hy'.2).trans_lt (hψ ▸ ht.2)⟩
  have hwv : ∀ s ∈ Iic s₀, pt (value (g (Real.sigmoid s))) = g (Real.sigmoid s) := fun s hs => by
    obtain ⟨v, -, k2, -⟩ := hgw s hs
    rw [k2]; rfl
  refine ⟨s₀, fun s => value (g (Real.sigmoid s)), fun s => ψ (Real.sigmoid s), hP, fun s hs => hψI _ (hsig s hs), ?_, fun s hs s' hs' h => ?_, ?_, fun s hs => ?_,
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, ?_, hent, ?_, fun r hr z hz hz0 e => ?_⟩
  · exact p1.comp (show Continuous Real.sigmoid by fun_prop).continuousOn hsig
  · exact p2 (hsig s hs) (hsig s' hs') (Real.sigmoid_strictMono h)
  · show ψ (Real.sigmoid s₀) = t₀
    rw [hs₀, N48_4Fin.sig_lt hy, hψ]
  · show value ((Z .right).run (ψ (Real.sigmoid s))) = _
    rw [p4 _ (hsig s hs)]
  · obtain ⟨v, k1, k2, -⟩ := hgw s hs
    show value (g (Real.sigmoid s)) ∈ _
    rw [k2]; exact k1
  · obtain ⟨v, -, k2, k3⟩ := hgw s hs
    show ζ (value (g (Real.sigmoid s))) = _
    rw [k2]; exact k3
  · rw [hwv s hs, ← hsa]
  · intro s hs
    have h3 : g (Real.sigmoid s) ≠ pole := by rw [← hwv s hs]; exact OnePoint.coe_ne_infty _
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun s => g (Real.sigmoid s)) (N4_5.continuousAt_value h3)
      ((hgc.comp (show Continuous Real.sigmoid by fun_prop).continuousOn hsig) s hs)
  · show value (g (Real.sigmoid s₀)) = _
    rw [hs₀, N48_4Fin.sig_lt hy, hge, ← hF.strip'.1.2.1]; rfl
  · have hrI : r ∈ Ico (0:ℝ) 1 := ⟨hr.1, hr.2.trans_lt ht.2⟩
    have h3 : (Z .right).run r = (F ∘ exchange) (pt z) := by
      rw [← hF.val hz, ← e]; exact (hA.val hrI).1.symm
    obtain ⟨y, hy', e3⟩ : r ∈ ψ '' Icc 0 y₀ := intermediate_value_Icc hy.1.le p1 (by rw [p5, hψ]; exact hr)
    have h4 : g y = (F ∘ exchange) (pt z) := by rw [← p4 y hy', e3, h3]
    have h5 : (F ∘ exchange) (pt z) ∈ closure C.U := hF.strip'.1.1.1.2.2.1.mapsTo.closure_of_continuousOn hF.strip'.1.1.2 (clH_half hz)
    have h6 := hL.off .right _ (hwt y hy') (by show g y ∈ _; rw [h4]; exact h5)
    have h7 : g y = C.leave := by show Φ (pt (lineArc a.pos y)) = _; rw [h6]; exact hL.lft.entry
    rw [h4, ← hF.strip'.1.2.1] at h7
    exact hz0 (OnePoint.coe_injective (hF.strip'.2 (clH_half hz) (clH_half zero_cl) h7))

end IGBlueprint.Lib.N50_2Fin
