import IGBlueprint.Lib.N53_3FinMeA
import IGBlueprint.Lib.N53_3FinMeB
import IGBlueprint.Lib.N53_3FinMeG
import IGBlueprint.Lib.N53_3FinLoE
import IGBlueprint.Lib.N53_1FinCAsm
import IGBlueprint.Lib.N53_1FinConTop

/-!
# Node 53.3, `MeasStep`: the picture of one visit

`Sit`: the filling path `S` and the chord path `S'` of the section of the record, the cell of the label, the time `x₀` of the label on `S` and the
two feet. `sit_ae`: almost every visit has such a picture, and the past in spherical area is `S` after a change of time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin.Me

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N53_1Fin (Cfg Lay Off ck Phy Zc phy cel zc_open through_eq fst fst_mem estp_inner scale_trace phy_eq)
open IGBlueprint.Lib.N53_2Fin (Cell CCut Contacts Pas lo up exp_mem exp_zero exp_trace)
open IGBlueprint.Lib.N29_5Fin (lt pk pk_injective)

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {i : ℕ} {g : PlaneField}

/-- The picture of one visit. -/
structure Sit (G : HGraph) (c : ThinCut) (T : Set Lens) (φ ψ : Lens → ℝ → ℝ) (S S' : ℝ → ℂ) (q : Lens → ℝ → ℝ) (l : Lens) (x₀ l₀ h₀ : ℝ) : Prop where
  cfg : Cfg c.K G c.p c.h T φ ψ S S' q
  mem : l ∈ T
  cht : EqOn c.l.chart l.chart (closure half)
  crd : c.chord = N48_4Fin.crd c.K c.p c.h l
  val : N53_1Fin.valid G c
  cell : Cell c (N53_1Fin.dom G c) (Pas S' (Real.sigmoid (ψ l c.stop))) l₀ h₀
  con : Contacts c.p c.d
  thin : Thin (lo c) (up c)
  now : ck T φ ψ q x₀ = ψ l c.stop
  past : Zc (Phy S x₀) = onSphere (N53_1Fin.dom G c)
  fin : S x₀ = c.u
  part : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ W₀, CCut (c.chord.part 0 t) W₀
  late : ∀ δ > 0, ∃ t ∈ Ioo 0 c.stop, ∀ y ∈ Icc (c.newEdge .left) (c.newEdge .right), δ ≤ |y - driver c| →
    c.cut.hydroChart (realPt y) ∈ (c.chord.part 0 t).trace

/-- The label is seen at one time of the filling path. -/
theorem past_time {S : ℝ → ℂ} {v : ℂ} {n j : ℤ} (hL : Lay K G p g S) (hv : v ≠ 0) (ho : Off p v (sectorWalls p (shift g (n * p.r))))
    (hj : deck j v.log ∈ sectorInterior p (sectorWalls p (shift g (n * p.r)))) :
    ∃ x, deck n (S x) = deck j v.log ∧
      N53_1Fin.passed G ⟨K, p, shift g (n * p.r), deck j v.log⟩ = Curve.ofFun fun u => estp S (Real.sigmoid x * u) := by
  obtain ⟨t, ht, e⟩ := hL.on_path hv ho hj
  obtain ⟨g1, g2⟩ := fst_mem hL.cE ⟨t, ht, e⟩
  obtain ⟨g3, -⟩ := estp_inner g1 g2 hv
  refine ⟨lt (fst (estp S) (pt v)), ?_, ?_⟩
  · have h1 := (hL.sec hv ho hj g1).2 g2
    rw [stp_mid _ g3] at h1
    exact pk_injective (OnePoint.coe_injective h1)
  · rw [sig_lt g3]
    refine (hL.past hv ho hj).trans ?_
    exact through_eq hL.cE ⟨t, ht, e⟩ (by rw [estp_zero]; exact fun h => OnePoint.infty_ne_coe _ h)

/-- The image of the raw past in the plane. -/
theorem raw_phy {R : Curve} {S' : ℝ → ℂ} {y : ℝ} (h1 : ∀ w : ℂ, pt (pk w) ∈ R.trace ↔ w ∈ Pas S' (Real.sigmoid y)) (h2 : pt 1 ∈ R.trace)
    (h3 : pt (-1) ∉ R.trace) (h4 : ∀ x ∈ R.trace, x = pt (-1) ∨ x = pt 1 ∨ ∃ w, x = pt (pk w)) : (R.map expPacked).trace = Phy S' y := by
  have hs : R.trace ⊆ N53_2Fin.Pts := fun x hx => h4 x hx
  ext w
  constructor
  · intro hw
    rw [exp_trace hs] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    rcases h4 x hx with rfl | rfl | ⟨w, rfl⟩
    · exact absurd hx h3
    · exact .inl N42_4Fin.expPacked_one
    · rw [h1, pas_iff] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      exact .inr ⟨s, hs, (N34_5FinPrj.expPacked_pk _).symm⟩
  · rintro (rfl | ⟨s, hs', rfl⟩)
    · rw [exp_trace hs]; exact ⟨_, h2, N42_4Fin.expPacked_one⟩
    · exact (exp_mem hs _).2 ⟨0, by rw [N53_2Fin.deck_zero', h1, pas_iff]; exact ⟨s, hs', rfl⟩⟩

theorem phy_deck (S : ℝ → ℂ) (n : ℤ) : phy (fun s => deck n (S s)) = phy S := by
  funext y; unfold phy; rw [N53_1Fin.exp_deck']

theorem Phy_deck (S : ℝ → ℂ) (n : ℤ) (x : ℝ) : Phy (fun s => deck n (S s)) x = Phy S x := by unfold Phy; rw [phy_deck]

/-- The chords of the cells grow away from the driver. -/
theorem late_ae (hK : narrow K) : ∀ᵐ g ∂(criticalPair K).field K, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ δ > 0, ∃ τ ∈ Ioo 0 t,
    ∀ y ∈ Icc (((graphPath K (criticalPair K) g).part 0 t).endImage .left) (((graphPath K (criticalPair K) g).part 0 t).endImage .right),
      δ ≤ |y - (N50_2Fin.criticalStage K g).W (((graphPath K (criticalPair K) g).part 0 t).halfCut.cap 1)| →
        ((graphPath K (criticalPair K) g).part 0 t).hydroChart (realPt y) ∈ ((graphPath K (criticalPair K) g).part 0 τ).trace := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hw : (criticalPair K).ordered := N3_2.ordered_adj _ _
  have h1 : ∀ᵐ g ∂(criticalPair K).field K, Chd (graphPath K (criticalPair K) g) := by
    have h2 := N38_4Fin.critical_facts hK
    have h3 : critical K = (paired K (criticalPair K)).map Prod.fst := (N15_6.paired_fst hK0 hw).symm
    rw [h3] at h2
    have hF := N15_6.fieldGraph_graphPath hK0 hw
    have h5 : (paired K (criticalPair K)).map Prod.fst = ((criticalPair K).field K).map (graphPath K (criticalPair K)) := by
      rw [← N4_1.paired_snd' hK0 hw, Measure.map_map hF.1 measurable_snd]
      exact Measure.map_congr (hF.2.mono fun x h => h.symm)
    rw [h5] at h2
    exact (ae_of_ae_map hF.1.aemeasurable h2).mono fun g hg => N48_4Fin.chd_of_facts hg
  filter_upwards [h1, N50_2Fin.stg_ae hK.1, N63_3Fin.ray_ae hK.1] with g a1 a2 a3 t ht δ hδ
  exact late_growth a2.good a2.path a3 a1 ht hδ

/-- **The picture of almost every visit.** -/
theorem sit_ae (E : Env K G p z) (i : ℕ) : ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, ∃ T φ ψ S S' q l x₀ l₀ h₀,
    Sit G (cutAt K G p z i h) T φ ψ S S' q l x₀ l₀ h₀ ∧
      0 < ((lowVisits K G p z).past h i).sTime 1 ∧ Continuous ((lowVisits K G p z).past h i).sPath ∧ ((lowVisits K G p z).past h i).sPath 0 = pole ∧
      ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioc 0 (((lowVisits K G p z).past h i).sTime 1)) ∧ ContinuousOn τ (Ioc 0 (((lowVisits K G p z).past h i).sTime 1)) ∧
        τ (((lowVisits K G p z).past h i).sTime 1) = x₀ ∧ τ '' Ioc 0 (((lowVisits K G p z).past h i).sTime 1) = Iic x₀ ∧
        ∀ a ∈ Ioc 0 (((lowVisits K G p z).past h i).sTime 1), ((lowVisits K G p z).past h i).sPath a = phy S (τ a) := by
  have hK := E.inp.narrow
  have hp := E.sector
  have hv := E.lab.2 i
  filter_upwards [seen_ae E i, ae_restrict_of_ae E.cone, ae_restrict_of_ae E.adm.2.2.2.2.2.2, ae_restrict_of_ae (N53_1Fin.cfg_ae E.inp hp),
    ae_restrict_of_ae (N53_1Fin.off_ae hK hp hv), ae_restrict_of_ae (N48_6Fin.realStep K p hK hp), ae_restrict_of_ae (thin_ae hK hp),
    ae_restrict_of_ae (N53_2Fin.wallStep K p hK hp), ae_restrict_of_ae (N53_2Fin.cellStep K G p hK hp),
    ae_restrict_of_ae (N53_1Fin.cells_ae hK hp (N53_2Fin.ccut_ae hK)), ae_restrict_of_ae (N53_1Fin.cells_ae hK hp (late_ae hK)),
    ae_restrict_of_ae (N53_1Fin.cells_ae hK hp (N53_1Fin.thick_pair hK E.inp.fill))] with h b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
  set d := lowVisits K G p z with hd
  set n := d.pin h i with hn
  set j := d.chosen h i + n with hj
  obtain ⟨S, hL, hC⟩ := b4
  obtain ⟨T, φ, ψ, S', q, C⟩ := hC n
  obtain ⟨-, -, -, hV⟩ := b2.2 n
  obtain ⟨hv1, hv2, hv3, hv4⟩ := hV i b1
  have hin : deck j (z i).log ∈ sectorInterior p (sectorWalls p (shift h.rep (n * p.r))) := (hv4 j).2 rfl
  obtain ⟨s1, s2⟩ := b6.shf n
  have ho : Off p (z i) (sectorWalls p (shift h.rep (n * p.r))) := b5.1.shf s1 s2
  obtain ⟨x₀, hx1, hx2⟩ := past_time hL hv ho hin
  set c : ThinCut := cutAt K G p z i h with hc
  obtain ⟨Tc, l₀, h₀, hcell⟩ := b9 n (deck j (z i).log) hv1
  have hstop : c.stop ∈ Ioo (0 : ℝ) 1 := hv1.2.2.2.2.1
  obtain ⟨l, hl, -, e2, e3, e4⟩ := N53_2Fin.raw_tr c C.shape C.era.two C.occ C.stp hv1.1 hv1.2.1 C.pq hstop
  obtain ⟨p1, p2, p3, p4⟩ := N53_2Fin.pas_pts S' (sig_mem (ψ l c.stop)) e4
  have hTc : Tc = Pas S' (Real.sigmoid (ψ l c.stop)) := by
    ext w; exact (hcell.trc w).symm.trans (p1 w)
  subst hTc
  have htr : (N53_1Fin.passed G c).trace = Phy S x₀ := by
    rw [phy_eq]
    exact (congrArg Curve.trace hx2).trans (scale_trace hL.cE ⟨(sig_mem x₀).1, (sig_mem x₀).2.le⟩)
  have hcl : IsClosed (Phy S x₀) := by
    have := N53_1Fin.phy_closed C.era.one x₀
    rwa [Phy_deck] at this
  have hpast : Zc (Phy S x₀) = onSphere (N53_1Fin.dom G c) := by
    rw [N53_1Fin.dom_sphere (by rw [htr]; exact .inl rfl) (by rw [htr]; exact hcl), htr]; rfl
  refine ⟨T, φ, ψ, fun s => deck n (S s), S', q, l, x₀, l₀, h₀, ?_, ?_⟩
  · refine ⟨C, hl, e2, e3, hv1, hcell, b8 n, b7 n, ?_, ?_, hx1, fun t ht => ⟨_, b10 n c.l hv1.1 hv1.2.1 t ht⟩, b11 n c.l hv1.1 hv1.2.1 _ hstop⟩
    · refine zc_inj C.era ?_
      have h5 : zeroComponent (c.raw.map expPacked).trace = onSphere (N53_1Fin.dom G c) := hv1.2.2.2.2.2.2.2.2.2.2.1
      rw [← C.era.zc_eq, Phy_deck, hpast, ← h5, raw_phy p1 p2 p3 p4]; rfl
    · rw [Phy_deck]; exact hpast
  · rw [phy_deck]
    have hT : d.time h i ∈ unitInterval := (N17_2Step.firstTime_spec b1).1
    refine tour E.lab.1 b3 hT hL.cE (fun s t hst => ?_) (hv2.symm.trans hx2)
    obtain ⟨O, o1, o2, o3⟩ := N53_1Fin.run_fat C.era.one C.era.inj C.era.full (fun l hl => b12 n l (C.occ l hl).1 (C.occ l hl).2) hst
    by_contra hn'
    push Not at hn'
    obtain ⟨w, hw⟩ := o2
    have key : ∀ y ∈ O, pt y = phy S s := fun y hy => by
      obtain ⟨t', ht', rfl⟩ := o3 hy
      rw [← hn' t' (Ioo_subset_Icc_self ht'), ← phy_deck S n]; rfl
    have h1 : O = {w} := Subset.antisymm (fun y hy => OnePoint.coe_injective ((key y hy).trans (key w hw).symm)) (singleton_subset_iff.2 hw)
    exact not_isOpen_singleton w (h1 ▸ o1)

end IGBlueprint.Lib.N53_3Fin.Me
