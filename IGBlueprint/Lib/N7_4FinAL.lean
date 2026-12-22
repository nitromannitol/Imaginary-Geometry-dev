import IGBlueprint.Lib.N7_4FinAK
import IGBlueprint.Lib.N7_3FinTwo
import IGBlueprint.Lib.N9_4FinCnjF
import IGBlueprint.S07

/-!
# Node 7.4: the walks in the pocket of a line as an increasing limit of measurable values

`Dp k s u Φ m (M, A)`: the value of the second pass, with at most `m` pieces, given the line `M` and the walk
`A` of the first pass in its pocket. `buf_sup`: the mean of `Φ` over the two walks in the pocket of `M`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Trav Emb Walk Side1 near seen flM realPt_mem realPt_inj sign_ne sign_opp realPt_zero)
open IGBlueprint.Lib.N9_4Fin (dnPay2 Ψ2 E2 wmap)
open IGBlueprint.Lib.N3_2 (wallChart fillChart BankMap)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {u : Wall}

/-! ### The first walk in the pocket -/

def loG (s : Side) : Set ((Curve × Curve) × Curve) :=
  {q | Function.Injective (wallChart s q.1.1) ∧ q.2.trace ⊆ closure half ∧ imgB (wallChart s q.1.1, q.2) = q.1.2}

theorem measurableSet_loG (s : Side) : MeasurableSet (loG s) := by
  have hM : Measurable fun q : (Curve × Curve) × Curve => wallChart s q.1.1 :=
    (N3_2.measurable_wallChart s).comp (measurable_fst.comp measurable_fst)
  refine (hM N3_2.bankMap_injective).inter
    ((measurable_snd (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet).inter ?_)
  exact measurableSet_eq_fun (measurable_imgB.comp (hM.prodMk measurable_snd)) (measurable_snd.comp measurable_fst)

theorem inj_fill {F : BankMap} (h : Function.Injective F) : InjOn (fillChart F) (closure half) := fun p hp q hq e => by
  rw [N3_2.fill_at F hp, N3_2.fill_at F hq] at e
  exact congrArg Subtype.val (h e)

theorem exists_lo (s : Side) : ∃ g : Curve × Curve → Curve, Measurable g ∧ ∀ x y, (x, y) ∈ loG s → y = g x := by
  refine N7_3Fin.exists_of_graph (measurableSet_loG s) fun x y y' h h' => ?_
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨-, h4, h5⟩ := h'
  have e := h3.trans h5.symm
  unfold imgB at e
  rw [ite_eq_left h2, ite_eq_left h4] at e
  exact N9_4Fin.map_inj' (N3_2.fill_cont _) (inj_fill h1) h2 h4 e

/-- The walk `A` read in the pocket of `M`. -/
def lo (s : Side) : Curve × Curve → Curve := (exists_lo s).choose

theorem measurable_lo (s : Side) : Measurable (lo s) := (exists_lo s).choose_spec.1

theorem lo_eq {M : Curve} (hM : Line M) (hg : M ∈ Gd s) {A : Curve} (hA : A.trace ⊆ closure half) :
    lo s (M, A.map (pk s M).chart) = A := by
  refine ((exists_lo s).choose_spec.2 _ _ ⟨?_, hA, ?_⟩).symm
  · intro a b e
    have h1 : fillChart (wallChart s M) a = fillChart (wallChart s M) b := by
      rw [N3_2.fill_at _ a.2, N3_2.fill_at _ b.2]; exact e
    rw [wch_eq hM hg a.2, wch_eq hM hg b.2] at h1
    exact Subtype.ext ((side1_pk hM hg).emb.inj a.2 b.2 h1)
  · unfold imgB
    rw [ite_eq_left hA]
    exact N17_2Chart.map_congr hA (wch_eq hM hg)

/-- The chart of the region between `A` and `M`. -/
def gB (s : Side) (p : Curve × Curve) : BankMap :=
  bk (fillChart (wallChart s p.1) ∘ fillChart (wallChart s.opp (lo s p)))

theorem measurable_gB (s : Side) : Measurable (gB s) := by
  refine measurable_bk.comp (Measurable.of_eval fun z => ?_)
  refine N7_3Fin.measurable_fillChart.comp (((N3_2.measurable_wallChart s).comp measurable_fst).prodMk ?_)
  exact N7_3Fin.measurable_fillChart.comp
    (((N3_2.measurable_wallChart s.opp).comp (measurable_lo s)).prodMk measurable_const)

theorem line_side {A : Curve} (h : Side1 s A (incident A s.opp.sign)) : Line A ∧ A ∈ Gd s.opp :=
  ⟨line_of h.walk.start h.walk.sub h.simple h.fin, h.fin, h.simple, h.walk.off⟩

theorem gB_eq {M : Curve} (hM : Line M) (hg : M ∈ Gd s) {A : Curve} (hA : Side1 s A (incident A s.opp.sign)) :
    gB s (M, A.map (pk s M).chart) = bk ((pk s M).chart ∘ ret s A) := by
  obtain ⟨hL, hG⟩ := line_side hA
  refine bk_congr fun p hp => ?_
  have h1 : fillChart (wallChart s.opp A) p = ret s A p := wch_eq hL hG hp
  show fillChart (wallChart s M) (fillChart (wallChart s.opp (lo s (M, A.map (pk s M).chart))) p) = _
  rw [lo_eq hM hg hA.walk.sub, h1]
  exact wch_eq hM hg (hA.emb.maps hp)

/-! ### The wall of the second pass -/

/-- The word of the second pass. -/
def dwd (k : ℝ) (s : Side) (u : Wall) (p : Curve × Curve) : Word :=
  passWord k s.opp (flM (N7_3Fin.rem s (u, gB s p)))

theorem measurable_dwd : Measurable (dwd k s u) :=
  (N7_3Fin.measurable_passWord k s.opp).comp (N7_3Fin.measurable_flM.comp ((N7_3Fin.measurable_rem s).comp
    (measurable_const.prodMk (measurable_gB s))))

/-- The payoff of the second pass. -/
def GP (s : Side) (Φ : Curve × WalkPair → ℝ≥0∞) (q : (Curve × Curve) × Curve) : ℝ≥0∞ :=
  Φ (q.1.1, (q.1.2, imgB (bk (fillChart (gB s q.1) ∘ exchange), q.2)))

theorem measurable_GP {Φ : Curve × WalkPair → ℝ≥0∞} (hΦ : Measurable Φ) : Measurable (GP s Φ) := by
  refine hΦ.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk
    (measurable_imgB.comp (Measurable.prodMk (measurable_bk.comp (Measurable.of_eval fun z => ?_))
      measurable_snd))))
  exact N7_3Fin.measurable_fillChart.comp (((measurable_gB s).comp measurable_fst).prodMk measurable_const)

/-- The value of the second pass with at most `m` pieces. -/
def Dp (k : ℝ) (s : Side) (u : Wall) (Φ : Curve × WalkPair → ℝ≥0∞) (m : ℕ) (p : Curve × Curve) : ℝ≥0∞ :=
  VV k s.opp (GP s Φ) m (p, st0 (dwd k s u p))

theorem measurable_Dp {Φ : Curve × WalkPair → ℝ≥0∞} (hΦ : Measurable Φ) (m : ℕ) : Measurable (Dp k s u Φ m) :=
  (measurable_VV (measurable_GP hΦ) m).comp (measurable_id.prodMk
    (measurable_const.prodMk (measurable_dwd.prodMk measurable_const)))

/-! ### Seen walls -/

/-- The chart of the pocket keeps the free ray. -/
theorem ray_iff {M : Curve} (h : Side1 s.opp M (incident M s.sign)) {p : Sph} (hp : p ∈ closure half) :
    (incident M s.sign).chart p ∈ s.physicalRay ↔ p ∈ s.physicalRay := by
  have hoo := opp_opp s
  rcases N7_3Fin.closed_cases hp with h1 | h1 | ⟨x, rfl⟩
  · constructor
    · rintro ⟨v, -, e⟩
      exact absurd (h.emb.up h1) (e ▸ N7_3Fin.realPt_not_half v)
    · rintro ⟨v, -, e⟩
      exact absurd h1 (e ▸ N7_3Fin.realPt_not_half v)
  · rw [h1, h.ends.2]
  · constructor
    · intro h2
      refine ⟨x, ?_, rfl⟩
      have := h.of_opp (y := x) (by rw [hoo]; exact h2)
      rwa [hoo] at this
    · rintro ⟨v, hv, e⟩
      have := h.to_opp (y := v) (by rw [hoo]; exact hv)
      rwa [hoo, e] at this

/-- **A wall seen from the pocket.** -/
theorem seen_comp {M : Curve} (h : Side1 s.opp M (incident M s.sign)) (hu : u.valid) {f : SphereMap}
    (hf : ∀ y : ℝ, f (realPt y) ∈ closure half) (y : ℝ) :
    seen s (u.inSide (incident M s.sign)) f y = seen s u ((incident M s.sign).chart ∘ f) y := by
  have h1 : near s f y ↔ near s ((incident M s.sign).chart ∘ f) y :=
    eventually_congr (Eventually.of_forall fun x => (ray_iff h (hf x)).symm)
  unfold seen
  by_cases hn : near s f y
  · rw [ite_eq_left hn, ite_eq_left (h1.1 hn)]
    obtain ⟨x, hx, e⟩ := real_mem hn.self_of_nhds
    have hv := (inSide_facts h hu).2.2 x (show 0 ≤ s.sign * x from le_of_lt hx)
    rw [Function.comp_apply, e]
    exact hv
  · rw [ite_eq_right hn, ite_eq_right fun h => hn (h1.2 h)]

/-- **The remaining wall of the pass in the pocket.** -/
theorem rem_pocket {M : Curve} (h : Side1 s.opp M (incident M s.sign)) (hu : u.valid) {p : Pass}
    (hp : p.good) (hs : p.side = s) (hd : p.data = u.inSide (incident M s.sign)) :
    p.remaining = N7_3Fin.rem s (u, bk ((incident M s.sign).chart ∘ ret s p.arc)) ∧ p.remaining.valid ∧
      ∀ i, p.remaining.diff i ≠ 0 := by
  subst hs
  have hS := (N7_3Fin.side1_incident (s := p.side) (A := p.arc)
    ⟨hp.2.1.1, hp.2.1.2.2, hp.2.2.2.1⟩ hp.2.2.1 hp.2.1.2.1).2
  have hd1 : p.describes p.remaining := hp.2.2.2.2.2.2.1
  refine ⟨N7_3Fin.rem_of (h.emb.comp hS.emb) hd1.1 hd1.2.1 (hd1.2.2.mono fun r hr => ?_), hd1.1, hd1.2.1⟩
  rw [hr.trans (N7_3Fin.exposed_eq p r), hd]
  exact seen_comp h hu (fun y => hS.emb.maps (realPt_mem y)) _

/-! ### The walks in the pocket -/

/-- **The mean over the walks in the pocket of a line.** -/
theorem buf_sup (hk : ordinary k) (hu : u.valid) {Φ : Curve × WalkPair → ℝ≥0∞} (hΦ : Measurable Φ) {M : Curve}
    (hM : Line M) (hg : M ∈ Gd s) : ∫⁻ x, Φ (M, x) ∂bufferedWalks k s u M =
      ⨆ m, ⨆ n, VV k s (Dp k s u Φ m) n (M, uini k s u M) := by
  have h1 : Side1 s.opp M (incident M s.sign) := side1_pk hM hg
  obtain ⟨hv, -, -⟩ := inSide_facts h1 hu
  set χ := (incident M s.sign).chart with hχ
  set v := u.inSide (incident M s.sign) with hvd
  have hc : ContinuousOn χ (closure half) := h1.emb.cont
  have hB : Base k s v := base_of (fun k s u hk hu => IGBlueprint.n7_3 k s u hk hu) hk hv
  have hw : Measurable (wmap χ) := (N9_4Fin.wmap_cont hc).measurable
  have hgm : Measurable fun ab : WalkPair => Φ (M, wmap χ ab) := hΦ.comp (measurable_const.prodMk hw)
  have hP : (Curve.const (pt 0)).finish = χ (pt 0) := by
    rw [show χ (pt 0) = pt 0 from h1.ends.1]; exact (N8_4Fin.const_ends _).2
  have hi : Inw k s (st0 (passWord k s v)) := inw_ini hk hv
  have e1 : ∀ m n, VV k s (Dp k s u Φ m) n (M, uini k s u M) =
      val k s (fun A => pull (Curve.const (pt 0)) χ (Dp k s u Φ m) (M, A)) n (ini k s v) := fun m n => by
    unfold uini
    rw [VV_pre hk (measurable_Dp hΦ m) hc hP n M hi, VV_inw hk (measurable_pull (measurable_Dp hΦ m)) n M hi]
    rfl
  simp only [e1]
  have hΦM : Measurable fun x : WalkPair => Φ (M, x) := hΦ.comp (measurable_const.prodMk measurable_id)
  rw [N9_4Fin.buf_eq hB, lintegral_map hΦM hw]
  refine dbl_sup hk (dbl_of hB) hgm (fun m => (measurable_pull (measurable_Dp hΦ m)).comp
    (measurable_const.prodMk measurable_id)) fun m => ?_
  filter_upwards [N7_3Fin.two_good (s := s) hk hv] with h ⟨hh, _, _⟩
  set p := upPass k s v h with hpd
  set A := p.arc with hAd
  have hS : Side1 s A (incident A s.opp.sign) := (N7_3Fin.side1_incident (s := s) (A := A)
    ⟨hh.2.1.1, hh.2.1.2.2, hh.2.2.2.1⟩ hh.2.2.1 hh.2.1.2.1).2
  obtain ⟨r1, r2, r3⟩ := rem_pocket h1 hu hh rfl rfl
  have hjoin : (Curve.const (pt 0)).join (imgB (bk χ, A)) = A.map χ := by
    rw [imgB_bk hc hS.walk.sub]
    have h2 := N7_3Fin.const_join (N7_3Fin.simple_map hS.simple hS.walk.sub hc h1.emb.inj)
    rwa [(N7_3Fin.map_facts hS.walk.sub hc).1, hS.walk.start, show χ (pt 0) = pt 0 from h1.ends.1] at h2
  have hgB : gB s (M, A.map χ) = bk (χ ∘ ret s A) := gB_eq hM hg hS
  have hwd : dwd k s u (M, A.map χ) = passWord k s.opp p.remaining.flip := by
    unfold dwd
    rw [hgB, ← r1, N7_3Fin.flM_eq r2]
  have hin : Inw k s.opp (st0 (passWord k s.opp p.remaining.flip)) := inw_ini hk (flip_valid r2)
  show Ψ2 k s _ m v A = pull (Curve.const (pt 0)) χ (Dp k s u Φ m) (M, A)
  unfold pull Dp
  rw [hjoin, hwd, VV_inw hk (measurable_GP hΦ) m _ hin]
  have er : remOf s v A = p.remaining := (remOf_eq p).symm
  unfold Ψ2
  rw [er]
  refine val_half hk (fun D hD _ => ?_) m hin
  have hcx : ContinuousOn exchange (closure half) := N17_2Rev.continuous_exchange.continuousOn
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hR : ContinuousOn (ret s A ∘ exchange) (closure half) := hS.emb.cont.comp hcx N17_2Raw.mapsTo_exchange
  have hRm : MapsTo (ret s A ∘ exchange) (closure half) (closure half) :=
    fun p hp => hS.emb.maps (N17_2Raw.mapsTo_exchange hp)
  have hsub : (D.map (ret s A ∘ exchange)).trace ⊆ closure half := by
    rw [(N7_3Fin.map_facts hD hR).2.2]
    rintro _ ⟨p, hp, rfl⟩
    exact hRm (hD hp)
  show Φ (M, (A.map (χ ∘ fold), (D.map (ret s A ∘ exchange)).map (χ ∘ fold))) =
    Φ (M, (A.map χ, imgB (bk (fillChart (gB s (M, A.map χ)) ∘ exchange), D)))
  rw [N9_4Fin.map_fold hS.walk.sub, N9_4Fin.map_fold hsub, N17_2Chart.map_map hK hK hD hR hRm hc, hgB]
  have hcc : ContinuousOn (χ ∘ ret s A) (closure half) := (h1.emb.comp hS.emb).cont
  have e2 : bk (fillChart (bk (χ ∘ ret s A)) ∘ exchange) = bk (χ ∘ (ret s A ∘ exchange)) :=
    bk_congr fun p hp => fill_bk hcc (N17_2Raw.mapsTo_exchange hp)
  rw [e2, imgB_bk (hc.comp hR hRm) hD]

end IGBlueprint.Lib.N7_4Fin
