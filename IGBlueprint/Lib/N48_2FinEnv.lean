import IGBlueprint.Lib.N48_2FinSce
import IGBlueprint.Lib.N48_1FinGiv
import IGBlueprint.Lib.N36_2FinFie

/-!
# Node 48.2: the scene holds almost surely

`exists_env`: the rays at a list of points, from 34.4 and the properties of the filling. `sc_ae`: the disk of the future at the mark `i`, its reversed
curve and the label of each mark `m` in this disk are a scene `Sc`. `tw_ae`: with the field of the exchanged colors they are a scene `Tw`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law)
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N36_2Fin (swp law_swp measurable_swp Fit prj arl)
open IGBlueprint.Lib.N36_2Fin.Fie (rw' tr' bas cell fit_len given_prod)
open IGBlueprint.Lib.N48_1Fin (pairG Turn turn_ae geo4 lensEq_of dual_wide)
open IGBlueprint.Lib.N48_3Fin (JJ Fill)

local notation "I" => unitInterval

/-- **The rays from the points of the list `q`** and the filling. -/
structure Env (K : ℝ) (G : HGraph) (F : WPField (sd (dual K)).r → PlaneRay) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) : Prop where
  nar : narrow K
  fill : Fill K G
  ver : PlaneVersion (sd (dual K)) F
  h4 : Open34_4
  base : ∀ b, Base (dual K) (q b) q L R

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- **The rays exist.** -/
theorem exists_env (hK : narrow K) (h4 : Open34_4) (hG : Fill K G) (hq : distinctDense q) (hd : dyadicSeeds ⊤ ⊆ range q) :
    ∃ F L R, Env K G F q L R := by
  have hk := N36_2Fin.flw hK.1
  have h2 := dual_wide hK
  obtain ⟨F, hF⟩ := N36_2Fin.exists_version hk
  have hP := isProb_plaw (good hk)
  choose L hLm hL hLe using fun i => exists_sample (good hk) hF (q i) (π / 2)
  choose R hRm hR hRe using fun i => exists_sample (good hk) hF (q i) (-π / 2)
  have sL := fun i => smp_of hk (hL i)
  have sR := fun i => smp_of hk (hR i)
  have r3 := fun i => N32_3Fin.n32_3 (dual K) (plaw (sd (dual K))) (q i) id (L i) (R i) hk hP (sL i) (sR i)
  have r5 := fun i => h4 (dual K) (plaw (sd (dual K))) (q i) id (L i) (R i) h2 hk.2 hP (sL i) (sR i)
  refine ⟨F, L, R, hK, hG, hF, h4, fun b => ⟨hk, ⟨hq, hd, mem_range_self b⟩, fun i => ⟨hLm i, sL i⟩, fun i => ⟨hRm i, sR i⟩, ?_, fun i => (r5 i).2,
    fun i => (r3 i).1, fun i => (r3 i).2.1, fun i => (r3 i).2.2.2.2⟩⟩
  exact geo4 h4 hk h2 (u := q b) ⟨hq, hd, mem_range_self b⟩ fun i => ⟨sL i, sR i⟩

/-- The label of the point `v` in the disk `l` at `z`. -/
def lb (l : Lens) (z v : ℂ) : ℂ := -(invFunOn (localCoord (l.chartAt z)) H v)⁻¹

/-- The label of a point of the disk. -/
theorem lb_spec {l : Lens} {z v : ℂ} (h : Extended (l.chartAt z) half (N36_2Fin.vis l z))
    (hv : v ∈ points (l.window z)) : lb l z v ∈ H ∧ l.chartAt z (exchange (pt (lb l z v))) = pt v := by
  have h2 := N43_5Fin.conf_of_ext h
  have h3 : invFunOn (localCoord (l.chartAt z)) H v ∈ H := invFunOn_mem (h2.2.surjOn hv)
  have h4 : localCoord (l.chartAt z) (invFunOn (localCoord (l.chartAt z)) H v) = v := invFunOn_eq (h2.2.surjOn hv)
  refine ⟨inv_H h3, ?_⟩
  unfold lb
  rw [exch_pt (N43_5Fin.ne_zero_of_H (inv_H h3)), inv_neg, inv_inv, neg_neg]
  conv_rhs => rw [← h4]
  exact (N14_2Fin.pt_value_eq fun e => N36_2Fin.pole_vis z (e ▸ h.1.2.2.1.mapsTo ⟨_, h3, rfl⟩)).symm

/-- The signed field of the disk. -/
def gG (K : ℝ) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i : ℕ) (h : PlaneField) : HField :=
  signedIn (dual K) (rw' (dual K) (q b) q L R i h)

/-- The reversed curve of the disk. -/
def cB (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i : ℕ) (h : PlaneField) : Curve := pairG K G (gG K b q L R i h)

/-- The disk. -/
abbrev lE (K : ℝ) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i : ℕ) (h : PlaneField) : Lens := len (dual K) (q b) q L R i h

namespace Env
variable (E : Env K G F q L R)
include E

theorem pos : 0 < K := by have := E.nar.1; linarith
theorem flow : flowing (dual K) := N36_2Fin.flw E.nar.1
theorem wide : 2 < dual K := dual_wide E.nar
theorem prob : IsProbabilityMeasure (plaw (sd (dual K))) := isProb_plaw (good E.flow)

/-- The field of the disk has the law of the critical pair, independent of the exterior. -/
theorem given_gG (b i : ℕ) : Given (lawAt (dual K) (q b) q i) (bas (dual K) (q b) q L R i) (gG K b q L R i) fun _ => JJ K := by
  have h1 := cell (E.base b) i
  have h2 := N48_1Fin.meas_in (dual K)
  have e : (plainHeights (dual (dual K))).law.map (signedIn (dual K)) = JJ K := by
    have h3 := N48_1Fin.law_outPair (G := G) E.pos E.fill.meas
    have h4 := congrArg (Measure.map Prod.fst) h3
    have m1 : Measurable fun g : HField => (g, pairG K G g) := measurable_id.prodMk (N48_1Fin.meas_pairG E.fill.meas)
    rw [Measure.map_map measurable_fst (N48_1Fin.meas_outPair E.fill.meas), Measure.map_map measurable_fst m1] at h4
    exact h4.trans Measure.map_id
  have h5 := N73_1Fin.given_map_right h1 h2
  rw [e] at h5
  exact h5

theorem ae_gG (b i : ℕ) {p : HField → Prop} (h : ∀ᵐ g ∂JJ K, p g) : ∀ᵐ x ∂lawAt (dual K) (q b) q i, p (gG K b q L R i x) := by
  have := N34_5FinDsk.fin_lawAt (E.base b) i
  have : IsProbabilityMeasure (JJ K) := N7_1F.isProb_word K _
  have h1 := E.given_gG b i
  have h4 : ∀ᵐ p' ∂((lawAt (dual K) (q b) q i).map (bas (dual K) (q b) q L R i)).prod (JJ K), p p'.2 := Measure.quasiMeasurePreserving_snd.ae h
  rw [← given_prod h1] at h4
  exact ae_of_ae_map (h1.1.prodMk h1.2.1) h4

/-- **The scene of each mark in the disk.** -/
theorem sc_ae (b i : ℕ) : ∀ᵐ h ∂lawAt (dual K) (q b) q i, h ∈ act (dual K) (q b) q i ∧ ∀ m, q m ∈ points ((lE K b q L R i h).window (q i)) →
    Sc (dual K) q (q b) (L · h) (R · h) (ctr (dual K) h) i m (lE K b q L R i h) (cB K G b q L R i h) (lb (lE K b q L R i h) (q i) (q m)) := by
  have B := E.base b
  have o1 : ∀ᵐ h ∂lawAt (dual K) (q b) q i, Geo (dual K) q (L · h) (R · h) (ctr (dual K) h) := (law_ac i).ae_le B.geo
  have o2 := (law_ac (k := dual K) (u := q b) (q := q) i).ae_le (lensEq_of E.nar.1 E.fill.cont (q i) (L i) (R i) ⟨(B.left i).2, (B.right i).2⟩)
  filter_upwards [o1, o2, mem_act_ae B i, E.ae_gG b i (N48_3Fin.pair_ae E.nar E.fill), E.ae_gG b i (N48_3Fin.endStep K G E.nar E.fill),
    E.ae_gG b i (N48_3Fin.to_pair E.nar E.fill.shape)] with h g1 g2 g3 g4 g5 g6
  refine ⟨g3, fun m hm => ?_⟩
  have hF := fit_len B.sites g1 g3
  have hext := (N36_2Fin.disk_data g1 hF.1).1
  obtain ⟨h1, h2⟩ := lb_spec hext hm
  refine ⟨B.sites, g1, hF, ⟨?_, g4.1, g5, g4.2.2.1, g4.2.2.2⟩, h1, h2⟩
  obtain ⟨e, he⟩ := N48_3Fin.pair_run g6
  refine ⟨e, fun t => (he t).trans ?_⟩
  have e1 : reverseSigned K (gG K b q L R i h) = -rw' (dual K) (q b) q L R i h := N48_1Fin.rev_in K _
  rw [e1]
  have e2 := g2 _ hF
  have e3 : (lE K b q L R i h).traversalOf (q i) ((ctr (dual K) h).side (q i) .right) = G (-rw' (dual K) (q b) q L R i h) := e2
  rw [e3]

/-- **The scene with the field of the exchanged colors.** -/
theorem tw_ae (b i : ℕ) : ∀ᵐ h ∂lawAt (dual K) (q b) q i, h ∈ act (dual K) (q b) q i ∧ ∀ m, q m ∈ points ((lE K b q L R i h).window (q i)) →
    ∀ a, q a ∈ Dm (lE K b q L R i h) (q i) ((cB K G b q L R i h).byLabel (lb (lE K b q L R i h) (q i) (q m))) →
      swp (dual K) h ∈ act (dual K) (q a) q m ∧
      Tw (dual K) q (q b) (L · h) (R · h) (L · (swp (dual K) h)) (R · (swp (dual K) h)) (ctr (dual K) h) (ctr (dual K) (swp (dual K) h)) i m
        (lE K b q L R i h) (len (dual K) (q a) q L R m (swp (dual K) h)) (cB K G b q L R i h) (lb (lE K b q L R i h) (q i) (q m)) := by
  have B := E.base b
  have o1 := B.geo
  rw [← law_swp E.flow] at o1
  have o2 : ∀ᵐ h ∂lawAt (dual K) (q b) q i, Geo (dual K) q (L · (swp (dual K) h)) (R · (swp (dual K) h)) (ctr (dual K) (swp (dual K) h)) :=
    (law_ac i).ae_le (ae_of_ae_map (measurable_swp E.flow).aemeasurable o1)
  have o3 : ∀ᵐ h ∂lawAt (dual K) (q b) q i, ∀ m, Turn (dual K) (q m) (L m) (R m) h :=
    (law_ac i).ae_le (ae_all_iff.2 fun m => turn_ae E.flow (B.left m).2 (B.right m).2)
  filter_upwards [E.sc_ae b i, o2, o3] with h ⟨h0, h1⟩ h2 h3
  refine ⟨h0, fun m hm a ha => ?_⟩
  have S := h1 m hm
  have ho : ∀ j, points ((ctr (dual K) (swp (dual K) h)).openSide (q j) .right) = points ((ctr (dual K) h).openSide (q j) .left) :=
    fun j => congrArg points (h3 j).opn
  have hs : Sites q (q a) := N36_2Fin.site B.sites a
  have h4 : swp (dual K) h ∈ act (dual K) (q a) q m := (h2.prj_act hs m).2 (by rw [ho]; exact (S.dom_sub ha).2)
  have h5 := N34_5Fin.mark_lens hs h2 h4
  exact ⟨h4, S, h2, ho, fit_len hs h2 h4, q a, ha, h5.2⟩

end Env
end IGBlueprint.Lib.N48_2Fin
