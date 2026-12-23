import IGBlueprint.Lib.N11_4SglOne
import IGBlueprint.Lib.N11_4SglSea

/-! # Node 11.4, one pass at the gate: the stroke `n` of the pass

`wm`: the picture of the walk up to the end of a stroke, as a Borel function of the state of the cursor and of the stroke. `int_n`: **the Markov property at the gate on
the event that the pass comes to the gate within the stroke `n`** (`one_stroke`, integrated over the state of the cursor `n`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N8_1Fin (Reg st bk imgB fill_bk measurable_imgB)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {A : Scheme} {Φ : Strand A} {t : Side} {w : Wall} {φ : SphereMap} {h : HField} {c : Cursor} {n : ℕ}

/-- The picture of a curve of the closed half-plane. -/
abbrev mt (φ : SphereMap) : Curve → Curve := N14_4.mapOnTrace (closure half) φ

theorem Hyp.meas_mt (H : Hyp Φ t w φ) : Measurable (mt φ) := N14_4.measurable_mapOnTrace half_cpt H.cont

/-- `whole`, read from the state of the cursor. -/
def wm (φ : SphereMap) (x : Cst × Curve) : Curve := (mt φ x.1.1).join (mt φ (imgB (x.1.2.2, x.2)))

theorem meas_wm (H : Hyp Φ t w φ) : Measurable (wm φ) :=
  CurveMeas.measurable_join.comp ((H.meas_mt.comp measurable_fst.fst).prodMk
    (H.meas_mt.comp (measurable_imgB.comp (measurable_fst.snd.snd.prodMk measurable_snd))))

theorem mt_past (hS : St Φ.k t w h c) : mt φ c.past = c.past.map φ := N14_4.mapOnTrace_apply hS.trav.walk.sub

theorem wm_eq (H : Hyp Φ t w φ) (hS : St Φ.k t w h c) {q : Curve} (hq : q.start = pt 0) (hs : q.trace ⊆ closure half) : wm φ (st c, q) = whole φ c q := by
  have e1 : imgB (bk c.chart, q) = q.map c.chart := (imgB_eq hs).trans (N17_2Chart.map_congr hs (fill_bk hS.trav.emb.cont))
  have m := map_facts hs hS.trav.emb.cont
  have sub : (q.map c.chart).trace ⊆ closure half := by rw [m.2.2]; rintro _ ⟨p, hp, rfl⟩; exact hS.trav.emb.maps (hs hp)
  show (mt φ c.past).join (mt φ (imgB (bk c.chart, q))) = _
  rw [e1, mt_past hS, show mt φ (q.map c.chart) = (q.map c.chart).map φ from N14_4.mapOnTrace_apply sub]
  unfold whole
  rw [N8_2Fin.map_join' (by rw [m.1, hq, hS.trav.tip]) hS.trav.walk.sub sub H.cont]

theorem meas_fol (H : Hyp Φ t w φ) : MeasurableSet (Fol Φ) :=
  ((N11_4ProtectedStroke.meas_zoom _ _).comp (meas_aft H.closed)) (N11_3Fin.meas_follows H.tube)

/-- The word is ready and the path has not come to the gate. -/
def Rd (Φ : Strand A) (φ : SphereMap) : Set Cst := {x | x.2.1.ready ∧ Disjoint (mt φ x.1).trace (gt Φ)}

theorem meas_rd (H : Hyp Φ t w φ) : MeasurableSet (Rd Φ φ) :=
  (measurable_snd.fst measurableSet_rdy).inter ((H.meas_mt.comp measurable_fst) (N19_1Rep.meas_miss H.closed))

/-- The two sides of the equation, as functions of state and stroke. -/
def lhs (Φ : Strand A) (φ : SphereMap) (F : Curve × Curve → ℝ≥0∞) (x : Cst × Curve) : ℝ≥0∞ :=
  if x.1 ∈ Rd Φ φ ∧ wm φ x ∈ Hit Φ ∧ wm φ x ∈ Fol Φ ∧ x.2.finish = pole then F (thr Φ (wm φ x), aft Φ (wm φ x)) else 0

def rhs (Φ : Strand A) (φ : SphereMap) (K : Kernel Curve Curve) (F : Curve × Curve → ℝ≥0∞) (x : Cst × Curve) : ℝ≥0∞ :=
  if x.1 ∈ Rd Φ φ ∧ wm φ x ∈ Hit Φ then ∫⁻ y, F (thr Φ (wm φ x), y) ∂K (thr Φ (wm φ x)) else 0

theorem meas_lhs (H : Hyp Φ t w φ) {F : Curve × Curve → ℝ≥0∞} (hF : Measurable F) : Measurable (lhs Φ φ F) := by
  have m := meas_wm H
  refine Measurable.ite ?_ (hF.comp (((N11_4Sdg.meas_thr H.closed).comp m).prodMk ((meas_aft H.closed).comp m))) measurable_const
  exact (measurable_fst (meas_rd H)).inter ((m (meas_hit H.closed)).inter ((m (meas_fol H)).inter
    (measurable_snd (N11_3Fin.meas_finish (A := {pole}) isClosed_singleton))))

theorem meas_rhs (H : Hyp Φ t w φ) (K : Kernel Curve Curve) [IsSFiniteKernel K] {F : Curve × Curve → ℝ≥0∞} (hF : Measurable F) : Measurable (rhs Φ φ K F) := by
  have m := meas_wm H
  refine Measurable.ite ((measurable_fst (meas_rd H)).inter (m (meas_hit H.closed))) ?_ measurable_const
  have m2 : Measurable fun u => ∫⁻ y, F (u, y) ∂K u := hF.lintegral_kernel_prod_right'
  exact m2.comp ((N11_4Sdg.meas_thr H.closed).comp m)

/-- The state of the cursor `n`, and the stroke which is sampled there. -/
def sn (k : ℝ) (t : Side) (w : Wall) (n : ℕ) (h : HField) : Cst × Curve :=
  (st (pc k t w h n), pth (smp k ((pc k t w h n).w, (pc k t w h n).h)))

/-- The event that the pass is alive at `n`. -/
def lv (k : ℝ) (t : Side) (w : Wall) (n : ℕ) : Set HField := {h | (pc k t w h n).done = false}

/-- The reading of the state and of the stroke from the observations. -/
def rdn (k : ℝ) (n : ℕ) (q : Obs Unit × HField) : Cst × Curve := (q.1.2 n, pth (smp k ((q.1.2 n).2.1, q.2)))

theorem meas_rdn (k : ℝ) (n : ℕ) : Measurable (rdn k n) :=
  ((measurable_at n).comp measurable_fst).prodMk (measurable_pth.comp (measurable_smo n))

theorem rdn_eq (k : ℝ) (n : ℕ) (g : HField) : rdn k n (obs k t (fun _ => ()) (fun _ => w) id n h, g) =
    (st (pc k t w h n), pth (smp k ((pc k t w h n).w, g))) := by
  unfold rdn
  rw [obs_self]; rfl

theorem aemeas_sn (hk : ordinary Φ.k) (hw : w.valid) (n : ℕ) : AEMeasurable (sn Φ.k t w n) (((passWord Φ.k t w).field Φ.k).restrict (lv Φ.k t w n)) := by
  have I := (ind (t := t) hk hw n).law
  refine ((meas_rdn Φ.k n).comp_aemeasurable (I.mF.prodMk I.mG)).congr (Eventually.of_forall fun h => ?_)
  exact rdn_eq _ _ _

/-- **The equation on the event that the pass comes to the gate within the stroke `n`.** -/
theorem int_n (H : Hyp Φ t w φ) (K : Kernel Curve Curve) [IsFiniteKernel K] (hK : ∀ P c z b d, Under t w φ Φ P c z b d → K P = N11_4Sda.awl Φ d)
    {F : Curve × Curve → ℝ≥0∞} (hF : Measurable F) (n : ℕ) :
    ∫⁻ h in lv Φ.k t w n, lhs Φ φ F (sn Φ.k t w n h) ∂(passWord Φ.k t w).field Φ.k =
      ∫⁻ h in lv Φ.k t w n, rhs Φ φ (K.map (zoomEnd Φ.J₁.e (-(ht Φ)))) F (sn Φ.k t w n h) ∂(passWord Φ.k t w).field Φ.k := by
  have hk := H.hk
  have I := ind (t := t) hk H.valid n
  set K' := K.map (zoomEnd Φ.J₁.e (-(ht Φ))) with hK'
  have mz := N11_4ProtectedStroke.meas_zoom Φ.J₁.e (-(ht Φ))
  have iK : IsFiniteKernel K' := by rw [hK']; exact Kernel.IsFiniteKernel.map _ _
  have step : ∀ E : Cst × Curve → ℝ≥0∞, Measurable E → ∫⁻ h in lv Φ.k t w n, E (sn Φ.k t w n h) ∂(passWord Φ.k t w).field Φ.k =
      ∫⁻ h in lv Φ.k t w n, ∫⁻ g, E (st (pc Φ.k t w h n), pth (smp Φ.k ((pc Φ.k t w h n).w, g))) ∂kap Unit Φ.k n (obs Φ.k t (fun _ => ()) (fun _ => w) id n h)
        ∂(passWord Φ.k t w).field Φ.k := fun E hE => by
    have e := I.law.test (fun q => E (rdn Φ.k n q)) (hE.comp (meas_rdn Φ.k n))
    simp only [rdn_eq] at e
    exact e
  rw [step _ (meas_lhs H hF), step _ (meas_rhs H K' hF)]
  refine lintegral_congr_ae ((ae_restrict_iff'₀ I.nul).2 ?_)
  filter_upwards [ae_nice (t := t) hk H.valid] with h hN ha
  have hS := hN.st hk H.valid (n := n) ha
  have hR := hN.runs hk H.valid n ha
  rw [kap_eq hk hS]
  by_cases hr : st (pc Φ.k t w h n) ∈ Rd Φ φ
  · have hr1 : (pc Φ.k t w h n).w.ready := hr.1
    have hm : Disjoint ((pc Φ.k t w h n).past.map φ).trace (gt Φ) := by rw [← mt_past (φ := φ) hS]; exact hr.2
    have ms : Measurable fun g : HField => smp Φ.k ((pc Φ.k t w h n).w, g) := (measurable_smp Φ.k).comp (measurable_const.prodMk measurable_id)
    have mE : ∀ E : Cst × Curve → ℝ≥0∞, Measurable E → ∫⁻ g, E (st (pc Φ.k t w h n), pth (smp Φ.k ((pc Φ.k t w h n).w, g))) ∂(pc Φ.k t w h n).w.field Φ.k =
        ∫⁻ a, E (st (pc Φ.k t w h n), pth a) ∂stageLaw Φ.k (pc Φ.k t w h n).w := fun E hE => by
      have m1 : Measurable fun a : Stage => E (st (pc Φ.k t w h n), pth a) := hE.comp (measurable_const.prodMk measurable_pth)
      rw [← smp_stage hk hr1, lintegral_map m1 ms]
    rw [mE _ (meas_lhs H hF), mE _ (meas_rhs H K' hF)]
    have ae := ae_stg H hR ⟨h, hS⟩ hr1
    refine Eq.trans (lintegral_congr_ae (ae.mono fun a ha => ?_)) ((one_stroke H hR ⟨h, hS⟩ hr1 hm K hK hF).trans (lintegral_congr_ae (ae.mono fun a ha => ?_)))
    all_goals
      have e1 : pth a = a.path := pth_eq ha.1
      have e2 := wm_eq H hS ha.2.fit.walk.start ha.2.fit.walk.sub
      beta_reduce
    · unfold lhs
      rw [e1, e2]
      exact if_congr ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩ rfl rfl
    · unfold rhs
      rw [e1, e2]
      exact if_congr ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩ rfl rfl
  · unfold lhs rhs
    simp only [hr, false_and, ite_false]

end IGBlueprint.Lib.N11_4Sgl
