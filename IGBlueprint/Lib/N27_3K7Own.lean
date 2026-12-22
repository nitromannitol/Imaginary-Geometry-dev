import IGBlueprint.Lib.N27_3K7Def
import IGBlueprint.Lib.N27_3FinNew
import IGBlueprint.Lib.N29_6FinTip

/-!
# Node 27.3, piece K7: one ray stopped at a general exit stop

`own_stop`: the statement `own_law` for an arbitrary stop before the exit. `ae_new_all`: almost surely every
point before the exit which was not visited before is a new tip. `reader_stop`: the statement `reader` for an
arbitrary stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K7

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N22_1Fin (StdAe Good Adm onGood onGood_eq measurable_onGood)
open IGBlueprint.Lib.N24_3Fin (F mapOf ext Hull hull_trace mapOf_trace)
open IGBlueprint.Lib.N27_1Fin (phys Clear)
open IGBlueprint.Lib.N25_6Fin (fx tm)
open IGBlueprint.Lib.N26_1Fin (bare)

/-- **Every point before the exit which was not visited before is a new tip.** -/
theorem ae_new_all {k : ℝ} (hk : flowing k) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) : ∀ᵐ x ∂exitJoint (Seed.flow k 0 0) m V U,
      ∀ σ ≤ x.1.exitTime V, (∀ u < σ, x.1.η u ≠ x.1.η σ) → New x.1 σ := by
  have hp : (Seed.flow k 0 0).good := good_flow hk
  refine N29_6Fin.transfer hp hU hV (N22_1Fin.uniqueExit _ hp _ _ hU V hV)
    (P := fun e => ∀ σ ≤ e.exitTime V, (∀ u < σ, e.η u ≠ e.η σ) → New e σ) ?_ ?_
  · intro e hl
    rw [N26_1Fin.bare_exit hl]
    refine forall₂_congr fun σ ht => ?_
    have hU : ∀ u ≤ e.exitTime V, cis ((bare V e).U u) = cis (e.U u) := fun u hu => by
      obtain ⟨n, hn⟩ := N22_1Fin.exists_turn (e.U (e.exitTime V))
      have h1 : (bare V e).U u = e.U u + (-n : ℤ) * (2 * π) := by
        show fracTurn (e.U (e.exitTime V)) + (e.U (min u (e.exitTime V)) - e.U (e.exitTime V)) = _
        rw [min_eq_left hu]
        unfold fullTurn at hn
        push_cast
        linarith
      rw [h1]
      unfold cis
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-n, by push_cast; ring⟩
    have hX : ∀ u ≤ e.exitTime V, (bare V e).X u = e.X u := fun u hu => by
      show e.X (min (e.exitTime V) u) = _
      rw [min_eq_right hu]
    have hη : ∀ u ≤ e.exitTime V, (bare V e).η u = e.η u := fun u hu => by
      show e.η (min (e.exitTime V) u) = _
      rw [min_eq_right hu]
    refine imp_congr (forall₂_congr fun u hu => ?_) ?_
    · rw [hη u (hu.le.trans ht), hη σ ht]
    · exact ⟨new_congr (fun u hu => (hη u hu).symm) (fun u hu => (hX u hu).symm) (fun u hu => (hU u hu).symm) ht,
        new_congr hη hX hU ht⟩
  · filter_upwards [N28_1Fin.ae_goodPlane hp hk.2] with e h1 σ _ h2
    exact new_of_good h1 (N29_6Fin.fresh_X h1 h2)

/-- **The conditional law of a stopped ray and the field given the past**, for a general stop. -/
theorem own_stop {k : ℝ} (hk : flowing k) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) {T : PlaneRay → ℝ} (hstop : exitStop V (exitJoint (Seed.flow k 0 0) m V U) T) :
    let p := Seed.flow k 0 0
    let J := exitJoint p m V U
    IsProbabilityMeasure J ∧ (∀ᵐ x ∂J, Adm p V x.1 ∧ T x.1 ≤ x.1.exitTime V) ∧
    AEMeasurable (fun x : ExitPair U => rcdAt T x.1) J ∧
    ∃ K : ℝ × PlaneRay → Measure (ExitPair U), Given J (fun x : ExitPair U => rcdAt T x.1) id K ∧
      ∀ᵐ x ∂J, IsProbabilityMeasure (K (rcdAt T x.1)) ∧
        (∀ᵐ x' ∂K (rcdAt T x.1), rcdAt T x'.1 = rcdAt T x.1 ∧ Adm p V x'.1 ∧ T x'.1 ≤ x'.1.exitTime V) ∧
        ∀ (o : Opening) (N : Nest),
          o.a = (rcdAt T x.1).2.lifted p.ρ (rcdAt T x.1).1 → o.usable N → o.unforced →
          MapsTo (localCoord ((rcdAt T x.1).2.inv (rcdAt T x.1).1) ∘ o.f)
            (closure (points N.outer.inside)) (points V) →
          o.tested N k ((K (rcdAt T x.1)).map (o.fromExit N p (rcdAt T x.1).1)) := by
  intro p J
  have hp : p.good := good_flow hk
  have hQ := N22_1Fin.uniqueExit _ hp _ _ hU V hV
  obtain ⟨hJ, -⟩ := N29_6Fin.exit_ac hp hU hV hQ
  have hprob : IsProbabilityMeasure J := hJ.1.1
  have hadm : ∀ᵐ x ∂J, Adm p V x.1 ∧ T x.1 ≤ x.1.exitTime V := (N22_1Fin.ae_adm hJ).and hstop.2
  have hgood : ∀ᵐ x ∂J, x.1 ∈ Good := hadm.mono fun x h => h.1.good
  have hm : AEMeasurable (fun x : ExitPair U => rcdAt T x.1) J := N22_1Fin.aemeasurable_record hgood hstop.1.1
  refine ⟨hprob, hadm, hm, ?_⟩
  obtain ⟨K, hK, hR⟩ := (N25_6Fin.interiorTests N22_1Fin.n22_1_of hk.1).2 U V _ hU hV _ hp rfl _ hstop
  refine ⟨K, hK, ?_⟩
  have hne : Nonempty (ExitPair U) := nonempty_of_isProbabilityMeasure J
  have hstd : StdAe J := N22_1Fin.stdAe_pair hgood
  obtain ⟨κ, hκ, hg⟩ := N25_6Fin.exists_kernel hstd hm
  have h1 : ∀ᵐ x ∂J, K (rcdAt T x.1) = κ (rcdAt T x.1) := N27_1Fin.given_unique hK hg.given (by
    rw [Measure.map_id]; exact hstd)
  have h2 := N27_1Fin.fibre_record hm hg (stdAe_rec (by
    refine (ae_map_iff hm (measurable_snd N22_1Fin.measurableSet_good)).2 ?_
    filter_upwards [hgood] with x hx
    exact N22_1Fin.good_absolute hx _))
  have h3 := N27_1Fin.fibre_ae hK hadm
  filter_upwards [h1, h2, h3, ae_of_ae_map hm hR] with x a1 a2 a3 a4
  refine ⟨?_, ?_, a4⟩
  · rw [a1]; infer_instance
  · rw [← a1] at a2
    exact a2.and a3

/-! ### The reader -/

section Reader

variable {U V : Window} {J : Measure (ExitPair U)} {T : PlaneRay → ℝ}

/-- A measurable version of the stop. -/
theorem stop_mk (hstop : exitStop V J T) : ∃ T₁ : PlaneRay → ℝ, Measurable T₁ ∧ ∀ᵐ x ∂J, T x.1 = T₁ x.1 :=
  ⟨hstop.1.1.mk T, hstop.1.1.measurable_mk, ae_of_ae_map measurable_fst.aemeasurable hstop.1.1.ae_eq_mk⟩

theorem aemeas_code_stop (hg : ∀ᵐ x ∂J, x.1 ∈ Good) (hstop : exitStop V J T) {D : Set ℂ} (hD : IsOpen D) :
    AEMeasurable (fun x : ExitPair U => cod x.1.η (T x.1) D) J := by
  obtain ⟨T₁, hT₁, he⟩ := stop_mk hstop
  refine ⟨fun x => onGood (fun e => cod e.η (T₁ e) D) x.1, (meas_cod hT₁ hD).comp measurable_fst, ?_⟩
  filter_upwards [hg, he] with x hx h1
  rw [onGood_eq hx, h1]

theorem aemeas_read_stop (hg : ∀ᵐ x ∂J, x.1 ∈ Good) (hm : AEMeasurable (fun x : ExitPair U => rcdAt T x.1) J)
    (D : Set ℂ) : AEMeasurable (fun x : ExitPair U => readF U D (x.1.trace (T x.1)) x.2) J := by
  refine ⟨fun x => readF U D (hol (hm.mk _ x).2) x.2, measurable_readF measurable_snd fun C hC =>
    hm.measurable_mk.snd (meas_hol hC), ?_⟩
  filter_upwards [hg, hm.ae_eq_mk] with x h1 h2
  rw [← h2]
  show _ = readF U D (hol (x.1.absolute (T x.1))) x.2
  rw [hol_absolute h1]

end Reader

/-- **The reader of a stopped ray**, for a general stop. -/
theorem reader_stop {k : ℝ} (hk : flowing k) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) (hVU : V ≤ U) {T : PlaneRay → ℝ}
    (hstop : exitStop V (exitJoint (Seed.flow k 0 0) m V U) T)
    {D' D : Set ℂ} (hD' : IsOpen D') (hD : IsOpen D) (hDU : D ⊆ points U) :
    ∃ Φ : (ℝ × PlaneRay) × (Ix → ℝ) → Cd, Measurable Φ ∧
      ∀ᵐ x ∂exitJoint (Seed.flow k 0 0) m V U,
        Ready V (Seed.flow k 0 0).ρ D' D x.1 (T x.1) →
        cod x.1.η (T x.1) D' = Φ (rcdAt T x.1, readF U D (x.1.trace (T x.1)) x.2) ∧
        ∀ (o : Opening) (N : Nest), Seat V x.1 (T x.1) (Seed.flow k 0 0).ρ o N →
          D' \ x.1.trace (T x.1) ⊆ phys (x.1.trace (T x.1)) o '' points N.inner.inside →
          ∀ (W : Window), points W = D \ x.1.trace (T x.1) →
          ∀ (B : Launch) (fi : ℂ → ℂ), B.valid N → o.model.matchesOn N k B → DifferentiableOn ℂ fi (points W) →
          MapsTo fi (points W) (points N.middle.inside) →
          (∀ z ∈ points W, phys (x.1.trace (T x.1)) o (fi z) = z) →
          ∀ᵐ w ∂paired k B.word,
            ccod (phys (x.1.trace (T x.1)) o) (x.1.η (T x.1)) D' (B.segment N w.1) =
              Φ (rcdAt T x.1, rd U W (pullAdd W fi
                (fun z => -tm (Seed.flow k 0 0) x.1 (T x.1) o N (fi z)) (B.localField N k w.2))) := by
  obtain ⟨hprob, hadm, hm, K, hK, hKx⟩ := own_stop hk hU hV hstop
  set J := exitJoint (Seed.flow k 0 0) m V U
  have hgood : ∀ᵐ x ∂J, x.1 ∈ Good := hadm.mono fun x h => h.1.good
  have hstd : StdAe J := N22_1Fin.stdAe_pair hgood
  have hstd' : StdAe (J.map fun x : ExitPair U => rcdAt T x.1) := stdAe_rec (by
    refine (ae_map_iff hm (measurable_snd N22_1Fin.measurableSet_good)).2 ?_
    filter_upwards [hgood] with x hx
    exact N22_1Fin.good_absolute hx _)
  have hrec : ∀ x x' : ExitPair U, rcdAt T x'.1 = rcdAt T x.1 → T x'.1 = T x.1 ∧
      x'.1.absolute (T x.1) = x.1.absolute (T x.1) := fun x x' h => by
    have h1 : T x'.1 = T x.1 := congrArg Prod.fst h
    have h2 : x'.1.absolute (T x'.1) = x.1.absolute (T x.1) := congrArg Prod.snd h
    exact ⟨h1, by rwa [h1] at h2⟩
  have hopen : ∀ᵐ x ∂J, IsOpen (D \ x.1.trace (T x.1)) := hadm.mono fun x h =>
    hD.sdiff (hull_trace h.1.2.1.1 h.2).comp.isClosed
  -- the fibre, written with the constant time of the record
  have hfibre : ∀ x : ExitPair U, (∀ᵐ x' ∂K (rcdAt T x.1), rcdAt T x'.1 = rcdAt T x.1 ∧
      Adm (Seed.flow k 0 0) V x'.1 ∧ T x'.1 ≤ x'.1.exitTime V) →
      ∀ᵐ x' ∂K (rcdAt T x.1), capT V (T x.1) x'.1 = T x.1 ∧
        x'.1.absolute (T x.1) = x.1.absolute (T x.1) ∧ Adm (Seed.flow k 0 0) V x'.1 := fun x h => by
    filter_upwards [h] with x' hx'
    obtain ⟨h1, h2⟩ := hrec x x' hx'.1
    exact ⟨min_eq_left (h1 ▸ hx'.2.2), h2, hx'.2.1⟩
  -- one function for all fibres
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_joint' (A := fun y => Ready V (Seed.flow k 0 0).ρ D' D y.2 y.1) hstd hm
    (aemeas_read_stop hgood hm D) (aemeas_code_stop hgood hstop hD') hK (by
      refine ae_map_std' hstd hm hstd' ?_
      filter_upwards [hadm, hKx, hopen] with x h1 ⟨h2, h3, h4⟩ h5 hA
      obtain ⟨o, N, hS, hc1, hc2⟩ := ready_absolute.1 hA
      have hg : x.1.geometricTo (x.1.exitTime V) := h1.1.2.1.1
      have hτ : T x.1 ≤ x.1.exitTime V := h1.2
      have hfib := hfibre x h3
      obtain ⟨g, hg1, hg2⟩ := hS.fibre_fn hk hg hτ hfib
        (h4 o N (by rw [hS.a]; exact (lifted_absolute _ _ _).symm) hS.use hS.unf (by
          have h6 := hS.maps
          intro z hz
          show localCoord ((x.1.absolute (T x.1)).inv (T x.1)) (o.f z) ∈ _
          rw [inv_absolute, inv_eq hg hτ]
          exact h6 hz)) hD' hc1 (W := ⟨_, h5⟩) (fun z hz => hDU hz.1) rfl hc2 rfl
      refine ⟨g, hg1, ?_⟩
      filter_upwards [hg2, h3] with x' a1 a2
      obtain ⟨a3, a4⟩ := hrec x x' a2.1
      rw [a3, trace_of_past a4]; exact a1)
  refine ⟨Φ, hΦ, ?_⟩
  have hfae := N27_1Fin.fibre_ae hK hΦe
  filter_upwards [hadm, hKx, hopen, hΦe, hfae] with x h1 ⟨h2, h3, h4⟩ h5 h6 h7 hA
  have hA' := ready_absolute.2 hA
  refine ⟨h6 hA', fun o N hS hc1 W hW B fi hB hmat hfi hfm hfe => ?_⟩
  have hg : x.1.geometricTo (x.1.exitTime V) := h1.1.2.1.1
  have hτ : T x.1 ≤ x.1.exitTime V := h1.2
  have hfib := hfibre x h3
  have hWU : W ≤ U := fun z (hz : z ∈ points W) => hDU (by rw [hW] at hz; exact hz.1)
  refine hS.fibre_launch hk hg hτ hfib
    (h4 o N (by rw [hS.a]; exact (lifted_absolute _ _ _).symm) hS.use hS.unf (by
      have h6 := hS.maps
      intro z hz
      show localCoord ((x.1.absolute (T x.1)).inv (T x.1)) (o.f z) ∈ _
      rw [inv_absolute, inv_eq hg hτ]
      exact h6 hz)) hD' hc1 (D := D) (g := fun s => Φ (rcdAt T x.1, s)) hWU hW rfl hVU ?_
    hB hmat hfi hfm hfe
  filter_upwards [h7, h3] with x' a1 a2
  obtain ⟨a3, a4⟩ := hrec x x' a2.1
  rw [a2.1, a3, trace_of_past a4] at a1
  exact a1 hA'

end IGBlueprint.Lib.N27_3K7
