import IGBlueprint.Lib.N50_2FinIrd

/-!
# Node 50.2, `InnStep`: the law of the surviving field at a mark

`ir_law`: 48.2 `mark_law` for a list with two marks which need not be dyadic. The record is: the walls of the two marks, the piece, the boundary data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Good Ker Reads gfld)
open IGBlueprint.Lib.N34_5Fin hiding rec_ac
open IGBlueprint.Lib.N48_2Fin

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The record: the walls of the two marks, the piece and the boundary data. -/
def Rci (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) :
    ((N28_2Fin.RayStd × N28_2Fin.RayStd) × (N28_2Fin.RayStd × N28_2Fin.RayStd)) × Curve × Dt :=
  ((en (wal L R i h), en (wal L R m h)), AA K G b q L R i m h, RR K G b q L R i m h)

/-- **The law of the surviving field at a mark.** -/
theorem ir_law (E : Env K G F q L R) {i m : ℕ} (hq : Mxd q i m) (b : ℕ) :
    Given (PE K b q L R i m) (Rci K G b q L R i m) (Fh K G b q L R i m) fun t => kap K t.2.2 := by
  obtain ⟨Y, _, Q, M, hQ, hK, hharm⟩ := E.kern i m
  have := E.prob
  have rq := E.zr_q hQ b
  -- the record
  have hs : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) (Rci K G b q L R i m) :=
    N30_4Fin.Recovers.pair (N30_4Fin.Recovers.pair (ir_wal E hQ b) (ir_wam E hQ b)) (N30_4Fin.Recovers.pair (ir_aa E hQ hq b)
      (ir_rr E hQ hq b (E.rr_meas b hQ hK hharm)))
  have hE : Known (plaw (sd (dual K))) (readSigma (plaw (sd (dual K))) (Zr K G b q L R i m Q)) (EE K b q L R i m) :=
    (N32_3Fin.known_iff_recovers (E.zr_meas hQ b)).2 (N30_4Fin.Recovers.trans rq (E.ee_rec b hQ))
  have key := law_side (P := plaw (sd (dual K))) (E.gf_meas i) hK (E.dw_rec b hQ) (E.dw_side b i m) hE (E.ee_null b i m)
    (ψ := fun h => Ps (lE K b q L R i h) (q i) (AA K G b q L R i m h)) (β := fun h => Bt (dual K) (lE K b q L R i h) (AA K G b q L R i m h))
    ?_ (fun w hw => ir_chart E hQ hq b (E.ps_meas b i m hw) fun x y h1 h2 => by rw [h1, h2])
    (fun w hw => ir_chart E hQ hq b (E.bt_meas b i m hw) fun x y h1 h2 => by rw [h1, h2]) hs (κ := fun t => kap K t.2.2)
    ((kap_meas K).comp (measurable_snd.comp measurable_snd)) (fun t => kap_prob K _) ?_
  · refine RMk.given_congr key (ae_of_all _ fun _ => rfl) ?_
    filter_upwards [E.pe_sc b i m] with h S
    exact (S.hyd_eq E.pos rfl _).symm
  · filter_upwards [E.sc_all b i] with h h1 hE
    have S := h1 m hE
    have e : (Dw K G b q L R i m h : Set ℂ) = Dm (lE K b q L R i h) (q i) (AA K G b q L R i m h) := dw_points S hE
    rw [e]
    exact ⟨S.conf_ps, harm_cont (S.bt_harm (dual K))⟩
  · filter_upwards [E.sc_all b i, E.dw_side b i m, hharm, E.pe_ae.1 (E.resp_ae b hQ hK hharm)] with h h1 h2 h3 h4 hE φ
    have S := h1 m hE
    obtain ⟨h5, h6⟩ := h4 hE
    have e : ∀ w ∈ H, Ps (lE K b q L R i h) (q i) (AA K G b q L R i m h) w ∈ points (off4 F (q i) (q m) h) := fun w hw => by
      have h7 : Ps (lE K b q L R i h) (q i) (AA K G b q L R i m h) w ∈ points (Dw K G b q L R i m h) := by rw [dw_points S hE]; exact ⟨w, hw, rfl⟩
      exact h2.1 h7
    obtain ⟨-, a2, a3⟩ := pull_harm S.conf_ps.1 S.conf_ps.2.injOn (S.bt_harm (dual K)) (off4 F (q i) (q m) h).isOpen h3
    have e2 : {w | w ∈ H ∧ Ps (lE K b q L R i h) (q i) (AA K G b q L R i m h) w ∈ points (off4 F (q i) (q m) h)} = H :=
      Subset.antisymm (fun w hw => hw.1) fun w hw => ⟨hw, e w hw⟩
    have a2' : HarmonicDist (pullAdd hWin (Ps (lE K b q L R i h) (q i) (AA K G b q L R i m h)) (Bt (dual K) (lE K b q L R i h) (AA K G b q L R i m h)) (M h)) H :=
      e2 ▸ a2
    exact kap_of (t := RR K G b q L R i m h) a2' h5.mem.1 h5.mem.2 (fun w hw => (a3 w hw (e w hw)).trans (h6 w hw)) φ

/-- The record is measurable and the piece can be cut. -/
theorem ir_rr_ae (E : Env K G F q L R) (b i m : ℕ) :
    ∀ᵐ h ∂PE K b q L R i m, (RR K G b q L R i m h).2.2.1 ∈ Icc (RR K G b q L R i m h).1 (RR K G b q L R i m h).2.1 := by
  obtain ⟨Y, _, Q, M, hQ, hK, hharm⟩ := E.kern i m
  filter_upwards [E.resp_ae b hQ hK hharm] with h h1 using h1.1.mem

end IGBlueprint.Lib.N50_2Fin
