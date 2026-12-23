import IGBlueprint.Lib.N48_2FinSwp

/-!
# Node 48.2: the law of the surviving field at a mark

`mark_law`: on the event that the mark `m` is in the disk of the mark `i`, the surviving field of the piece has, given the walls, the past, the field
off the disk, the piece and its swept field, the law `kap` of the boundary data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Good Ker Reads gfld)
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N36_2Fin.Fie (bas)

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The surviving field. -/
def Fh (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : HField :=
  -(AA K G b q L R i m h).hydroField K (gG K b q L R i h)

/-- The record at the mark. -/
def Rcd (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : ((Walls × Curve × Patch) × Curve × Patch) × Dt :=
  ((bas (dual K) (q b) q L R i h, AA K G b q L R i m h, Sw K G b q L R i m h), RR K G b q L R i m h)

/-- What holds at almost every field of the event. -/
structure Mkd (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : Prop where
  rsp : Rsp (bb K G b q L R i m h) (al K G b q L R i m h) (xe K G b q L R i m .left h) (xe K G b q L R i m .right h) (i0 L R i m h)
    (Wn K G b q L R i m h).1 (Wn K G b q L R i m h).2

namespace Env
variable (E : Env K G F q L R)
include E

/-- The rays at the two marks and their kernel. -/
theorem kern (i m : ℕ) : ∃ (Y : Type) (_ : MeasurableSpace Y) (Q : PlaneField → Y) (M : PlaneField → PlaneField),
    Reads (plaw (sd (dual K))) Q (rc K F q L R i m) ∧ Ker (plaw (sd (dual K))) Q (gfld (dual K) (L i)) M (off4 F (q i) (q m)) ∧
      ∀ᵐ h ∂plaw (sd (dual K)), HarmonicDist (M h) (points (off4 F (q i) (q m) h)) :=
  ker4 E.flow E.ver ((E.base i).left i).2 ((E.base i).right i).2 ((E.base i).left m).2 ((E.base i).right m).2

/-- The charts are read from the record. -/
theorem chart_rec {i m : ℕ} {Y : Type} [MeasurableSpace Y] {Q : PlaneField → Y} (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m))
    (hq : ∀ a, q a ∈ dyadicSeeds ⊤) (b : ℕ) {T : Type} [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T] {f : PlaneField → T}
    (hf : AEMeasurable f (PE K b q L R i m)) (h : ∀ x y, lE K b q L R i x = lE K b q L R i y → AA K G b q L R i m x = AA K G b q L R i m y → f x = f y) :
    Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) f := by
  have hac := pe_ac' (K := K) (q := q) (L := L) (R := R) b i m
  have := E.prob
  let en : Walls → N28_2Fin.RayStd × N28_2Fin.RayStd := fun w => (N28_2Fin.encR w.1, N28_2Fin.encR w.2)
  have hen : Measurable en := (N28_2Fin.measurable_encR.comp measurable_fst).prodMk (N28_2Fin.measurable_encR.comp measurable_snd)
  have r2 : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) fun h => en (wal L R i h) := by
    obtain ⟨a1, f, hf, hfe⟩ := rec_ac (N30_4Fin.Recovers.trans (E.zr_q hQ b) (E.wal_i hQ)) hac
    exact ⟨a1, en ∘ f, hen.comp hf, hfe.mono fun h h1 => congrArg en h1⟩
  have r3 := N30_4Fin.Recovers.pair r2 (E.rs_aa hQ hq b)
  have hX : AEMeasurable (fun h => (en (wal L R i h), AA K G b q L R i m h)) (PE K b q L R i m) := by
    obtain ⟨a1, g, hg, hge⟩ := r3
    exact (hg.comp_aemeasurable a1).congr hge
  have hstd : N22_1Fin.StdAe (PE K b q L R i m) := by
    obtain ⟨S, x, y, c, d, h1, h2, h3⟩ := N32_3Fin.std_plaw (dual K)
    exact ⟨S, x, y, c, d, h1, h2, hac.ae_le h3⟩
  refine N30_4Fin.Recovers.trans r3 (N32_3Fin.recovers_std hstd hX hf
    (D := {h | (∀ n, (wal L R i h).1 n ∈ N22_1Fin.Good) ∧ ∀ n, (wal L R i h).2 n ∈ N22_1Fin.Good}) (hac.ae_le (E.wal_good i)) ?_)
  rintro x ⟨x3, x4⟩ y ⟨y3, y4⟩ hxy
  obtain ⟨e1, e2⟩ := Prod.mk.inj hxy
  obtain ⟨e5, e6⟩ := Prod.mk.inj e1
  refine h x y (lE_eq (Prod.ext ?_ ?_)) e2
  · have := congrArg N28_2Fin.decR e5
    rwa [N28_2Fin.decR_encR x3, N28_2Fin.decR_encR y3] at this
  · have := congrArg N28_2Fin.decR e6
    rwa [N28_2Fin.decR_encR x4, N28_2Fin.decR_encR y4] at this

/-- **The boundary data exist and are measurable.** -/
theorem mark_rr (b i m : ℕ) : AEMeasurable (RR K G b q L R i m) (PE K b q L R i m) ∧ ∀ᵐ h ∂PE K b q L R i m, Mkd K G b q L R i m h := by
  obtain ⟨Y, _, Q, M, hQ, hK, hharm⟩ := E.kern i m
  exact ⟨E.rr_meas b hQ hK hharm, (E.resp_ae b hQ hK hharm).mono fun h h => ⟨h.1⟩⟩

/-- **The law of the surviving field at a mark.** -/
theorem mark_law (hq : ∀ a, q a ∈ dyadicSeeds ⊤) (b i m : ℕ) :
    Given (PE K b q L R i m) (Rcd K G b q L R i m) (Fh K G b q L R i m) fun t => kap K t.2 := by
  obtain ⟨Y, _, Q, M, hQ, hK, hharm⟩ := E.kern i m
  have := E.prob
  have hac := pe_ac' (K := K) (q := q) (L := L) (R := R) b i m
  have rq := E.zr_q hQ b
  -- the record
  have r1 : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) (bas (dual K) (q b) q L R i) :=
    N30_4Fin.Recovers.pair (rec_ac (N30_4Fin.Recovers.trans rq (E.wal_i hQ)) hac) (N30_4Fin.Recovers.pair (E.rs_pst hQ b) (E.rs_off hQ b))
  have r2 := E.rs_aa hQ hq b
  have r3 : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) (RR K G b q L R i m) :=
    N30_4Fin.Recovers.trans (N30_4Fin.Recovers.pair r1 r2) (E.rr_read hq b i m (E.rr_meas b hQ hK hharm))
  have hs : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) (Rcd K G b q L R i m) :=
    N30_4Fin.Recovers.pair (N30_4Fin.Recovers.pair r1 (N30_4Fin.Recovers.pair r2 (E.rs_sw hQ hq b))) r3
  have hE : Known (plaw (sd (dual K))) (readSigma (plaw (sd (dual K))) (Zr K G b q L R i m Q)) (EE K b q L R i m) :=
    (N32_3Fin.known_iff_recovers (E.zr_meas hQ b)).2 (N30_4Fin.Recovers.trans rq (E.ee_rec b hQ))
  have key := law_side (P := plaw (sd (dual K))) (E.gf_meas i) hK (E.dw_rec b hQ) (E.dw_side b i m) hE (E.ee_null b i m)
    (ψ := fun h => Ps (lE K b q L R i h) (q i) (AA K G b q L R i m h)) (β := fun h => Bt (dual K) (lE K b q L R i h) (AA K G b q L R i m h))
    ?_ (fun w hw => E.chart_rec hQ hq b (E.ps_meas b i m hw) fun x y h1 h2 => by rw [h1, h2])
    (fun w hw => E.chart_rec hQ hq b (E.bt_meas b i m hw) fun x y h1 h2 => by rw [h1, h2]) hs (κ := fun t => kap K t.2) ((kap_meas K).comp measurable_snd)
    (fun t => kap_prob K _) ?_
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

end Env
end IGBlueprint.Lib.N48_2Fin
