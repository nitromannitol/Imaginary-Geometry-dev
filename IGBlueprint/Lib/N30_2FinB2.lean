import IGBlueprint.Lib.N30_2FinB2Mean
import IGBlueprint.Lib.N25_1FinAsm

/-!
# Node 30.2, step B2: one request in the plane

`one_request_plane`: the statement `OneRequest d` of `N30_2FinDefs` for the plane. The proof is
`Smp.mean`, written for the record of the schedule with one request.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N30_2FinB2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_2Fin LQGMetric
open IGBlueprint.Lib.N25_1Fin (Full Rg bg_cases ae_rg)
open IGBlueprint.Lib.N27_3K8 (h21 h22)

variable {n : ℕ} {W : Window} {k : ℕ}

/-- The time and the history in a report with one cut. -/
def rd [NeZero n] (L : Reports n) : ℝ × Ray :=
  (N30_2Meas.tcv (N30_2Rec.entry L 0).2.1, (N30_2Rec.entry L 0).2.2.2)

theorem measurable_rd [NeZero n] : Measurable (rd (n := n)) := by
  have h1 : Measurable fun L : Reports n => N30_2Rec.entry L 0 := N30_2Rec.measurable_entry _
  exact (N30_2Meas.measurable_tcv.comp (measurable_fst.comp (measurable_snd.comp h1))).prodMk
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp h1)))

/-- The report with one cut from its time and its history. -/
def wr (i : Fin n) (q : ℝ × Ray) : Reports n := [] ++ [(i, .cut q.1, true, q.2)]

theorem measurable_wr (i : Fin n) : Measurable (wr i) := by
  have h1 : Measurable fun q : ℝ × Ray => ((i, .cut q.1, true, q.2) : N30_2Rec.Entry n) :=
    measurable_const.prodMk ((N25_1Fin.measurable_cutOf.comp measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd))
  exact N25_1Fin.measurable_append measurable_const h1

theorem record_one (z : Fin n → ℂ) (g : Fin n → Ray) (i : Fin n) (o : Option ℝ) (W : Window) (k : ℕ)
    (d : Disclosure) : Schedule.record ⊤ z g (oneCut i o W k g) d =
      [(i, .cut (stp o W (g i k)), (⟨i, .cut (stp o W (g i k)), true⟩ : Request n).shows d,
        Ray.history ⊤ (g i) (stp o W (g i k)))] :=
  report_cut z g i _ d

theorem rd_record [NeZero n] (z : Fin n → ℂ) (g : Fin n → Ray) (i : Fin n) (o : Option ℝ) (W : Window) (k : ℕ)
    (d : Disclosure) : rd (Schedule.record ⊤ z g (oneCut i o W k g) d) =
      (stp o W (g i k), Ray.history ⊤ (g i) (stp o W (g i k))) := by
  rw [record_one]; rfl

theorem full_adm {e : PlaneRay} (h : Full e) : e.admissible :=
  ⟨h.can.1, fun T => ⟨(h.can.2 T).1, (h.can.2 T).2.1⟩⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The unseen window of the request. -/
theorem outside_one {p : Seed} {z : Fin n → ℂ} {c : ℝ} {h : Ω → PlaneField} {γ : Ω → Fin n → Ray} {i : Fin n}
    {e : Ω → PlaneRay} {I : Ω → ℤ} (S : Smp P p (z i) c h (fun x => γ x i) e I) (hW : exitWindow W ⊤)
    (hk : points W ⊆ points (exhauster ⊤ k)) (o : Option ℝ) :
    ∀ᵐ x ∂P, points (Schedule.outside ⊤ z (γ x) (oneCut i o W k (γ x))) =
      ((· + z i) '' (e x).trace (stp o W (e x)))ᶜ := by
  filter_upwards [S.full, S.seq, S.time_eq hW hk o] with x x1 x2 x3
  have hle := stp_le_lv x1 hW.1 hk o
  have h1 : (⋃ j, (oneCut i o W k (γ x) j).seen ⊤ z (γ x)) = (· + z i) '' (e x).trace (stp o W (e x)) := by
    have h2 : ∀ j, (oneCut i o W k (γ x) j).seen ⊤ z (γ x) = (· + z i) '' (e x).trace (stp o W (e x)) := fun j => by
      show (Ray.front ⊤ (z i) (γ x i) (stp o W (γ x i k))).finiteTrace = _
      rw [x3, x2]
      exact seen_seq x1 (I x) hle (z i)
    simp only [h2]
    exact iUnion_const _
  have h3 : IsClosed ((· + z i) '' (e x).trace (stp o W (e x))) :=
    ((N21_3.isCompact_trace_of_admissible (full_adm x1) _).image (continuous_add_const (z i))).isClosed
  rw [N25_1Fin.points_outside, h1, h3.closure_eq, compl_eq_univ_sdiff]
  rfl

theorem recorded_of {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {F : Ω → X} {f : X → Y} {G : Ω → Y}
    (hF : AEMeasurable F P) (hf : Measurable f) (h : ∀ᵐ x ∂P, G x = f (F x)) :
    Recorded P (readSigma P F) G :=
  ⟨(hf.comp_aemeasurable hF).congr (h.mono fun _ hx => hx.symm), fun _ hB => known_of_factor hF hf h hB⟩

/-- **One request in the plane.** -/
theorem one_request_plane (d : Survey n) (hU : d.b.U = ⊤) : OneRequest d := by
  obtain ⟨b, p, z, θ⟩ := d
  intro Ω _ P h γ hs i o W k hW hk
  obtain ⟨hp, -, -, hf⟩ := hs
  change p.good at hp
  change RayFamily b p P z θ h γ at hf
  rcases bg_cases hf.1 with ⟨hU', -⟩ | ⟨-, rfl⟩
  · exact absurd hU hU'
  have hprob : IsProbabilityMeasure P := hf.2.1
  have : NeZero n := ⟨i.pos.ne'⟩
  have hr := N21_3Fin.r_pos hp
  change exitWindow W (around ⊤ (z i)) at hW
  change points W ⊆ points (exhauster (around ⊤ (z i)) k) at hk
  rw [N25_1Fin.around_top rfl] at hW hk
  obtain ⟨e, I, S⟩ := exists_smp hp hf.2.2.1.1 (hf.2.2.2.1 i)
  obtain ⟨M, f, hfm, hM, hharm, hG, hMf⟩ := S.mean hW hk o
  have hA := outside_one (z := z) S hW hk o
  have had : Schedule.adapted ⊤ z P γ (fun x => oneCut i o W k (γ x)) .all := adapted i S.mg S.rg hW.1 hk o
  have hrec := N25_1Fin.recovers_record (b := .plane p.r) (ae_rg h21 h22 hp hf) had .all
  have hR : AEMeasurable (fun x => Schedule.record ⊤ z (γ x) (oneCut i o W k (γ x)) .all) P := hrec.1
  have hsig : readSigma P (fun x => Schedule.record ⊤ z (γ x) (oneCut i o W k (γ x)) .all) =
      readSigma P fun x => (stp o W (γ x i k), Ray.history ⊤ (γ x i) (stp o W (γ x i k))) :=
    le_antisymm (N42_1Fin.readSigma_mono_of (measurable_wr i) (ae_of_all _ fun x => record_one z (γ x) i o W k .all))
      (N42_1Fin.readSigma_mono_of measurable_rd (ae_of_all _ fun x => (rd_record z (γ x) i o W k .all).symm))
  have hidx : ∀ x, (oneCut i o W k (γ x) 0).index ⊤ z (γ x) =
      (γ x i 0).index (min (stp o W (γ x i k)) (Ray.endTime ⊤ (γ x i) 0)) := fun x => by
    show (γ x i 0).index (min _ (Ray.endTime (around ⊤ (z i)) (γ x i) 0)) = _
    rw [N25_1Fin.around_top rfl]
  refine ⟨had, M, fun L => f (rd L), hfm.comp measurable_rd, ⟨?_, hM, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨-, u, hu, hue⟩ := hrec
    exact recorded_of hR hu (hue.mono fun x hx => hx.symm)
  · refine recorded_of (f := fun L => (reduceField p.r (f (rd L))).rep) hR
      ((N21_2.measurable_rep hr).comp ((N22_1Fin.measurable_reduceField p.r).comp (hfm.comp measurable_rd))) ?_
    filter_upwards [hMf] with x hx
    show (reduceField p.r (M x)).rep = (reduceField p.r (f (rd (Schedule.record ⊤ z (γ x) _ .all)))).rep
    rw [rd_record, hx]
    refine congrArg ModField.rep (Quot.sound
      ⟨(γ x i 0).index (min (stp o W (γ x i k)) (Ray.endTime ⊤ (γ x i) 0)), ?_⟩).symm
    refine N25_2.fld_ext fun φ => ?_
    show f _ φ + ((_ * p.r) • regular ⊤ (fun _ => 1) : PlaneField) φ = _
    rw [one_apply, N25_2Pin.shift_apply]
  · filter_upwards [hharm, hA] with x x1 x2
    show HarmonicDist (M x) (points (Schedule.outside ⊤ z (γ x) (oneCut i o W k (γ x))))
    rw [x2]
    exact x1
  · show GreenGiven P (readSigma P fun x => Schedule.record ⊤ z (γ x) (oneCut i o W k (γ x)) .all) _ _ _
    rw [hsig]
    exact N26_1Fin.greenGiven_congr hG (ae_of_all _ fun _ => rfl) (hA.mono fun x hx => hx.symm)
  · filter_upwards [hMf] with x hx g _
    show M x = f (rd (Schedule.record ⊤ z (γ x) (oneCut i o W k (γ x)) .geometric)) +
      (((oneCut i o W k (γ x) 0).index ⊤ z (γ x) : ℝ) * p.r) • turnMean ⊤ _ g
    have h1 : ∀ K : Set ℂ, turnMean ⊤ K g = regular ⊤ fun _ => 1 := fun K => ite_eq_left rfl
    rw [rd_record, hidx, h1]
    exact hx

end IGBlueprint.Lib.N30_2FinB2
