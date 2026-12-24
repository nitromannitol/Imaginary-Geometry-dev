import IGBlueprint.Lib.PrintedP8eTime
import IGBlueprint.Lib.PrintedP8eStage
import IGBlueprint.Lib.PrintedP8eBanked
import IGBlueprint.Lib.PrintedP8eThin
import IGBlueprint.Lib.PrintedP8eLimits
import IGBlueprint.Lib.N2_2
import IGBlueprint.Lib.N27_4FinClock
import IGBlueprint.Lib.N27_4FinFacts
import IGBlueprint.Lib.N40_1FinLaw
import IGBlueprint.Lib.N42_1FinStop
import IGBlueprint.Lib.N62_8FinRdCar
import IGBlueprint.Lib.N62_8FinRdTime

/-!
# The stopped line when both first moves are possible

The heights on the banks and the values at the real points, for a line of a word which is ready.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical Real

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N42_1Announced
open IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N27_4Fin InteractingSLE QuantumZipper

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {k x θ : ℝ} {b : Steps}
  {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}

/-- **The heights on the banks**, for one sample. -/
theorem sample_banks {w : Word} {a : Stage} {σ0 ζ0 : ℝ≥0∞} {v : ℂ → ℝ} {p : Passage} {τ : ℝ → ℝ≥0}
    {η0 : ℝ≥0 → ℂ}
    (h1 : Reg w a) (htr : N4_1Parts.Traced w a) (hw : w.ordered) (hl : 0 < a.life)
    {S : Set Sample} (hS : ∀ q ∈ S, q.1.ready) {g0 : HField} (htc : (w, (a, g0)) ∈ timeCarrier k S)
    (hσ : σ0 ≤ a.life) (R : Rides p η0 ζ0 τ) {x : ℝ} {M' : HField}
    (hζ : a.life = ζ0) (hpath : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ0 → a.η t = η0 t - x)
    (hdata : ∀ j : ℚ, 0 < (j : ℝ).toNNReal → (((j : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < σ0 →
      TimeData k w a σ0 v (j : ℝ).toNNReal)
    (hv : Harmonic (offLine a σ0) v) (hvr : Represents M' (offLine a σ0) v)
    {rest : Set ℂ} (hro : IsOpen rest) (hrH : rest ⊆ QuantumZipper.H)
    (hrest : rest = (fun z => z - (x : ℂ)) ⁻¹' offLine a σ0)
    {θ : ℝ} (hoff : p.offset = -θ * chi k)
    {r : ℝ} (hbefore : (τ r : ℝ≥0∞) < σ0) (σs : Side) (rr : ℝ) (Φ : ℂ → ℂ)
    (L : ℂ → ℂ → ℝ) (α : ℂ → ℝ) (ρ : ℝ → ℝ) (C : SideChart p σs r rr Φ L α ρ)
    (hm : MapsTo Φ (halfDisk rr) rest) :
    ∃ r' ∈ Ioc 0 rr, ∀ x1 ∈ Ioo (-r') r', ∀ y1 ∈ Ioo (-r') r', x1 < y1 →
      boundaryValue (coordField (hCap r') Φ α (chi k)
        (unroot x (θ * QuantumZipper.chiC k) M')) (Ioo (-r') r')
        (bankHeight k p σs L ρ x1 y1) := by
  have C' : SideChart (movedBy p x) σs r rr (fun z => Φ z - x) L α ρ := by
    refine ⟨C.pos, C.cont.sub continuousOn_const,
      fun u hu u' hu' e => C.inj hu hu' (sub_left_injective e), C.diff.sub_const _,
      ⟨C.pair.1, fun z hz u hu e => ?_⟩, C.diag, C.at_, C.time, C.mono, fun y hy => ?_⟩
    · have h2 := C.pair.2 z hz u hu e
      refine ⟨?_, h2.2⟩
      show ArgOf (L z u) ((Φ u - x - (Φ z - x)) / (u - z))
      rw [sub_sub_sub_cancel_right]
      exact h2.1
    · have h2 := C.mem y hy
      exact ⟨h2.1, by rw [h2.2]; rfl⟩
  have hpos : ∀ u ∈ Ico (0 : ℝ) 1, a.η (τ u) = p.pos u - x := fun u hu => by
    rw [hpath _ (R.lt u hu).le, R.pos u hu]
  have A : Rides (movedBy p x) a.η a.life τ := by
    have hsec := R.sec
    refine ⟨R.I, R.mono, R.cont, R.zero, fun u hu => hζ ▸ R.lt u hu,
      fun t ht => R.surj t (hζ ▸ ht), fun u hu => (hpos u hu).symm, h1.cont.continuousOn,
      h1.inj.mono fun t (ht : (t : ℝ≥0∞) < a.life) => le_of_lt ht,
      ⟨hsec.1, fun q hq => ?_⟩, fun s hs => ?_⟩
    · show ArgOf (p.arg q.1 q.2) (p.pos q.2 - x - (p.pos q.1 - x))
      rw [sub_sub_sub_cancel_right]; exact hsec.2 q hq
    · show p.arg 0 s = (p.pos s - x - (p.pos 0 - x)).arg
      rw [sub_sub_sub_cancel_right]; exact R.start s hs
  have hm' : MapsTo (fun z => Φ z - x) (halfDisk rr) (offLine a σ0) := fun z hz => by
    have h2 := hm hz
    rw [hrest] at h2
    exact h2
  obtain ⟨r', hr', bv, ⟨B0, hB0⟩, hlim, hheight⟩ :=
    bank_heights h1 htr hw hl hS htc hσ A rfl hdata C' hbefore hm'
  refine ⟨r', hr', fun x1 hx1 y1 hy1 hxy => ?_⟩
  set c : ℝ := θ * QuantumZipper.chiC k with hc
  obtain ⟨hu, hur⟩ := unroot_rep (c := c) hro hrest hv hvr
  have Cr : SideChart p σs r r' Φ L α ρ := chart_restrict C hr'.1 hr'.2
  have hmr : MapsTo Φ (halfDisk r') rest := fun z hz =>
    hm ⟨hz.1, Metric.ball_subset_ball hr'.2 hz.2⟩
  obtain ⟨hrep, hcont⟩ := coord_rep hrH hu hur Cr hmr (chi k)
  have e1 : (fun z => (v (Φ z - x) - c) - chi k * α z) =
      fun z => (v (Φ z - x) - chi k * α z) - c := by
    funext z
    ring
  rw [e1] at hrep hcont
  have e2 : bankHeight k p σs L ρ x1 y1 = bv - c := by
    rw [← hheight x1 hx1 y1 hy1 hxy]
    have e3 : c = θ * chi k := rfl
    unfold bankHeight movedBy
    rw [hoff, e3]
    ring
  rw [e2]
  refine thin_limit (C := B0 + |c|) hcont (fun z hz => ?_) ?_ _ hrep
  · have h2 := hB0 z hz
    calc |v (Φ z - x) - chi k * α z - c| ≤ |v (Φ z - x) - chi k * α z| + |c| := abs_sub _ _
      _ ≤ B0 + |c| := by linarith
  · filter_upwards [hlim] with y hy hy2
    exact (hy hy2).sub_const c

/-- **The stopped line**, when both first moves of its word are possible. -/
theorem sample_ready [IsProbabilityMeasure P] (hk : flowing k) (hb : b.valid)
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (Xc : Ω → Curve) (hX : ∀ᵐ ω ∂P, Xc ω = completedTrace (η ω) (ζ ω))
    (τ : Ω → ℝ≥0∞)
    (hτ : ∀ t : ℝ≥0, MeasurableSet[readSigma P (fun ω => fun s : Iic t => η ω s)] {ω | τ ω ≤ t})
    (hw : (b.word k x θ).ready) :
    let last : Ω → ℝ≥0∞ := fun ω => min (τ ω) (ζ ω)
    let stop : Ω → ℝ≥0 → ℂ := fun ω s => η ω (min (s : ℝ≥0∞) (last ω)).toNNReal
    let seg : Ω → Set ℂ := fun ω => closure (range (stop ω))
    let rest : Ω → Set ℂ := fun ω => H \ seg ω
    ∃ M : Ω → HField,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest ω)) ∧
      GreenGiven P (readSigma P (fun ω => (stop ω, last ω))) h M rest ∧
      ∀ᵐ ω ∂P,
        let B := boundaryPassage k θ (Xc ω)
        (∀ r ∈ B.I, B.pos r ∈ η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < last ω} →
          ∀ σ rr Φ L α ρ, SideChart B σ r rr Φ L α ρ → MapsTo Φ (halfDisk rr) (rest ω) →
            ∃ r' ∈ Ioc 0 rr, ∀ x1 ∈ Ioo (-r') r', ∀ y1 ∈ Ioo (-r') r', x1 < y1 →
              boundaryValue (coordField (hCap r') Φ α (chi k) (M ω)) (Ioo (-r') r')
                (bankHeight k B σ L ρ x1 y1)) ∧
        (∀ y : ℝ, (y : ℂ) ∉ seg ω → y ∉ b.changes →
          Tendsto (hvalue (M ω)) (𝓝[rest ω] (y : ℂ)) (𝓝 (b.value y))) := by
  intro last stop seg rest
  set w := b.word k x θ with hwdef
  obtain ⟨h', Y, F, Bm, hT, hYm, hC, hae⟩ := flow_signed (x := x) hk.1 hη
  rw [← hwdef] at hC hae
  have hfg : ∀ᵐ ω ∂P, (Y ω).toDrive.frozen w ∧ (Y ω).generated :=
    hae.mono fun ω h => ⟨h.1, h.2.1⟩
  have htr : ∀ᵐ ω ∂P, (Y ω).life = ζ ω ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → (Y ω).η t = η ω t - x := hae.mono fun ω h => h.2.2
  have r : RecordedDrive w Y := N2_2.recordedDrive_of_coupling hC
  obtain ⟨hcpl, hstg⟩ := signed_laws hk.1 hw.1 hC hYm hfg
  have hreg : ∀ᵐ ω ∂P, Reg w (Y ω) ∧ 0 < (Y ω).life := by
    have h1 := N40_1Fin.ae_reg hk hw
    rw [← hstg.2] at h1
    exact ae_of_ae_map hstg.1 h1
  have hreg' : ∀ᵐ ω ∂P, Lib.N2_3.Regular w (Y ω) ∧ 0 < (Y ω).life := by
    filter_upwards [N42_1Fin.regular_ae hC hfg, hreg] with ω h1 h2 using ⟨h1, h2.2⟩
  have hcar : ∃ S : Set Sample, (∀ q ∈ S, q.1.ready) ∧
      ∀ᵐ ω ∂P, (w, (Y ω, h' ω)) ∈ timeCarrier k S := by
    obtain ⟨S, hS, -⟩ := exists_read_carrier hk.1
    have h1 := ae_timeCarrier hk.1 hw.1 hS.1 hS.2.2
    rw [← hcpl.2] at h1
    exact ⟨S, hS.2.1, ae_of_ae_map hcpl.1 h1⟩
  obtain ⟨S, hS, htc⟩ := hcar
  obtain ⟨hσ, M', hMm, hK, -, hχ, hH, -⟩ := stopped_master hk.1 hw hC hYm hfg htr r hreg' hτ
  obtain ⟨hHD, hGG⟩ := stopped_mean hT hfg htr hMm hK hχ hH
  set c : ℝ := θ * QuantumZipper.chiC k with hc
  have hMm' : Measurable fun ω => unroot x c (M' ω) := (measurable_unroot x c).comp hMm
  refine ⟨fun ω => unroot x c (M' ω), hHD, hGG, ?_⟩
  have hlim := line_limits (V := fun ω => (stop ω, last ω)) (K := seg) hb hh.1 hlaw hMm'
    (fun _ => isClosed_closure) hGG hHD
  have htime : ∀ᵐ ω ∂P, ∀ j : ℚ, ∀ v : ℂ → ℝ,
      Harmonic (offLine (Y ω) (min (τ ω) (Y ω).life)) v →
      Represents (M' ω) (offLine (Y ω) (min (τ ω) (Y ω).life)) v →
      (((j : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < min (τ ω) (Y ω).life →
      TimeData k w (Y ω) (min (τ ω) (Y ω).life) v (j : ℝ).toNNReal :=
    ae_all_iff.2 fun j => time_data hk.1 hw hC hYm hfg htr r hreg hreg' hτ hMm hK hχ hH _
  filter_upwards [hlim, htime, hX, hfg, htr, hreg, hreg', htc, hH, ae_nice hk hb hh hw hη] with ω
    hl1 ht hXω hg htrω hrg hreg2 htcω hHω hn
  intro Bp
  refine ⟨fun m hm ⟨t, ht1, hpos⟩ σs rr Φ L α ρ C hmaps => ?_, hl1⟩
  obtain ⟨τr, R⟩ : ∃ τr, Rides Bp (η ω) (ζ ω) τr := by
    have h1 := rides_ct hn.reg hn.inj hn.pos (by rw [hn.zero]; simp) (fun t ht => hn.im t ht.le) k θ
    rw [← hXω] at h1
    exact h1
  have hm01 : m ∈ Ico (0 : ℝ) 1 := by
    rw [R.I] at hm
    exact Ioo_subset_Ico_self hm
  have htζ : (t : ℝ≥0∞) < ζ ω := ht1.trans_le (min_le_right _ _)
  have hτm : τr m = t := R.inj (R.lt m hm01) htζ ((R.pos m hm01).symm.trans hpos.symm)
  have hσ0 : min (τ ω) (Y ω).life = last ω := by rw [htrω.1]
  have hbefore : (τr m : ℝ≥0∞) < min (τ ω) (Y ω).life := by
    rw [hτm, hσ0]
    exact ht1
  have hoff : offLine (Y ω) (min (τ ω) (Y ω).life) =
      stoppedDomain (Y ω) (min (τ ω) (Y ω).life) :=
    (stoppedDomain_eq_offLine hg.2 (min_le_right _ _)).symm
  have hrest : rest ω = (fun z => z - (x : ℂ)) ⁻¹' offLine (Y ω) (min (τ ω) (Y ω).life) := by
    rw [hoff]
    refine rest_eq hg.2 (min_le_right _ _) fun s => ?_
    have h2 : ((min (s : ℝ≥0∞) (last ω)).toNNReal : ℝ≥0∞) ≤ ζ ω :=
      (ENNReal.coe_toNNReal_le_self).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [hσ0, htrω.2 _ h2, sub_add_cancel]
  rw [← hoff] at hHω
  obtain ⟨v, hv, hvr⟩ := hHω
  have htraced : N4_1Parts.Traced w (Y ω) :=
    ⟨hreg2.1.1, hreg2.1.2.1, hreg2.1.2.2.1, hreg2.1.2.2.2.1, hreg2.1.2.2.2.2, hrg.1.tr⟩
  exact sample_banks hrg.1 htraced hw.1 hrg.2 hS htcω (min_le_right _ _) R htrω.1 htrω.2
    (fun j _ hj => ht j v hv hvr hj) hv (fun φ hφ => hvr φ hφ)
    (QuantumZipper.isOpen_H.sdiff isClosed_closure) sdiff_subset hrest rfl hbefore σs rr Φ L α ρ C
    hmaps

end IGBlueprint.PrintedIV.Segment
