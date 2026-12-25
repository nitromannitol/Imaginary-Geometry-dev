import MoT.S08IK
import MoT.S08IH

/-!
# Piece 8i: the reverse block of the chord is a `Run`

`infoI`: the information, the marked reverse driver of piece 8i1 with the null sets (`knownAlg`). `run_law`: `Run.Law`, from piece 8i1.
`strip_eq`: the field in the moving strip is the pinned field in a strip chart of the component. `S08I.n8i`: the main theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open QuantumZipper (fwdMapInv)
open scoped Real NNReal ENNReal Classical

namespace MoT.S08I
open Anc6 Anc8 Sk08

variable {γ w : ℝ} {u : ℝ≥0} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {a : Ω → Stage} {ℓ : Ω → ℝ≥0 → ℝ≥0} {h : Ω → HField}

theorem chordInfo_le {β : ℝ} (ha : Measurable a) (t : ℝ≥0) : chordInfo a (endT β u) t ≤ mΩ := by
  have hZ : Measurable fun ω => fun s : Iic t => (chordTip (a ω) (endT β u (a ω)) s, chordForce (a ω) (endT β u (a ω)) s) :=
    measurable_pi_iff.2 fun s : Iic t => (measurable_rec β u (s : ℝ≥0)).comp ha
  exact hZ.comap_le

omit mΩ in
theorem chordInfo_mono {τ : Stage → ℝ≥0} {s t : ℝ≥0} (hst : s ≤ t) : chordInfo a τ s ≤ chordInfo a τ t := by
  have hr : Measurable fun z : Iic t → ℝ × ℝ => fun r : Iic s => z ⟨r, r.2.trans hst⟩ := measurable_pi_iff.2 fun r => measurable_pi_apply _
  rintro _ ⟨B, hB, rfl⟩
  exact ⟨_, hr hB, rfl⟩

/-- The geometric information through the reverse time `t`, with the null sets. -/
def infoI (P : Measure Ω) (a : Ω → Stage) (τ : Stage → ℝ≥0) : Filtration ℝ≥0 mΩ where
  seq t := knownAlg (chordInfo a τ t) P
  mono' _ _ hst := knownAlg_mono (chordInfo_mono hst)
  le' _ := knownAlg_le

omit mΩ in
theorem measurable_mark {τ : Stage → ℝ≥0} {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[chordInfo a τ t] fun ω => (chordTip (a ω) (τ (a ω)) s, chordForce (a ω) (τ (a ω)) s) := by
  rintro _ hB
  exact ⟨(fun z : Iic t → ℝ × ℝ => z ⟨s, hst⟩) ⁻¹' _, (measurable_pi_apply (⟨s, hst⟩ : Iic t)) hB, rfl⟩

theorem shift_eval_zero (x : HField) (c : ℝ) (φ : Test hWin) (hφ : ∫ z, φ z = 0) : shift x c φ = x φ := by
  rw [S03F1.shift_eval, hφ, mul_zero, add_zero]

/-- **The strip chart of the moving strip** is a chart of the component. -/
theorem strip_eq {a : Stage} {T : ℝ≥0} {q : C(ℝ≥0, ℝ × ℝ)} (b : Blok a T q) (g : ArcGap a T) {v : ℝ≥0} (hv : v ∈ Ioo g.1.1 g.1.2) (hp : HField) :
    ∃ F x y, ArcChart g F x y ∧
      chg γ quantumStrip (fun z => gG (lk q (T - v), z)) (chg γ hWin (tr q (min (T - v) T) T) hp) = chg γ quantumStrip F hp := by
  obtain ⟨F, x, y, hc⟩ := S08B.exists_arcChart b.good.ch g
  have hvT : v ≤ T := hv.2.le.trans g.2.2
  have e : T - (T - v) = v := tsub_tsub_cancel_of_le hvT
  have hg : T - (T - v) ∈ Ioo g.1.1 g.1.2 := by rwa [e]
  have hf : Conf (fun z => gG (lk q (T - v), z)) quantumStrip hWin :=
    (S08J.freeEnd_congr (fun z hz => ((b.read hc hg).1 z hz).symm) (b.cut hc hg).free_end).conf
  refine ⟨_, _, _, S08B.shift_chart b.good.ch g hc (x (T - (T - v) : ℝ≥0)), ?_⟩
  rw [min_eq_left tsub_le_self, chg_comp γ (conf_tr _ _ _) hf]
  exact chg_congr γ (fun z hz => (b.phys hc hg hz).2) hp

/-- **8i.** The reverse block of the chord, read backwards from the inverse local time, is a reverse exploration (`Run`) with the geometry and
the field of piece 8h; the field in its moving strip is the pinned field in the strip charts of the excursions of the chord. -/
theorem n8i (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {a : Ω → Stage} {ℓ : Ω → ℝ≥0 → ℝ≥0} {h : Ω → HField}
    (E : ChordPair γ w P a ℓ h) {u : ℝ≥0} (hu : 0 < u) {ρ : Test hWin} (hρ : ∫ z, ρ z = 1) :
    ∃ R : Run .half Ω, R.Geom ∧ R.Law γ w P ρ ∧ ∀ᵐ ω ∂P,
      let T := Lev.invR (ℓ ω) u
      let back := QuantumZipper.fwdMapInv (a ω).realDriver T
      let hp := pinIn γ back ρ (h ω)
      R.stop 0 ω = 0 ∧ R.stop 1 ω = T ∧ (∀ t, R.sep t ω = chordGap (a ω) T t) ∧
      R.field 0 ω = chg γ hWin back hp ∧
      ∀ g : ArcGap (a ω) T, ∀ v ∈ Ioo g.1.1 g.1.2, ∃ F x y, ArcChart g F x y ∧
        R.strip γ (T - v) ω = chg γ quantumStrip F hp := by
  have hP := E.field.prob
  have hm : AEMeasurable h P := by simpa using E.field.meas
  set β : ℝ := 1 / 2 - w / γ ^ 2 with hβ
  set τ : Stage → ℝ≥0 := endT β u with hτ
  -- the good event
  have h2 : ∀ᵐ ω ∂P, Good (a ω) ∧ (τ (a ω) = Lev.invR (ℓ ω) u ∧ Lev.invR (ℓ ω) u ∈ zeros (a ω)) ∧ hm.mk h ω = h ω := by
    filter_upwards [ae_goodChord hγ hw E, end_eq (u := u) hγ hw E, hm.ae_eq_mk] with ω h1 h2 h3 using ⟨h1, h2, h3.symm⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  have hin : ∀ ω ∈ Nᶜ, Good (a ω) ∧ (τ (a ω) = Lev.invR (ℓ ω) u ∧ Lev.invR (ℓ ω) u ∈ zeros (a ω)) ∧ hm.mk h ω = h ω := fun ω hω =>
    by_contra fun hn => hω (hN hn)
  have hae : ∀ᵐ ω ∂P, ω ∈ Nᶜ := by rw [ae_iff]; simpa using hN0
  -- the end and the path
  set T : Ω → ℝ≥0 := fun ω => if ω ∈ Nᶜ then τ (a ω) else 0 with hTd
  set q : Ω → C(ℝ≥0, ℝ × ℝ) := fun ω => if ω ∈ Nᶜ then (chB β u (a ω)).2 else 0 with hqd
  have hTe : ∀ ω ∈ Nᶜ, T ω = τ (a ω) := fun ω hω => ite_eq_left hω
  have hqe : ∀ ω ∈ Nᶜ, q ω = (chB β u (a ω)).2 := fun ω hω => ite_eq_left hω
  have hTm : Measurable T := Measurable.ite hNm.compl ((measurable_endT β u).comp E.meas) measurable_const
  have hqm : Measurable q := Measurable.ite hNm.compl (measurable_snd.comp ((measurable_chB β u).comp E.meas)) measurable_const
  have hqs : ∀ t, Measurable fun ω => q ω t := fun t => (S08F.measurable_ev t).comp hqm
  have hblok : ∀ ω ∈ Nᶜ, Blok (a ω) (T ω) (q ω) := fun ω hω => by
    obtain ⟨h1, h3, -⟩ := hin ω hω
    rw [hTe ω hω, hqe ω hω]
    exact ⟨h1, by rw [h3.1]; exact h3.2, fun s => chB_path h1.cts s⟩
  have hfine : ∀ ω, Fine (a ω) (T ω) (q ω) := fun ω => by
    by_cases hω : ω ∈ Nᶜ
    · exact Or.inl (hblok ω hω)
    · exact Or.inr ⟨ite_eq_right hω, ite_eq_right hω⟩
  have hqk : ∀ t, Measurable[infoI P a τ t] fun ω => q ω t := fun t =>
    meas_known (hqs t) (measurable_mark (a := a) (τ := τ) le_rfl) (hae.mono fun ω hω => by
      show q ω t = _
      rw [hqe ω hω]; exact chB_path (hin ω hω).1.cts t)
  have hTk : ∀ t, MeasurableSet[infoI P a τ t] {ω | T ω ≤ t} := fun t => by
    obtain ⟨B, hB, e⟩ := chord_known hγ hw hu E t
    refine ⟨hTm measurableSet_Iic, B, hB, ?_⟩
    filter_upwards [e, hae] with ω h1 hω
    show T ω ≤ t ↔ _
    rw [hTe ω hω]; exact h1
  set k := fieldI γ T q ρ (hm.mk h) with hk
  have hkm : ∀ t, Measurable (k t) := measurable_fieldI hqs hTm hm.measurable_mk
  have hsepe : ∀ ω ∈ Nᶜ, ∀ t, sepP (q ω) t = chordGap (a ω) (τ (a ω)) t := fun ω hω t => by rw [(hblok ω hω).sep_eq, hTe ω hω]
  refine ⟨runI (infoI P a τ) a T q k, run_geom hfine hqk hTk k, ?_, ?_⟩
  · refine ⟨hkm, fun ω s t hst => fieldI_move hst ω, hρ, fieldI_pin hρ, fun t => ?_⟩
    have hle := chordInfo_le (u := u) (β := β) E.meas t
    have hmean : ∀ φ : Test hWin, Measurable[chordInfo a τ t]
        fun ω => ∫ z, Anc6.Frame.half.mean γ (w + 2) 0 (chordGap (a ω) (τ (a ω)) t : ℂ) z * φ z := fun φ => by
      have h1 := (measurable_recMean γ (w + 2) (t := t) φ).comp (comap_measurable (fun ω => fun s : Iic t =>
        (chordTip (a ω) (τ (a ω)) s, chordForce (a ω) (τ (a ω)) s)))
      have e : (fun ω => ∫ z, Anc6.Frame.half.mean γ (w + 2) 0 (chordGap (a ω) (τ (a ω)) t : ℂ) z * φ z) =
          fun ω => ∫ z, recMean γ (w + 2) (fun s : Iic t => (chordTip (a ω) (τ (a ω)) s, chordForce (a ω) (τ (a ω)) s)) z * φ z := by
        funext ω
        have e1 : lastGap (fun s : Iic t => (chordTip (a ω) (τ (a ω)) s, chordForce (a ω) (τ (a ω)) s)) = chordGap (a ω) (τ (a ω)) t :=
          chordGap_eq (a ω) (τ (a ω)) t
        rw [recMean, e1]
      rw [e]; exact h1
    have k1 := chord_field hγ hw hw' hu E t
    have k2 := augment (𝒟' := infoI P a τ t) k1 ((infoI P a τ).le t) (fun A hA => hA.2) (le_knownAlg hle _ k1.event)
      fun φ => (hmean φ).mono (le_knownAlg hle) le_rfl
    have hact : ∀ ω, (runI (infoI P a τ) a T q k).Active t ω ↔ 0 < sepP (q ω) t := fun ω =>
      ⟨fun h1 => h1.2, fun h1 => ⟨show (0 : ℝ≥0) ≤ t from zero_le, h1⟩⟩
    have hE : MeasurableSet[infoI P a τ t] {ω | (runI (infoI P a τ) a T q k).Active t ω} := by
      rw [show {ω | (runI (infoI P a τ) a T q k).Active t ω} = {ω | 0 < sepP (q ω) t} from Set.ext hact]
      exact (@sep_aux Ω (infoI P a τ t) t q (fun r hr => (hqk r).mono ((infoI P a τ).mono hr) le_rfl) t le_rfl) measurableSet_Ioi
    have k3 := coarsen k2 le_rfl hE (hae.mono fun ω hω h1 => by
      show 0 < chordGap (a ω) (τ (a ω)) t
      rw [← hsepe ω hω]; exact (hact ω).1 h1) fun φ => (hmean φ).mono (le_knownAlg hle) le_rfl
    have k4 := congr_mean (M' := fun ω => Anc6.Frame.half.mean γ (w + 2) 0 ((sepP (q ω) t : ℝ) : ℂ)) k3
      (hae.mono fun ω hω _ => by rw [hsepe ω hω])
    refine congr_field k4 (hkm t).aemeasurable fun φ hφ => ?_
    filter_upwards [hae] with ω hω h1
    have b := hblok ω hω
    have htT := (b.lt_end ((hact ω).1 h1)).le
    have e1 : k t ω = shift (chg γ hWin (tr (q ω) t (T ω)) (h ω)) (-(chg γ hWin (tr (q ω) 0 (T ω)) (h ω) ρ)) := by
      show chg γ hWin (tr (q ω) (min t (T ω)) (T ω)) (pinIn γ (tr (q ω) 0 (T ω)) ρ (hm.mk h ω)) = _
      rw [min_eq_left htT, (hin ω hω).2.2, pinIn, chg_shift (conf_tr _ _ _)]
    have e2 : chg γ hWin (chordChart (a ω) (τ (a ω)) t) (h ω) = chg γ hWin (tr (q ω) t (T ω)) (h ω) := by
      refine chg_congr γ (fun z hz => ?_) _
      rw [b.tr_end t hz, ← hTe ω hω, chordChart, NNReal.coe_sub htT]
    show (k t ω) φ = (chg γ hWin (chordChart (a ω) (τ (a ω)) t) (h ω)) φ
    rw [e1, e2]
    exact shift_eval_zero _ _ φ hφ
  · filter_upwards [hae] with ω hω
    have b := hblok ω hω
    have eT : T ω = Lev.invR (ℓ ω) u := by rw [hTe ω hω]; exact (hin ω hω).2.1.1
    have eb : ∀ x : HField, chg γ hWin (tr (q ω) 0 (T ω)) x = chg γ hWin (fwdMapInv (a ω).realDriver (T ω)) x := fun x =>
      chg_congr γ (fun z hz => by rw [b.tr_end 0 hz, tsub_zero]) x
    have ep : pinIn γ (tr (q ω) 0 (T ω)) ρ (hm.mk h ω) = pinIn γ (fwdMapInv (a ω).realDriver (T ω)) ρ (h ω) := by
      rw [pinIn, pinIn, eb, (hin ω hω).2.2]
    rw [← eT]
    refine ⟨rfl, ?_, fun t => ?_, ?_, fun g v hv => ?_⟩
    · show T ω + ((0 : ℕ) : ℝ≥0) = T ω
      rw [Nat.cast_zero, add_zero]
    · exact b.sep_eq t
    · show chg γ hWin (tr (q ω) (min 0 (T ω)) (T ω)) (pinIn γ (tr (q ω) 0 (T ω)) ρ (hm.mk h ω)) = _
      rw [min_eq_left (show (0 : ℝ≥0) ≤ T ω from zero_le), eb, ep]
    · obtain ⟨F, x, y, hc, he⟩ := strip_eq (γ := γ) b g hv (pinIn γ (fwdMapInv (a ω).realDriver (T ω)) ρ (h ω))
      refine ⟨F, x, y, hc, ?_⟩
      rw [← he, ← ep]
      rfl

end MoT.S08I
