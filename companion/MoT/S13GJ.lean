import MoT.S13GI

/-!
# 13.G, part J: a weld from its pieces

`weld_of`: a simple chord `W` in a field `h`; the lists of the pieces on both sides are tame, the lengths of the two sides are matched along the chord, and the
times of the chord off ONE of the two rays are dense (`dense_chord`: the chord covers no interval of this ray). Then `(h, W)`, with the lengths of the pieces as measures on the three arcs, is a configuration of §12.2.
The clauses on the area alone (`area`, `recover`, `null`) are hypotheses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13C1
open IGBlueprint.Lib.N5_3Fin (Good shore)
open scoped ENNReal

namespace MoT.S13G

open S05M5

variable {γ : ℝ} {R : Measure ℂ → HField} {h : HField} {W : Curve} {s : Side} {d e : CutData} {p : Piece}

/-- The points of the open bank `τ` of a piece at the distances `B`, as times. -/
theorem sub_times (hp : Pc W s p) (τ : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0) : p.u τ '' B ⊆ Ioo 0 1 := by
  have h1 := times hp τ
  refine (image_mono hB).trans ?_
  rw [(hp.2 τ).2.2.2.2.2.2.1]; exact Ioo_subset_Ioo h1.1 h1.2.2

/-- **A weld from its pieces.** -/
theorem weld_of (A : Side1 γ h W s d) (B : Side1 γ h W s.opp e) (hM : Matched γ d s.opp e s) (hd : Dense1 W s)
    (area : ∀ (V : Window) (ψ : ℂ → ℂ), Conf ψ V hWin → ∀ B ⊆ points V, MeasurableSet B → qArea γ (chg γ V ψ h) B = qArea γ h (ψ '' B))
    (recover : ∀ a : ℝ, 0 < a → R (qArea γ (chg γ hWin (mulChart a) h)) = chg γ hWin (mulChart a) h)
    (null : qArea γ h W.finiteTrace = 0) : ∃ ray seam, Weldable γ R ⟨h, W, ray, seam⟩ := by
  have hc := A.good
  have hS := seam_agree A B hM hd
  have hd' := dense_opp A B hS hd
  have key : ∀ σ, ∃ d', Side1 γ h W σ d' ∧ M γ d' σ.opp = M γ d s.opp ∧ Dense1 W σ := fun σ => by
    rcases side_cases s σ with rfl | rfl
    · exact ⟨d, A, rfl, hd⟩
    · exact ⟨e, B, by rw [opp_opp, hS], hd'⟩
  generalize M γ d s.opp = S at key
  clear hS hd hd' hM A B
  choose ds H hS hD using key
  let ρ : Side → Measure ℝ := fun σ => M γ (ds σ) σ
  let O : Side → Set ℝ := fun σ => Tm (ds σ) σ
  have h0 : ∀ σ, ρ σ (O σ)ᶜ = 0 := fun σ => ((H σ).banks σ).supp
  have hO : ∀ σ, O σ ⊆ Ioo 0 1 := fun σ => ((H σ).banks σ).times_sub
  let P : Side → Set ℝ := fun σ => Tm (ds σ) σ.opp
  have p0 : ∀ σ, S (P σ)ᶜ = 0 := fun σ => hS σ ▸ ((H σ).banks σ.opp).supp
  have hP : ∀ σ, P σ ⊆ Ioo 0 1 := fun σ => ((H σ).banks σ.opp).times_sub
  have sat : ∀ t, S {t} = 0 := fun t => hS .left ▸ ((H .left).banks _).atom t
  have sfin : ∀ t < 1, S (Iio t) < ⊤ := fun t ht => hS .left ▸ (H .left).fin (hD _) _ ht
  have spos : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < S (Ioo a b) := fun a b ha hab hb =>
    hS .left ▸ ((H .left).banks _).pos ((H .left).dense (hD _) _ ha hab hb)
  obtain ⟨z0, rdiff⟩ := ray_diff h0 hO (fun σ => ((H σ).banks σ).atom) fun σ a b ha hab hb =>
    ((H σ).banks σ).pos ((H σ).dense (hD σ) σ ha hab hb)
  refine ⟨rayM ρ, seamM S W, ?_⟩
  exact
  { simple := hc.1
    chord := hc.2
    order := outwards hc
    pieces := fun U hU => by
      obtain ⟨σ, ⟨p, hp, e⟩, -⟩ := comp_side hc hU
      exact ⟨σ, p, hp, e⟩
    area := area
    recover := recover
    null := null
    seam_on := by
      have hm : MeasurableSet (pt ⁻¹' W.openTrace)ᶜ :=
        (embed_pt.measurable (meas_run hc.1 Ioo_subset_Icc_self measurableSet_Ioo)).compl
      refine (seamM_eq (E := ∅) (p0 .left) hm fun t ht => iff_of_false ?_ (notMem_empty t)).trans measure_empty
      rintro ⟨z, hz, e⟩
      exact hz (show pt z ∈ W.openTrace from ⟨t, hP _ ht, e.symm⟩)
    seam_atom := fun z => by
      by_cases hz : ∃ t ∈ P .left, W.run t = pt z
      · obtain ⟨t, ht, e⟩ := hz
        refine (seamM_eq (E := {t}) (p0 .left) (measurableSet_singleton z) fun r hr => ?_).trans (sat t)
        rw [image_singleton, mem_singleton_iff, mem_singleton_iff, ← e]
        exact ⟨fun h => hc.1 (Ioo_subset_Icc_self (hP _ hr)) (Ioo_subset_Icc_self (hP _ ht)) h, fun h => by rw [h]⟩
      · refine (seamM_eq (E := ∅) (p0 .left) (measurableSet_singleton z) fun t ht => iff_of_false ?_ (notMem_empty t)).trans measure_empty
        rintro ⟨w, hw, e⟩
        exact hz ⟨t, ht, by rw [← e, mem_singleton_iff.1 hw]⟩
    seam_pos := fun t u ht htu hu => by
      show 0 < seamM S W _
      rw [seam_arc hc (p0 .left) (hP _) (Ioo_subset_Ioo ht hu) measurableSet_Ioo]; exact spos t u ht htu hu
    seam_fin := fun u hu => by
      show seamM S W _ < ⊤
      rw [seam_arc hc (p0 .left) (hP _) (Ioo_subset_Ioo le_rfl hu.le) measurableSet_Ioo]
      exact (measure_mono fun t ht => ht.2).trans_lt (sfin u hu)
    ray_zero := z0
    ray_diffuse := rdiff
    ray_fin := ray_finite h0 hO fun σ t ht => (H σ).fin (hD σ) σ ht
    total := by
      refine Or.inl ⟨?_, ray_total h0 hO fun σ => (H σ).M_total σ⟩
      refine (seamM_eq (E := univ) (p0 .left) MeasurableSet.univ fun t ht => iff_of_true ?_ (mem_univ t)).trans
        (hS .left ▸ (H .left).M_total _)
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (run_ne_pole hc (Ioo_subset_Ico_self (hP _ ht)))
      exact ⟨z, mem_univ _, hz⟩
    contact_ray := by
      refine ray_null h0 (embed_real.measurable (N9_8.isClosed_trace W).measurableSet) fun σ t ht => ?_
      rintro ⟨v, hv, e⟩
      exact ((H σ).times_ray (Ioo_subset_Icc_self (hO σ ht))).1 ht (e ▸ hv)
    contact_seam := by
      have h1 : S (P .left ∩ P .right)ᶜ = 0 := by rw [compl_inter]; exact measure_union_null (p0 _) (p0 _)
      refine (seamM_eq (E := ∅) h1 (measurableSet_eq_fun Complex.measurable_im measurable_const) fun t ht =>
        iff_of_false ?_ (notMem_empty t)).trans measure_empty
      rintro ⟨z, hz, e⟩
      have h2 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl hz
      have h3 : ∀ σ : Side, 0 ≤ σ.sign * z.re → W.run t ∈ shore σ := fun σ hσ => by
        rw [← e, h2]
        rcases hσ.eq_or_lt with h | h
        · have : z.re = 0 := (mul_eq_zero.1 h.symm).resolve_left (sign_ne σ)
          rw [this]; exact N14_1.zero_mem_closure_ray σ
        · exact subset_closure ⟨_, h, rfl⟩
      have h4 : ∀ σ, t ∈ P σ → W.run t ∉ shore σ := fun σ h => ((H σ).times_chord (Ioo_subset_Icc_self (hP σ h))).1 h
      rcases le_total z.re 0 with h | h
      · exact h4 .left ht.1 (h3 .left (show 0 ≤ (-1 : ℝ) * z.re by linarith))
      · exact h4 .right ht.2 (h3 .right (show 0 ≤ (1 : ℝ) * z.re by linarith))
    outer := fun σ p hp B hB hm => by
      obtain ⟨e1, e2⟩ := (H σ).piece_len hp σ hB hm
      refine e1.trans ((ray_arc h0 hO σ (sub_times hp σ hB) e2).symm.trans ?_)
      show _ = rayM ρ (realPt ⁻¹' (p.F '' (realPt '' raySet σ B)))
      rw [bank_set (out hp).2 hB]
    inner := fun σ p hp B hB hm => by
      obtain ⟨e1, e2⟩ := (H σ).piece_len hp σ.opp hB hm
      rw [hS σ] at e1
      refine e1.trans ((seam_arc hc (p0 .left) (hP _) (sub_times hp _ hB) e2).symm.trans ?_)
      show _ = seamM S W (pt ⁻¹' (p.F '' (realPt '' raySet σ.opp B)))
      rw [bank_set (inn hp).2 hB] }

/-- `Matched` read from the other side. -/
theorem matched_symm {t t' : Side} (h : Matched γ d t e t') : Matched γ e t' d t :=
  ⟨h.2.1, h.1, fun m m' x y hm hm' hx hy => (and_congr eq_comm eq_comm).trans ((h.2.2 m' m y x hm' hm hy hx).trans eq_comm)⟩

end MoT.S13G
