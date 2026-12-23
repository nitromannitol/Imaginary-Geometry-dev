import IGBlueprint.Lib.N62_6FinWfb
import IGBlueprint.Lib.N62_6FinAsm

/-!
# Node 62.6: the stages of the kernel

`Mks`: the path of the stage is the measurable path `crv`, its life is infinite, and it lies in the set `U`; `fib_marks`: this holds for almost every extension.
`fib_lies`: some of these paths stay as far away as one wants.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib

attribute [-instance] curveTopology
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)

variable {k θ φ l : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField}
  {Φ : Curve × ℂ → ℂ} {T : Rec × ℝ → ℝ} {h g : HField} {i : Idx} {U : Set (Word × (Curve × HField))} {E : Set (Word × (Stage × HField))} {d₀ : ℕ → ℂ}

/-- The path of the stage is the measurable path, and it is a good sample. -/
def Mks (k φ l c₀ : ℝ) (U : Set (Word × (Curve × HField))) (ρ : HField → Rec) (p : Side → Rec → ℝ) (T : Rec × ℝ → ℝ) (v : ℝ) : Set (HField × HField) :=
  {q | (wrd k φ l c₀ p T v (ρ q.1), (crv k φ l c₀ p T v (ρ q.1, q.2), fldU k φ p T v (ρ q.1, q.2))) ∈ U ∧
    (wrd k φ l c₀ p T v (ρ q.1), sampleStage (k, wrd k φ l c₀ p T v (ρ q.1), fldU k φ p T v (ρ q.1, q.2))) ∈ N62_8Fin.CoreSet ∧
      Curve.ofRaw (PathMeasurable.raw (sampleStage (k, wrd k φ l c₀ p T v (ρ q.1), fldU k φ p T v (ρ q.1, q.2)))) = crv k φ l c₀ p T v (ρ q.1, q.2) ∧
        (sampleStage (k, wrd k φ l c₀ p T v (ρ q.1), fldU k φ p T v (ρ q.1, q.2))).life = ⊤ ∧ (crv k φ l c₀ p T v (ρ q.1, q.2)).run 1 = pole}

/-- What `Mks` says. -/
theorem mks_iff {c₀ v : ℝ} (hU : Marked k U) {q : HField × HField} (h : q ∈ Mks k φ l c₀ U ρ p T v) :
    let X := sampleStage (k, wrd k φ l c₀ p T v (ρ q.1), fldU k φ p T v (ρ q.1, q.2))
    X.path = crv k φ l c₀ p T v (ρ q.1, q.2) ∧ X.life = ⊤ ∧ N5_3Fin.Good X.path := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h6 := (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (N62_8Fin.core_facts h2).2.1.gen)).trans h3
  have hG := (hU.2.1 _ h1).1
  refine ⟨h6, h4, ?_⟩
  rw [h6]
  exact ⟨hG.simple, hG.start, h5, hG.upper⟩

theorem meas_mks {c₀ : ℝ} (hU : Marked k U) (hρ : Measurable ρ) (hp : ∀ s, Measurable (p s)) (hT : Measurable T) (v : ℝ) : MeasurableSet (Mks k φ l c₀ U ρ p T v) := by
  have h0 : Measurable fun q : HField × HField => (ρ q.1, q.2) := (hρ.comp measurable_fst).prodMk measurable_snd
  have h1 : Measurable fun q : HField × HField => crv k φ l c₀ p T v (ρ q.1, q.2) := (meas_crv hp hT v).comp h0
  have h2 : Measurable fun q : HField × HField => fldU k φ p T v (ρ q.1, q.2) := (meas_fldU hp hT v).comp h0
  have h3 : Measurable fun q : HField × HField => wrd k φ l c₀ p T v (ρ q.1) := (meas_wrd hp hT v).comp (hρ.comp measurable_fst)
  have h4 : Measurable fun q : HField × HField => sampleStage (k, wrd k φ l c₀ p T v (ρ q.1), fldU k φ p T v (ρ q.1, q.2)) :=
    N42_1Fin.sampler.1.comp (measurable_const.prodMk (h3.prodMk h2))
  refine ((h3.prodMk (h1.prodMk h2)) hU.1.1).inter (((h3.prodMk h4) N62_8Fin.measurableSet_coreSet).inter (.inter ?_ ?_))
  · exact measurableSet_eq_fun (PathMeasurable.measurable_path'.comp h4) h1
  · exact ((PathMeasurable.measurable_life.comp h4) (measurableSet_singleton _)).inter (((N1_1.measurable_run 1).comp h1) (measurableSet_singleton _))

theorem fib_marks (hk : flowing k) (hU : Marked k U)
    (hl : l = wallH k θ i.1 .left + period k) (h1 : l + φ * chi k < lam k) (h2 : |d.value i.2.1 + φ * chi k| < lam k) (v : ℝ) (r : Rec) :
    ∀ᵐ g ∂cLaw k θ d .left i, ∀ h, ρ h = r → (h, g) ∈ Mks k φ l (d.value i.2.1) U ρ p T v := by
  have h0 : 0 < xi p T v r := xi_pos _ _
  have hw : (wrd k φ l (d.value i.2.1) p T v r).legal := two_legal hk.1 h1 (fun _ => (abs_lt.1 h2).2) (fun h => absurd h (not_lt.2 h0.le)) (abs_lt.1 h2).1
  obtain ⟨m1, m2⟩ := inv_two k (d.value i.2.1) (wallH k θ i.1 .left)
  rw [← hl] at m2
  have h6 := ae_facts (φ := φ) (x := xi p T v r) hk (two_valid l (d.value i.2.1)) hw
  rw [← m2] at h6
  have h3 := sample_ae (φ := φ) (x := xi p T v r) hk (two_valid l (d.value i.2.1)) (N5_2.ready_of_legal hw) hU.1
  rw [← m2] at h3
  have hEc : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ {p : Word × (Stage × HField) | (p.1, p.2.1) ∈ N62_8Fin.CoreSet} := fun w hw =>
    ae_of_ae_map (f := Prod.fst) (p := fun a => (w, a) ∈ N62_8Fin.CoreSet) measurable_fst.aemeasurable
      ((N15_6.coupled_fst hk.1 hw.1).symm ▸ N62_8Fin.ae_coreSet hk hw)
  filter_upwards [ae_of_ae_map m1.aemeasurable h3, ae_of_ae_map m1.aemeasurable h6, fiber_ae (p := p) (T := T) hk hl h1 h2 hEc v r] with g h4 h7 h5 h he
  obtain ⟨s1, s2, s3, s4⟩ := h5
  have s5 := PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (N62_8Fin.core_facts s3).2.1.gen)
  show (wrd k φ l (d.value i.2.1) p T v (ρ h), (crv k φ l (d.value i.2.1) p T v (ρ h, g), fldU k φ p T v (ρ h, g))) ∈ U ∧
    (wrd k φ l (d.value i.2.1) p T v (ρ h), sampleStage (k, wrd k φ l (d.value i.2.1) p T v (ρ h), fldU k φ p T v (ρ h, g))) ∈ N62_8Fin.CoreSet ∧
      Curve.ofRaw (PathMeasurable.raw (sampleStage (k, wrd k φ l (d.value i.2.1) p T v (ρ h), fldU k φ p T v (ρ h, g)))) = crv k φ l (d.value i.2.1) p T v (ρ h, g) ∧
        _ ∧ (crv k φ l (d.value i.2.1) p T v (ρ h, g)).run 1 = pole
  rw [he]
  refine ⟨?_, s3, s5.symm.trans (s2.trans s1.symm), s4, ?_⟩
  · rw [s1, fldU_eq]; exact h4
  · rw [s1]; exact h7.1.2.2.1

/-- **Some lines stay as far away as one wants**, for roots as near as one wants. -/
theorem fib_lies (hk : flowing k) (hR : Read k θ d z G ρ p x t Z) (hT : Inv G ρ p x T) (hl : l = wallH k θ i.1 .left + period k) (h1 : l + φ * chi k < lam k)
    (h2 : |d.value i.2.1 + φ * chi k| < lam k) (r : Rec) : ∀ᵐ g ∂cLaw k θ d .left i, ∀ h ∈ G, ρ h = r → (h, g) ∈ Lies k φ l (d.value i.2.1) ρ p x T := by
  by_cases hex : ∃ h₀ ∈ G, ρ h₀ = r
  swap
  · exact Eventually.of_forall fun g h hh he => absurd ⟨h, hh, he⟩ hex
  obtain ⟨h₀, hh₀, rfl⟩ := hex
  have hv : ∀ n : ℕ, ∃ v : ℚ, (v:ℝ) ∈ Ioo (x (ρ h₀) - 1 / ((n:ℝ) + 1)) (x (ρ h₀)) := fun n =>
    exists_rat_btwn (show x (ρ h₀) - 1 / ((n:ℝ) + 1) < x (ρ h₀) from sub_lt_self _ (by positivity))
  choose v hv using hv
  have hlim : Tendsto (fun n : ℕ => ((v n : ℚ) : ℝ)) atTop (𝓝 (x (ρ h₀))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => x (ρ h₀) - 1 / ((n:ℝ) + 1)) ?_ tendsto_const_nhds (fun n => (hv n).1.le) fun n => (hv n).2.le
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  -- the roots in the frame go to infinity
  have S : Slit (⟨k,θ,d,z,h₀⟩ : Arrival).stem z (⟨k,θ,d,z,h₀⟩ : Arrival).x (⟨k,θ,d,z,h₀⟩ : Arrival).port (⟨k,θ,d,z,h₀⟩ : Arrival).seam := (hR.known h₀ hh₀).slit
  have hst : (⟨k,θ,d,z,h₀⟩ : Arrival).stem = (ρ h₀).1 := congrArg Prod.fst (hR.record h₀ hh₀)
  rw [hst] at S
  have hmo := (slit_mono S).1
  rw [hR.port h₀ hh₀ .left] at hmo
  have htop : Tendsto (fun n : ℕ => xi p T (v n) (ρ h₀)) atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    have hB : 0 < (max B 1)⁻¹ := inv_pos.2 (lt_max_of_lt_right one_pos)
    have h3 := ((hT h₀ hh₀).2 (p .left (ρ h₀) - (max B 1)⁻¹) (by linarith)).1
    filter_upwards [hlim.eventually (lt_mem_nhds h3)] with n h4
    obtain ⟨h5, h6⟩ := (hT h₀ hh₀).1 (v n) (hv n).2
    have h7 : p .left (ρ h₀) - (max B 1)⁻¹ < T (ρ h₀, v n) := by
      by_contra hn
      have h8 := hmo.monotoneOn (show T (ρ h₀, v n) ≤ _ from h5.le) (show p .left (ρ h₀) - (max B 1)⁻¹ ≤ _ by linarith) (not_lt.1 hn)
      have h9 : (hf (ρ h₀).1 (T (ρ h₀, v n))).re ≤ (hf (ρ h₀).1 ((p .left (ρ h₀) - (max B 1)⁻¹ : ℝ) : ℂ)).re := h8
      rw [h6, Complex.ofReal_re] at h9; linarith
    have h10 : 0 < p .left (ρ h₀) - T (ρ h₀, v n) := by linarith
    show B ≤ xi p T (v n) (ρ h₀)
    unfold xi
    rw [ite_eq_left h10]
    exact (le_max_left _ _).trans ((le_inv_comm₀ (lt_max_of_lt_right one_pos) h10).2 (by linarith))
  obtain ⟨m1, m2⟩ := inv_two k (d.value i.2.1) (wallH k θ i.1 .left)
  rw [← hl] at m2
  have a1 : ∀ n : ℕ, ∀ᵐ g ∂cLaw k θ d .left i, ∀ M : ℕ, ∃ m, chd (two l (d.value i.2.1)) k (xi p T (v (m + n)) (ρ h₀)) φ (invM k g) ∈ Far (xi p T (v (m + n)) (ρ h₀)) M := fun n => by
    have h3 := reach (φ := φ) hk h1 h2 (ξ := fun m => xi p T (v (m + n)) (ρ h₀)) (fun m => xi_pos _ _) (htop.comp (tendsto_add_atTop_nat n))
    rw [← m2] at h3
    exact ae_of_ae_map m1.aemeasurable h3
  have a2 := ae_all_iff.2 fun v : ℚ => fiber_ae (p := p) (T := T) (E := univ) hk hl h1 h2 (fun _ _ => Eventually.of_forall fun _ => mem_univ _) v (ρ h₀)
  filter_upwards [ae_all_iff.2 a1, a2] with g h3 h4 h hh he M n
  obtain ⟨m, hm⟩ := h3 n M
  refine ⟨v (m + n), ?_, ?_⟩
  · show ((v (m + n) : ℚ) : ℝ) ∈ Ioo (x (ρ h) - _) (x (ρ h))
    rw [he]
    refine ⟨lt_of_le_of_lt ?_ (hv (m + n)).1, (hv (m + n)).2⟩
    have : 1 / (((m + n : ℕ) : ℝ) + 1) ≤ 1 / ((n:ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
    linarith
  · show crv k φ l (d.value i.2.1) p T (v (m + n)) (ρ h, g) ∈ Far (xi p T (v (m + n)) (ρ h)) M
    rw [he, (h4 _).1]; exact hm

end IGBlueprint.Lib.N62_6Fin
