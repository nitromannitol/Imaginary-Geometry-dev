import IGBlueprint.Lib.N40_4FinSlt
import IGBlueprint.Lib.N40_4FinMea
import IGBlueprint.Lib.N29_8FibGraph
import IGBlueprint.Lib.N7_1Field

/-!
# Node 40.4, one fibre: the graph statement for a general word

`fib_gen`: the field in a cell whose law is the free field with the heights of the word `w`, and a path `pth I Z` in the half
plane. If the conditional mean has the values `-λ`, `λ` at the two sides of the tip (read with the argument of the chart of
the path), then all clauses of `Fib` hold for the word `w`. `graph_gen`: so the path is the field graph of `w`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Fib
  IGBlueprint.Lib.N21_2Fin IGBlueprint.Lib.N29_4Fin
open IGBlueprint.Lib.N26_2 (chartBound)

variable {p : Seed} {φ : ℝ} {S : Set ℂ} {Λ : ℂ → ℂ} {A : ℂ → ℝ} {w : Word} {q : ℝ}

theorem Mean.word (q : ℝ) (w : Word) : Mean (w.mean q) := by
  have h := N7_1F.mean_spec q w
  exact ⟨h.1, h.2.1⟩

/-- Near the tip the mean `n` has the values `-λ`, `λ`, read with the argument of the chart of the path, off finitely many points. -/
def TipVal (q : ℝ) (X : HalfPath) (s : ℝ≥0) (W : ℝ) (n : ℂ → ℝ) : Prop :=
  ∃ E : Set ℝ, E.Finite ∧ ∀ x ∈ Ioo (X.edge .left s) (X.edge .right s), x ≠ W → x ∉ E →
    Tendsto (fun y => n (Fi X s y) + chi q * al X s y) (𝓝[H] (x : ℂ)) (𝓝 (if x < W then -lam q else lam q))

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} {X : Type} [MeasurableSpace X]
    {K : ℚ → Ω → Set ℂ} {g : Ω → PlaneField} {D : ℚ → Ω → PlaneField} {c : ℚ → Ω → X}
    {I : Ω → Set ℝ} {Z : Ω → ℝ → ℂ} {W : Ω → ℝ≥0 → ℝ}

/-- **The clauses of `Fib`** for a general word. -/
theorem fib_gen [IsProbabilityMeasure κ] (hg : Measurable g)
    (hO : Obs κ (fun t : ℚ => readSigma κ (c t)) I Z) (hw : w.legal)
    {V : Set ℚ} (hV : ∀ (t : ℚ) x, (t : ℝ) ∈ I x → t ∈ V) (hVn : V.Nonempty)
    (T : ∀ t ∈ V, Slit κ p φ S Λ A (w.mean p.q) (K t) g (D t) (c t))
    (hK : ∀ (t : ℚ) x, (t : ℝ) ∈ I x → Z x t ∈ H → rg Λ (K t x) = H \ (pth I Z x).track (ckt I Z t x))
    (hW : ∀ x, (pth I Z x).driven (W x))
    (hB : ∀ t : ℚ, ∀ᵐ x ∂κ, (t : ℝ) ∈ I x → Z x t ∈ H → TipVal p.q (pth I Z x) (ckt I Z t x) (W x (ckt I Z t x))
      (mn p Λ A φ (hvalue (g x - D t x)))) :
    Fib κ (fun t : ℚ => readSigma κ (c t)) I Z (fun x => fd p Λ A φ (g x)) p.q w (bR p.q w) W
      (fun t x => fd p Λ A φ (g x - D t x)) := by
  have hval := fun x => pth_valid hO x
  have hinj := fun x => pth_inj hO x
  have hext : ∀ (t : ℚ) x, (t : ℝ) ∈ I x → Z x t ∈ H →
      H \ Kf (pth I Z x) (ckt I Z t x) ⊆ rg Λ (K t x) := fun t x ht hz => by
    rw [hK t x ht hz]
    exact fun z hz => ⟨hz.1, exterior_track hz⟩
  obtain ⟨t₀, ht₀⟩ := hVn
  refine ⟨hO, ((T t₀ ht₀).cell.fd_meas p φ).comp hg, hW, fun t => ?_, fun t => ?_, fun t => ?_, fun t ψ => ?_⟩
  · by_cases htV : t ∈ V
    swap
    · exact ⟨_, le_rfl, hO.le t, fun ψ => ae_of_all _ fun x ht => absurd (hV t x ht) htV⟩
    have T := T t htV
    refine ⟨readSigma κ fun x => (c t x, g x - D t x),
      N42_1Fin.readSigma_mono_of measurable_fst (ae_of_all _ fun x => rfl), N42_1Fin.readSigma_le _, fun ψ => ?_⟩
    filter_upwards [fib_law (N42_1Fin.readSigma_le _) T.cell T.cls T.mD
      (mean_known T.mc T.mg T.mD) T.green ψ] with x hx ht hz
    rw [hx, hK t x ht hz]
  · by_cases htV : t ∈ V
    swap
    · exact ae_of_all _ fun x ht => absurd (hV t x ht) htV
    have T := T t htV
    filter_upwards [T.rep] with x hx ht hz
    rw [← hK t x ht hz]
    exact ⟨_, hx⟩
  · by_cases htV : t ∈ V
    swap
    · exact ae_of_all _ fun x ht => absurd (hV t x ht) htV
    have T := T t htV
    have hE : ∀ x, IsOpen (H \ Kf (pth I Z x) (ckt I Z t x)) ∧ H \ Kf (pth I Z x) (ckt I Z t x) ⊆ H := fun x =>
      ext_open _ (hval x) _
    filter_upwards [T.rep, T.free, T.growth hE, hB t] with x h1 h2 h3 h4 ht hz ψ hψ
    have hsub := hext t x ht hz
    have hZ : (pth I Z x).η (ckt I Z t x) ∈ H := by
      have : (pth I Z x).η (ckt I Z t x) = Z x t := run_ck (hO.run x) ht
      rw [this]; exact hz
    have hfree : ∀ (d : Side) (u : ℝ), (pth I Z x).extent d (ckt I Z t x) < d.sign * u → u ∉ w.marks →
        Tendsto (mn p Λ A φ (hvalue (g x - D t x))) (𝓝[H] (u : ℂ)) (𝓝 (w.heights p.q u)) := fun d u hu hm => by
      obtain ⟨ρ, hρ, hdj⟩ := N29_4Fin.free (hval x) hu
      have h5 := h2 u ρ hρ fun v hv' => hsub ⟨hv'.1, fun h => Set.disjoint_left.1 hdj hv'.2 h⟩
      have h6 := h5.add ((N7_1F.mean_spec p.q w).2.2 u hm)
      rw [zero_add] at h6
      refine h6.congr fun v => ?_
      ring
    obtain ⟨E, hEf, h4⟩ := h4 ht hz
    have h5 := mean_word (hval x) hw.1 (driver_mid (hval x) (hinj x) (hW x) hZ) hEf (fun v hv => h1.1 v (hsub hv))
      (fun f r hf => h3 hsub f r hf) h4 hfree
    have hψ' : tsupport (ψ : ℂ → ℝ) ⊆ H \ Kf (pth I Z x) (ckt I Z t x) := fun z hz' =>
      (ext_eq (hval x) (ckt I Z t x)).subset (hψ hz')
    rw [h1.2 ψ (hψ'.trans hsub)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases h0 : ψ z = 0
    · simp only [h0, mul_zero]
    · beta_reduce
      rw [h5 z (hψ' (subset_closure h0))]
  · obtain ⟨v, h1, h2⟩ := chr_known (q := p.q) (b := bR p.q w) hO hW hw t ψ
    exact ⟨v, h1, ae_of_all _ fun x ht _ hs => h2 x ht hs⟩

/-- **The graph statement for a general word.** -/
theorem graph_gen [IsProbabilityMeasure κ] (hq : 0 < p.q) (hg : Measurable g)
    (hO : Obs κ (fun t : ℚ => readSigma κ (c t)) I Z) (hw : w.legal)
    {V : Set ℚ} (hV : ∀ (t : ℚ) x, (t : ℝ) ∈ I x → t ∈ V) (hVn : V.Nonempty)
    (T : ∀ t ∈ V, Slit κ p φ S Λ A (w.mean p.q) (K t) g (D t) (c t))
    (hK : ∀ (t : ℚ) x, (t : ℝ) ∈ I x → Z x t ∈ H → rg Λ (K t x) = H \ (pth I Z x).track (ckt I Z t x))
    (hW : ∀ x, (pth I Z x).driven (W x))
    (hB : ∀ t : ℚ, ∀ᵐ x ∂κ, (t : ℝ) ∈ I x → Z x t ∈ H → TipVal p.q (pth I Z x) (ckt I Z t x) (W x (ckt I Z t x))
      (mn p Λ A φ (hvalue (g x - D t x)))) :
    ∀ᵐ x ∂κ, hcurve (pth I Z x) = graphPath p.q w (fd p Λ A φ (g x)) :=
  hVn.elim fun t₀ h => (fib_gen hg hO hw hV ⟨t₀, h⟩ T hK hW hB).graph hw hq (T t₀ h).gff

end IGBlueprint.Lib.N40_4Fin
