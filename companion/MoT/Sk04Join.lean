import MoT.Sk04
import MoT.S04B2
import MoT.S04C2BC
import MoT.S04C2BF
import MoT.S04C2E
import MoT.S04C3I
import MoT.S04J1A
import MoT.S04L6
import MoT.Sk03JoinB

/-!
# The join of Section 4: the numbered statements `Anc_4_text`, `Anc_4_text2`, `Anc_4_text3` and the size statements of `SrfOpen` from the pieces

Lemma 4.1 (`Lev.lemma_4_1_last`, `Lev.lemma_4_1_zero`, `S04L3.bridgeLaw_mass`) is proved in `S04L2`, `S04L3`; the decay in `S04L5A`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk04

variable {γ : ℝ}

/-! ## Part 1 -/

theorem level : ∀ {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : MoT.Anc.Lat U G v) {d : ℝ} (hd : 0 ≤ d) (a : ℝ),
    (∀ᵐ p ∂fieldSample U G, {x | firstHit v d p.1 x = a}.Nonempty ∧ BddBelow {x | firstHit v d p.1 x = a}) ∧
    HasLawOn (fieldSample U G) (fun p => MoT.Anc.seenFrom (firstHit v d p.1) p.2 (MoT.Anc.firstTime (firstHit v d p.1) a) a)
      ((fieldSample U G).map fun p => (MoT.Anc.toR (firstHit v d p.1), p.2)) := @n4_L4a
theorem lastZero : ∀ {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : MoT.Anc.Lat U G v) {d : ℝ} (hd : 0 < d),
    (∀ᵐ p ∂fieldSample U G, {x | firstHit v d p.1 x = 0}.Nonempty ∧ BddAbove {x | firstHit v d p.1 x = 0}) ∧
    HasLawOn (fieldSample U G) (fun p => MoT.Anc.seenFrom (firstHit v d p.1) p.2 (MoT.Anc.lastTime (firstHit v d p.1) 0) 0)
      ((fieldSample U G).map fun p => (MoT.Anc.toR (MoT.Anc.lastZero v d p.1), p.2)) := @n4_L4b
theorem ambient : ∀ (γ : ℝ) {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : MoT.Anc.Lat U G v) {K : ℂ → ℂ → ℝ} {σ : Measure ℂ}
    (hK : (U = ⊤ ∧ K = S03F1.kerC ∧ σ = S03F1.circ) ∨ (U = hWin ∧ K = S03F1.kerH ∧ σ = S03F1.semi)) {α : ℝ} (hα : α < Q γ),
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (H : Ω → Fld U) (F : Ω → ℂ → ℝ),
      HasLawOn P H (gaussField U (S03F1.pinKer K σ)) ∧
      (∀ ω, Continuous (F ω) ∧ (∀ z, F ω z = F ω ‖z‖) ∧ ∀ z, ‖z‖ ≤ 1 → F ω z = 0) ∧
      HasLawOn P (fun ω => H ω + regular U fun z => -α * Real.log ‖z‖ + F ω z)
        ((fieldSample U G).map fun p => radField γ (MoT.Anc.lastZero v (Q γ - α) p.1) p.2) := @n4_L4c
theorem insertion : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {α : ℝ} (hα : α < Q γ),
    (∀ p : ℝ, 0 < p → p < Min.min 1 (2 / γ ^ 2) → ∃ C : ℝ, ∀ j : ℕ, ∫⁻ h, qArea γ h (MoT.Anc.band (-(j + 1))) ^ p ∂MoT.Anc.modelH α ≤
      ENNReal.ofReal (C * Real.exp ((-(p * γ * (Q γ - α)) + p ^ 2 * γ ^ 2) * j))) ∧
    (∀ p : ℝ, 0 < p → p ≤ 1 → ∃ C : ℝ, ∀ (s : Side) (j : ℕ),
      ∫⁻ h, bankLen γ h s (Icc (Real.exp (-(j + 1))) (Real.exp (-j))) ^ p ∂MoT.Anc.modelH α ≤
        ENNReal.ofReal (C * Real.exp ((-(p * (γ / 2) * (Q γ - α)) + p ^ 2 * (γ / 2) ^ 2) * j))) ∧
    (∀ p : ℝ, 0 < p → p ≤ 1 → ∃ C : ℝ, ∀ j : ℕ, ∫⁻ h, planeArea γ h (MoT.Anc.band (-(j + 1))) ^ p ∂MoT.Anc.modelC α ≤
      ENNReal.ofReal (C * Real.exp ((-(p * γ * (Q γ - α)) + p ^ 2 * γ ^ 2 / 2) * j))) ∧
    (∀ᵐ h ∂MoT.Anc.modelH α, ∀ R : ℝ, qArea γ h (Metric.ball 0 R) < ⊤ ∧ ∀ s, bankLen γ h s (Ioc 0 R) < ⊤) ∧
    (∀ᵐ h ∂MoT.Anc.modelC α, ∀ R : ℝ, planeArea γ h (Metric.ball 0 R) < ⊤) ∧
    ∀ η : ℝ, 0 < η → ∃ δ > 0, ∃ s₀ : ℝ, ∀ s ≥ s₀,
      MoT.Anc.modelH α {h | ENNReal.ofReal η ≤ ∫⁻ x in Ioo (-δ) δ, ENNReal.ofReal (lenDens γ h s x)} ≤ ENNReal.ofReal η := @MoT.S04L6.insertion

theorem Lat.pos {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (h : Anc.Lat U G v) : 0 < v := by cases h <;> norm_num

theorem excursion : ∀ {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : MoT.Anc.Lat U G v) {c : ℝ} (hc : 0 < c) (r : ℝ),
    maxInt v c (Ici r) = ENNReal.ofReal (Real.exp (-(2 * c * r / v))) ∧
    HasLawOn (((fieldSample U G).prod (maxInt v c)).restrict {q | r ≤ q.2})
      (fun q => MoT.Anc.seenFrom (fun x => q.2 + hat v c q.1.1 x) q.1.2 (MoT.Anc.firstTime (fun x => q.2 + hat v c q.1.1 x) r) 0)
      (ENNReal.ofReal (Real.exp (-(2 * c * r / v))) • (fieldSample U G).map fun p => (MoT.Anc.toR (MoT.Anc.firstDown v c r p.1), p.2)) := by
  intro U G v hv c hc r
  exact ⟨S04B2.mass_ge (Lat.pos hv) hc r, MoT.S04J1.bead_first_hit hv hc r⟩

theorem beadSymm : ∀ {γ c : ℝ} (hγ : γ ∈ Ioo 0 2) (hc : 0 < c),
    HasLawOn (beadMeasure γ c) (chg γ hWin fun z => -1 / z) (beadMeasure γ c) ∧
    HasLawOn (beadMeasure γ c) MoT.Anc.flipFld (beadMeasure γ c) ∧
    (∀ b : ℝ, (beadMeasure γ c).map (fun h => shift h b) = ENNReal.ofReal (Real.exp (c * b)) • beadMeasure γ c) ∧
    ∀ W : ℝ, 0 < W →
      HasLawOn (sphereField γ W) (fun h => chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h))
        ((sphereField γ W).map (restrictField deletedPlane)) ∧
      HasLawOn (sphereField γ W) (S03F1.conjFld ⊤) (sphereField γ W) ∧
      (∀ a : ℂ, ‖a‖ = 1 → HasLawOn (sphereField γ W) (chg γ ⊤ (mulChart a)) (sphereField γ W)) ∧
      ∀ b : ℝ, (sphereField γ W).map (fun h => shift h b) = ENNReal.ofReal (Real.exp (W / γ * b)) • sphereField γ W := @MoT.S04C1.beadSymm

/-! ## The tails -/

theorem gamma_exp (hγ : γ ∈ Ioo 0 2) {c : ℝ} : c < 2 / γ → 2 * c / γ < 4 / γ ^ 2 := by
  intro h
  have h0 := hγ.1
  rw [div_lt_div_iff₀ h0 (by positivity)]
  rw [lt_div_iff₀ h0] at h
  nlinarith

theorem tails : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ c ∈ Ioo 0 (2 / γ), ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ s : Side, ∫⁻ h, bankTotal γ h s ^ (2 * c / γ) ∂MoT.Anc.maxZero γ c = K ∧
      ∀ z : ℝ, 0 < z → beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h s} = K * ENNReal.ofReal (z ^ (-(2 * c / γ)))) ∧
    (∀ c ∈ Ioo 0 (2 / γ), ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧
      ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ (2 * c / γ) ∂MoT.Anc.maxZero γ c = K ∧
      ∀ z : ℝ, 0 < z → beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h .left + bankTotal γ h .right} =
        K * ENNReal.ofReal (z ^ (-(2 * c / γ)))) ∧
    (∀ c ∈ Ioo 0 (γ / 2), ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∫⁻ h, qArea γ h univ ^ (c / γ) ∂MoT.Anc.maxZero γ c = K ∧
      ∀ z : ℝ, 0 < z → beadMeasure γ c {h | ENNReal.ofReal z < qArea γ h univ} = K * ENNReal.ofReal (z ^ (-(c / γ)))) ∧
    (∀ c : ℝ, 0 < c → ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∫⁻ b, MoT.Anc.lifetime γ c (b, 0) ^ (c / γ) ∂twoSided = K ∧
      ∀ z : ℝ, 0 < z → twoSided.prod (maxInt 2 c) {q | ENNReal.ofReal z < MoT.Anc.lifetime γ c q} =
        K * ENNReal.ofReal (z ^ (-(c / γ)))) ∧
    ∀ c : ℝ, 0 < c → (∀ᵐ h ∂beadMeasure γ c, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧
        ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧
      ∀ᵐ q ∂twoSided.prod (maxInt 2 c), 0 < MoT.Anc.lifetime γ c q ∧ MoT.Anc.lifetime γ c q < ⊤ := by
  intro γ hγ
  have h0 : 0 < γ := hγ.1
  obtain ⟨T, F, M⟩ := MoT.S04C1.tails hγ
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ⟨(F c hc).1, (F c hc).2.2⟩⟩
  · have hq : 0 < 2 * c / γ := by have := hc.1; positivity
    have : ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ s : Side, ∫⁻ h, bankTotal γ h s ^ (2 * c / γ) ∂Anc.maxZero γ c = K := by
      rcases le_or_gt (2 * c / γ) 1 with h1 | h1
      · exact (M c hc.1).1 _ ⟨hq, h1⟩
      · exact (MoT.S04C3.moments_aux hγ hc.1 h1 (gamma_exp hγ hc.2)).1
    obtain ⟨K, k0, k1, hK⟩ := this
    exact ⟨K, k0, k1, fun s => ⟨hK s, fun z hz => by rw [(T c hc.1 z hz).1 s, hK s]⟩⟩
  · have hq : 0 < 2 * c / γ := by have := hc.1; positivity
    have : 0 < ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ (2 * c / γ) ∂Anc.maxZero γ c ∧
        ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ (2 * c / γ) ∂Anc.maxZero γ c < ⊤ := by
      rcases le_or_gt (2 * c / γ) 1 with h1 | h1
      · exact (M c hc.1).2.1 _ ⟨hq, h1⟩
      · exact (MoT.S04C3.moments_aux hγ hc.1 h1 (gamma_exp hγ hc.2)).2.1
    exact ⟨_, this.1, this.2, rfl, fun z hz => (T c hc.1 z hz).2.1⟩
  · have hq : c / γ < 1 / 2 := by rw [div_lt_iff₀ h0]; linarith [hc.2]
    have hk : (1 : ℝ) / 2 < min 1 (2 / γ ^ 2) := by
      refine lt_min (by norm_num) ?_
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [hγ.2]
    have := (M c hc.1).2.2.1 _ ⟨div_pos hc.1 h0, hq.trans hk⟩
    exact ⟨_, this.1, this.2, rfl, fun z hz => (T c hc.1 z hz).2.2.1⟩
  · have := (M c hc).2.2.2 _ (div_pos hc h0)
    exact ⟨_, this.1, this.2, rfl, fun z hz => (T c hc z hz).2.2.2⟩

/-! ## Disks and spheres -/

theorem perimeter_ae (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ h ∂Anc.maxZero γ c, ENNReal.ofReal (perimeter γ h) = bankTotal γ h .left + bankTotal γ h .right := by
  filter_upwards [((MoT.S04C1.tails hγ).2.1 c hc).2.1] with h hh
  exact ENNReal.ofReal_toReal (ENNReal.add_lt_top.2 ⟨(hh.2.2 _).2, (hh.2.2 _).2⟩).ne

theorem perimeter_moment (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) {q : ℝ} (hq : 0 < q) (hq' : q < 4 / γ ^ 2) :
    0 < ∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ q ∂Anc.maxZero γ c ∧ ∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ q ∂Anc.maxZero γ c < ⊤ := by
  have e : ∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ q ∂Anc.maxZero γ c =
      ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c :=
    lintegral_congr_ae ((perimeter_ae hγ hc).mono fun h hh => by dsimp only; rw [hh])
  rw [e]
  rcases le_or_gt q 1 with h1 | h1
  · exact ((MoT.S04C1.tails hγ).2.2 c hc).2.1 q ⟨hq, h1⟩
  · exact (MoT.S04C3.moments_aux hγ hc h1 hq').2.1

theorem disk_drift (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 < W) : 0 < wedgeDrift γ W := div_pos (by linarith) hγ.1

theorem disk_exp (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW' : W < 2 + γ ^ 2 / 2) : 2 * wedgeDrift γ W / γ < 4 / γ ^ 2 := by
  refine gamma_exp hγ ?_
  unfold wedgeDrift
  exact (div_lt_div_iff_of_pos_right hγ.1).2 (by linarith)

theorem disk : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 < W),
    (∀ q ∈ Ioo 0 (4 / γ ^ 2), 0 < ∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ q ∂MoT.Anc.maxZero γ (wedgeDrift γ W) ∧
      ∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ q ∂MoT.Anc.maxZero γ (wedgeDrift γ W) < ⊤) ∧
    (W < 2 + γ ^ 2 / 2 → diskField γ W = ((volume.restrict (Ioi 0)).withDensity fun l =>
      (∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ (2 * wedgeDrift γ W / γ) ∂MoT.Anc.maxZero γ (wedgeDrift γ W)) *
        ENNReal.ofReal (2 * wedgeDrift γ W / γ * l ^ (-(2 * wedgeDrift γ W / γ) - 1))).bind (diskAt γ W)) ∧
    ∀ l : ℝ, 0 < l → diskAt γ W l = (diskAt γ W 1).map fun h => shift h (2 / γ * Real.log l) := by
  intro γ W hγ hW
  have hd := disk_drift hγ hW
  have h := MoT.S04C3.disk_aux hγ hW
  exact ⟨fun q hq => perimeter_moment hγ hd hq.1 hq.2, fun hW' => (h.1 (perimeter_moment hγ hd (by have := hγ.1; positivity) (disk_exp hγ hW')).2).2.2, h.2⟩

theorem sphere_exp (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW' : W < 4) : 2 * coneDrift γ W / γ < 4 / γ ^ 2 := by
  refine gamma_exp hγ ?_
  unfold coneDrift
  have := hγ.1
  rw [div_lt_div_iff₀ (by positivity) this]
  nlinarith

theorem sphere_drift (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) : 0 < coneDrift γ W := div_pos hW (by have := hγ.1; positivity)

theorem sphere_moment (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) {q : ℝ} (hq : 0 < q) (hq' : q < 4 / γ ^ 2) :
    0 < ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂Anc.maxZeroC γ (coneDrift γ W) ∧
      ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂Anc.maxZeroC γ (coneDrift γ W) < ⊤ := by
  rcases le_or_gt q 1 with h1 | h1
  · exact (MoT.S04C3.sphere_aux hγ hW).2.2.1 q ⟨hq, h1⟩
  · exact (MoT.S04C3.moments_aux hγ (sphere_drift hγ hW) h1 hq').2.2

theorem sphere : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W),
    (∀ᵐ h ∂sphereField γ W, 0 < planeArea γ h univ ∧ planeArea γ h univ < ⊤) ∧
    (∀ q ∈ Ioo 0 (4 / γ ^ 2), 0 < ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂MoT.Anc.maxZeroC γ (coneDrift γ W) ∧
      ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂MoT.Anc.maxZeroC γ (coneDrift γ W) < ⊤) ∧
    (W < 4 → sphereField γ W = ((volume.restrict (Ioi 0)).withDensity fun A =>
      (∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ (2 * coneDrift γ W / γ) ∂MoT.Anc.maxZeroC γ (coneDrift γ W)) *
        ENNReal.ofReal (2 * coneDrift γ W / γ * A ^ (-(2 * coneDrift γ W / γ) - 1))).bind (sphereAt γ W)) ∧
    ∀ A : ℝ, 0 < A → sphereAt γ W A = (sphereAt γ W 1).map fun h => shift h (γ⁻¹ * Real.log A) := by
  intro γ W hγ hW
  have hd := sphere_drift hγ hW
  have h := MoT.S04C3.sphere_aux hγ hW
  exact ⟨h.1, fun q hq => sphere_moment hγ hW hq.1 hq.2,
    fun hW' => (h.2.2.2.1 (sphere_moment hγ hW (by have := hγ.1; positivity) (sphere_exp hγ hW')).2).2.2, h.2.2.2.2⟩

theorem disk_spec : ∀ {γ W l : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 < W) (hW' : W < 2 + γ ^ 2 / 2) (hl : 0 < l),
    IsProbabilityMeasure (diskAt γ W l) ∧ ∀ᵐ h ∂diskAt γ W l, perimeter γ h = l := by
  intro γ W l hγ hW hW' hl
  have hd := disk_drift hγ hW
  exact ((MoT.S04C3.disk_aux hγ hW).1 (perimeter_moment hγ hd (by have := hγ.1; positivity) (disk_exp hγ hW')).2).1 l hl

theorem sphere_spec : ∀ {γ W A : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < 4) (hA : 0 < A),
    IsProbabilityMeasure (sphereAt γ W A) ∧ ∀ᵐ h ∂sphereAt γ W A, sphereArea γ h = A := by
  intro γ W A hγ hW hW' hA
  have hd := sphere_drift hγ hW
  exact ((MoT.S04C3.sphere_aux hγ hW).2.2.2.1 (sphere_moment hγ hW (by have := hγ.1; positivity) (sphere_exp hγ hW')).2).1 A hA

/-- The density `K · a l^{-a-1}` with `K ∈ (0,∞)` in the form of `SrfOpen`. -/
theorem density_eq {K : ℝ≥0∞} (hK : K < ⊤) (a : ℝ) :
    (fun l : ℝ => K * ENNReal.ofReal (a * l ^ (-a - 1))) = fun l => ENNReal.ofReal (K.toReal * a * l ^ (-1 - a)) := by
  funext l
  rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK.ne, show -a - 1 = -1 - a by ring]

theorem disk_disintegration : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 < W) (hW' : W < 2 + γ ^ 2 / 2),
    ∃ C : ℝ, 0 < C ∧ AEMeasurable (diskAt γ W) (volume.restrict (Ioi 0)) ∧ diskField γ W =
      ((volume.restrict (Ioi 0)).withDensity fun l =>
        ENNReal.ofReal (C * l ^ (-1 - 2 * wedgeDrift γ W / γ))).bind (diskAt γ W) := by
  intro γ W hγ hW hW'
  have hd := disk_drift hγ hW
  have ha : 0 < 2 * wedgeDrift γ W / γ := by have := hγ.1; positivity
  have hm := perimeter_moment hγ hd ha (disk_exp hγ hW')
  obtain ⟨-, h2, h3⟩ := (MoT.S04C3.disk_aux hγ hW).1 hm.2
  refine ⟨_, mul_pos (ENNReal.toReal_pos hm.1.ne' hm.2.ne) ha, h2, ?_⟩
  rw [density_eq hm.2] at h3
  exact h3

theorem sphere_disintegration : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < 4),
    ∃ C : ℝ, 0 < C ∧ AEMeasurable (sphereAt γ W) (volume.restrict (Ioi 0)) ∧ sphereField γ W =
      ((volume.restrict (Ioi 0)).withDensity fun A =>
        ENNReal.ofReal (C * A ^ (-1 - 2 * coneDrift γ W / γ))).bind (sphereAt γ W) := by
  intro γ W hγ hW hW'
  have hd := sphere_drift hγ hW
  have ha : 0 < 2 * coneDrift γ W / γ := by have := hγ.1; positivity
  have hm := sphere_moment hγ hW ha (sphere_exp hγ hW')
  obtain ⟨-, h2, h3⟩ := (MoT.S04C3.sphere_aux hγ hW).2.2.2.1 hm.2
  refine ⟨_, mul_pos (ENNReal.toReal_pos hm.1.ne' hm.2.ne) ha, h2, ?_⟩
  rw [density_eq hm.2] at h3
  exact h3

/-! ## The chain -/

theorem subord : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (g : MoT.Anc.Gauge),
    ∃ C : ℝ, 0 < C ∧ Lev.IsStableSub (-wedgeDrift γ w / g.rate γ) C (MoT.Anc.cumul γ g) (thinRaw γ w) := @MoT.S04C2B.subord
theorem poisaction : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (b : ℝ),
    HasLawOn (thinRaw γ w)
      (fun r => pointMeasure fun n => (r n).map fun p => (Real.exp (-wedgeDrift γ w * b) * p.1, shift p.2 b))
      ((thinRaw γ w).map pointMeasure) := @MoT.S04C2B.poisaction
theorem pinch : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2),
    ∀ᵐ r ∂thinRaw γ w,
      (∀ s, (∀ i, (r i).isSome → MoT.Anc.endLen γ r s i < ⊤) ∧ volume (MoT.Anc.pinches γ r s) = 0 ∧
        MoT.Anc.pinches γ r s = closure ({0} ∪ ⋃ i ∈ {i | (r i).isSome}, {(MoT.Anc.prefixLen γ r s i).toReal, (MoT.Anc.endLen γ r s i).toReal})) ∧
      ∃! e : MoT.Anc.pinches γ r .left ≃o MoT.Anc.pinches γ r .right, ∀ (x : MoT.Anc.pinches γ r .left) (i : ℕ), (r i).isSome →
        ((x : ℝ) = (MoT.Anc.prefixLen γ r .left i).toReal → (e x : ℝ) = (MoT.Anc.prefixLen γ r .right i).toReal) ∧
        ((x : ℝ) = (MoT.Anc.endLen γ r .left i).toReal → (e x : ℝ) = (MoT.Anc.endLen γ r .right i).toReal) := @MoT.S04C2E.pinch

theorem sigmaFinite_bead (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw' : w < γ ^ 2 / 2) : SigmaFinite (beadMeasure γ (-wedgeDrift γ w)) :=
  SRO3.sigmaFinite_beadMeasure hγ (by have := hγ.1; unfold wedgeDrift; rw [← neg_div]; exact div_pos (by linarith) this)

theorem drift_pos (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw' : w < γ ^ 2 / 2) : 0 < -wedgeDrift γ w := by
  have := hγ.1; unfold wedgeDrift; rw [← neg_div]; exact div_pos (by linarith) this

theorem flatEdge_zero : Anc.FlatEdge hWin {0}ᶜ :=
  ⟨isOpen_compl_singleton, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩

theorem measurable_total (hγ : γ ∈ Ioo 0 2) (g : Anc.Gauge) : Measurable (g.total γ) := by
  cases g with
  | len s =>
    have h1 : Measurable (qLen γ) := by
      have := (MoT.Sk03.lem3_1 hγ).2.2.2.1 hWin {0}ᶜ flatEdge_zero
      have e : (Anc.edgeLen γ {0}ᶜ : HField → Measure ℝ) = qLen γ := funext fun h => Anc.edgeLen_half γ _ h
      rwa [e] at this
    have h2 : Anc.Gauge.total γ (.len s) = fun h => qLen γ h ((fun x => s.sign * x) ⁻¹' Ioi 0) := by
      funext h
      show bankTotal γ h s = _
      rw [bankTotal, bankLen, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        Measure.map_apply (measurable_const_mul _) measurableSet_Ioi]
    rw [h2]
    exact (Measure.measurable_coe (measurable_const_mul _ measurableSet_Ioi)).comp h1
  | area => exact (Measure.measurable_coe MeasurableSet.univ).comp ((MoT.Sk03.lem3_1 hγ).2.2.1 hWin)

/-- The tail of the size `g` for a bead of the thin wedge, from `S04C1.tails`. -/
theorem tail_gauge (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (g : Anc.Gauge) :
    0 < -wedgeDrift γ w / g.rate γ ∧
    0 < ∫⁻ h, g.total γ h ^ (-wedgeDrift γ w / g.rate γ) ∂Anc.maxZero γ (-wedgeDrift γ w) ∧
    ∫⁻ h, g.total γ h ^ (-wedgeDrift γ w / g.rate γ) ∂Anc.maxZero γ (-wedgeDrift γ w) < ⊤ ∧
    ∀ ε : ℝ, 0 < ε → beadMeasure γ (-wedgeDrift γ w) {h | ENNReal.ofReal ε < g.total γ h} =
      (∫⁻ h, g.total γ h ^ (-wedgeDrift γ w / g.rate γ) ∂Anc.maxZero γ (-wedgeDrift γ w)) *
        ENNReal.ofReal (ε ^ (-(-wedgeDrift γ w / g.rate γ))) := by
  have h0 := hγ.1
  have e : -wedgeDrift γ w = γ / 2 - w / γ := by unfold wedgeDrift; field_simp; ring
  have p1 : 0 < w / γ := div_pos hw h0
  have p2 : w / γ < γ / 2 := by rw [div_lt_iff₀ h0]; nlinarith
  have hc : 0 < -wedgeDrift γ w := by rw [e]; linarith
  have hc' : -wedgeDrift γ w < γ / 2 := by rw [e]; linarith
  set c := -wedgeDrift γ w
  obtain ⟨T, -, M⟩ := MoT.S04C1.tails hγ
  cases g with
  | len s =>
    have er : c / Anc.Gauge.rate γ (.len s) = 2 * c / γ := by show c / (γ / 2) = _; field_simp
    rw [er]
    have hq : 0 < 2 * c / γ := by positivity
    have hq1 : 2 * c / γ ≤ 1 := by rw [div_le_one h0]; linarith
    obtain ⟨K, k0, k1, hK⟩ := (M c hc).1 _ ⟨hq, hq1⟩
    refine ⟨hq, ?_, ?_, fun ε hε => (T c hc ε hε).1 s⟩
    · exact k0.trans_eq (hK s).symm
    · exact (hK s).trans_lt k1
  | area =>
    have hk : (1 : ℝ) / 2 < min 1 (2 / γ ^ 2) := by
      refine lt_min (by norm_num) ?_
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [hγ.2]
    have hq : c / γ < 1 / 2 := by rw [div_lt_iff₀ h0]; linarith
    have := (M c hc).2.2.1 _ ⟨div_pos hc h0, hq.trans hk⟩
    exact ⟨div_pos hc h0, this.1, this.2, fun ε hε => (T c hc ε hε).2.2.1⟩

theorem labels : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (g : MoT.Anc.Gauge),
    ∀ᵐ r ∂thinRaw γ w, ∀ S : ℝ, TendstoUniformlyOn
      (fun ε v => ({i | (r i).isSome ∧ lab r i < v ∧ ENNReal.ofReal ε < g.total γ (fieldAt r i)}.ncard : ℝ) /
        ((∫⁻ h, g.total γ h ^ (-wedgeDrift γ w / g.rate γ) ∂MoT.Anc.maxZero γ (-wedgeDrift γ w)).toReal *
          ε ^ (-(-wedgeDrift γ w / g.rate γ)))) (fun v => v) (𝓝[>] 0) (Icc 0 S) := by
  intro γ w hγ hw hw' g
  obtain ⟨hβ, k0, k1, hT⟩ := tail_gauge hγ hw hw' g
  have h := MoT.S04C2B.labels hγ hw hw' (measurable_total hγ g) (ENNReal.toReal_pos k0.ne' k1.ne) hβ fun ε hε => by
    rw [hT ε hε, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal k1.ne]
  filter_upwards [h] with r hr using hr.2

theorem thin : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < γ ^ 2 / 2),
    ∀ᵐ r ∂thinRaw γ W,
      (∀ i, (r i).isSome → 0 < lab r i ∧ qArea γ (fieldAt r i) univ < ⊤ ∧
        ∀ s, 0 < bankTotal γ (fieldAt r i) s ∧ bankTotal γ (fieldAt r i) s < ⊤) ∧
      (∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → ∃ i, (r i).isSome ∧ lab r i ∈ Ioo a b) ∧
      ∀ s, (∀ T, (∑' i, if (r i).isSome ∧ lab r i ≤ T then bankTotal γ (fieldAt r i) s else 0) < ⊤) ∧
        (∑' i, if (r i).isSome then bankTotal γ (fieldAt r i) s else 0) = ⊤ := by
  intro γ W hγ hW hW'
  filter_upwards [MoT.S04J0.labels_sizes_sums hγ hW hW'] with r hr
  exact ⟨fun i hi => ⟨(hr.1 i hi).1, ((hr.1 i hi).2 .area).2, fun s => (hr.1 i hi).2 (.len s)⟩, hr.2.1, hr.2.2.1, fun s => hr.2.2.2 (.len s)⟩

end MoT.Sk04
