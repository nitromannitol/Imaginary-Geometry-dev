import IGBlueprint.Lib.N4_5ZL
import IGBlueprint.Lib.N4_5T
import IGBlueprint.Lib.N2_2Act8

/-!
# Node 4.5: the tested mean at closing

The frozen value of `N4_5ZL` is a locally uniform limit of the stage means read through the pocket
chart. Here it becomes a limit of the tested means `∫ 𝔥_s Φ` for a test `Φ` supported in the pocket
domain, with the limit read from any mean with the point mean of the pocket (`N4_5J.PointMean`):

* `integrable_mul_of_cont`: a function continuous on the support of a test, times the test, is
  integrable.
* `tendsto_pair`: uniform convergence on the support of a test gives convergence of the pairings.
* `tendstoUniformlyOn_chart`: locally uniform convergence on `H` of `f i ∘ L`, with `L` the
  coordinate of a pocket chart, gives uniform convergence of `f i` on compact subsets of the pocket
  domain.
* `continuousOn_stageMean`: the stage mean at `s` is continuous off the hull at `s`.
* **`tendsto_pair_frozen`**: at a pocket with the frozen value, `∫ 𝔥_s Φ → ∫ m Φ` as `s` increases
  to the closing time, for every test `Φ` supported in the pocket domain.
* `disjoint_hull`: before closing, the pocket domain avoids the hull.
* **`ae_pair`**: the same at every eligible pocket, almost surely under the stage law.
* **`condExp_prot`**: at a protected stop of the driving filtration, the conditional mean of the
  field tested against `Φ` is the tested stage mean `∫ 𝔥_σ Φ` (node 2.2's master mean and the
  moment identity `IsProt.cmT_eq`).
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N4_5ZM

open IGBlueprint

/-- A function continuous on the support of a test, times the test, is integrable. -/
theorem integrable_mul_of_cont {v : ℂ → ℝ} (Φ : HTest) (hv : ContinuousOn v (tsupport Φ)) :
    Integrable fun z => v z * Φ z := by
  have hK : IsCompact (tsupport Φ) := Φ.hasCompactSupport
  have hon : IntegrableOn (fun z => v z * Φ z) (tsupport Φ) :=
    (hv.mul Φ.continuous.continuousOn).integrableOn_compact hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hon
  intro z hz
  by_contra hn
  exact hz (by show v z * Φ z = 0; rw [image_eq_zero_of_notMem_tsupport hn, mul_zero])

/-- **Pairings converge under uniform convergence on the support of the test.** -/
theorem tendsto_pair {ι : Type*} {l : Filter ι} {f : ι → ℂ → ℝ} {m : ℂ → ℝ} (Φ : HTest)
    (hf : ∀ᶠ i in l, ContinuousOn (f i) (tsupport Φ)) (hm : ContinuousOn m (tsupport Φ))
    (hu : TendstoUniformlyOn f m l (tsupport Φ)) :
    Tendsto (fun i => ∫ z, f i z * Φ z) l (𝓝 (∫ z, m z * Φ z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hΦi : Integrable fun z => |Φ z| :=
    (Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport).abs
  set c : ℝ := ∫ z, |Φ z| with hc
  have hc0 : 0 ≤ c := integral_nonneg fun _ => abs_nonneg _
  have hδ : 0 < ε / (c + 1) := div_pos hε (by linarith)
  filter_upwards [hf, Metric.tendstoUniformlyOn_iff.1 hu _ hδ] with i hi hi'
  rw [Real.dist_eq, ← integral_sub (integrable_mul_of_cont Φ hi) (integrable_mul_of_cont Φ hm)]
  have hb : ∀ z, ‖f i z * Φ z - m z * Φ z‖ ≤ ε / (c + 1) * |Φ z| := by
    intro z
    by_cases hz : z ∈ tsupport Φ
    · rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      have h1 := hi' z hz
      rw [Real.dist_eq, abs_sub_comm] at h1
      exact mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hz]
      simp
  calc |∫ z, (f i z * Φ z - m z * Φ z)| = ‖∫ z, (f i z * Φ z - m z * Φ z)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ε / (c + 1) * |Φ z| :=
        norm_integral_le_of_norm_le (hΦi.const_mul _) (Eventually.of_forall hb)
    _ = ε / (c + 1) * c := integral_const_mul _ _
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

/-- **Uniform convergence through a pocket chart**, on compact subsets of the pocket domain. -/
theorem tendstoUniformlyOn_chart {ι : Type*} {l : Filter ι} {p : Pocket} {c : Curve}
    (hp : p.ofChord c) {f : ι → ℂ → ℝ} {g : ℂ → ℝ}
    (hconv : TendstoLocallyUniformlyOn (fun i z => f i (localCoord p.chart z)) g l
      QuantumZipper.H) {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ points p.dom) :
    TendstoUniformlyOn f (fun x => g ((IGBlueprint.Lib.N4_5J.pc p).1 x)) l K := by
  have hc := IGBlueprint.Lib.N4_5J.pc_conformal hp
  have hKd' : K ⊆ ((IGBlueprint.Lib.N4_5J.pc p).dom : Set ℂ) := by
    rw [IGBlueprint.Lib.N4_5J.coe_pc_dom hp]; exact hKd
  set K' := (IGBlueprint.Lib.N4_5J.pc p).1 '' K with hK'
  have hK'c : IsCompact K' := hK.image_of_continuousOn
    (hc.differentiableOn_fwd.continuousOn.mono hKd')
  have hK'H : K' ⊆ QuantumZipper.H := by
    rintro _ ⟨x, hx, rfl⟩
    exact hc.fwd_mem (hKd' hx)
  have hopen : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).1 hconv K' hK'H hK'c
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hu ε hε] with i hi x hx
  have h1 := hi _ ⟨x, hx, rfl⟩
  have e : localCoord p.chart ((IGBlueprint.Lib.N4_5J.pc p).1 x) = x := hc.inv_fwd (hKd' hx)
  rw [e] at h1
  exact h1

/-- The forward Loewner chart at a nonnegative time is conformal. -/
theorem isConformal_loewner {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    (InteractingSLE.Chart.id.loewner W t).IsConformal :=
  InteractingSLE.Chart.isConformal_id.loewner hW hW0 ht

/-- **The coupling mean is continuous on the domain of the Loewner chart.** -/
theorem continuousOn_couplingMean {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ}
    (ht : 0 ≤ t) (κ : ℝ) {u : ℂ → ℝ} (hu : ContinuousOn u QuantumZipper.H) :
    ContinuousOn (InteractingSLE.couplingMean κ W t u)
      (InteractingSLE.Chart.id.loewner W t).dom := by
  have hc := isConformal_loewner hW hW0 ht
  have h1 : ContinuousOn (fun z => u (QuantumZipper.fwdMap W t z))
      (InteractingSLE.Chart.id.loewner W t).dom :=
    hu.comp hc.differentiableOn_fwd.continuousOn fun z hz => hc.fwd_mem hz
  have h2 := InteractingSLE.Chart.continuousOn_lift_loewner hW hW0 ht
  refine h1.sub (continuousOn_const.mul ?_)
  refine h2.congr fun z _ => ?_
  show (QuantumZipper.logDerivFwd W t z).im = (QuantumZipper.logDerivFwd W t z).im + 0
  rw [add_zero]

/-- **The stage mean at `s` is continuous off the hull at `s`.** -/
theorem continuousOn_stageMean (k : ℝ) (w : Word) {a : Stage}
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) (s : ℝ≥0) {K : Set ℂ}
    (hK : K ⊆ QuantumZipper.H)
    (hKh : ∀ x ∈ K, x ∉ QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) :
    ContinuousOn (IGBlueprint.Lib.N4_5W.stageMean k w a s) K := by
  have hW0' : (fun r : ℝ => a.W r.toNNReal) 0 = 0 := by simpa using hW0
  have hu := IGBlueprint.Lib.N2_2Integrand.uExt_spec k w (fun _ : Unit => a) () s
  have huc : ContinuousOn (IGBlueprint.Lib.N2_2Integrand.uExt k w (fun _ : Unit => a) () s)
      QuantumZipper.H := fun z hz => (hu.1 z hz).1.continuousAt.continuousWithinAt
  refine (continuousOn_couplingMean hW hW0' s.2 k huc).mono fun x hx => ?_
  obtain ⟨v, hv⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull s.2 (hK hx) (hKh x hx)
  exact (InteractingSLE.Chart.mem_dom_loewner_iff hW hW0' s.2).2 ⟨hK hx, v, hv⟩

/-- **The tested means converge at closing**, at a pocket with the frozen value, to the pairing with
any mean that has the point mean of the pocket. -/
theorem tendsto_pair_frozen (k : ℝ) (w : Word) {a : Stage}
    (hW : Continuous fun r : ℝ => a.W r.toNNReal) (hW0 : a.W 0 = 0) {p : Pocket}
    (hp : p.ofChord a.path) (hF : IGBlueprint.Lib.N4_5ZL.Frozen k w a p) {m : ℂ → ℝ}
    (hm : IGBlueprint.Lib.N4_5J.PointMean k w p m) (Φ : HTest) (hΦ : tsupport Φ ⊆ points p.dom) :
    Tendsto (fun s : ℝ≥0 => ∫ z, IGBlueprint.Lib.N4_5W.stageMean k w a s z * Φ z)
      (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] IGBlueprint.Lib.N4_5ZE.closeTime a p))
      (𝓝 (∫ z, m z * Φ z)) := by
  obtain ⟨-, hout, u, hu, hconv⟩ := hF
  obtain ⟨u', hu', hm'⟩ := hm
  have hc := IGBlueprint.Lib.N4_5J.pc_conformal hp
  have hd : (points p.dom : Set ℂ) = ((IGBlueprint.Lib.N4_5J.pc p).dom : Set ℂ) :=
    (IGBlueprint.Lib.N4_5J.coe_pc_dom hp).symm
  have hdH : points p.dom ⊆ QuantumZipper.H := by rw [hd]; exact hc.dom_subset
  have hEq := InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension
    (IGBlueprint.Lib.N4_5J.changes_finite hp w) hu hu'
  have hg : ContinuousOn (fun z => u z + chi k * p.arg z) QuantumZipper.H :=
    (show ContinuousOn u QuantumZipper.H from
      fun z hz => (hu.1 z hz).1.continuousAt.continuousWithinAt).add
      (continuousOn_const.mul (IGBlueprint.Lib.N4_5J.pocket_facts hp).2.2.2.2)
  have hK : IsCompact (tsupport Φ) := Φ.hasCompactSupport
  have hunif := tendstoUniformlyOn_chart hp hconv hK hΦ
  have hmK : EqOn (fun x => u ((IGBlueprint.Lib.N4_5J.pc p).1 x) +
      chi k * p.arg ((IGBlueprint.Lib.N4_5J.pc p).1 x)) m (tsupport Φ) := by
    intro x hx
    have hxd : x ∈ ((IGBlueprint.Lib.N4_5J.pc p).dom : Set ℂ) := by rw [← hd]; exact hΦ hx
    have hy := hc.fwd_mem hxd
    have e : localCoord p.chart ((IGBlueprint.Lib.N4_5J.pc p).1 x) = x := hc.inv_fwd hxd
    have h1 := hm' _ hy
    rw [e] at h1
    rw [h1, hEq hy]
  refine tendsto_pair Φ ?_ ?_ (hunif.congr_right hmK)
  · filter_upwards [hout] with s hs
    refine continuousOn_stageMean k w hW hW0 s (hΦ.trans hdH) fun x hx => ?_
    have hx' := hΦ hx
    rw [← (IGBlueprint.Lib.N4_5J.pocket_facts hp).2.2.2.1] at hx'
    obtain ⟨z, hz, rfl⟩ := hx'
    exact hs z hz
  · refine ContinuousOn.congr ?_ hmK.symm
    refine hg.comp (hc.differentiableOn_fwd.continuousOn.mono ?_) fun x hx => hc.fwd_mem ?_
    · rw [← hd]; exact hΦ
    · have h1 := hΦ hx
      rw [hd] at h1
      exact h1

/-- **Before closing, the pocket domain avoids the hull**, at a pocket with the frozen value. -/
theorem disjoint_hull {k : ℝ} {w : Word} {a : Stage} {p : Pocket} (hp : p.ofChord a.path)
    (hF : IGBlueprint.Lib.N4_5ZL.Frozen k w a p) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < IGBlueprint.Lib.N4_5ZE.closeTime a p) :
    Disjoint (points p.dom) (QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ)) := by
  have h1 := Filter.eventually_comap.1 hF.2.1
  have : (𝓝[<] IGBlueprint.Lib.N4_5ZE.closeTime a p).NeBot := nhdsLT_neBot_of_exists_lt ⟨_, hs⟩
  obtain ⟨b, hb, hbs⟩ := (h1.and (Ioo_mem_nhdsLT hs)).exists
  have hbt : b ≠ ⊤ := ne_top_of_lt hbs.2
  have hP := hb b.toNNReal (ENNReal.coe_toNNReal hbt)
  have hsb : s ≤ b.toNNReal := by
    have := hbs.1.le
    rw [← ENNReal.coe_toNNReal hbt] at this
    exact ENNReal.coe_le_coe.1 this
  rw [Set.disjoint_left]
  intro x hx hxK
  rw [← (IGBlueprint.Lib.N4_5J.pocket_facts hp).2.2.2.1] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  refine hP z hz ⟨hxK.1, hxK.2.trans ?_⟩
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hsb)

open IGBlueprint.Lib.N2_8 in
/-- **The tested means converge at closing at every eligible pocket**, almost surely under the stage
law. -/
theorem ae_pair (k : ℝ) (w : Word) (hk : 0 < k) :
    ∀ᵐ a ∂stageLaw k w, a.generated → a.toDrive.frozen w → SimpleStage a → a.W 0 = 0 →
      a.toDrive.transports w → ∀ p : Pocket, p.eligible w a.path →
        IGBlueprint.Lib.N4_5ZE.closeTime a p ≤ a.life ∧ ∀ m : ℂ → ℝ,
        IGBlueprint.Lib.N4_5J.PointMean k w p m → ∀ Φ : HTest, tsupport Φ ⊆ points p.dom →
        Tendsto (fun s : ℝ≥0 => ∫ z, IGBlueprint.Lib.N4_5W.stageMean k w a s z * Φ z)
          (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] IGBlueprint.Lib.N4_5ZE.closeTime a p))
          (𝓝 (∫ z, m z * Φ z)) := by
  filter_upwards [IGBlueprint.Lib.N4_5ZL.ae_frozen k w hk] with a h ha hf hs hW0 htr p hp
  have hF := h ha hf hs hW0 htr p hp
  exact ⟨hF.1, fun m hm Φ hΦ => tendsto_pair_frozen k w
    (IGBlueprint.Lib.N4_5W.continuous_W_of_frozen hf) hW0 hp.1 hF hm Φ hΦ⟩

section Stop

open ProbabilityTheory Complex IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N2_2Integrand

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **The conditional mean at a protected stop of the driving filtration is the tested stage
mean.** -/
theorem condExp_prot (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered)
    (r : RecordedDrive w X) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (driveInfo P w X r) fun ω => (σ ω : ℝ≥0∞))
    (hσζ : ∀ᵐ ω ∂P, (σ ω : ℝ≥0∞) < (X ω).life) {Φ : HTest} {G : Set Ω} {δ R N : ℝ}
    (hp : IsProt P F q w X B Φ σ G δ R N) :
    P[fun ω => h ω Φ | hσ.measurableSpace] =ᵐ[P]
      fun ω => ∫ z, IGBlueprint.Lib.N4_5W.stageMean q w (X ω) (σ ω) z * Φ z := by
  obtain ⟨M, hM, hMe, hcf⟩ := exists_master hC hq hw r hσ hσζ
  have hc : ∀ φ : HTest, P[fun ω => cexp (I * (h ω φ : ℂ)) | hσ.measurableSpace] =ᵐ[P]
      fun ω => charGaussian (M ω φ) (greenCov (offAt (X ω) (σ ω)) φ φ) := fun φ => by
    filter_upwards [hcf φ, vcov_eq_greenCov hC hσζ φ φ] with ω h1 h2
    rw [h1, h2]
    rfl
  filter_upwards [IGBlueprint.Lib.N4_5T.condExp_master hC hσ hσζ hM hc Φ, hMe Φ, hp.cmT_eq hC hq]
    with ω h1 h2 h3
  exact h1.trans (h2.trans (h3.symm.trans rfl))

end Stop

end IGBlueprint.Lib.N4_5ZM
