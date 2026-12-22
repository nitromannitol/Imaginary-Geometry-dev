import IGBlueprint.Lib.N4_1ChainDrive
import IGBlueprint.Lib.N4_1PartsDefs
import InteractingSLE.Foundations.Loewner.TraceClose
import InteractingSLE.Spec.RealContact.TermSide

/-!
# The image stage

For the image chain (`N4_1Chain`). `imgStage ψ a S` is the image of the stage `a`, run up to time `S`, under the
transition map `ψ`, reparametrized by capacity; `Setup` is the situation in which it is used and
`Setup.generated`, `Setup.flowB`, `Setup.hullB`, … are its first properties.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped ComplexConjugate NNReal ENNReal
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage
open InteractingSLE.ConformalImage.IsContinuouslyGrowing (drv invCap)
open QuantumZipper (H Hbar fwdHull fwdMap IsForwardSol)
open IGBlueprint.Lib.N4_1Parts (flow)

namespace IGBlueprint.Lib.N4_1Chain

theorem continuous_realDriver {a : Stage} (hW : Continuous a.W) : Continuous a.realDriver :=
  hW.comp continuous_real_toNNReal

theorem realDriver_zero {a : Stage} (hW0 : a.W 0 = 0) : a.realDriver 0 = 0 := by
  simp [Drive.realDriver, hW0]

theorem realDriver_coe (a : Stage) (t : ℝ≥0) : a.realDriver t = a.W t := by simp [Drive.realDriver]

/-- The hulls of a generated stage are the fillings of the trace, up to and including the lifetime. -/
theorem trace_hull {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hη : Continuous a.η) (hg : a.generated)
    {S : ℝ≥0} (hS : (S : ℝ≥0∞) ≤ a.life) {t : ℝ≥0} (ht : t ≤ S) (h0 : t < S ∨ 0 < t) :
    fwdHull a.realDriver t = fillH (a.η '' Icc 0 t) := by
  have key : ∀ u : ℝ≥0, (u : ℝ≥0∞) < a.life → fwdHull a.realDriver u = fillH (a.η '' Icc 0 u) := fun u hu => by
    have hA : IsCompact (a.η '' Icc 0 u) := isCompact_Icc.image hη
    exact (fillH_eq_iff_isFilling_of_isClosed hA.isBounded hA.isClosed fun z hz => hz.1).1 (hg.1.2.2 u hu)
  rcases lt_or_ge (t : ℝ≥0∞) a.life with hlt | hge
  · exact key t hlt
  · have htS : t = S := le_antisymm ht (by exact_mod_cast hS.trans hge)
    have ht0 : 0 < t := h0.resolve_left (by rw [htS]; exact lt_irrefl _)
    have hηc : Continuous fun s : ℝ => a.η s.toNNReal := hη.comp continuous_real_toNNReal
    have hlife : a.life = t := le_antisymm hge (by rw [htS]; exact hS)
    have hLT : IsLoewnerTraceLT a.realDriver t fun s : ℝ => a.η s.toNNReal := by
      refine ⟨by simpa using hg.1.1, hηc.continuousOn, fun u hu hut => ?_⟩
      have := key u.toNNReal (by
        rw [hlife]
        exact_mod_cast (Real.toNNReal_lt_iff_lt_coe hu).2 hut)
      rw [← RealContact.Term.image_Icc_nnreal, Real.coe_toNNReal u hu] at this
      exact this
    have := TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT hLT (continuous_realDriver hW) (realDriver_zero hW0)
      (by exact_mod_cast ht0) hηc.continuousOn
    rwa [RealContact.Term.image_Icc_nnreal] at this

/-- The image of the stage `a`, run up to time `S`, under `ψ`. -/
def imgStage (ψ : ℂ → ℂ) (a : Stage) (S : ℝ≥0) : Stage where
  W σ := drv (fun t => ψ '' fwdHull a.realDriver t) (Chain.U ψ (fun t => fwdHull a.realDriver t) a.realDriver) S σ
  V _ _ _ := 0
  life := ((cap (fun t => ψ '' fwdHull a.realDriver t) S).toNNReal : ℝ≥0)
  η σ := ψ (a.η (invCap (fun t => ψ '' fwdHull a.realDriver t) S
    (max 0 (min (σ : ℝ) (cap (fun t => ψ '' fwdHull a.realDriver t) S)))).toNNReal)

/-- The clock. -/
def clk (ψ : ℂ → ℂ) (a : Stage) (t : ℝ≥0) : ℝ≥0 := (cap (fun t => ψ '' fwdHull a.realDriver t) t).toNNReal

/-- A stage `a` in the first picture of a `Duo` whose trace stays in the core up to time `S`. -/
structure Setup (Ω C : Set ℂ) (p L R q : ℝ) (Ω' C' : Set ℂ) (p' L' R' q' : ℝ) (ψ φ : ℂ → ℂ) (ρ M κ : ℝ)
    (a : Stage) (S : ℝ≥0) : Prop where
  chain : Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ (fun t => fwdHull a.realDriver t) a.realDriver S ρ M κ
  contW : Continuous a.W
  zero : a.W 0 = 0
  contη : Continuous a.η
  gen : a.generated
  life : (S : ℝ≥0∞) ≤ a.life
  core : ∀ t ≤ S, a.η t ∈ C

variable {Ω C Ω' C' : Set ℂ} {p L R q p' L' R' q' : ℝ} {ψ φ : ℂ → ℂ} {ρ M κ : ℝ} {a : Stage} {S : ℝ≥0}

theorem track_sub (hcore : ∀ t ≤ S, a.η t ∈ C) {t : ℝ≥0} (ht : t ≤ S) : a.η '' Icc 0 t ⊆ C := by
  rintro _ ⟨u, hu, rfl⟩; exact hcore u (hu.2.trans ht)

theorem Duo.setup (h : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ) (hρ : 0 < ρ) (hM : 0 < M) (hκ : 0 < κ)
    (hf : ∀ K, IsHPHull K → K ⊆ C → IsHPHull (ψ '' K) → Refl (rf ψ K) (bv K L) (bv K R) ρ M ∧
      (∀ w ∈ Aux10.rect (bv K L) (bv K R) ρ, 0 < w.im → inv K w ∈ Ω) ∧
      rf ψ K (bv K L) = bv (ψ '' K) L' ∧ rf ψ K (bv K R) = bv (ψ '' K) R' ∧
      ∀ x ∈ Icc (bv K L) (bv K R), κ ≤ (deriv (rf ψ K) x).re)
    (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hη : Continuous a.η) (hg : a.generated) (hS : (S : ℝ≥0∞) ≤ a.life)
    (hcore : ∀ t ≤ S, a.η t ∈ C) : Setup Ω C p L R q Ω' C' p' L' R' q' ψ φ ρ M κ a S := by
  have hWc := continuous_realDriver hW
  have hWz := realDriver_zero hW0
  have hK0 : fwdHull a.realDriver 0 = ∅ := QuantumZipper.RS.fwdHull_zero_eq_empty hWc
  have hpos : ∀ t : ℝ, 0 < t → t ≤ S → fwdHull a.realDriver t ⊆ C ∧ IsHPHull (ψ '' fwdHull a.realDriver t) := by
    intro t h0 htS
    lift t to ℝ≥0 using h0.le
    have htS' : t ≤ S := by exact_mod_cast htS
    rw [trace_hull hW hW0 hη hg hS htS' (Or.inr (by exact_mod_cast h0))]
    refine ⟨(h.A.fill_sub (track_sub hcore htS')).trans inter_subset_left,
      h.hull_image (track_sub hcore htS') (isCompact_Icc.image hη) (isPreconnected_Icc.image _ hη.continuousOn)
        ⟨0, ⟨le_rfl, zero_le⟩, hg.1.1⟩⟩
  refine ⟨h.chain hρ hM hκ hf hWc hWz S.coe_nonneg ?_ fun t ht => ?_, hW, hW0, hη, hg, hS, hcore⟩
  · rcases eq_or_lt_of_le S.coe_nonneg with h0 | h0
    · have : (S : ℝ) = 0 := h0.symm
      rw [this, hK0]; exact empty_subset _
    · exact (hpos S h0 le_rfl).1
  · rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0, hK0, image_empty]; exact isHPHull_empty
    · exact (hpos t h0 ht.2).2

namespace Setup

variable (h : Setup Ω C p L R q Ω' C' p' L' R' q' ψ φ ρ M κ a S)

theorem _root_.IGBlueprint.Lib.N4_1Chain.mem_Icc_coe {t : ℝ≥0} (ht : t ≤ S) : (t : ℝ) ∈ Icc (0 : ℝ) S := ⟨t.coe_nonneg, by exact_mod_cast ht⟩

include h

theorem coe_clk {t : ℝ≥0} (ht : t ≤ S) : (clk ψ a t : ℝ) = cap (fun t => ψ '' fwdHull a.realDriver t) t :=
  Real.coe_toNNReal _ (h.chain.grow'.cap_nonneg h.chain.nonneg (mem_Icc_coe ht))

theorem clk_zero : clk ψ a 0 = 0 := by
  have := h.chain.grow'.cap_zero h.chain.nonneg
  simp only [clk, NNReal.coe_zero, this, Real.toNNReal_zero]

theorem clk_strictMono : StrictMonoOn (clk ψ a) (Iic S) := fun s hs t ht hst => by
  rw [← NNReal.coe_lt_coe, h.coe_clk hs, h.coe_clk ht]
  exact h.chain.grow'.strictMonoOn_cap (mem_Icc_coe hs) (mem_Icc_coe ht) (by exact_mod_cast hst)

theorem clk_continuousOn : ContinuousOn (clk ψ a) (Iic S) :=
  continuous_real_toNNReal.comp_continuousOn
    (h.chain.grow'.continuousOn_cap.comp NNReal.continuous_coe.continuousOn fun _ ht => mem_Icc_coe ht)

theorem realDriver_img : (imgStage ψ a S).realDriver = drv (fun t => ψ '' fwdHull a.realDriver t)
    (Chain.U ψ (fun t => fwdHull a.realDriver t) a.realDriver) S := by
  funext σ
  simp only [Drive.realDriver, imgStage, drv]
  rcases le_total 0 σ with h0 | h0
  · rw [Real.coe_toNNReal σ h0]
  · have hc := h.chain.grow'.cap_nonneg h.chain.nonneg (mem_Icc_coe le_rfl)
    rw [Real.toNNReal_of_nonpos h0, NNReal.coe_zero, min_eq_left hc, min_eq_left (h0.trans hc), max_self,
      max_eq_left h0]

theorem continuous_img : Continuous (imgStage ψ a S).realDriver := by
  rw [h.realDriver_img]
  exact h.chain.grow'.continuous_drv h.chain.nonneg

theorem continuous_imgW : Continuous (imgStage ψ a S).W := by
  have : (imgStage ψ a S).W = fun t : ℝ≥0 => (imgStage ψ a S).realDriver t := funext fun t => by simp [Drive.realDriver]
  rw [this]
  exact h.continuous_img.comp NNReal.continuous_coe

theorem driver {t : ℝ≥0} (ht : t ≤ S) : rf ψ (fwdHull a.realDriver t) (a.W t) = ((imgStage ψ a S).W (clk ψ a t) : ℂ) := by
  have h1 := (h.chain.grow'.loewner h.chain.nonneg (mem_Icc_coe ht)).1
  have h2 := h.chain.ofReal_U (mem_Icc_coe ht)
  rw [realDriver_coe] at h2
  rw [← h2, ← h1, ← h.coe_clk ht]
  rfl

theorem img_zero : (imgStage ψ a S).W 0 = 0 := by
  have h1 := h.driver (zero_le : 0 ≤ S)
  rw [h.clk_zero, h.zero] at h1
  have hK0 : fwdHull a.realDriver ((0 : ℝ≥0) : ℝ) = ∅ := h.chain.grow.zero
  rw [hK0] at h1
  have hR := h.chain.refl (mem_Icc_coe (zero_le : 0 ≤ S))
  have hm := h.chain.W_mem (mem_Icc_coe (zero_le : 0 ≤ S)) h.chain.ρpos
  rw [realDriver_coe, h.zero] at hm
  have hP : Chain.P (fun t => fwdHull a.realDriver t) L R ((0 : ℝ≥0) : ℝ) ρ = Aux10.rect (bv ∅ L) (bv ∅ R) ρ := by
    simp only [Chain.P, hK0]
  rw [hP] at hm
  simp only [hK0] at hR
  have hc : Tendsto (rf ψ ∅) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 (rf ψ ∅ ((0 : ℝ) : ℂ))) :=
    (hR.diff.continuousOn.continuousAt ((Aux10.isOpen_rect _ _ _).mem_nhds hm)).tendsto.mono_left nhdsWithin_le_nhds
  have h0Ω : (0 : ℂ) ∈ Ω := h.chain.duo.A.sub h.chain.duo.A.zero
  have hψ : Tendsto ψ (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 0) := by
    have h2 := h.chain.duo.cont 0 h0Ω
    rw [ContinuousWithinAt, h.chain.duo.atZero] at h2
    refine h2.mono_left (nhdsWithin_le_iff.2 ?_)
    obtain ⟨ε, hε, hb⟩ := h.chain.duo.A.rel 0 h0Ω
    rw [Complex.ofReal_zero]
    exact mem_nhdsWithin.2 ⟨ball 0 ε, isOpen_ball, mem_ball_self hε, fun w hw => hb w hw.1 (le_of_lt hw.2)⟩
  have heq : ψ =ᶠ[𝓝[H] ((0 : ℝ) : ℂ)] rf ψ ∅ := by
    have he : ∀ z ∈ H, mapOut ∅ z = z := fun z hz =>
      (isMapOut_mapOut isHPHull_empty).eqOn isHPHull_empty IsContinuouslyGrowing.isMapOut_id_empty ⟨hz, notMem_empty z⟩
    obtain ⟨ε, hε, hb⟩ := h.chain.duo.A.rel 0 h0Ω
    have hmem : ball (0 : ℂ) ε ∈ 𝓝 ((0 : ℝ) : ℂ) := by rw [Complex.ofReal_zero]; exact ball_mem_nhds _ hε
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with z hz hzb
    have h3 := rf_mapOut ψ isHPHull_empty (z := z) ⟨hz, notMem_empty z⟩
    rw [he z hz, image_empty, he (ψ z) (h.chain.duo.mem_H (hb z hzb (le_of_lt hz)) hz)] at h3
    exact h3.symm
  have hne : (𝓝[H] ((0 : ℝ) : ℂ)).NeBot := Theorem14.SB.Fm.neBot_nhdsWithin_H_real 0
  have := tendsto_nhds_unique (hψ.congr' heq) hc
  rw [← this] at h1
  exact_mod_cast h1.symm

theorem hullB {t : ℝ≥0} (ht : t ≤ S) : fwdHull (imgStage ψ a S).realDriver (clk ψ a t) = ψ '' fwdHull a.realDriver t := by
  rw [h.realDriver_img, h.coe_clk ht]
  exact (h.chain.grow'.loewner h.chain.nonneg (mem_Icc_coe ht)).2.1

theorem flowA {t : ℝ≥0} {z : ℂ} (hz : z ∈ H \ fwdHull a.realDriver t) :
    flow a t z = mapOut (fwdHull a.realDriver t) z := by
  rw [mapOut_fwdHull (continuous_realDriver h.contW) (realDriver_zero h.zero) t.coe_nonneg hz, realDriver_coe]; rfl

theorem flowB {t : ℝ≥0} (ht : t ≤ S) {z : ℂ} (hz : z ∈ H \ ψ '' fwdHull a.realDriver t) :
    flow (imgStage ψ a S) (clk ψ a t) z = mapOut (ψ '' fwdHull a.realDriver t) z := by
  have h1 := mapOut_fwdHull h.continuous_img (realDriver_zero h.img_zero) (clk ψ a t).coe_nonneg (z := z)
    (by rw [h.hullB ht]; exact hz)
  rw [h.hullB ht, realDriver_coe] at h1
  exact h1.symm

/-- The comparison maps conjugate the two flows. -/
theorem chart {t : ℝ≥0} (ht : t ≤ S) {z : ℂ} (hz : z ∈ Ω) (hzH : z ∈ H \ fwdHull a.realDriver t) :
    rf ψ (fwdHull a.realDriver t) (flow a t z) = flow (imgStage ψ a S) (clk ψ a t) (ψ z) := by
  rw [h.flowA hzH, h.flowB ht (h.chain.duo.mem_diff (h.chain.sub t (mem_Icc_coe ht)) hz hzH)]
  exact rf_mapOut ψ (h.chain.grow.isHPHull t (mem_Icc_coe ht)) hzH

theorem ηB {t : ℝ≥0} (ht : t ≤ S) : (imgStage ψ a S).η (clk ψ a t) = ψ (a.η t) := by
  have h1 := h.chain.grow'.cap_mem h.chain.nonneg (mem_Icc_coe ht)
  simp only [imgStage]
  rw [h.coe_clk ht, min_eq_left h1.2, max_eq_right h1.1, h.chain.grow'.invCap_cap (mem_Icc_coe ht), Real.toNNReal_coe]

theorem invCap_mem (σ : ℝ) : (invCap (fun t => ψ '' fwdHull a.realDriver t) S
    (max 0 (min σ (cap (fun t => ψ '' fwdHull a.realDriver t) S)))).toNNReal ≤ S := by
  have hc := h.chain.grow'.cap_nonneg h.chain.nonneg (mem_Icc_coe le_rfl)
  have := h.chain.grow'.invCap_mem h.chain.nonneg (σ := max 0 (min σ (cap (fun t => ψ '' fwdHull a.realDriver t) S)))
    ⟨le_max_left _ _, max_le hc (min_le_right _ _)⟩
  exact Real.toNNReal_le_iff_le_coe.2 this.2

theorem continuous_ηB : Continuous (imgStage ψ a S).η := by
  have hc := h.chain.grow'.cap_nonneg h.chain.nonneg (mem_Icc_coe le_rfl)
  have h1 : Continuous fun σ : ℝ≥0 => (invCap (fun t => ψ '' fwdHull a.realDriver t) S
      (max 0 (min (σ : ℝ) (cap (fun t => ψ '' fwdHull a.realDriver t) S)))).toNNReal :=
    continuous_real_toNNReal.comp ((h.chain.grow'.continuousOn_invCap h.chain.nonneg).comp_continuous
      (continuous_const.max (NNReal.continuous_coe.min continuous_const))
      fun σ => ⟨le_max_left _ _, max_le hc (min_le_right _ _)⟩)
  exact (h.chain.duo.cont.comp_continuous (h.contη.comp h1)
    fun σ => h.chain.duo.A.sub (h.core _ (h.invCap_mem σ)))

theorem exists_clk {σ : ℝ≥0} (hσ : σ ≤ clk ψ a S) : ∃ t ≤ S, clk ψ a t = σ := by
  have h1 : (σ : ℝ) ∈ Icc 0 (cap (fun t => ψ '' fwdHull a.realDriver t) S) :=
    ⟨σ.coe_nonneg, by rw [← h.coe_clk le_rfl]; exact_mod_cast hσ⟩
  obtain ⟨t, ht, hts⟩ := h.chain.grow'.exists_cap_eq h.chain.nonneg h1
  lift t to ℝ≥0 using ht.1
  have ht' : t ≤ S := by exact_mod_cast ht.2
  exact ⟨t, ht', NNReal.coe_injective (by rw [h.coe_clk ht', hts])⟩

theorem trackB {t : ℝ≥0} (ht : t ≤ S) : (imgStage ψ a S).η '' Icc 0 (clk ψ a t) = ψ '' (a.η '' Icc 0 t) := by
  rw [image_image]
  ext z
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨u, hu, rfl⟩ := h.exists_clk (hσ.2.trans (h.clk_strictMono.monotoneOn ht (le_refl S) ht))
    exact ⟨u, ⟨zero_le, (h.clk_strictMono.le_iff_le hu ht).1 hσ.2⟩, (h.ηB hu).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨clk ψ a u, ⟨zero_le, h.clk_strictMono.monotoneOn (hu.2.trans ht) ht hu.2⟩, h.ηB (hu.2.trans ht)⟩

/-- **The image stage is generated by its curve.** -/
theorem generated : (imgStage ψ a S).generated := by
  have hlife : (imgStage ψ a S).life = (clk ψ a S : ℝ≥0) := rfl
  have hη0 : (imgStage ψ a S).η 0 = 0 := by
    rw [← h.clk_zero, h.ηB zero_le, h.gen.1.1, h.chain.duo.atZero]
  refine ⟨⟨hη0, h.continuous_ηB.continuousOn, fun σ hσ => ?_⟩, fun σ _ => ?_, fun σ hσ => ?_, fun htop => ?_⟩
  · rw [hlife] at hσ
    have hσ' : σ < clk ψ a S := by exact_mod_cast hσ
    obtain ⟨t, ht, rfl⟩ := h.exists_clk hσ'.le
    have htS : t < S := (h.clk_strictMono.lt_iff_lt ht (le_refl S)).1 hσ'
    have h1 := h.hullB ht
    have hsub := track_sub h.core ht
    have hcomp : IsCompact (a.η '' Icc 0 t) := isCompact_Icc.image h.contη
    rw [trace_hull h.contW h.zero h.contη h.gen h.life ht (Or.inl htS), h.chain.duo.image_fillH hsub hcomp,
      ← h.trackB ht] at h1
    have h2 : fwdHull (fun s : ℝ => (imgStage ψ a S).W s.toNNReal) (clk ψ a t) =
        fillH ((imgStage ψ a S).η '' Icc 0 (clk ψ a t)) := h1
    rw [h2]
    exact isFilling_fillH (isCompact_Icc.image h.continuous_ηB)
  · exact h.chain.duo.B.nonneg _ (h.chain.duo.maps (h.chain.duo.A.sub (h.core _ (h.invCap_mem σ))))
  · rw [hlife] at hσ ⊢
    have hσ' : clk ψ a S ≤ σ := by exact_mod_cast hσ
    have h1 : cap (fun t => ψ '' fwdHull a.realDriver t) S ≤ σ := by
      rw [← h.coe_clk le_rfl]; exact_mod_cast hσ'
    simp only [ENNReal.toNNReal_coe, imgStage]
    rw [min_eq_right h1, h.coe_clk le_rfl, min_self]
  · rw [hlife] at htop
    exact absurd htop ENNReal.coe_ne_top

end Setup

end IGBlueprint.Lib.N4_1Chain
