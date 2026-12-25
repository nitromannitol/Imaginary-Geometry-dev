import IGBlueprint.S76WeldingData

/-! The two shores of the beads of a welding: where the banks lie on the seam, what the strip charts
give there, and the value of the shore clock at a bank point. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N76_5Seam

open IGBlueprint

/-- The point of the strip at the parameter `y` of a shore. -/
def shorePt (s : Side) (y : ℝ) : ℂ :=
  if s = .left then -(y:ℂ) + π * Complex.I else (y:ℂ)

/-- The parameters of a shore up to `y`, in the order of the seam. -/
def upTo (s : Side) (y : ℝ) : Set ℝ := if s = .left then Ici y else Iic y

theorem shorePt_mem (s : Side) (y : ℝ) : shorePt s y ∈ closure stripArea := by
  have h : stripArea = Complex.im ⁻¹' Ioo 0 π := rfl
  rw [h, Complex.closure_preimage_im, closure_Ioo Real.pi_pos.ne]
  unfold shorePt
  split_ifs <;> simp [Real.pi_pos.le]

theorem isOpen_stripArea : IsOpen stripArea := isOpen_Ioo.preimage Complex.continuous_im

/-- What the chart of a bead gives. -/
structure BeadChart (e : QuantumBead) (A : Curve) : Prop where
  ends : (A.start = pt 0 ∧ A.finish = pole) ∨ (A.start = pole ∧ A.finish = pt 0)
  disk : e.openDisk ∈ componentsOf A.traceᶜ
  image : e.openDisk = (fun z => e.strip (pt z)) '' stripArea
  inj : InjOn (fun z => e.strip (pt z)) stripArea
  cont : ContinuousOn (fun z => e.strip (pt z)) (closure stripArea)
  finite : ∀ z ∈ stripArea, e.strip (pt z) ≠ pole
  bank_cont : ∀ s, Continuous (e.bank s)
  bank_mem : ∀ s y, e.bank s y ∈ Ioo (0:ℝ) 1
  bank_le : ∀ s y y', e.bank s y' ≤ e.bank s y ↔ y' ∈ upTo s y
  run_bank : ∀ s y, A.run (e.bank s y) = e.strip (pt (shorePt s y))

theorem beadChart {e : QuantumBead} {A : Curve} (h : e.geometry A) : BeadChart e A := by
  obtain ⟨hends, p, a, b, U, F, hpc, hpi, hpA, hab, henter, hleave, hdisj, hchart, hbij, hcomp,
    hstrip, hbank⟩ := h
  obtain ⟨⟨⟨⟨_, _, hFbij, _, _⟩, hFc⟩, _, _⟩, hFinj⟩ := hchart
  have hexp_half : ∀ z ∈ stripArea, pt (Complex.exp z) ∈ half := by
    intro z hz
    refine ⟨Complex.exp z, ?_, rfl⟩
    change 0 < (Complex.exp z).im
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo hz)
  have hcl : ∀ z ∈ closure stripArea, pt (Complex.exp z) ∈ closure half := by
    intro z hz
    have hc : Continuous fun z => pt (Complex.exp z) :=
      OnePoint.continuous_coe.comp Complex.continuous_exp
    exact map_mem_closure (f := fun z => pt (Complex.exp z)) (t := half) hc hz hexp_half
  have hval : ∀ z ∈ stripArea, ∃ w ∈ U, F (pt (Complex.exp z)) = pt w := by
    intro z hz
    obtain ⟨w, hw, hwF⟩ := hFbij.mapsTo (hexp_half z hz)
    exact ⟨w, hw, hwF.symm⟩
  have hproj : Continuous (beadProjection A) := by
    unfold beadProjection
    refine OnePoint.continuous_coe.comp (Complex.continuous_exp.comp ?_)
    split_ifs
    · exact continuous_neg
    · exact continuous_id
  have hsval : ∀ z ∈ closure stripArea,
      e.strip (pt z) = beadProjection A (value (F (pt (Complex.exp z)))) := hstrip
  have hbdry : ∀ (s : Side) (y : ℝ), ∃ u : ℝ → ℝ, Continuous u ∧ StrictMono u ∧
      range u = Ioo (a s) (b s) ∧ (∀ y, e.bank s y = u (if s = .left then -y else y)) ∧
      F (pt (Complex.exp (shorePt s y))) = pt (beadWall p s (e.bank s y)) := by
    intro s y
    obtain ⟨u, hu, hm, hr, hb, hF⟩ := hbank s
    refine ⟨u, hu, hm, hr, hb, ?_⟩
    have h1 := hF (if s = .left then -y else y)
    rw [hb y]
    cases s
    · simpa [shorePt] using h1
    · simpa [shorePt] using h1
  have hbmem : ∀ s y, e.bank s y ∈ Ioo (a s) (b s) := by
    intro s y
    obtain ⟨u, _, _, hr, hb, _⟩ := hbank s
    rw [hb y, ← hr]
    exact mem_range_self _
  have hbmem' : ∀ s y, e.bank s y ∈ Ioo (0:ℝ) 1 := fun s y =>
    ⟨(hab s).1.trans (hbmem s y).1, (hbmem s y).2.trans (hab s).2.2⟩
  refine ⟨hends, hcomp, ?_, ?_, ?_, ?_, ?_, hbmem', ?_, ?_⟩
  · apply Subset.antisymm
    · intro q hq
      obtain ⟨w, hw, rfl⟩ := hbij.surjOn hq
      obtain ⟨ζ, ⟨x, hx, rfl⟩, hζ⟩ := hFbij.surjOn (show pt w ∈ pt '' U from ⟨w, hw, rfl⟩)
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact lt_irrefl (0:ℝ) (by exact hx)
      have hz : Complex.log x ∈ stripArea := by
        have h1 : 0 ≤ x.arg := Complex.arg_nonneg_iff.2 (le_of_lt hx)
        have h2 : x.arg ≠ 0 := fun h => (ne_of_gt hx) (Complex.arg_eq_zero_iff.1 h).2
        have h3 : x.arg ≠ π := fun h => (ne_of_gt hx) (Complex.arg_eq_pi_iff.1 h).2
        change (Complex.log x).im ∈ Ioo 0 π
        rw [Complex.log_im]
        exact ⟨lt_of_le_of_ne h1 (Ne.symm h2), lt_of_le_of_ne (Complex.arg_le_pi x) h3⟩
      refine ⟨Complex.log x, hz, ?_⟩
      show e.strip (pt (Complex.log x)) = _
      rw [hsval _ (subset_closure hz), Complex.exp_log hx0]
      change beadProjection A (value (F (pt x))) = _
      rw [show F (pt x) = pt w from hζ]
      rfl
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hwF⟩ := hval z hz
      show e.strip (pt z) ∈ e.openDisk
      rw [hsval _ (subset_closure hz), hwF]
      exact hbij.mapsTo hw
  · intro z hz z' hz' h
    obtain ⟨w, hw, hwF⟩ := hval z hz
    obtain ⟨w', hw', hwF'⟩ := hval z' hz'
    change e.strip (pt z) = e.strip (pt z') at h
    rw [hsval _ (subset_closure hz), hsval _ (subset_closure hz'), hwF, hwF'] at h
    have h1 : w = w' := hbij.injOn hw hw' h
    have h2 : F (pt (Complex.exp z)) = F (pt (Complex.exp z')) := by rw [hwF, hwF', h1]
    have h3 := hFinj (subset_closure (hexp_half z hz)) (subset_closure (hexp_half z' hz')) h2
    have h4 : Complex.exp z = Complex.exp z' := OnePoint.coe_injective h3
    have h5 := Complex.log_exp (x := z) (by linarith [hz.1, Real.pi_pos]) hz.2.le
    have h6 := Complex.log_exp (x := z') (by linarith [hz'.1, Real.pi_pos]) hz'.2.le
    rw [← h5, ← h6, h4]
  · have hfin : ∀ z ∈ closure stripArea, F (pt (Complex.exp z)) ≠ pole := by
      intro z hz
      have hz' : z.im ∈ Icc 0 π := by
        have h : stripArea = Complex.im ⁻¹' Ioo 0 π := rfl
        rwa [h, Complex.closure_preimage_im, closure_Ioo Real.pi_pos.ne] at hz
      rcases eq_or_lt_of_le hz'.1 with h0 | h0
      · have hz0 : z = shorePt .right z.re := by
          apply Complex.ext <;> simp [shorePt, ← h0]
        obtain ⟨u, _, _, _, _, hF⟩ := hbdry .right z.re
        rw [hz0, hF]
        exact OnePoint.coe_ne_infty _
      rcases eq_or_lt_of_le hz'.2 with hπ | hπ
      · have hz0 : z = shorePt .left (-z.re) := by
          apply Complex.ext <;> simp [shorePt, hπ]
        obtain ⟨u, _, _, _, _, hF⟩ := hbdry .left (-z.re)
        rw [hz0, hF]
        exact OnePoint.coe_ne_infty _
      obtain ⟨w, _, hwF⟩ := hval z ⟨h0, hπ⟩
      rw [hwF]
      exact OnePoint.coe_ne_infty _
    have h1 : ContinuousOn (fun z => F (pt (Complex.exp z))) (closure stripArea) :=
      hFc.comp (OnePoint.continuous_coe.comp Complex.continuous_exp).continuousOn hcl
    have h2 : ContinuousOn (fun z => value (F (pt (Complex.exp z)))) (closure stripArea) := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
      refine h1.congr fun z hz => ?_
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hfin z hz)
      show ((value (F (pt (Complex.exp z))) : ℂ) : Sph) = F (pt (Complex.exp z))
      rw [← hw]
      rfl
    exact (hproj.comp_continuousOn h2).congr hsval
  · intro z hz
    rw [hsval _ (subset_closure hz)]
    exact OnePoint.coe_ne_infty _
  · intro s
    obtain ⟨u, hu, _, _, hb, _⟩ := hbank s
    have : e.bank s = fun y => u (if s = .left then -y else y) := funext hb
    rw [this]
    split_ifs
    · exact hu.comp continuous_neg
    · exact hu
  · intro s y y'
    obtain ⟨u, _, hm, _, hb, _⟩ := hbank s
    rw [hb y, hb y', hm.le_iff_le]
    unfold upTo
    split_ifs
    · exact neg_le_neg_iff
    · exact Iff.rfl
  · intro s y
    obtain ⟨u, _, _, _, _, hF⟩ := hbdry s y
    rw [hsval _ (shorePt_mem s y), hF]
    change A.run (e.bank s y) = beadProjection A (beadWall p s (e.bank s y))
    have ht : e.bank s y ∈ Ioo (0:ℝ) 1 := hbmem' s y
    rw [← hpA _ ht]
    unfold beadWall beadProjection
    split_ifs <;> simp [fullTurn, Complex.exp_add, Complex.exp_neg]

/-- A measure carried by the banks of a family of beads. -/
def shoreSum (γ : ℝ) (e : ℕ → QuantumBead) (P : ℕ → Prop) [DecidablePred P] (s : Side) : Measure ℝ :=
  Measure.sum fun n => if P n then ((e n).length γ s).map ((e n).bank s) else 0

theorem shoreSum_apply (γ : ℝ) (e : ℕ → QuantumBead) (P : ℕ → Prop) [DecidablePred P] (s : Side)
    (hc : ∀ n, P n → Continuous ((e n).bank s)) {S : Set ℝ} (hS : MeasurableSet S) :
    shoreSum γ e P s S = ∑' n, if P n then (e n).length γ s ((e n).bank s ⁻¹' S) else 0 := by
  rw [shoreSum, Measure.sum_apply _ hS]
  refine tsum_congr fun n => ?_
  split_ifs with h
  · rw [Measure.map_apply (hc n h).measurable hS]
  · rfl

/-- **The clock at a bank point**: the shores of the earlier beads and the part of this one. -/
theorem shoreSum_bank (γ : ℝ) (D : BeadSequence) (e : ℕ → QuantumBead) (P : ℕ → Prop)
    [DecidablePred P] (s : Side) (A : Curve) (t : ℝ)
    (hch : ∀ n, P n → BeadChart (e n) A) (hlen : ∀ n, P n → (e n).length γ s = (D n).2.length γ s)
    (hinj : InjOn (fun n => (D n).1) {n | P n})
    (hord : ∀ n k, P n → P k → (D n).1 < (D k).1 → ∀ y z, (e n).bank s y < (e k).bank s z)
    {i : ℕ} (hi : P i) (hP : ∀ n, (D n).1 ∈ Ioo 0 (D i).1 ↔ P n ∧ (D n).1 < (D i).1) (y : ℝ) :
    shoreSum γ e P s (Icc 0 ((e i).bank s y)) =
      sideMass γ D s (Ioo 0 (D i).1) + (D i).2.length γ s (upTo s y) := by
  rw [shoreSum_apply γ e P s (fun n h => (hch n h).bank_cont s) measurableSet_Icc]
  have hterm : ∀ n, (if P n then (e n).length γ s ((e n).bank s ⁻¹' Icc 0 ((e i).bank s y)) else 0)
      = (if (D n).1 ∈ Ioo 0 (D i).1 then (D n).2.length γ s univ else 0)
        + (if n = i then (D i).2.length γ s (upTo s y) else 0) := by
    intro n
    by_cases hn : P n
    swap
    · have h1 : (D n).1 ∉ Ioo 0 (D i).1 := fun h => hn ((hP n).1 h).1
      have h2 : n ≠ i := fun h => hn (h ▸ hi)
      simp [hn, h1, h2]
    rw [if_pos hn]
    rcases lt_trichotomy (D n).1 (D i).1 with h | h | h
    · have h1 : (D n).1 ∈ Ioo 0 (D i).1 := (hP n).2 ⟨hn, h⟩
      have h2 : n ≠ i := fun h' => (lt_irrefl (D i).1) (h' ▸ h)
      have h3 : (e n).bank s ⁻¹' Icc 0 ((e i).bank s y) = univ := by
        refine eq_univ_of_forall fun z => ⟨((hch n hn).bank_mem s z).1.le, ?_⟩
        exact (hord n i hn hi h z y).le
      rw [if_pos h1, if_neg h2, h3, add_zero, hlen n hn]
    · have h1 : n = i := hinj hn hi h
      subst h1
      have h2 : (D n).1 ∉ Ioo 0 (D n).1 := fun h => lt_irrefl _ h.2
      have h3 : (e n).bank s ⁻¹' Icc 0 ((e n).bank s y) = upTo s y := by
        ext z
        refine ⟨fun hz => ((hch n hn).bank_le s y z).1 hz.2, fun hz =>
          ⟨((hch n hn).bank_mem s z).1.le, ((hch n hn).bank_le s y z).2 hz⟩⟩
      rw [if_neg h2, if_pos rfl, h3, zero_add, hlen n hn]
    · have h1 : (D n).1 ∉ Ioo 0 (D i).1 := fun h' => lt_asymm h h'.2
      have h2 : n ≠ i := fun h' => (lt_irrefl (D i).1) (h' ▸ h)
      have h3 : (e n).bank s ⁻¹' Icc 0 ((e i).bank s y) = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => ?_
        exact absurd hz.2 (not_le.2 (hord i n hi hn h y z))
      rw [if_neg h1, if_neg h2, h3, measure_empty, add_zero]
  rw [tsum_congr hterm, ENNReal.tsum_add]
  congr 1
  · unfold sideMass
    exact tsum_congr fun n => by split_ifs <;> rfl
  · rw [tsum_eq_single i (fun n hn => ite_eq_right hn)]
    exact ite_eq_left rfl

/-- Bank points are dense in any interval on which the clock increases. -/
theorem exists_bank_mem (γ : ℝ) (e : ℕ → QuantumBead) (P : ℕ → Prop) [DecidablePred P] (s : Side)
    (hc : ∀ n, P n → Continuous ((e n).bank s)) {t u : ℝ} (ht : 0 ≤ t) (htu : t < u)
    (hlt : (shoreSum γ e P s (Icc 0 t)).toReal < (shoreSum γ e P s (Icc 0 u)).toReal)
    (hfin : shoreSum γ e P s (Icc 0 t) ≠ ⊤) :
    ∃ n, P n ∧ ∃ y, (e n).bank s y ∈ Ioc t u := by
  by_contra h
  push Not at h
  have h0 : shoreSum γ e P s (Ioc t u) = 0 := by
    rw [shoreSum_apply γ e P s hc measurableSet_Ioc]
    refine ENNReal.tsum_eq_zero.2 fun n => ?_
    split_ifs with hn
    · have : (e n).bank s ⁻¹' Ioc t u = ∅ := eq_empty_of_forall_notMem fun y hy => h n hn y hy
      rw [this, measure_empty]
    · rfl
  have h1 : shoreSum γ e P s (Icc 0 u) ≤ shoreSum γ e P s (Icc 0 t) := by
    rw [← Icc_union_Ioc_eq_Icc ht htu.le]
    refine (measure_union_le _ _).trans ?_
    rw [h0, add_zero]
  exact absurd hlt (not_lt.2 (ENNReal.toReal_mono hfin h1))

end IGBlueprint.Lib.N76_5Seam
