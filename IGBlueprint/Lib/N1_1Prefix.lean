import IGBlueprint.Lib.N1_1PassFn
import IGBlueprint.Lib.N1_1StageMap
import InteractingSLE.Spec.Supplement.SB2NdRead
import InteractingSLE.Spec.Supplement.GB6LifeBase
import InteractingSLE.Spec.Sec7.PocketMeas

/-!
# Node 1.1, step 4: what a prefix determines (IG.tex 233-262, "determined by the prefix")

Two curves with the same prefix (`c.part 0 τ = c'.part 0 τ'`, `τ, τ' < 1`) have the same path
images in the stretched chart up to the stretched time `R = τ / (1 - τ)` of the cut
(`image_cf_of_part`). Hence, for driven curves:
* the capacity of the cut is the same (`capClock_of_part`);
* below it the filled prefixes at each capacity agree (`image_capInv_of_part`), so the canonical
  drivers agree (`segDrv_eq_of_part`, by Leo's `segDrv_congr_prefix`);
* on a set `E` of good driven curves with infinite capacity lifetime the driver `WE` and the mark
  `VE` of the stage agree below that capacity (`WE_eq_of_part`, `VE_eq_of_part`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal
  IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-- The curve read in the value chart. -/
def vrun (c : Curve) (v : ℝ) : ℂ := value (c.run v)

/-- The stretched image up to `A` is the curve image up to `A / (1 + A)`. -/
theorem image_cf (c : Curve) {A : ℝ} (hA : 0 ≤ A) :
    cf c '' Icc 0 A = vrun c '' Icc 0 (A / (1 + A)) := by
  ext z
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨a, ⟨ha0, ha⟩, rfl⟩
    refine ⟨a / (1 + a), ⟨div_nonneg ha0 (by linarith), ?_⟩, rfl⟩
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · rintro ⟨v, ⟨hv0, hv⟩, rfl⟩
    have hA1 : A / (1 + A) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hv1 : v < 1 := lt_of_le_of_lt hv hA1
    refine ⟨v / (1 - v), ⟨div_nonneg hv0 (by linarith), ?_⟩, ?_⟩
    · rw [div_le_iff₀ (by linarith)]
      rw [le_div_iff₀ (by linarith)] at hv
      nlinarith
    · show value (c.run (v / (1 - v) / (1 + v / (1 - v)))) = value (c.run v)
      rw [stretch_inv hv1]

/-- The image of a prefix. -/
theorem image_vrun_part (d : Curve) {σ s : ℝ} (hσ : σ ∈ I) (hs : s ∈ I) :
    vrun d '' Icc 0 (σ * s) = vrun (d.part 0 σ) '' Icc 0 s := by
  ext z
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨v, ⟨hv0, hv⟩, rfl⟩
    rcases eq_or_lt_of_le hσ.1 with h0 | hpos
    · have hv0' : v = 0 := le_antisymm (by rw [← h0, zero_mul] at hv; exact hv) hv0
      refine ⟨0, ⟨le_rfl, hs.1⟩, ?_⟩
      show value ((d.part 0 σ).run 0) = value (d.run v)
      rw [part_run d hσ ⟨le_rfl, zero_le_one⟩, hv0', mul_zero]
    · have hvs : v / σ ≤ s := (div_le_iff₀ hpos).2 (by linarith [mul_comm σ s])
      refine ⟨v / σ, ⟨div_nonneg hv0 hpos.le, hvs⟩, ?_⟩
      show value ((d.part 0 σ).run (v / σ)) = value (d.run v)
      have e : σ * (v / σ) = v := by field_simp
      rw [part_run d hσ ⟨div_nonneg hv0 hpos.le, hvs.trans hs.2⟩, e]
  · rintro ⟨v, ⟨hv0, hv⟩, rfl⟩
    refine ⟨σ * v, ⟨mul_nonneg hσ.1 hv0, mul_le_mul_of_nonneg_left hv hσ.1⟩, ?_⟩
    show value (d.run (σ * v)) = value ((d.part 0 σ).run v)
    rw [part_run d hσ ⟨hv0, hv.trans hs.2⟩]

/-- **Equal prefixes have equal stretched images.** -/
theorem image_cf_of_part {c c' : Curve} {τ τ' : ℝ} (hτ : τ ∈ I) (hτ' : τ' ∈ I)
    (h : c.part 0 τ = c'.part 0 τ') {s : ℝ} (hs : s ∈ I) (hτs : τ' * s < 1) {A : ℝ} (hA : 0 ≤ A)
    (hAs : A / (1 + A) = τ * s) :
    cf c '' Icc 0 A = cf c' '' Icc 0 (τ' * s / (1 - τ' * s)) := by
  have hA' : 0 ≤ τ' * s / (1 - τ' * s) := div_nonneg (mul_nonneg hτ'.1 hs.1) (by linarith)
  rw [image_cf c hA, hAs, image_vrun_part c hτ hs, h, ← image_vrun_part c' hτ' hs, image_cf c' hA',
    stretch_inv hτs]

/-- **The capacity of the cut is read from the prefix.** -/
theorem capClock_of_part {c c' : Curve} {τ τ' : ℝ} (hτ : τ ∈ I) (hτ1 : τ < 1) (hτ' : τ' ∈ I)
    (hτ1' : τ' < 1) (h : c.part 0 τ = c'.part 0 τ') :
    capClock (cf c) (τ / (1 - τ)) = capClock (cf c') (τ' / (1 - τ')) := by
  have hR : 0 ≤ τ / (1 - τ) := div_nonneg hτ.1 (by linarith)
  have himg := image_cf_of_part hτ hτ' h ⟨zero_le_one, le_rfl⟩ (by rwa [mul_one]) hR
    (by rw [stretch_inv hτ1, mul_one])
  unfold capClock
  rw [himg, mul_one]

/-- **Below the capacity of the cut the filled prefixes agree.** -/
theorem image_capInv_of_part {c c' : Curve} (hd : IsDrivenCurve (cf c))
    (hd' : IsDrivenCurve (cf c')) {τ τ' : ℝ} (hτ : τ ∈ I) (hτ1 : τ < 1) (hτ' : τ' ∈ I)
    (hτ1' : τ' < 1) (h : c.part 0 τ = c'.part 0 τ') {s : ℝ}
    (hs : s < capClock (cf c) (τ / (1 - τ))) :
    cf c '' Icc 0 (capInv (cf c) s) = cf c' '' Icc 0 (capInv (cf c') s) := by
  rcases le_or_gt s 0 with h0 | h0
  · rw [hd.capInv_of_nonpos h0, hd'.capInv_of_nonpos h0, Icc_self, image_singleton,
      image_singleton, hd.zero, hd'.zero]
  have hR : 0 ≤ τ / (1 - τ) := div_nonneg hτ.1 (by linarith)
  have hlife : ENNReal.ofReal s < capLife (cf c) :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.le) (hd.ofReal_capClock_lt hR)
  obtain ⟨hA0, hA⟩ := hd.capInv_spec h0.le hlife
  set A := capInv (cf c) s with hAdef
  have hAR : A < τ / (1 - τ) := by
    by_contra hle
    push_neg at hle
    have := hd.strictMonoOn_capClock.monotoneOn hR hA0 hle
    linarith
  have hu : A / (1 + A) ≤ τ := (stretch_le_iff hA0 hτ1).2 hAR.le
  have hτpos : 0 < τ := by
    rcases eq_or_lt_of_le hτ.1 with h' | h'
    · exfalso
      rw [← h'] at hAR
      simp at hAR
      linarith
    · exact h'
  set s₀ := A / (1 + A) / τ with hs₀
  have hs₀I : s₀ ∈ I :=
    ⟨div_nonneg (div_nonneg hA0 (by linarith)) hτpos.le, (div_le_one hτpos).2 hu⟩
  have hτs : τ' * s₀ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hτ'.1 hs₀I.2) hτ1'
  have hAs : A / (1 + A) = τ * s₀ := by
    rw [hs₀]
    field_simp
  have himg := image_cf_of_part hτ hτ' h hs₀I hτs hA0 hAs
  have hA'0 : 0 ≤ τ' * s₀ / (1 - τ' * s₀) := div_nonneg (mul_nonneg hτ'.1 hs₀I.1) (by linarith)
  have hcap : capClock (cf c') (τ' * s₀ / (1 - τ' * s₀)) = s := by
    rw [← hA]
    unfold capClock
    rw [himg]
  rw [himg, ← hcap, hd'.capInv_eq hA'0]

/-- **Below the capacity of the cut the canonical drivers agree.** -/
theorem segDrv_eq_of_part {c c' : Curve} (hd : IsDrivenCurve (cf c))
    (hd' : IsDrivenCurve (cf c')) {τ τ' : ℝ} (hτ : τ ∈ I) (hτ1 : τ < 1) (hτ' : τ' ∈ I)
    (hτ1' : τ' < 1) (h : c.part 0 τ = c'.part 0 τ') {s : ℝ}
    (hs : s < capClock (cf c) (τ / (1 - τ))) : segDrv (cf c) s = segDrv (cf c') s :=
  InteractingSLE.Theorem14.SB.Nd.segDrv_congr_prefix fun s' hs' =>
    image_capInv_of_part hd hd' hτ hτ1 hτ' hτ1' h (lt_of_le_of_lt hs' hs)

/-- The good driven curves of infinite capacity lifetime. -/
def GoodD (c : Curve) : Prop := Good c ∧ IsDrivenCurve (cf c) ∧ capLife (cf c) = ⊤

/-- **Below the capacity of the cut the drivers of the stages agree.** -/
theorem WE_eq_of_part {E : Set Curve} {c c' : Curve} (hc : c ∈ E) (hc' : c' ∈ E) (hg : GoodD c)
    (hg' : GoodD c') {τ τ' : ℝ} (hτ : τ ∈ I) (hτ1 : τ < 1) (hτ' : τ' ∈ I) (hτ1' : τ' < 1)
    (h : c.part 0 τ = c'.part 0 τ') {t : ℝ≥0} (ht : (t : ℝ) < capClock (cf c) (τ / (1 - τ))) :
    WE E c t = WE E c' t := by
  rw [WE_eq hc hg.2.1 hg.2.2, WE_eq hc' hg'.2.1 hg'.2.2]
  exact segDrv_eq_of_part hg.2.1 hg'.2.1 hτ hτ1 hτ' hτ1' h ht

/-- **Below the capacity of the cut the marks of the stages agree.** -/
theorem VE_eq_of_part {E : Set Curve} {c c' : Curve} (hc : c ∈ E) (hc' : c' ∈ E) (hg : GoodD c)
    (hg' : GoodD c') {τ τ' : ℝ} (hτ : τ ∈ I) (hτ1 : τ < 1) (hτ' : τ' ∈ I) (hτ1' : τ' < 1)
    (h : c.part 0 τ = c'.part 0 τ') (x : ℝ) {t : ℝ≥0}
    (ht : (t : ℝ) < capClock (cf c) (τ / (1 - τ))) : VE E x c t = VE E x c' t := by
  unfold VE
  refine InteractingSLE.Supp8.GB6.rightImg_congr (continuous_WE_real E c') t.2 fun r hr => ?_
  have hr0 : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1
  exact WE_eq_of_part hc hc' hg hg' hτ hτ1 hτ' hτ1' h (by rw [hr0]; exact lt_of_le_of_lt hr.2 ht)

/-! ### The s-clock and its first passages -/

/-- A curve that is a full curve's own prefix. -/
theorem part_zero_one (c : Curve) : c.part 0 1 = c := by
  have : c.part 0 1 = Curve.ofFun c.run := N1_2.ofFun_congr fun u _ => by
    show c.run (0 + (1 - 0) * u) = c.run u
    rw [zero_add, sub_zero, one_mul]
  rw [this, N1_2.ofFun_run (hasRep c)]

theorem Good.Lc_pos {c : Curve} (hc : Good c) : 0 < Lc c :=
  Lc_pos_of_ne (by
    rw [show c.start = pt 0 from hc.1.1, show c.finish = pole from hc.1.2.1]
    exact OnePoint.coe_ne_infty 0)

/-- A good curve is not a strict prefix of a good curve. -/
theorem not_part_one_eq {c c' : Curve} (hc : Good c) (hc' : Good c') {τ' : ℝ} (hτ' : τ' ∈ I)
    (hτ1' : τ' < 1) (h : c.part 0 1 = c'.part 0 τ') : False := by
  have h1 : (c.part 0 1).run 1 = (c'.part 0 τ').run 1 := by rw [h]
  rw [part_run c ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩,
    part_run c' hτ' ⟨zero_le_one, le_rfl⟩, mul_one, mul_one] at h1
  exact run_ne_pole_of hc'.2.2 ⟨hτ'.1, hτ1'⟩ (h1.symm.trans hc.1.2.1)

/-- The gap of the stage at real time `t`. -/
def gapR (E : Set Curve) (x : ℝ) (c : Curve) (t : ℝ) : ℝ :=
  VE E x c t.toNNReal - WE E c t.toNNReal

theorem continuous_gapR (E : Set Curve) (x : ℝ) (c : Curve) : Continuous (gapR E x c) :=
  ((continuous_VE E x c).comp continuous_real_toNNReal).sub
    ((continuous_WE E c).comp continuous_real_toNNReal)

/-- The capacity reached at curve time `u` (`⊤` at the end). -/
def capU (c : Curve) (u : ℝ) : ℝ≥0∞ :=
  if u < 1 then ENNReal.ofReal (capClock (cf c) (u / (1 - u))) else ⊤

/-- The capacity times before curve time `u`. -/
def capSet (c : Curve) (u : ℝ) : Set ℝ := {t | 0 ≤ t ∧ ENNReal.ofReal t < capU c u}

/-- The density `1 / X²` of the s-clock (`⊤` at a zero of the gap). -/
def sDen (E : Set Curve) (x : ℝ) (c : Curve) (t : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (gapR E x c t ^ 2))⁻¹

/-- **The s-clock** `∫ dt / X²` up to the capacity of curve time `u`. -/
def sclk (E : Set Curve) (x : ℝ) (c : Curve) (u : ℝ) : ℝ≥0∞ := ∫⁻ t in capSet c u, sDen E x c t

theorem measurableSet_capSet (c : Curve) (u : ℝ) : MeasurableSet (capSet c u) :=
  (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

theorem lt_of_mem_capSet {c : Curve} {u t : ℝ} (hu : u < 1) (ht : t ∈ capSet c u) :
    t < capClock (cf c) (u / (1 - u)) := by
  have h := ht.2
  unfold capU at h
  rw [if_pos hu] at h
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 h).1

/-- **The s-clock at a cut is read from the prefix.** -/
theorem sclk_of_part {E : Set Curve} {x : ℝ} {c c' : Curve} (hc : c ∈ E) (hc' : c' ∈ E)
    (hg : GoodD c) (hg' : GoodD c') {τ τ' : ℝ} (hτ : τ ∈ I) (hτ' : τ' ∈ I)
    (h : c.part 0 τ = c'.part 0 τ') : sclk E x c τ = sclk E x c' τ' := by
  rcases eq_or_lt_of_le hτ.2 with h1 | h1
  · rcases eq_or_lt_of_le hτ'.2 with h1' | h1'
    · subst h1
      subst h1'
      rw [part_zero_one, part_zero_one] at h
      rw [h]
    · rw [h1] at h
      exact (not_part_one_eq hg.1 hg'.1 hτ' h1' h).elim
  · rcases eq_or_lt_of_le hτ'.2 with h1' | h1'
    · rw [h1'] at h
      exact (not_part_one_eq hg'.1 hg.1 hτ h1 h.symm).elim
    · have hC := capClock_of_part hτ h1 hτ' h1' h
      have hS : capSet c τ = capSet c' τ' := by
        unfold capSet capU
        rw [if_pos h1, if_pos h1', hC]
      unfold sclk
      rw [← hS]
      refine setLIntegral_congr_fun (measurableSet_capSet c τ) fun t ht => ?_
      have ht' : ((t.toNNReal : ℝ≥0) : ℝ) < capClock (cf c) (τ / (1 - τ)) := by
        rw [Real.coe_toNNReal t ht.1]
        exact lt_of_mem_capSet h1 ht
      unfold sDen gapR
      rw [VE_eq_of_part hc hc' hg hg' hτ h1 hτ' h1' h x ht',
        WE_eq_of_part hc hc' hg hg' hτ h1 hτ' h1' h ht']

theorem capU_mono {c : Curve} (hd : IsDrivenCurve (cf c)) : MonotoneOn (capU c) I := by
  intro u hu v hv huv
  unfold capU
  by_cases hv1 : v < 1
  · have hu1 : u < 1 := lt_of_le_of_lt huv hv1
    rw [if_pos hu1, if_pos hv1]
    refine ENNReal.ofReal_le_ofReal (hd.strictMonoOn_capClock.monotoneOn
      (div_nonneg hu.1 (by linarith)) (div_nonneg hv.1 (by linarith)) ?_)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · rw [if_neg hv1]
    exact le_top

/-- The s-clock is nondecreasing along the curve. -/
theorem sclk_mono {E : Set Curve} {x : ℝ} {c : Curve} (hd : IsDrivenCurve (cf c)) :
    MonotoneOn (sclk E x c) I := fun _ hu _ hv huv =>
  lintegral_mono_set fun _ ht => ⟨ht.1, lt_of_lt_of_le ht.2 (capU_mono hd hu hv huv)⟩

/-- Before curve time `u`, every capacity time below that of `u` is reached. -/
theorem exists_capU_gt {c : Curve} (hg : GoodD c) {u : ℝ} (hu : u ∈ I) (hu0 : 0 < u) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < capU c u) :
    ∃ n : ℕ, ENNReal.ofReal t < capU c (u * (1 - 1 / ((n : ℝ) + 1))) := by
  have hw1 : ∀ n : ℕ, u * (1 - 1 / ((n : ℝ) + 1)) < 1 := fun n => by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    nlinarith [hu.2]
  have hcapw : ∀ n : ℕ, capU c (u * (1 - 1 / ((n : ℝ) + 1))) =
      ENNReal.ofReal (capClock (cf c) (u * (1 - 1 / ((n : ℝ) + 1)) /
        (1 - u * (1 - 1 / ((n : ℝ) + 1))))) := fun n => by
    unfold capU
    exact if_pos (hw1 n)
  simp only [hcapw]
  rcases eq_or_lt_of_le hu.2 with h1 | h1
  · subst h1
    have hlt : ENNReal.ofReal t < capLife (cf c) := by
      rw [hg.2.2]
      exact ENNReal.ofReal_lt_top
    unfold InteractingSLE.Sec7.Lemma71C.capLife at hlt
    obtain ⟨N, hN⟩ := lt_iSup_iff.1 hlt
    refine ⟨N, ?_⟩
    have e : (1 : ℝ) * (1 - 1 / ((N : ℝ) + 1)) / (1 - 1 * (1 - 1 / ((N : ℝ) + 1))) = N := by
      field_simp
      ring
    rw [e]
    exact hN
  · unfold capU at ht
    rw [if_pos h1] at ht
    have htC := (ENNReal.ofReal_lt_ofReal_iff'.1 ht).1
    have hwlim : Tendsto (fun n : ℕ => u * (1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 u) := by
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat).const_sub (1 : ℝ)).const_mul u
      simpa using this
    have hw0 : ∀ n : ℕ, 0 ≤ u * (1 - 1 / ((n : ℝ) + 1)) := fun n => by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      exact mul_nonneg hu.1 (by linarith)
    have h1' : Tendsto (fun n : ℕ => u * (1 - 1 / ((n : ℝ) + 1)) /
        (1 - u * (1 - 1 / ((n : ℝ) + 1)))) atTop (𝓝 (u / (1 - u))) :=
      hwlim.div (tendsto_const_nhds.sub hwlim) (sub_pos.2 h1).ne'
    have h2 : Tendsto (fun n : ℕ => u * (1 - 1 / ((n : ℝ) + 1)) /
        (1 - u * (1 - 1 / ((n : ℝ) + 1)))) atTop (𝓝[Ici 0] (u / (1 - u))) :=
      tendsto_nhdsWithin_iff.2 ⟨h1', Eventually.of_forall fun n =>
        div_nonneg (hw0 n) (by linarith [hw1 n])⟩
    have hlim := ((hg.2.1.continuousOn_capClock _
      (div_nonneg hu.1 (by linarith) : (0 : ℝ) ≤ u / (1 - u))).tendsto).comp h2
    obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds htC)).exists
    exact ⟨n, ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hn, lt_of_le_of_lt ht0 hn⟩⟩

/-- **The s-clock is left-continuous along the curve.** -/
theorem sclk_leftCont {E : Set Curve} {x : ℝ} {c : Curve} (hg : GoodD c) {u : ℝ} (hu : u ∈ I)
    (hu0 : 0 < u) : sclk E x c u ≤ ⨆ w ∈ Ico (0 : ℝ) u, sclk E x c w := by
  set w : ℕ → ℝ := fun n => u * (1 - 1 / ((n : ℝ) + 1)) with hw
  have hwI : ∀ n, w n ∈ Ico (0 : ℝ) u := fun n => by
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    exact ⟨mul_nonneg hu.1 (by linarith), by
      show u * (1 - 1 / ((n : ℝ) + 1)) < u
      nlinarith⟩
  have hwmemI : ∀ n, w n ∈ I := fun n => ⟨(hwI n).1, (hwI n).2.le.trans hu.2⟩
  have hwmono : Monotone w := by
    intro m n hmn
    show u * (1 - 1 / ((m : ℝ) + 1)) ≤ u * (1 - 1 / ((n : ℝ) + 1))
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) hu.1
  have hdir : Directed (· ⊆ ·) fun n => capSet c (w n) :=
    Monotone.directed_le fun m n hmn t ht =>
      ⟨ht.1, lt_of_lt_of_le ht.2 (capU_mono hg.2.1 (hwmemI m) (hwmemI n) (hwmono hmn))⟩
  have hsub : capSet c u ⊆ ⋃ n, capSet c (w n) := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_capU_gt hg hu hu0 ht.1 ht.2
    exact mem_iUnion.2 ⟨n, ht.1, hn⟩
  calc sclk E x c u ≤ ∫⁻ t in ⋃ n, capSet c (w n), sDen E x c t := lintegral_mono_set hsub
    _ = ⨆ n, sclk E x c (w n) := setLIntegral_iUnion_of_directed _ hdir
    _ ≤ ⨆ w' ∈ Ico (0 : ℝ) u, sclk E x c w' :=
      iSup_le fun n => le_iSup₂_of_le (w n) (hwI n) le_rfl

end IGBlueprint.Lib.N1_1
