import IGBlueprint.Lib.N2_9M
import IGBlueprint.Lib.N61_1U

/-!
# Node 61.1, step (F): Fubini over the dilation

* Every skip landing `x` on the side `s` is the point of first visit of a compact real set
  `Fz b q M = realPt '' Z b q M` (levels between a rational `q > 0` and `M` on the side `b`), so
  the skip landings of a curve lie among the countably many measurable points `G b q M A`
  (`cover`).
* Fubini on `Curve × ℝ` with a measurable set built from the `G b q M` gives, for any law `μ`
  of curves and null `N`, that almost every dilation sends no skip landing into `N`
  (`ae_ae_avoid`).
* With the dilated chordal law (`chordal_wdil'`), almost every dilated word has a chordal law
  whose skip landings avoid `N` (`ae_avoid_wdil`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N61_1

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N2_9

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

/-! ### Levels -/

def sg : Bool → ℝ
  | true => 1
  | false => -1

def bOf : Side → Bool
  | .left => false
  | .right => true

theorem sg_bOf (s : Side) : sg (bOf s) = s.sign := by cases s <;> rfl

/-- Real points between the levels `q > 0` and `M` on the side `b`. -/
def Z (b : Bool) (q : ℚ) (M : ℕ) : Set ℝ :=
  {z | (q : ℝ) ≤ sg b * z} ∩ {z | sg b * z ≤ M} ∩ {_z | (0 : ℝ) < q}

theorem isCompact_Z (b : Bool) (q : ℚ) (M : ℕ) : IsCompact (Z b q M) := by
  have hc : IsClosed (Z b q M) :=
    ((isClosed_le continuous_const (continuous_const.mul continuous_id)).inter
      (isClosed_le (continuous_const.mul continuous_id) continuous_const)).inter isClosed_const
  refine (isCompact_Icc (a := -(M : ℝ)) (b := M)).of_isClosed_subset hc fun z hz => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  have h1' : (q : ℝ) ≤ sg b * z := h1
  have h2' : sg b * z ≤ M := h2
  have h3' : (0 : ℝ) < q := h3
  cases b <;> simp only [sg] at h1' h2' <;> constructor <;> linarith

theorem ne_zero_of_mem_Z {b : Bool} {q : ℚ} {M : ℕ} {z : ℝ} (hz : z ∈ Z b q M) : z ≠ 0 := by
  rintro rfl
  obtain ⟨⟨h1, -⟩, h3⟩ := hz
  have h1' : (q : ℝ) ≤ sg b * 0 := h1
  have h3' : (0 : ℝ) < q := h3
  rw [mul_zero] at h1'
  linarith

def Fz (b : Bool) (q : ℚ) (M : ℕ) : Set Sph := realPt '' Z b q M

theorem continuous_realPt : Continuous realPt :=
  OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem isClosed_Fz (b : Bool) (q : ℚ) (M : ℕ) : IsClosed (Fz b q M) :=
  ((isCompact_Z b q M).image continuous_realPt).isClosed

/-- The point of first visit of `Fz b q M`. -/
def G (b : Bool) (q : ℚ) (M : ℕ) (A : Curve) : Sph := A.rep (tau A (Fz b q M))

theorem measurable_G (b : Bool) (q : ℚ) (M : ℕ) : Measurable (G b q M) :=
  continuous_eval'.measurable.comp (CurveRepMeasurable.measurable_rep.prodMk
    (measurable_firstTime (isClosed_Fz b q M)).subtype_mk)

/-- **Skip landings are first visits of compact real sets.** -/
theorem cover {A : Curve} {s : Side} {t x : ℝ} (h : skips A s t x) :
    ∃ b q M, x ∈ Z b q M ∧ G b q M A = realPt x := by
  obtain ⟨⟨ht0, ht1⟩, hrun, hray, y, hy, hz⟩ := h
  have hray' : 0 < s.sign * x := hray
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hy hray')
  obtain ⟨M, hM⟩ := exists_nat_ge (s.sign * x)
  have hq0 : (0 : ℝ) < q := (le_max_right _ _).trans_lt hq1
  have hqy : y < q := (le_max_left _ _).trans_lt hq1
  have hxZ : x ∈ Z (bOf s) q M := by
    refine ⟨⟨?_, ?_⟩, hq0⟩
    · show (q : ℝ) ≤ sg (bOf s) * x
      rw [sg_bOf]
      exact hq2.le
    · show sg (bOf s) * x ≤ M
      rw [sg_bOf]
      exact hM
  refine ⟨bOf s, q, M, hxZ, ?_⟩
  have htI : t ∈ I := ⟨ht0.le, ht1⟩
  have hft : A.firstTime (Fz (bOf s) q M) = t := by
    refine le_antisymm (csInf_le (bdd_first A _) (mem_insert_of_mem _ ⟨htI, ⟨x, hxZ, hrun.symm⟩⟩))
      (le_csInf ⟨1, mem_insert _ _⟩ fun u hu => ?_)
    rcases hu with rfl | ⟨huI, z, hzZ, hzr⟩
    · exact ht1
    · by_contra hlt
      push_neg at hlt
      have h1 := hz z ⟨u, ⟨huI.1, hlt⟩, hzr.symm⟩
      have h2 : (q : ℝ) ≤ sg (bOf s) * z := hzZ.1.1
      rw [sg_bOf] at h2
      linarith
  show A.rep (tau A (Fz (bOf s) q M)) = realPt x
  rw [show tau A (Fz (bOf s) q M) = ⟨t, htI⟩ from Subtype.ext hft, ← run_of_mem htI]
  exact hrun

/-! ### Fubini -/

/-- **For almost every dilation `k`, `μ`-almost every curve has no skip landing `x` with
`k * x ∈ N`.** -/
theorem ae_ae_avoid (μ : Measure Curve) [IsProbabilityMeasure μ] {N : Set ℝ}
    (hN : volume N = 0) :
    ∀ᵐ k ∂volume, ∀ᵐ A ∂μ, ∀ s t x, skips A s t x → k * x ∉ N := by
  obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN
  let T : Bool → ℚ → ℕ → Set (Sph × ℝ) := fun b q M =>
    (fun zk : ℝ × ℝ => (realPt zk.1, zk.2)) '' {zk | zk.1 ∈ Z b q M ∧ zk.2 * zk.1 ∈ N'}
  have hT : ∀ b q M, MeasurableSet (T b q M) := fun b q M => by
    refine MeasurableSet.image_of_continuousOn_injOn ?_
      ((continuous_realPt.comp continuous_fst).prodMk continuous_snd).continuousOn ?_
    · exact ((isCompact_Z b q M).isClosed.measurableSet.preimage measurable_fst).inter
        (hN'm.preimage (measurable_snd.mul measurable_fst))
    · rintro ⟨z1, k1⟩ - ⟨z2, k2⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [realPt_injective h.1, h.2]
  let S : Set (Curve × ℝ) :=
    ⋃ b, ⋃ q, ⋃ M, (fun x : Curve × ℝ => (G b q M x.1, x.2)) ⁻¹' T b q M
  have hS : MeasurableSet S := MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun q =>
    MeasurableSet.iUnion fun M =>
      (((measurable_G b q M).comp measurable_fst).prodMk measurable_snd) (hT b q M)
  have hsec : ∀ A : Curve, volume (Prod.mk A ⁻¹' S) = 0 := by
    intro A
    let X : Set ℝ := {z | ∃ b q M, z ∈ Z b q M ∧ G b q M A = realPt z}
    have hX : X.Countable := by
      refine Set.Countable.mono (fun z (hz : z ∈ X) => ?_)
        (Set.countable_iUnion fun b => Set.countable_iUnion fun q => Set.countable_iUnion fun M =>
          Set.Subsingleton.countable (s := {z : ℝ | G b q M A = realPt z})
            fun z1 h1 z2 h2 => realPt_injective (h1.symm.trans h2))
      obtain ⟨b, q, M, -, hz⟩ := hz
      exact mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨M, hz⟩⟩⟩
    have h0 : (0 : ℝ) ∉ X := fun ⟨b, q, M, hz, _⟩ => ne_zero_of_mem_Z hz rfl
    refine measure_mono_null (fun k hk => ?_) (volume_dilations_null hX h0 hN'0)
    have hk' : (A, k) ∈ S := hk
    obtain ⟨b, hk'⟩ := mem_iUnion.1 hk'
    obtain ⟨q, hk'⟩ := mem_iUnion.1 hk'
    obtain ⟨M, hk'⟩ := mem_iUnion.1 hk'
    have hk'' : (G b q M A, k) ∈ T b q M := hk'
    obtain ⟨⟨z, k'⟩, ⟨hz, hzk⟩, he⟩ := hk''
    simp only [Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    subst he2
    exact ⟨z, ⟨b, q, M, hz, he1.symm⟩, hzk⟩
  have h1 : (μ.prod volume) S = 0 :=
    Measure.measure_prod_null_of_ae_null hS (Eventually.of_forall fun A => hsec A)
  have h2 : (volume.prod μ) (Prod.swap ⁻¹' S) = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap (hS.preimage measurable_swap),
      ← Set.preimage_comp, Prod.swap_swap_eq, Set.preimage_id]
    exact h1
  have h3 := Measure.measure_ae_null_of_prod_null h2
  filter_upwards [h3] with k hk
  rw [ae_iff]
  refine measure_mono_null (fun A hA => ?_) hk
  have hA' : ¬ ∀ s t x, skips A s t x → k * x ∉ N := hA
  push_neg at hA'
  obtain ⟨s, t, x, hsk, hkx⟩ := hA'
  obtain ⟨b, q, M, hxZ, hG⟩ := cover hsk
  show (A, k) ∈ S
  refine mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨M, ⟨(x, k), ⟨hxZ, hNN' hkx⟩, ?_⟩⟩⟩⟩
  show (realPt x, k) = (G b q M A, k)
  rw [hG]

/-! ### Dilated words -/

theorem map_comp_curve {f g : Sph → Sph} (hf : Continuous f) (hg : Continuous g) (A : Curve) :
    (A.map f).map g = A.map (g ∘ f) := by
  rw [map_eq_ofRaw hg, map_eq_ofRaw (hg.comp hf)]
  have h := matchCost_comp_zero hg (matchCost_map_rep hf A)
  have e : (ContinuousMap.mk g hg).comp ((ContinuousMap.mk f hf).comp A.rep) =
      (ContinuousMap.mk (g ∘ f) (hg.comp hf)).comp A.rep := ContinuousMap.ext fun _ => rfl
  rw [e] at h
  exact Quot.sound h

theorem map_id_curve (A : Curve) : A.map id = A := by
  rw [map_eq_ofRaw continuous_id]
  exact N1_2.ofRaw_rep (N4_3Rep.hasRep A)

theorem dil_inv_comp {k : ℝ} (hk : k ≠ 0) : dilation k⁻¹ ∘ dilation k = id := by
  funext p
  cases p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show OnePoint.some (((k⁻¹ : ℝ) : ℂ) * ((k : ℂ) * z)) = OnePoint.some z
    congr 1
    rw [← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hk), one_mul]

theorem map_map_dil {k : ℝ} (hk : 0 < k) (A : Curve) :
    (A.map (dilation k)).map (dilation k⁻¹) = A := by
  rw [map_comp_curve (continuous_dilation hk.ne') (continuous_dilation (inv_ne_zero hk.ne')),
    dil_inv_comp hk.ne', map_id_curve]

/-- The chordal law of the word dilated by `k > 0` is the dilated chordal law. -/
theorem chordal_wdil' {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered) {k : ℝ} (hk : 0 < k) :
    chordal q (wdil k w) = (chordal q w).map fun A => A.map (dilation k) := by
  let c : ℝ≥0 := ⟨k⁻¹ ^ 2, sq_nonneg _⟩
  have hc : c ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero]
    show k⁻¹ ^ 2 ≠ 0
    positivity
  have e : (√(c : ℝ))⁻¹ = k := by
    show (√(k⁻¹ ^ 2))⁻¹ = k
    rw [Real.sqrt_sq (inv_nonneg.2 hk.le), inv_inv]
  have h := chordal_wdil hq hw hc
  rw [e] at h
  exact h

/-- **(F), unstopped form.** For almost every `k > 0`, the chordal law of the dilated word has no
skip landing in the null set `N`. -/
theorem ae_avoid_wdil {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered) {N : Set ℝ}
    (hN : volume N = 0) :
    ∀ᵐ k ∂volume, 0 < k → ∀ᵐ A ∂chordal q (wdil k w), ∀ s t x, skips A s t x → x ∉ N := by
  have := StageLaw.isProbabilityMeasure_chordal hq hw
  filter_upwards [ae_ae_avoid (chordal q w) hN] with k hk hkpos
  rw [chordal_wdil' hq hw hkpos]
  obtain ⟨B', hBsub, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.1 hk)
  have hk1 : k⁻¹ ≠ 0 := inv_ne_zero hkpos.ne'
  rw [ae_iff]
  refine measure_mono_null (t := (fun A' : Curve => A'.map (dilation k⁻¹)) ⁻¹' B')
    (fun A' hA' => ?_) ?_
  · have h' : ¬ ∀ s t x, skips A' s t x → x ∉ N := hA'
    push_neg at h'
    obtain ⟨s, t, x, hs, hx⟩ := h'
    apply hBsub
    show ¬ ∀ s t x, skips (A'.map (dilation k⁻¹)) s t x → k * x ∉ N
    intro hall
    obtain ⟨t', ht'⟩ := (exists_skips_dilation (inv_pos.2 hkpos) A' s x).2 ⟨t, hs⟩
    exact hall s t' _ ht' (by rw [← mul_assoc, mul_inv_cancel₀ hkpos.ne', one_mul]; exact hx)
  · rw [Measure.map_apply (measurable_cmap (continuous_dilation hkpos.ne'))
      ((measurable_cmap (continuous_dilation hk1)) hBm)]
    show chordal q w {A | (A.map (dilation k)).map (dilation k⁻¹) ∈ B'} = 0
    simp only [map_map_dil hkpos, setOf_mem_eq]
    exact hB0

end IGBlueprint.Lib.N61_1
