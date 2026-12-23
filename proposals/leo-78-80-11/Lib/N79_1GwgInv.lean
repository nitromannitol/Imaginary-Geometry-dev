import IGBlueprint.Lib.N80_3FinGrwCom
import IGBlueprint.Lib.N80_3FinGrwArm

/-!
# Node 79.1, `GrowGrow`: the strip of a later cut read in the strip of an earlier cut

`inv_lim`: the inverse of the strip chart is continuous, up to the inner edge.
`chart_map`: for two cuts on one ray the lifted inverse transition of the ray is a continuous map of the later strip into the
earlier strip, up to the inner edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N79_1Gwg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N80_3Fin IGBlueprint.Lib.N80_3Fin.Grw
open IGBlueprint.Lib.N80_3Fin.Clk IGBlueprint.Lib.N80_3Fin.Edg

variable {I J : AnnularCut} {e : PlaneRay} {Θ Θ' : ℂ → ℂ} {θ θ' : ℝ → ℝ}

/-- The outer edge is not read inside the outer region. -/
theorem outer_off (hI : I.marked) {w : ℂ} (hw : w.re = I.modulus) : I.logPoint w ∉ I.outer.region := by
  have hO : IsOpen I.outer.region := (ext_disk hI.1).1.2.1.1
  have h := N79_2.circles (m := I.modulus) (F := I.map) (c := I.outer.diskChart) (O := I.outer.region) (Dm := I.fillᶜ) hI.2.2.2.1
    (ext_map hI) hO isPreconnected_connectedComponentIn (fun h => region_ne_pole hI.1 h rfl) (fill_closed hI).isOpen_compl
    (by rw [compl_compl]; exact hI.2.1) (by rw [compl_compl]; exact ⟨_, finish_fill⟩) (ext_disk hI.1) hI.2.2.2.2.2.2.2.2.1
  refine h.2 _ ?_
  rw [Complex.norm_exp, Real.exp_eq_one_iff]
  simp [hw]

theorem logPoint_int (I : AnnularCut) (w : ℂ) (n : ℤ) : I.logPoint (w + n * (2 * π * Complex.I)) = I.logPoint w := by
  unfold AnnularCut.logPoint
  rw [show w + n * (2 * π * Complex.I) - (I.modulus : ℂ) = w - I.modulus + n * (2 * π * Complex.I) by ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem re_int (w : ℂ) (n : ℤ) : (w + n * (2 * π * Complex.I)).re = w.re := by simp

theorem per_int (S : StripC I e Θ θ) {w : ℂ} (hw : w.re ∈ Ico 0 I.modulus) (n : ℤ) :
    Θ (w + n * (2 * π * Complex.I)) = Θ w - n * (2 * π) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h := S.per (w + (k : ℤ) * (2 * π * Complex.I)) (by rw [re_int]; exact hw)
    rw [ih] at h
    rw [show w + ((k : ℤ) + 1 : ℤ) * (2 * π * Complex.I) = w + (k : ℤ) * (2 * π * Complex.I) + 2 * π * Complex.I by push_cast; ring, h]
    push_cast; ring
  | pred k ih =>
    have h := S.per (w + (-(k : ℤ) - 1 : ℤ) * (2 * π * Complex.I)) (by rw [re_int]; exact hw)
    rw [show w + (-(k : ℤ) - 1 : ℤ) * (2 * π * Complex.I) + 2 * π * Complex.I = w + (-(k : ℤ) : ℤ) * (2 * π * Complex.I) by push_cast; ring, ih] at h
    rw [eq_add_of_sub_eq h.symm]
    push_cast; ring

section
variable (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (S : StripC I e Θ θ)
include hI he S

omit hI S in
/-- The reading of the closed disk is continuous at a point of the closed half-plane. -/
theorem read_tendsto {X : Type*} {l : Filter X} {f : X → ℂ} {b : ℂ} (hf : ∀ᶠ x in l, 0 ≤ (f x).im) (hb : 0 ≤ b.im)
    (h : Tendsto f l (𝓝 b)) (s : ℝ) :
    Tendsto (fun x => e.inv s (pt (Complex.exp (Complex.I * f x)))) l (𝓝 (e.inv s (pt (Complex.exp (Complex.I * b))))) := by
  have hd : ∀ z : ℂ, 0 ≤ z.im → pt (Complex.exp (Complex.I * z)) ∈ closure disc := fun z hz => by
    refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, ?_, rfl⟩
    rw [show D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, Complex.norm_exp]
    simpa using hz
  have h1 : Tendsto (fun x => pt (Complex.exp (Complex.I * f x))) l (𝓝 (pt (Complex.exp (Complex.I * b)))) :=
    ((OnePoint.continuous_coe.comp (by fun_prop : Continuous fun z : ℂ => Complex.exp (Complex.I * z))).tendsto b).comp h
  exact ((rec_disk he s).1.2 _ (hd b hb)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, hf.mono fun x hx => hd _ hx⟩)

/-- **The inverse of the strip chart is continuous.** -/
theorem inv_ultra {X : Type*} (U : Ultrafilter X) {g : X → ℂ} (hg : ∀ᶠ x in U, (g x).re ∈ Ico 0 I.modulus) {b : ℂ} (hb : 0 ≤ b.im)
    (h : Tendsto (fun x => Θ (g x)) U (𝓝 b)) (hO : e.inv I.time (pt (Complex.exp (Complex.I * b))) ∈ I.outer.region) :
    ∃ z : ℂ, z.re ∈ Ico 0 I.modulus ∧ Θ z = b ∧ Tendsto g U (𝓝 z) := by
  have hπ := Real.two_pi_pos
  set n : X → ℤ := fun x => ⌊(g x).im / (2 * π)⌋ with hn
  set r : X → ℂ := fun x => g x + ((-n x : ℤ) : ℂ) * (2 * π * Complex.I) with hr
  have hgr : ∀ x, g x = r x + (n x : ℂ) * (2 * π * Complex.I) := fun x => by rw [hr]; push_cast; ring
  have hK : IsCompact (Icc (0 : ℝ) I.modulus ×ℂ Icc (0 : ℝ) (2 * π)) := isCompact_Icc.reProdIm isCompact_Icc
  have hrK : ∀ᶠ x in U, r x ∈ Icc (0 : ℝ) I.modulus ×ℂ Icc (0 : ℝ) (2 * π) := by
    filter_upwards [hg] with x hx
    have h1 : (r x).im = (g x).im - n x * (2 * π) := by simp [hr]; ring
    have h2 := Int.floor_le ((g x).im / (2 * π))
    have h3 := Int.lt_floor_add_one ((g x).im / (2 * π))
    rw [le_div_iff₀ hπ] at h2
    rw [div_lt_iff₀ hπ] at h3
    refine Complex.mem_reProdIm.2 ⟨?_, ?_⟩
    · rw [hr, re_int]; exact Ico_subset_Icc_self hx
    · rw [h1]; exact ⟨by simp only [hn]; linarith, by simp only [hn]; linarith⟩
  obtain ⟨r0, hr0, hlim⟩ := hK.ultrafilter_le_nhds (U.map r) (le_principal_iff.2 hrK)
  have hlim' : Tendsto r U (𝓝 r0) := hlim
  have hr0' := Complex.mem_reProdIm.1 hr0
  -- the point read at `r0`
  have t1 : Tendsto (fun x => I.logPoint (r x)) U (𝓝 (I.logPoint r0)) :=
    (cont_log hI r0 hr0'.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim', hrK.mono fun x hx => (Complex.mem_reProdIm.1 hx).1⟩)
  have t2 := read_tendsto he (hg.mono fun x hx => S.im _ hx) hb h I.time
  have e0 : I.logPoint r0 = e.inv I.time (pt (Complex.exp (Complex.I * b))) := by
    refine tendsto_nhds_unique t1 (t2.congr' ?_)
    filter_upwards [hg] with x hx
    rw [S.read _ hx, hr, logPoint_int]
  have hre : r0.re ∈ Ico 0 I.modulus := ⟨hr0'.1.1, lt_of_le_of_ne hr0'.1.2 fun h0 => outer_off hI h0 (e0 ▸ hO)⟩
  have hrI : ∀ᶠ x in U, (r x).re ∈ Ico 0 I.modulus := hg.mono fun x hx => by rw [hr, re_int]; exact hx
  have t3 : Tendsto (fun x => Θ (r x)) U (𝓝 (Θ r0)) :=
    (S.cont r0 hre).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim', hrI⟩)
  -- the integer is constant
  have t4 : Tendsto (fun x => ((n x : ℤ) : ℝ)) U (𝓝 ((Θ r0 - b).re / (2 * π))) := by
    have h1 := ((Complex.continuous_re.tendsto _).comp (t3.sub h)).div_const (2 * π)
    refine h1.congr' ?_
    filter_upwards [hrI] with x hx
    have h2 := per_int S hx (n x)
    rw [← hgr] at h2
    simp only [Function.comp_apply]
    rw [h2, sub_sub_cancel, show ((n x : ℂ) * (2 * π)) = ((n x * (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    field_simp
  obtain ⟨k, hk⟩ : (Θ r0 - b).re / (2 * π) ∈ range ((↑) : ℤ → ℝ) :=
    Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto t4 (Eventually.of_forall fun x => mem_range_self _)
  rw [← hk] at t4
  have hnk : ∀ᶠ x in U, n x = k := by
    have h1 := Int.isClosedEmbedding_coe_real.isInducing.tendsto_nhds_iff.2 t4
    rw [nhds_discrete] at h1
    exact (h1.eventually (p := fun j => j = k) (eventually_pure.2 rfl))
  have hgt : Tendsto g U (𝓝 (r0 + (k : ℂ) * (2 * π * Complex.I))) := by
    refine (hlim'.add_const _).congr' ?_
    filter_upwards [hnk] with x hx
    rw [hgr x, hx]
  have hz : (r0 + (k : ℂ) * (2 * π * Complex.I)).re ∈ Ico 0 I.modulus := by rw [re_int]; exact hre
  exact ⟨_, hz, tendsto_nhds_unique ((S.cont _ hz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hgt, hg⟩)) h, hgt⟩

theorem inv_lim {X : Type*} {l : Filter X} [l.NeBot] {g : X → ℂ} (hg : ∀ᶠ x in l, (g x).re ∈ Ico 0 I.modulus) {b : ℂ} (hb : 0 ≤ b.im)
    (h : Tendsto (fun x => Θ (g x)) l (𝓝 b)) (hO : e.inv I.time (pt (Complex.exp (Complex.I * b))) ∈ I.outer.region) :
    ∃ z : ℂ, z.re ∈ Ico 0 I.modulus ∧ Θ z = b ∧ Tendsto g l (𝓝 z) := by
  obtain ⟨z, h1, h2, -⟩ := inv_ultra hI he S (Ultrafilter.of l) (hg.filter_mono (Ultrafilter.of_le l)) hb (h.mono_left (Ultrafilter.of_le l)) hO
  refine ⟨z, h1, h2, tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_⟩
  obtain ⟨z', h1', h2', h3'⟩ := inv_ultra hI he S U (hg.filter_mono hU) hb (h.mono_left hU) hO
  rwa [S.inj h1 h1' (h2.trans h2'.symm)]

end

/-- The hulls of two cuts on one ray. -/
theorem region_sub (he : e.generated) (hst : I.stub = e.prefixTo I.time) (hst' : J.stub = e.prefixTo J.time)
    (ho : J.outer = I.outer) (h : I.time ≤ J.time) : J.region ⊆ I.region := by
  rintro x ⟨h1, h2⟩
  refine ⟨ho ▸ h1, fun h3 => h2 ?_⟩
  rw [fill_eq he hst] at h3
  rw [fill_eq he hst']
  exact fun h4 => h3 (N21_3.unboundedComp_anti (trace_mono e h) h4)

/-- The left side of a strip is read inside the outer region. -/
theorem left_outer (hI : I.marked) {w : ℂ} (hw : w.re ∈ Ico 0 I.modulus) : I.logPoint w ∈ I.outer.region := by
  rcases hw.1.eq_or_lt with h | h
  · have h1 := edge_fill hI w.im
    rw [show (w.im : ℂ) * Complex.I = w by apply Complex.ext <;> simp [← h]] at h1
    exact hI.2.1 h1
  · have := pt_Pl hI (w := w) ⟨h, hw.2⟩
    rw [this.1] at this
    exact this.2.1

section
variable (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (S : StripC I e Θ θ)
  (hJ : J.marked) (hst' : J.stub = e.prefixTo J.time) (S' : StripC J e Θ' θ') (ho : J.outer = I.outer) {t : ℝ≥0} (ht : J.time = I.time + t)
include hI he hst S hJ hst' S' ho ht

/-- **The map of the later strip into the earlier one.** -/
theorem chart_map : ∃ Φ : ℂ → ℂ, ContinuousOn Φ {w | w.re ∈ Ico 0 J.modulus} ∧
    (∀ w : ℂ, w.re ∈ Ico 0 J.modulus → (Φ w).re ∈ Ico 0 I.modulus ∧ Θ (Φ w) = N23_1.radialCoverInv (e.inward I.time).W t (Θ' w) ∧
      I.logPoint (Φ w) = J.logPoint w) ∧ ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip := by
  have hA := N28_1Fin.inward_allGen he I.time
  obtain ⟨k1, -, k3, -, -, k6, -⟩ := N23_1.radialCoverInv_spec hA.cont (hA.gen0 t)
  set L := N23_1.radialCoverInv (e.inward I.time).W t with hL
  have hm' := hJ.2.2.2.1
  have hstep := ((he (I.time + t)).2.2.2 I.time (by simp)).2.2.2 t le_rfl
  have hread : ∀ w : ℂ, w.re ∈ Ico 0 J.modulus → e.inv I.time (pt (Complex.exp (Complex.I * L (Θ' w)))) = J.logPoint w := fun w hw => by
    have a3 := hstep.2.2 _ (E_closure S' hw)
    rw [← ht] at a3
    rw [k6 _ (S'.im w hw)]
    exact a3.symm.trans (S'.read w hw)
  have hc : ContinuousOn (fun w => L (Θ' w)) {w | w.re ∈ Ico 0 J.modulus} := k1.comp S'.cont fun w hw => S'.im w hw
  have him : ∀ w : ℂ, w.re ∈ Ico 0 J.modulus → 0 ≤ (L (Θ' w)).im := fun w hw => k3 (S'.im w hw)
  have hO : ∀ w : ℂ, w.re ∈ Ico 0 J.modulus → e.inv I.time (pt (Complex.exp (Complex.I * L (Θ' w)))) ∈ I.outer.region := fun w hw => by
    rw [hread w hw, ← ho]; exact left_outer hJ hw
  have hopen : ∀ w ∈ J.openStrip, ∃ z ∈ I.openStrip, Θ z = L (Θ' w) := fun w hw => by
    have hw' : w.re ∈ Ico 0 J.modulus := Ioo_subset_Ico_self hw
    have h1 := (pt_Pl hJ hw).2
    obtain ⟨ζ, hζ, h2⟩ := surj_Pl hI (region_sub he hst hst' ho (by rw [ht]; simp) h1)
    have h3 : I.logPoint ζ = J.logPoint w := by rw [← (pt_Pl hI hζ).1, h2, (pt_Pl hJ hw).1]
    have hζ' : ζ.re ∈ Ico 0 I.modulus := Ioo_subset_Ico_self hζ
    have h4 : Same I e (Complex.exp (Complex.I * L (Θ' w))) ζ := by
      refine ⟨?_, hζ', (hread w hw').trans h3.symm⟩
      rw [show D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, Complex.norm_exp]
      simpa using him w hw'
    have h5 := (key hI he hst S h4).2 ((key hI he hst S h4).1.2 hζ.1)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
    refine ⟨ζ + ((-n : ℤ) : ℂ) * (2 * π * Complex.I), ?_, ?_⟩
    · show (_ : ℂ).re ∈ Ioo 0 I.modulus
      rw [re_int]; exact hζ
    · rw [per_int S hζ']
      refine mul_left_cancel₀ Complex.I_ne_zero ?_
      rw [hn]; push_cast; ring
  have hall : ∀ w : ℂ, w.re ∈ Ico 0 J.modulus → ∃ z : ℂ, z.re ∈ Ico 0 I.modulus ∧ Θ z = L (Θ' w) := fun w hw => by
    rcases hw.1.eq_or_lt with h | h
    · have hw0 : w = (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [← h]
      have : (𝓝[J.openStrip] w).NeBot := by rw [hw0]; exact strip_near hm' _
      choose! g hg1 hg2 using hopen
      obtain ⟨z, h1, h2, -⟩ := inv_lim hI he S (l := 𝓝[J.openStrip] w) (g := g)
        (eventually_nhdsWithin_of_forall fun v hv => Ioo_subset_Ico_self (hg1 v hv)) (him w hw)
        (((hc w hw).mono fun v hv => Ioo_subset_Ico_self hv).tendsto.congr'
          (eventually_nhdsWithin_of_forall fun v hv => (hg2 v hv).symm)) (hO w hw)
      exact ⟨z, h1, h2⟩
    · obtain ⟨z, h1, h2⟩ := hopen w ⟨h, hw.2⟩
      exact ⟨z, Ioo_subset_Ico_self h1, h2⟩
  choose! Φ h1 h2 using hall
  refine ⟨Φ, fun w hw => ?_, fun w hw => ⟨h1 w hw, h2 w hw, ?_⟩, fun w hw => ?_⟩
  · have : (𝓝[{w | w.re ∈ Ico 0 J.modulus}] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hw)
    obtain ⟨z, h3, h4, h5⟩ := inv_lim hI he S (l := 𝓝[{w | w.re ∈ Ico 0 J.modulus}] w) (g := Φ)
      (eventually_nhdsWithin_of_forall h1) (him w hw)
      ((hc w hw).tendsto.congr' (eventually_nhdsWithin_of_forall fun v hv => (h2 v hv).symm)) (hO w hw)
    rw [S.inj h3 (h1 w hw) (h4.trans (h2 w hw).symm)] at h5
    exact h5
  · rw [← S.read _ (h1 w hw), h2 w hw, hread w hw]
  · obtain ⟨z, h3, h4⟩ := hopen w hw
    have hw' : w.re ∈ Ico 0 J.modulus := Ioo_subset_Ico_self hw
    rwa [← S.inj (Ioo_subset_Ico_self h3) (h1 w hw') (h4.trans (h2 w hw').symm)]

end

end IGBlueprint.Lib.N79_1Gwg
