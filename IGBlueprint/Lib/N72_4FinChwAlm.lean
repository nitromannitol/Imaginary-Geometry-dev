import IGBlueprint.Lib.N72_4FinChwKer
import IGBlueprint.Lib.N72_4FinChwMea
import IGBlueprint.Lib.N62_6FinQKEnd

/-!
# Node 72.4, part 3 (the chord world): almost every start

* `ae_exit`: for a left pocket `p` of the chord with exit `y₀ < -m`, a neighbourhood `F` of `y₀` and a point `q` of the base, the starts `ξ < q` on the base from which the line
  meets the chord off the real line, inside of `F`, are not a null set.
* `ae_hit`: from almost every point of the base of a small left pocket the line meets the chord first off the closed left half-line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N62_6Fin.Qk (Fre measurableSet_fre base_free base_cross)
open IGBlueprint.Lib.N65_1Fin

variable {k m h : ℝ} {p : Pocket} {c : Curve}

/-- The arc of a left pocket is off the real line. -/
theorem arc_half (hc : N4_5I.Good c) (hC : Cln m c) (hm : 0 ≤ m) (hp : p.ofChord c) (hs : p.side = .left) : ∀ t ∈ Ioo p.first p.last, c.run t ∈ half := by
  intro t ht
  have hG : N5_3Fin.Good c := ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
  have htI : t ∈ unitInterval := ⟨hp.1.trans ht.1.le, ht.2.le.trans hp.2.2.1⟩
  have h1 := disjoint_left.1 (N5_3Fin.gap_left hG hp hs) ht
  rcases closure_half_cases (hc.2.2.2.1 ⟨t, htI, rfl⟩) with h2 | ⟨z, hz, h2⟩
  · have := hc.1 htI ⟨zero_le_one, le_rfl⟩ (h2.trans hc.2.2.1.symm)
    linarith [ht.2, hp.2.2.1]
  rcases (show 0 ≤ z.im from hz).lt_or_eq with h3 | h3
  · rw [h2]; exact N4_5.pt_mem_half h3
  exfalso
  have h4 : c.run t = realPt z.re := by rw [h2]; exact congrArg pt (Complex.ext rfl h3.symm)
  rcases lt_or_ge z.re 0 with h5 | h5
  · exact h1 ⟨htI, by rw [mem_preimage, h4]; exact subset_closure ⟨z.re, (by show 0 < -1 * z.re; linarith), rfl⟩⟩
  rcases h5.eq_or_lt with h6 | h6
  · have h7 : c.run t = c.run 0 := by rw [h4, ← h6, hc.2.1]; rfl
    have := hc.1 htI ⟨le_rfl, zero_le_one⟩ h7
    linarith [ht.1, hp.1]
  · exact hC z.re (by linarith) h6.ne' (h4 ▸ ⟨t, htI, rfl⟩)

theorem arc_half' (hc : N4_5I.Good c) (hC : Cln m c) (hm : 0 ≤ m) (hp : p.ofChord c) (hs : p.side = .left) : (p.arc c).openTrace ⊆ half := by
  intro z hz
  obtain ⟨τ, hτ, rfl⟩ := N5_2.exists_of_mem_openTrace_part c hp.1 hp.2.1 hp.2.2.1 (ends_closure hp).2.2 hz
  exact arc_half hc hC hm hp hs τ hτ

/-! ### The starts near the exit -/

/-- The line from `ζ + r`, for some rational `r`, joins the chord in `F`, and `ζ + r` is on the same free interval as `q`, left of `q`. -/
def Nex (k m h q : ℝ) (F : Set Sph) (ζ : ℝ) (c : Curve) (g : HField) : Prop :=
  ∃ r q' : ℚ, (q':ℝ) < ζ + r ∧ ζ + r < q ∧ Fre q' q c ∧ Nic (ζ + r) F c (gr k m h (ζ + r) g)

theorem meas_nex (hk : 0 < k) (q : ℝ) {F : Set Sph} (hF : IsClosed F) : MeasurableSet {z : ℝ × Curve × HField | Nex k m h q F z.1 z.2.1 z.2.2} := by
  have e : {z : ℝ × Curve × HField | Nex k m h q F z.1 z.2.1 z.2.2} = ⋃ (r : ℚ) (q' : ℚ), ({z | (q':ℝ) < z.1 + r} ∩ ({z | z.1 + r < q} ∩ ({z | Fre q' q z.2.1} ∩
      {z | Nic (z.1 + r) F z.2.1 (gr k m h (z.1 + r) z.2.2)}))) := by
    ext z; simp only [mem_iUnion]; rfl
  rw [e]
  have h1 : ∀ r : ℚ, Measurable fun z : ℝ × Curve × HField => z.1 + (r:ℝ) := fun r => measurable_fst.add_const _
  refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun q' => (measurableSet_lt measurable_const (h1 r)).inter
    ((measurableSet_lt (h1 r) measurable_const).inter (((measurable_fst.comp measurable_snd) (measurableSet_fre _ _)).inter ?_))
  exact ((h1 r).prodMk ((measurable_fst.comp measurable_snd).prodMk ((gr_meas hk).comp ((h1 r).prodMk (measurable_snd.comp measurable_snd))))) (meas_nic hF)

/-- What is used of the pocket. -/
def Ex (m q : ℝ) (F : Set Sph) (c : Curve) : Prop := N4_5I.Good c ∧ Cln m c ∧
  ∃ (p : Pocket) (y₀ : ℝ), p.ofChord c ∧ p.side = .left ∧ p.last < 1 ∧ c.run p.last = realPt y₀ ∧ y₀ < -m ∧ F ∈ 𝓝 (realPt y₀) ∧ realPt q ∈ p.base ∧ y₀ < q

theorem isProb_cw (hk : flowing k) (hm : 0 ≤ m) (h1 : -2 < h) : IsProbabilityMeasure (paired k (cw m h)) :=
  N4_5K.isProb_paired ⟨hk.1, hk.2.le⟩ (N5_2.ready_of_legal (cw_legal hm h1))

/-- One coset, one point, one set. -/
theorem ae_nex (hk : flowing k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) (ζ q : ℝ) {F : Set Sph} (hF : IsClosed F) :
    ∀ᵐ z ∂paired k (cw m h), Ex m q F z.1 → Nex k m h q F ζ z.1 z.2 := by
  have hk0 := hk.1
  have h41 : Local41 k := (N4_1Final.n4_1 k hk.1).1
  have hr : ∀ r : ℚ, ζ + r < -m → (lin k m h (ζ + r)).ready := fun r hr => lin_ready hk0 hm h1 h2 hr
  have Φ : ∀ r : ℚ, ζ + r < -m → Fam k (lin k m h (ζ + r)) := fun r h3 => (nonempty_fam h41 (hr r h3)).some
  have hπ := isProb_cw (m := m) (h := h) hk hm h1
  have hgood : ∀ᵐ z ∂paired k (cw m h), ∀ (r : ℚ) (h3 : ζ + r < -m), (Φ r h3).good (shiftField (ζ + r) z.2) := by
    refine ae_all_iff.2 fun r => ?_
    by_cases h3 : ζ + r < -m
    · filter_upwards [fld_ae hk hm (ζ + r) ((Φ r h3).ae_good hk0 (hr r h3).1)] with z hz _ using hz
    · exact Eventually.of_forall fun _ h4 => absurd h4 h3
  have hgr : ∀ᵐ z ∂paired k (cw m h), ∀ r : ℚ, ζ + r < -m → graphPath k (lin k m h (ζ + r)) (shiftField (ζ + r) z.2) = gr k m h (ζ + r) z.2 := by
    refine ae_all_iff.2 fun r => ?_
    by_cases h3 : ζ + r < -m
    · filter_upwards [fld_ae hk hm (ζ + r) (N5_2Fin.ae_graph hk0 (hr r h3).1 (Q := fun x => N47_2Fin.jointGraph ((k, lin k m h (ζ + r)), x.2) = x.1)
        (N47_2Fin.Wal.jointGraph_spec.2 k _ hk0 (hr r h3).1).2)] with z hz _ using hz.symm
    · exact Eventually.of_forall fun _ h4 => absurd h4 h3
  rw [← fwc_paired hk0 hm] at hπ hgood hgr ⊢
  obtain ⟨K, hK, hKf⟩ := N4_5ConditionalAll.C2 ⟨hk0, hk.2.le⟩ (N5_2.ready_of_legal (fwc_legal (m := m) hk0 hm h1))
  have hKg := ae_kernel_pair hK hgood
  have hKr := ae_kernel_pair hK hgr
  have hSm : MeasurableSet {z : Curve × HField | Nex k m h q F ζ z.1 z.2} := measurable_prodMk_left (meas_nex hk0 q hF)
  refine ae_of_given_on (F := Prod.fst) (G := Prod.snd) hK hSm (A := Ex m q F) ?_
  filter_upwards [hKf, hKg, hKr, hK.2.2.2.1] with c a1 a2 a3 a4
  rintro ⟨hc, hC, p, y₀, hp, hs, hl, he, hy, hFy, hqb, hqy⟩
  have := a4
  have hme : MeasurableSet {g | (c, g) ∈ {z : Curve × HField | Nex k m h q F ζ z.1 z.2}} := measurable_prodMk_left hSm
  refine (mem_ae_iff_prob_eq_one hme).2 (le_antisymm prob_le_one (le_of_forall_lt fun δ hδ => ?_))
  obtain ⟨r, hb, h3, h4, h5⟩ := exit_kernel hk h41 hm h1 h2 hp hs hl he hy (fun q hq hqs _ => arc_half' hc hC hm hq hqs) a1 ζ Φ
    (fun r h3 => by filter_upwards [a2] with g hg using hg r h3) hFy hδ (show 0 < q - y₀ by linarith)
  -- a rational point of the base left of `ζ + r`
  obtain ⟨q', hq1, hq2⟩ : ∃ q' : ℚ, (q':ℝ) < ζ + r ∧ realPt q' ∈ p.base := by
    obtain ⟨ρ, hρ, hρe⟩ := base_point hp hb
    obtain ⟨d, hd, hda⟩ := atReal_deriv hp (neg_ray hs (show p.side.sign * ρ < 0 by rw [hs]; show -1 * ρ < 0; linarith))
    have hlt : p.atReal (p.side.sign * ρ - 1) < p.atReal (p.side.sign * ρ) := atReal_mono hp (neg_ray hs (by rw [hs]; show -1 * ρ - 1 < 0; linarith))
      (neg_ray hs (by rw [hs]; show -1 * ρ < 0; linarith)) (by linarith)
    obtain ⟨q', h6, h7⟩ := exists_rat_btwn hlt
    refine ⟨q', by rw [hρe] at h7; exact h7, ?_⟩
    have hfr := base_free hp (base_atReal hp (neg_ray hs (show p.side.sign * ρ - 1 < 0 by rw [hs]; show -1 * ρ - 1 < 0; linarith))) hb
    refine base_cross hp hb (hfr.mono_right (image_mono (uIcc_subset_uIcc ?_ right_mem_uIcc)))
    rw [hρe] at h7 hlt; rw [uIcc_of_le hlt.le]; exact ⟨h6.le, h7.le⟩
  refine h5.trans_le (measure_mono_ae ?_)
  filter_upwards [a3] with g h6 h7
  exact ⟨r, q', hq1, by linarith, base_free hp hq2 hqb, h6 r h3 ▸ h7⟩

/-- **The starts near the exit are not a null set.** -/
theorem ae_exit (hk : flowing k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) (q : ℝ) {F : Set Sph} (hF : IsClosed F) :
    ∀ᵐ z ∂paired k (cw m h), Ex m q F z.1 → volume {ξ : ℝ | ξ < q ∧ (∃ q' : ℚ, (q':ℝ) < ξ ∧ Fre q' q z.1) ∧ Nic ξ F z.1 (gr k m h ξ z.2)} ≠ 0 := by
  have hπ := isProb_cw (m := m) (h := h) hk hm h1
  filter_upwards [ae_ae_of (A := {z : Curve × HField | Ex m q F z.1}) (meas_nex hk.1 q hF) fun ζ => ae_nex hk hm h1 h2 ζ q hF] with z hz hE
  refine coset_pos ((hz hE).mono ?_)
  rintro ζ ⟨r, q', a1, a2, a3, a4⟩
  exact ⟨r, a2, ⟨q', a1, a3⟩, a4⟩

end IGBlueprint.Lib.N72_4Fin.Mg
