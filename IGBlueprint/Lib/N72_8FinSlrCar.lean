import IGBlueprint.Lib.N72_8FinLnrLaw
import IGBlueprint.Lib.N72_8FinRidMrk
import IGBlueprint.Lib.N42_1FinWMean
import IGBlueprint.Lib.N14_1FinTrcTrfLow
import IGBlueprint.Lib.N4_3Heights
import IGBlueprint.Lib.AeFactor

/-!
# Node 72.8, `RideRun`: the partners of the restarts at an inner tip

`d2 k s`: the data with the value `-λ` on the left and `λ` on the right, for which the walk of the angle of the side `s` is a sample of the word `adjacent 0 0`. `exists_car`: a carrier in
which each sample without marks near the root has a partner: a field `G` in a given full set of these data, whose walk is a sample in a given carrier, and near `0` its field is that of the
sample in the chart `cq r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Slr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N72_7Fin.Acn (first_chord tw_law)
open IGBlueprint.Lib.N72_8Fin.Lnr (cq ct cq_sym ct_lift ct_real pl pl_valid)

variable {k r : ℝ} {s : Side}

/-- The word of a tip in the open half-plane. -/
def w0 : Word := Word.adjacent 0 0

theorem w0_ready : w0.ready := N37_3.adjacent_ready (by norm_num) (by norm_num)

/-- The data with one jump. -/
def d2 (k : ℝ) (s : Side) : Steps := ⟨fun x => (if x < 0 then -lam k else lam k) - s.θ * chi k, {0}⟩

/-- The walk in the field `G`. -/
def wl (k : ℝ) (s : Side) (G : HField) : Curve := (Outward.result k (d2 k s) (pl s) G).state.past

theorem d2_neg {x : ℝ} (hx : x < 0) : (N72_7Fin.Acn.tw k s.θ (d2 k s)).value x = -lam k := by
  show (if x < 0 then -lam k else lam k) - s.θ * chi k + s.θ * chi k = _
  rw [ite_eq_left hx]; ring

theorem d2_pos {x : ℝ} (hx : 0 < x) : (N72_7Fin.Acn.tw k s.θ (d2 k s)).value x = lam k := by
  show (if x < 0 then -lam k else lam k) - s.θ * chi k + s.θ * chi k = _
  rw [ite_eq_right hx.not_gt]; ring

theorem d2_valid : (d2 k s).valid := fun x hx => by
  have hx0 : x ≠ 0 := fun h => hx (by rw [h]; exact Finset.mem_singleton_self 0)
  rcases hx0.lt_or_gt with h | h
  · filter_upwards [gt_mem_nhds h] with y hy
    show (if y < 0 then -lam k else lam k) - _ = (if x < 0 then -lam k else lam k) - _
    rw [ite_eq_left hy, ite_eq_left h]
  · filter_upwards [lt_mem_nhds h] with y hy
    show (if y < 0 then -lam k else lam k) - _ = (if x < 0 then -lam k else lam k) - _
    rw [ite_eq_right hy.not_gt, ite_eq_right h.not_gt]

theorem d2_word (hk : 0 < k) : (N72_7Fin.Acn.tw k s.θ (d2 k s)).word k 0 0 = w0 := by
  have hl := (N9_5Fin.lam_pos hk).ne'
  rw [N42_4Fin.word_two (k := k) (fun x hx => d2_neg hx) (fun x hx => d2_pos hx)]
  unfold w0; congr 1 <;> field_simp <;> ring

theorem d2_reading (hk : 0 < k) (s' : Side) {x : ℝ} (hx : x ∈ s'.ray) : (d2 k s).reading k s.θ s' x = 0 := by
  have hl := (N9_5Fin.lam_pos hk).ne'
  unfold Steps.reading
  cases s'
  · have h1 : x < 0 := by have h2 : 0 < Side.left.sign * x := hx; simp only [Side.sign] at h2; linarith
    have e : (d2 k s).value x + s.θ * chi k = -lam k := d2_neg h1
    rw [e]; simp only [Side.sign]; field_simp; ring
  · have h1 : 0 < x := by have h2 : 0 < Side.right.sign * x := hx; simp only [Side.sign] at h2; linarith
    have e : (d2 k s).value x + s.θ * chi k = lam k := d2_pos h1
    rw [e]; simp only [Side.sign]; field_simp; ring

theorem d2_permits (hk : flowing k) : (d2 k s).permits k (pl s) := by
  intro i hi s' x hx _
  obtain rfl := List.mem_singleton.1 hi
  have h1 := d2_reading (s := s) hk.1 s' hx
  show _ < (d2 k s).reading k s.θ s' x
  rw [h1]
  have := hk.2
  unfold avoid; linarith

/-- **The walks of the data.** -/
theorem wl_ae (hk : flowing k) {S : Set Sample} (hS : Carrier k S) {A : Set HField} (hA : ∀ᵐ G ∂(d2 k s).law, G ∈ A) :
    ∀ᵐ G ∂(d2 k s).law, G ∈ A ∧ (wl k s G).Simple ∧ halfChord (wl k s G) ∧ (w0, (wl k s G, shift G (s.θ * chi k))) ∈ S := by
  have hsm : Measurable fun g : HField => shift g (s.θ * chi k) := N25_2.measurable_add_fld _
  have a1 := first_chord (θ := s.θ) (s := s) hk (d2_valid (k := k) (s := s)) pl_valid (d2_permits hk) (fun s' => by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : 0 < z := hz
      rw [d2_reading hk.1 s' (by cases s' <;> simp [Side.ray, Side.sign, hz'])]
      norm_num)
    (by rw [d2_word hk.1]; exact N72_4Fin.Lnd.adj_legal w0_ready)
  rw [d2_word hk.1] at a1
  have a2 : ∀ᵐ g ∂(d2 k s).law, (w0, (graphPath k w0 (shift g (s.θ * chi k)), shift g (s.θ * chi k))) ∈ S := by
    have := N5_2Fin.ae_graph hk.1 w0_ready.1 (hS.2.2 _ w0_ready)
    rw [← d2_word (s := s) hk.1, ← tw_law d2_valid hk.1, d2_word hk.1] at this
    exact ae_of_ae_map hsm.aemeasurable this
  filter_upwards [a1, a2, hA] with G ⟨b1, b2, b3⟩ b4 b5
  have e : wl k s G = graphPath k w0 (shift G (s.θ * chi k)) := b1
  exact ⟨b5, b2, b3, by rw [e]; exact b4⟩

theorem sites_w0 {s : Side} {y : ℝ} (hy : y ∈ w0.sites s) : y = 0 := by
  obtain ⟨b, hb⟩ := hy
  cases s
  · have h1 : (y, b) ∈ [((0 : ℝ), (0 : ℝ))] := hb
    simp only [List.mem_singleton, Prod.mk.injEq] at h1; exact h1.1
  · have h1 : (y, b) ∈ [((0 : ℝ), (0 : ℝ))] := hb
    simp only [List.mem_singleton, Prod.mk.injEq] at h1; exact h1.1

theorem cum_w0 (s : Side) (t : ℝ) : w0.cum s t = 0 := Finset.sum_eq_zero fun i _ => by
  have h : ((w0.atSide s).get i).2 = 0 := by
    have h1 := List.get_mem (w0.atSide s) i
    cases s
    · have h2 : (w0.atSide .left).get i ∈ [((0 : ℝ), (0 : ℝ))] := h1
      rw [List.mem_singleton.1 h2]
    · have h2 : (w0.atSide .right).get i ∈ [((0 : ℝ), (0 : ℝ))] := h1
      rw [List.mem_singleton.1 h2]
  rw [h, ite_self]

theorem marks_near {w : Word} (hw : ∀ s, ∀ y ∈ w.sites s, r ≤ |y|) {x : ℝ} (hx : |x| < r) : x ∈ w.marks ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ N11_1FinWord.zero_mem_marks w⟩
  rcases N14_1FinTrcFwd.mem_marks h with h | ⟨i, m, hm, rfl⟩
  · exact h
  · have := hw i m.1 ⟨m.2, hm⟩; linarith

theorem marks_w0 {x : ℝ} : x ∈ w0.marks ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ N11_1FinWord.zero_mem_marks w0⟩
  rcases N14_1FinTrcFwd.mem_marks h with h | ⟨i, m, hm, rfl⟩
  · exact h
  · exact sites_w0 (s := i) ⟨m.2, hm⟩

/-- The heights near the root of a word without marks there. -/
theorem heights_near {w : Word} (ho : w.ordered) (hw : ∀ s, ∀ y ∈ w.sites s, r ≤ |y|) {x : ℝ} (hx : |x| < r) {s : Side} (h0 : x ∈ s.ray) :
    w.heights k x = s.sign * lam k := by
  have h1 : w.cum s |x| = 0 := Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => by
    have := hw s _ ⟨((w.atSide s).get i).2, List.get_mem _ _⟩
    linarith
  have h2 : 0 < s.sign * x := h0
  rw [N42_1Fin.heights_cum ho h0 fun h => by rw [(marks_near hw hx).1 h, mul_zero] at h2; exact lt_irrefl _ h2, h1, add_zero, mul_one]

theorem heights_w0 {x : ℝ} {s : Side} (h0 : x ∈ s.ray) : w0.heights k x = s.sign * lam k := by
  have h2 : 0 < s.sign * x := h0
  rw [N42_1Fin.heights_cum w0_ready.1 h0 fun h => by rw [marks_w0.1 h, mul_zero] at h2; exact lt_irrefl _ h2, cum_w0, add_zero, mul_one]

/-- The chart keeps the two sides of the root. -/
theorem cq_side (hr : 0 < r) {x : ℝ} (hx : |x| < 1/2) {s : Side} (h0 : x ∈ s.ray) : (cq r x).re ∈ s.ray := by
  have h1 : (Lnr.mi x).im = 0 := Lnr.mi_sym.real x hx
  have h2 : N72_5Fin.sE (Lnr.mi x) = x := Lnr.sE_mi (by rwa [Complex.norm_real])
  set m : ℝ := (Lnr.mi x).re with hm
  have e : Lnr.mi x = (m : ℂ) := Complex.ext rfl (by rw [h1, Complex.ofReal_im])
  rw [e, N72_5Fin.sE_eq] at h2
  have h3 : m / (1 + m ^ 2) = x := by exact_mod_cast h2
  have h4 : m = x * (1 + m ^ 2) := by rw [← h3]; field_simp
  have h5 : (cq r x).re = r * m := by unfold cq; rw [Complex.re_ofReal_mul]
  show 0 < s.sign * (cq r x).re
  have h6 : 0 < s.sign * x := h0
  rw [h5, h4]
  have : s.sign * (r * (x * (1 + m ^ 2))) = (s.sign * x) * (r * (1 + m ^ 2)) := by ring
  rw [this]; positivity

theorem side_of {x : ℝ} (h : x ≠ 0) : ∃ s : Side, x ∈ s.ray := by
  rcases h.lt_or_gt with h | h
  · exact ⟨.left, by show 0 < Side.left.sign * x; simp only [Side.sign]; linarith⟩
  · exact ⟨.right, by show 0 < Side.right.sign * x; simp only [Side.sign]; linarith⟩

theorem id_lift : Lift (ball 0 (1/2)) (fun z : ℂ => z) fun _ => 0 := ⟨continuousOn_const, fun z _ => by
  rw [show deriv (fun z : ℂ => z) z = 1 from deriv_id z]; exact ⟨one_ne_zero, by simp [cis]⟩⟩

theorem id_sym : N5_2Fin.Sym (1/2) (fun z : ℂ => z) where
  pos := by norm_num
  diff := differentiableOn_id
  inj := fun _ _ _ _ h => h
  real x _ := Complex.ofReal_im x
  up _ _ h := h
  zero := rfl

/-- **The local law of a restart at an inner tip.** -/
theorem near_ae (hk : 0 < k) (hr : 0 < r) {w : Word} (hw : w.ready) (hs : ∀ s, ∀ y ∈ w.sites s, r ≤ |y|) {B : Set (Fld (hCap (1/4)))}
    (hB : ∀ᵐ g ∂w0.field k, restrictField (hCap (1/4)) g ∈ B) : ∀ᵐ h ∂w.field k, coordField (hCap (1/4)) (cq r) (fun z => (ct r z).im) (chi k) h ∈ B := by
  have hm := N5_2Fin.lau_matches (R := 1/2) (r₁ := 1/8) (r₂ := 1/4) (r₃ := 3/8) (by norm_num) (w := w) (v := w0) (ct_lift hr) (fun x hx => ct_real hx) id_lift (fun _ _ => rfl) k
    fun x hx => by
      have hx2 : |x| < 1/2 := hx.trans (by norm_num)
      have h1 : |(cq r x).re| < r := (Complex.abs_re_le_norm _).trans_lt (Lnr.cq_norm hr (by rwa [Complex.norm_real]))
      have h2 : ((x : ℂ)).re = x := Complex.ofReal_re x
      rw [h2]
      by_cases h0 : x = 0
      · have h3 : (cq r x).re = 0 := by rw [h0, Complex.ofReal_zero, (cq_sym hr).zero]; rfl
        rw [h3]
        exact ⟨iff_of_true (N11_1FinWord.zero_mem_marks _) (h0 ▸ N11_1FinWord.zero_mem_marks _), fun h => absurd (N11_1FinWord.zero_mem_marks _) h⟩
      · obtain ⟨s, h3⟩ := side_of h0
        have h4 := cq_side hr hx2 h3
        have h5 : (cq r x).re ≠ 0 := fun h => by
          have h6 : 0 < s.sign * (cq r x).re := h4
          rw [h, mul_zero] at h6; exact lt_irrefl _ h6
        exact ⟨iff_of_false (fun h => h5 ((marks_near hs h1).1 h)) fun h => h0 (marks_w0.1 h), fun _ => by rw [heights_near hw.1 hs h1 h4, heights_w0 h3]⟩
  have key := N72_5Fin.transfer hk hw w0_ready (cq_sym hr) id_sym (by norm_num) (by norm_num) (by norm_num) (by norm_num) (ct_lift hr) id_lift hm hB
    (G := fun y => pt (Function.invFunOn (cq r) (ball 0 (1/2)) (value y))) fun z hz => by
      have hz' : z ∈ ball (0 : ℂ) (1/2) := mem_ball_zero_iff.2 (lt_of_le_of_lt hz.2 (by norm_num))
      show pt (Function.invFunOn (cq r) (ball 0 (1/2)) (cq r z)) = pt z
      rw [(cq_sym hr).inj.leftInvOn_invFunOn hz']
  filter_upwards [key] with h hh
  obtain ⟨g, h1, h2, -⟩ := hh
  have h3 : coordField (hCap (1/4)) (cq r) (fun z => (ct r z).im) (chi k) h = coordField (hCap (1/4)) (fun z => z) (fun _ => 0) (chi k) g := h2
  rw [h3, show coordField (hCap (1/4)) (fun z => z) (fun _ => 0) (chi k) g = restrictField (hCap (1/4)) g from N62_8Fin.coord_id (N62_8Fin.hCap_sub _) g]
  exact h1

/-- **A carrier with partners.** -/
theorem exists_car (hk : flowing k) {S : Set Sample} (hS : Carrier k S) {A : Set HField} (hA : ∀ᵐ G ∂(d2 k s).law, G ∈ A) :
    ∃ C : Set Sample, Carrier k C ∧ C ⊆ S ∧ ∀ r₀ > 0, ∃ r ∈ Ioc 0 r₀, ∀ q ∈ C, (∀ s, ∀ y ∈ q.1.sites s, r₀ ≤ |y|) → ∃ G ∈ A, (wl k s G).Simple ∧ halfChord (wl k s G) ∧
      (w0, (wl k s G, shift G (s.θ * chi k))) ∈ S ∧
      restrictField (hCap (1/4)) (shift G (s.θ * chi k)) = coordField (hCap (1/4)) (cq r) (fun z => (ct r z).im) (chi k) q.2.2 := by
  have hsm : Measurable fun g : HField => shift g (s.θ * chi k) := N25_2.measurable_add_fld _
  have hle : hCap (1/4) ≤ hWin := N62_8Fin.hCap_sub _
  have m1 : Measurable (restrictField (hCap (1/4)) : HField → Fld (hCap (1/4))) := N2_3R.measurable_restrictField hle
  have hp := N27_1Q3.points_hCap (1/4)
  have hb : points (hCap (1/4)) ⊆ ball 0 (1/2) := by rw [hp]; exact inter_subset_right.trans (ball_subset_ball (by norm_num))
  have m2 : ∀ r > 0, Measurable (coordField (hCap (1/4)) (cq r) (fun z => (ct r z).im) (chi k) : HField → Fld (hCap (1/4))) := fun r hr =>
    N27_1Fin.coord_meas _ ((cq_sym hr).diff.mono hb) ((cq_sym hr).inj.mono hb) (fun z hz => (cq_sym hr).up z (hb hz) (hle hz)) ((ct_lift hr).1.mono hb)
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (hCap (1/4))) := LQGMetric.standardBorelSpace_distOn _
  have : IsProbabilityMeasure (d2 k s).law := by
    have := N7_1F.isProb_word k ((d2 k s).word k 0 0)
    rwa [N42_1Fin.field_word hk.1 d2_valid] at this
  obtain ⟨E, hE, hEm, hEP⟩ := (wl_ae hk hS hA).exists_measurable_mem
  have key : ∀ᵐ y ∂(d2 k s).law.map (fun G => restrictField (hCap (1/4)) (shift G (s.θ * chi k))), ∃ G ∈ E, restrictField (hCap (1/4)) (shift G (s.θ * chi k)) = y :=
    AeFactor.ae_map_of_image (m1.comp hsm) hEm (mem_ae_iff.1 hE) fun G hG => ⟨G, hG, rfl⟩
  obtain ⟨B, hB, hBm, hBP⟩ := key.exists_measurable_mem
  have hB0 : ∀ᵐ g ∂w0.field k, restrictField (hCap (1/4)) g ∈ B := by
    rw [← d2_word (s := s) hk.1, ← tw_law d2_valid hk.1]
    have h1 : ∀ᵐ y ∂(d2 k s).law.map (fun G => restrictField (hCap (1/4)) (shift G (s.θ * chi k))), y ∈ B := hB
    rw [ae_map_iff (hsm.aemeasurable) (m1 hBm)]
    exact ae_of_ae_map (m1.comp hsm).aemeasurable h1
  set ρ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hρ
  have hρ0 : ∀ n, 0 < ρ n := fun n => by positivity
  set F : ℕ → HField → Fld (hCap (1/4)) := fun n => coordField (hCap (1/4)) (cq (ρ n)) (fun z => (ct (ρ n) z).im) (chi k) with hF
  have mF : ∀ n, Measurable (F n) := fun n => m2 _ (hρ0 n)
  set Z : ℕ → Set Word := fun n => {w | w.field k (F n ⁻¹' Bᶜ) = 0} with hZ
  have mZ : ∀ n, MeasurableSet (Z n) := fun n =>
    ((Measure.measurable_coe (mF n hBm.compl)).comp (N42_1Fin.measurable_wfield k)) (measurableSet_singleton 0)
  refine ⟨{q ∈ S | ∀ n, q.1 ∈ Z n → F n q.2.2 ∈ B}, ⟨?_, fun q hq => hS.2.1 q hq.1, fun w hw => ?_⟩, fun q hq => hq.1, fun r₀ hr₀ => ?_⟩
  · refine hS.1.inter ?_
    change MeasurableSet {q : Sample | ∀ n, q.1 ∈ Z n → F n q.2.2 ∈ B}
    rw [show {q : Sample | ∀ n, q.1 ∈ Z n → F n q.2.2 ∈ B} = ⋂ n, {q : Sample | q.1 ∈ Z n → F n q.2.2 ∈ B} by ext; simp]
    exact MeasurableSet.iInter fun n => (measurable_fst (mZ n)).himp (((mF n).comp (measurable_snd.comp measurable_snd)) hBm)
  · refine (hS.2.2 w hw).and (ae_all_iff.2 fun n => ?_)
    by_cases h : w ∈ Z n
    · have h1 : ∀ᵐ g ∂w.field k, F n g ∈ B := h
      rw [← N37_3.paired_snd hk.1 hw.1] at h1
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h1] with u hu _
      exact hu
    · exact Eventually.of_forall fun _ h1 => absurd h1 h
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr₀
    refine ⟨ρ n, ⟨hρ0 n, hn.le⟩, fun q hq hs => ?_⟩
    have h1 : q.1 ∈ Z n := near_ae hk.1 (hρ0 n) (hS.2.1 q hq.1) (fun s y hy => hn.le.trans (hs s y hy)) hB0
    obtain ⟨G, hG, e⟩ := hBP _ (hq.2 n h1)
    obtain ⟨b1, b2, b3, b4⟩ := hEP G hG
    exact ⟨G, b1, b2, b3, b4, e⟩

end IGBlueprint.Lib.N72_8Fin.Slr
