import IGBlueprint.Lib.N72_8FinSstDefs
import IGBlueprint.Lib.N72_7FinAbtFin
import IGBlueprint.Lib.N72_8FinLstExt
import IGBlueprint.Lib.N72_7FinAcnNea
import IGBlueprint.Lib.N72_7FinAbf
import IGBlueprint.Lib.N40_4FinFbs

/-!
# Node 72.8, `StartStage`: the held stages

`wlk_stage`: the walk with constant data is the path of the sample of the word `w0 p` in the field moved by `c0 p`. `fam_ae`: a countable family of held stages, one for each code
of a chart of `Near`, such that almost surely, for each chart, a stage of the family has the walk of some field `G` in a given full set as its path, and `G` is the passage field in the half disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Sst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T hK0 ae_all used72 marked_ordered marginal)
open IGBlueprint.Lib.N72_5Fin (passageField)
open IGBlueprint.Lib.N72_7Fin IGBlueprint.Lib.N72_7Fin.Abf IGBlueprint.Lib.N72_7Fin.Acn
open IGBlueprint.Lib.N69_3Fin (heldS)

variable {p : ConeProfile}

theorem shift_back {U : Window} (g : Fld U) (c : ℝ) : shift (shift g (-c)) c = g ∧ shift (shift g c) (-c) = g := by
  constructor <;> exact N25_2Pin.fld_ext fun φ => by rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring

/-- **The walk is the path of a sample.** -/
theorem wlk_stage (hp : Fit p) (hc : crit p.K < p.c) : ∀ᵐ g ∂(w0 p).field (dual p.K), wlk p (shift g (-c0 p)) = (sampleStage (dual p.K, w0 p, g)).path := by
  have hk := N47_2Fin.dual_flowing hp.1.1
  have h1 := first_chord hk (flat_valid p) lft_valid (flat_permits hp hc) (fun s => Eventually.of_forall fun z => read_gt hp hc rfl s) (w0_legal hp hc)
  have e : ((w0 p).field (dual p.K)).map (fun g => shift g (-c0 p)) = (flat p).law := by
    rw [show (w0 p).field (dual p.K) = _ from (tw_law (flat_valid p) hk.1).symm, Measure.map_map (shift_meas _) (shift_meas _)]
    refine Eq.trans (congrArg (fun f => Measure.map f _) (funext fun g => ?_)) Measure.map_id
    exact (shift_back g (c0 p)).2
  rw [← e] at h1
  filter_upwards [ae_of_ae_map (shift_meas _).aemeasurable h1, N40_4Fin.smp_graph hk (w0_ready hp hc)] with g a1 a2
  rw [a2]
  refine a1.1.trans ?_
  show graphPath _ (w0 p) (shift (shift g (-c0 p)) (c0 p)) = _
  rw [(shift_back g (c0 p)).1]

theorem cap_ne : Fact (points cap).Nonempty := ⟨Complex.I / 8, by
  have h : pt (Complex.I / 8) ∈ onSphere cap := by
    rw [cap_ball]
    exact ⟨⟨_, by rw [mem_ball_zero_iff, norm_div, Complex.norm_I]; norm_num, rfl⟩, _, by show 0 < (Complex.I / 8).im; simp, rfl⟩
  obtain ⟨z, hz, e⟩ := h
  exact OnePoint.coe_injective e ▸ hz⟩

/-- The left reading of the word is constant. -/
theorem w0_cum (hp : Fit p) (hc : crit p.K < p.c) {r : ℝ} (hr : 0 ≤ r) : (w0 p).cum .left r = (flat p).reading (dual p.K) Side.left.θ .left 0 := by
  have hk := (N47_2Fin.dual_flowing hp.1.1).1
  have hw : (w0 p).ordered := N5_2.word_ordered _ _ _ _
  obtain ⟨S, hS, hh⟩ := tw_heights (θ := Side.left.θ) hk (flat_valid p)
  have hfin : ((fun z : ℝ => Side.left.sign * z) ⁻¹' (S ∪ (w0 p).marks)).Finite := by
    refine (hS.union ?_).preimage fun a _ b _ e => mul_left_cancel₀ (N7_3Fin.sign_ne .left) e
    rw [← N7_1H.coe_marksF]; exact Finset.finite_toSet _
  obtain ⟨z, h1, h2, h3⟩ := ((N7_3Fin.cum_right_cont hw .left r).and ((N8_2Fin.ne_of_finite hfin r).and
    (show ∀ᶠ z in 𝓝[>] r, z ∈ Ioi r from self_mem_nhdsWithin))).exists
  have hz : 0 < z := hr.trans_lt h3
  have hray : Side.left.sign * z ∈ Side.left.ray := by
    show 0 < Side.left.sign * (Side.left.sign * z)
    rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hz
  have e1 := N42_1Fin.heights_cum (k := dual p.K) hw hray fun h => h2 (Or.inr h)
  have hab : |Side.left.sign * z| = z := by simp [Side.sign, abs_of_pos hz]
  have e2 : _ = (w0 p).heights (dual p.K) (Side.left.sign * z) := hh _ fun h => h2 (Or.inl h)
  rw [hab, h1, ← e2] at e1
  have hl := N17_1Fin.lam_pos hk
  unfold Steps.reading
  rw [show (flat p).value 0 = (flat p).value (Side.left.sign * z) from rfl, e1, ← mul_assoc, ← mul_assoc, N7_3Fin.sign_sq, one_mul, mul_div_cancel_left₀ _ hl.ne']
  ring

/-- The code of a chart. -/
abbrev Cde : Type := ℚ≥0 × ℚ × ℚ × ℤ × ℤ

/-- The field of a code in the half disc. -/
def hh (p : ConeProfile) (i : Cde) (x : DiskPair) : Fld cap :=
  if 0 < (i.2.2.1 : ℝ) ∧ (i.2.2.1 : ℝ) ≤ π then
    shift (pullAdd cap (ph (i.2.1 : ℝ) (i.2.2.1 : ℝ)) (ad p (i.2.1 : ℝ) (i.2.2.1 : ℝ) i.2.2.2.1 i.2.2.2.2) (-(x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) i.1 x.2))) (c0 p)
  else 0

theorem hh_meas (hp : Fit p) (i : Cde) : AEMeasurable (hh p i) (markedLaw p) := by
  unfold hh
  by_cases h : 0 < (i.2.2.1 : ℝ) ∧ (i.2.2.1 : ℝ) ≤ π
  swap
  · simp only [h, ite_false]; exact aemeasurable_const
  simp only [h, true_and, ite_true]
  obtain ⟨h0, hπ⟩ := h
  have hK := hK0 hp
  have hspec := N35_2Fin.diskK_spec p.K (-p.b) p.C hK
  obtain ⟨M, h⟩ := N35_2Fin.exists_data hspec (marked_ordered hp.1) ((ae_all used72 hp).mono fun r h => h.1.life)
  have hg := h.given _ (N21_2Fin.recordStop_const (i.1 : ℝ≥0))
  rw [marked_strength] at hg
  set y : ℝ := (i.2.1 : ℝ)
  set ρ : ℝ := (i.2.2.1 : ℝ)
  have hsH : points cap ⊆ H := cap_le
  have d1 : DifferentiableOn ℂ (ph y ρ) (points cap) := ph_diff.mono hsH
  have d2 : InjOn (ph y ρ) (points cap) := (ph_inj h0 hπ).mono hsH
  have d3 : MapsTo (ph y ρ) (points cap) (points dWin) := fun z hz => by rw [N46_1Noise.dpts]; exact ph_D h0 (hsH hz)
  have cmu : ContinuousOn mu (points cap) := mu_cont.mono fun z hz => le_of_lt (show 0 < z.im from hsH hz)
  have d4 : ContinuousOn (ad p y ρ i.2.2.2.1 i.2.2.2.2) (points cap) :=
    ((continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cmu)))).add
      (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cmu)))).sub (continuousOn_const.mul ((ta_lift h0).1.mono hsH))
  have mp : Measurable (pullAdd cap (ph y ρ) (ad p y ρ i.2.2.2.1 i.2.2.2.2) : DiskField → Fld cap) := N27_1Q8.meas_pull d1 d2 d3 d4
  have mn : Measurable fun g : DiskField => -g := N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg
  exact ((shift_meas (c0 p)).comp (mp.comp mn)).comp_aemeasurable (measurable_snd.comp_aemeasurable hg.2.1)

/-- **The family.** `A` is a full set for the constant data. -/
theorem fam_ae (hp : Fit p) (hc : crit p.K < p.c) {A : Set HField} (hA : ∀ᵐ G ∂(flat p).law, G ∈ A) :
    ∃ P : ℕ → Measure (DiskPair × HField), Fams p (w0 p) P ∧ ∀ Γ : ℕ → Set (DiskPair × HField), (∀ n, ∀ᵐ y ∂P n, y ∈ Γ n) → ∀ᵐ x ∂markedLaw p,
      ∀ (v : ℚ≥0) (y ρ : ℚ) (f : SphereMap) (a : ℂ → ℝ), (v : ℝ≥0) < T p x.1 → Near p x v y ρ f → Lift H (localCoord f) a →
        boundaryValue (passageField p x f a) (Ioo (-(1 / 2)) (1 / 2)) (beta p) → ∃ n g, (x, g) ∈ Γ n ∧ shift g (-c0 p) ∈ A ∧
          restrictField cap (shift g (-c0 p)) = restrictField cap (passageField p x f a) ∧ (heldS (dual p.K) (w0 p, 0) g).X.path = wlk p (shift g (-c0 p)) := by
  have hk := N47_2Fin.dual_flowing hp.1.1
  have := N72_4Fin.prob_marked hp
  have : Fact (points cap).Nonempty := cap_ne
  have : Fact (points hWin).Nonempty := ⟨cap_ne.out.mono cap_le⟩
  have hπ : Measurable (restrictField cap : HField → Fld cap) := N2_3R.measurable_restrictField cap_le
  obtain ⟨u, hu⟩ := exists_surjective_nat Cde
  choose P B h1 h2 h3 h4 h5 h6 h7 using fun n => Lst.exists_ext hk (w0_ready hp hc) cap hπ (hh_meas hp (u n))
  refine ⟨P, ⟨h1, h2, h4⟩, fun Γ hΓ => ?_⟩
  have e0 : (flat p).law.map (fun g => shift g (c0 p)) = (w0 p).field (dual p.K) := tw_law (flat_valid p) hk.1
  have k1 : ∀ᵐ g ∂(w0 p).field (dual p.K), shift g (-c0 p) ∈ A ∧ wlk p (shift g (-c0 p)) = (sampleStage (dual p.K, w0 p, g)).path := by
    refine Eventually.and ?_ (wlk_stage hp hc)
    rw [← e0]
    obtain ⟨A', hA', mA, hA0⟩ := (show ∃ A' ⊆ A, MeasurableSet A' ∧ (flat p).law A'ᶜ = 0 from
      ⟨(toMeasurable (flat p).law Aᶜ)ᶜ, compl_subset_comm.1 (subset_toMeasurable _ _), (measurableSet_toMeasurable _ _).compl, by
        rw [compl_compl, measure_toMeasurable]; exact hA⟩)
    have m1 : Measurable fun g : HField => shift g (-c0 p) := shift_meas _
    refine ((ae_map_iff (shift_meas _).aemeasurable (m1 mA)).2 ?_).mono fun g hg => hA' hg
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with g hg
    show shift (shift g (c0 p)) (-c0 p) ∈ A'
    rw [(shift_back g (c0 p)).2]; exact not_not.1 hg
  have k2 : ∀ n, ∀ᵐ y ∂P n, y ∈ Γ n ∧ shift y.2 (-c0 p) ∈ A ∧ wlk p (shift y.2 (-c0 p)) = (sampleStage (dual p.K, w0 p, y.2)).path := fun n =>
    (hΓ n).and (ae_of_ae_map measurable_snd.aemeasurable ((h3 n).ae_le k1))
  have k3 := ae_all_iff.2 fun n => h7 n _ (k2 n)
  have k4 : ∀ᵐ G ∂(flat p).law, G ∈ {G : HField | ∀ n, restrictField cap (shift G (c0 p)) ∉ B n} := by
    have := ae_all_iff.2 h6
    rw [← e0] at this
    exact ae_of_ae_map (shift_meas _).aemeasurable this
  have hg := ae_of_ae_map measurable_fst.aemeasurable (by rw [marginal hp]; exact ae_all used72 hp : ∀ᵐ r ∂(markedLaw p).map Prod.fst, N72_3Fin.Sol p r ∧ N72_3Fin.Sound p r)
  filter_upwards [k3, abvField p hp hc _ k4, hg] with x b1 b2 b3 v y ρ f a hv hN ha hb
  obtain ⟨G, hG, hGe⟩ := b2 v y ρ f a hv hN ha hb
  obtain ⟨n, m, e⟩ := field_id (hK0 hp) b3.2.gen hN (Near.le_pi hN) ha
  obtain ⟨j, hj⟩ := hu (v, y, ρ, n, m)
  have e1 : hh p (u j) x = shift (restrictField cap (passageField p x f a)) (c0 p) := by
    rw [hj, e]; exact ite_eq_left ⟨hN.pos, Near.le_pi hN⟩
  have e2 : hh p (u j) x ∉ B j := by
    rw [e1, ← hGe, ← N21_2Fin.restrict_shift cap_le]; exact hG j
  obtain ⟨g, ⟨c1, c2, c3⟩, c4⟩ := b1 j e2
  refine ⟨j, g, c1, c2, ?_, c3.symm⟩
  rw [N21_2Fin.restrict_shift cap_le, c4, e1, (shift_back _ (c0 p)).2]

end IGBlueprint.Lib.N72_8Fin.Sst
