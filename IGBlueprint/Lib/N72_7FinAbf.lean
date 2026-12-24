import IGBlueprint.Lib.N72_7FinAbfLaw
import IGBlueprint.Lib.N72_7FinAbfId
import IGBlueprint.Lib.N72_7FinAbfNul
import IGBlueprint.Lib.N72_4FinCod

/-!
# Node 72.7, `AbvField`

`abvField`: the passage field in the chart of a small half disc about a free arc extends to a field in a given full set of the constant data. The conditional law of the
field in the domain at a rational time (`fibre`), its law near the free arc (`law_flat`), the identity in the chart (`field_id`) and one null set for all constants
(`exists_null`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T hK0 marked_ordered ae_all used72 marginal)

namespace Abf

theorem flat_law (p : ConeProfile) : (flat p).law = gffLaw hWin fun _ => beta p := by
  have h : InteractingSLE.IsBoundedHarmonicExtension (fun _ : ℝ => beta p) (∅ : Set ℝ) fun _ => beta p :=
    ⟨fun _ _ => InnerProductSpace.harmonicAt_const _, ⟨|beta p|, fun _ _ => le_rfl⟩, fun _ _ => tendsto_const_nhds⟩
  have hv : (flat p).valid := fun _ _ => Eventually.of_forall fun _ => rfl
  exact N15_6.gffLaw_congr fun _ hx => N5_3Fin.ext_unique (Finset.finite_toSet _) finite_empty (N25_6Fin.mean_spec hv) h finite_empty (fun _ _ => rfl) hx

theorem marked_strength (p : ConeProfile) : (markedWord p).strength p.K = p.circular.strength p.K := by
  unfold CircleWord.strength
  rw [N72_3Fin.total_marked, N72_2Fin.Fo.circ_total]

theorem cut_strength (r : Radial) (a : CircleWord) (v : ℝ≥0) (q : ℝ) : (r.atCut a v).strength q = a.strength q := by
  have h : (r.atCut a v).total = a.total :=
    (Fintype.sum_equiv (N21_1Pair.cutLabel r a v) _ _ fun i => (N21_1Pair.cutLabel_ρ r a v i).symm).symm
  unfold CircleWord.strength
  rw [h]

theorem Near.free {p : ConeProfile} {x : DiskPair} {v : ℝ≥0} {y ρ : ℝ} {f : SphereMap} (h : Near p x v y ρ f) : Free (x.1.atCut (markedWord p) v) y ρ := by
  refine fun θ hθ => ⟨h.tip θ (Ioo_subset_Icc_self hθ), fun i => ?_⟩
  obtain ⟨j, rfl⟩ := (N21_1Pair.cutLabel x.1 (markedWord p) v).surjective i
  rw [N21_1Pair.cutLabel_v]
  exact h.mark θ (Ioo_subset_Icc_self hθ) j

/-- The arc is not the whole circle. -/
theorem Near.le_pi {p : ConeProfile} {x : DiskPair} {v : ℝ≥0} {y ρ : ℝ} {f : SphereMap} (h : Near p x v y ρ f) : ρ ≤ π := by
  by_contra hρ
  have h1 := toIcoMod_mem_Ico Real.two_pi_pos (y - ρ) (x.1.W v)
  refine h.tip (toIcoMod Real.two_pi_pos (y - ρ) (x.1.W v)) ⟨h1.1, by linarith [h1.2, not_le.1 hρ]⟩ ?_
  unfold cis toIcoMod
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-toIcoDiv Real.two_pi_pos (y - ρ) (x.1.W v), ?_⟩
  rw [zsmul_eq_mul]; push_cast; ring

/-- **The fibre at a fixed time.** -/
theorem fibre {p : ConeProfile} (hp : Fit p) {N : Set (Fld cap)} (hN : MeasurableSet N) (hN0 : ∀ c₀ : ℝ, (gffLaw hWin fun _ => c₀).map (restrictField cap) N = 0)
    (v : ℝ≥0) (y ρ : ℝ) (n m : ℤ) : ∀ᵐ x ∂markedLaw p, Free (x.1.atCut (markedWord p) v) y ρ → 0 < ρ → ρ ≤ π →
      pullAdd cap (ph y ρ) (ad p y ρ n m) (-(x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2)) ∉ N := by
  by_cases hρ : 0 < ρ ∧ ρ ≤ π
  swap
  · exact Eventually.of_forall fun x _ h1 h2 => absurd ⟨h1, h2⟩ hρ
  obtain ⟨h0, hπ⟩ := hρ
  have hK := hK0 hp
  have hspec := N35_2Fin.diskK_spec p.K (-p.b) p.C hK
  have hw := ae_of_ae_map measurable_fst.aemeasurable (by rw [marginal hp]; exact ae_all used72 hp : ∀ᵐ r ∂(markedLaw p).map Prod.fst, N72_3Fin.Sol p r ∧ N72_3Fin.Sound p r)
  have hk : ¬ (markedWord p).killed := fun hk => by
    have := N72_3Fin.prob_rad hp
    obtain ⟨r, h2, h3⟩ := ((ae_all used72 hp).and (N21_1Pair.ae_radial_valid_all (μ := -p.b / Real.sqrt p.K) hK (marked_ordered hp.1))).exists
    have := h3.2.2 hk
    rw [h2.1.life] at this
    exact ENNReal.top_ne_zero this
  have ho := ae_of_ae_map measurable_fst.aemeasurable (by rw [marginal hp]; exact N21_1Parts.ae_live_cut hK (marked_ordered hp.1) hk :
    ∀ᵐ r ∂(markedLaw p).map Prod.fst, ∀ t : ℝ≥0, (t : ℝ≥0∞) < r.life → (r.atCut (markedWord p) t).ordered ∧ ¬(r.atCut (markedWord p) t).killed)
  obtain ⟨M, h⟩ := N35_2Fin.exists_data hspec (marked_ordered hp.1) ((ae_all used72 hp).mono fun r h => h.1.life)
  have hg := h.given _ (N21_2Fin.recordStop_const v)
  rw [marked_strength] at hg
  have hsH : points cap ⊆ H := cap_le
  have d1 : DifferentiableOn ℂ (ph y ρ) (points cap) := ph_diff.mono hsH
  have d2 : InjOn (ph y ρ) (points cap) := (ph_inj h0 hπ).mono hsH
  have d3 : MapsTo (ph y ρ) (points cap) (points dWin) := fun z hz => by rw [N46_1Noise.dpts]; exact ph_D h0 (hsH hz)
  have cmu : ContinuousOn mu (points cap) := mu_cont.mono fun z hz => le_of_lt (show 0 < z.im from hsH hz)
  have d4 : ContinuousOn (ad p y ρ n m) (points cap) :=
    ((continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cmu)))).add
      (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cmu)))).sub (continuousOn_const.mul ((ta_lift h0).1.mono hsH))
  have mp : Measurable (pullAdd cap (ph y ρ) (ad p y ρ n m) : DiskField → Fld cap) := N27_1Q8.meas_pull d1 d2 d3 d4
  have mn : Measurable fun g : DiskField => -g := N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg
  have hE : MeasurableSet ((fun g : DiskField => pullAdd cap (ph y ρ) (ad p y ρ n m) (-g)) ⁻¹' N) := (mp.comp mn) hN
  filter_upwards [miss hg (measurable_snd hE), hw, ho] with x hx hs hox hf _ _
  refine hx ?_
  have hc := (hox v (by rw [hs.1.life]; exact ENNReal.coe_lt_top)).1
  set c := x.1.atCut (markedWord p) v with hcdef
  show diskK p.K (-p.b) p.C c (Prod.snd ⁻¹' _) = 0
  rw [← Measure.map_apply measurable_snd hE, (hspec.2 _ hc).1.2]
  obtain ⟨c₀, h1⟩ := law_flat (q := p.K) (C := p.C) (k := dual p.K) hf h0 hπ
    (period (dual p.K) / 2 - p.circular.strength p.K * (y + 2 * π * n) - chi (dual p.K) * (2 * π * m)) (-p.circular.strength p.K) (-p.b)
    (by rw [hcdef, cut_strength, marked_strength, N72_5Fin.chi_dual' hK]; ring)
  have h2 : (gffLaw dWin fun ζ => -c.harmonic p.K p.C ζ).map (pullAdd cap (ph y ρ) (ad p y ρ n m)) N = 0 := h1 (hN0 c₀)
  have e : (gffLaw dWin (c.harmonic p.K p.C)).map (fun g : DiskField => -g) = gffLaw dWin fun ζ => -c.harmonic p.K p.C ζ :=
    N34_5FinDsk.neg_law N21_1Pair.diskWin_admissible (N72_4Fin.Pex.harm_cont _ _ _)
  rw [← e, Measure.map_map mp mn, Measure.map_apply (mp.comp mn) hN] at h2
  exact h2

end Abf

open Abf in
/-- **The field near a free arc.** -/
theorem abvField : AbvField := by
  intro p hp _ A hA
  rw [flat_law] at hA
  obtain ⟨N, hN, hN0, hNA⟩ := exists_null hA
  have hg := ae_of_ae_map measurable_fst.aemeasurable (by rw [marginal hp]; exact ae_all used72 hp : ∀ᵐ r ∂(markedLaw p).map Prod.fst, N72_3Fin.Sol p r ∧ N72_3Fin.Sound p r)
  have hf : ∀ᵐ x ∂markedLaw p, ∀ (v : ℚ≥0) (y ρ : ℚ) (n m : ℤ), Free (x.1.atCut (markedWord p) v) y ρ → 0 < (ρ : ℝ) → (ρ : ℝ) ≤ π →
      pullAdd cap (ph y ρ) (ad p y ρ n m) (-(x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2)) ∉ N := by
    simp only [ae_all_iff]
    exact fun v y ρ n m => fibre hp hN hN0 v y ρ n m
  filter_upwards [hg, hf] with x h1 h2 v y ρ f a _ hn ha hb
  obtain ⟨n, m, e⟩ := field_id (hK0 hp) h1.2.gen hn (Near.le_pi hn) ha
  refine hNA _ hb ?_
  rw [e]
  exact h2 v y ρ n m (Near.free hn) hn.pos (Near.le_pi hn)

end IGBlueprint.Lib.N72_7Fin
