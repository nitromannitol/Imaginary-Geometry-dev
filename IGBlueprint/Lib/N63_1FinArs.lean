import IGBlueprint.Lib.N63_1FinRea
import IGBlueprint.Lib.N17_3FinClock

/-!
# Node 63.1: the two arcs of the closing chord, for fixed depths

`arcStep`: the step `ArcStep`. The outward field of the law of the closing chord has step data (`bands_ae`, `read_ae`); the closing chord is
the path which `jointGraph` reads off the returned field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Cor (outS outS_valid)
open IGBlueprint (jointGraph)

variable {K : ℝ} {e : Side → ℝ}

/-- The closing chord read off the returned outward field. -/
theorem chd_ae (hK : narrow K) (he : Dep e) : ∀ᵐ g ∂(wd K e).field K,
    jointGraph ((K, (outS K (wd K e)).innerWord K), g) = chd K e g := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h1 := (N47_2Fin.Wal.jointGraph_spec.2 K _ hK0 (wd_ordered (K := K) he)).2
  have h2 := (N47_2Fin.Wal.jointGraph_spec.2 K _ hK0 (inner_legal' hK he).1).2
  rw [N47_2Fin.Wal.inner_eq, show (N19_1Cor.retS K (outS K (wd K e))).word K 0 0 = N19_1Cor.outW K (wd K e) from rfl,
    N33_1FinBd.pair_out hK0 (wd_ordered he)] at h2
  rw [← N37_3.paired_snd hK0 (wd_ordered (K := K) he)]
  refine (ae_map_iff measurable_snd.aemeasurable ?_).2 ?_
  · have h3 : Measurable fun g : HField => jointGraph ((K, (outS K (wd K e)).innerWord K), g) :=
      N47_2Fin.Wal.jointGraph_spec.1.comp (measurable_const.prodMk measurable_id)
    have h4 : Measurable fun g : HField => jointGraph ((K, wd K e), g) :=
      N47_2Fin.Wal.jointGraph_spec.1.comp (measurable_const.prodMk measurable_id)
    exact measurableSet_eq_fun h3 h4
  · filter_upwards [h1, h2] with p h3 h4
    rw [N47_2Fin.Wal.inner_eq]
    exact h4.trans h3.symm

theorem ends_not {c : Curve} (hc : c.Simple) : c.start ∉ c.openTrace ∧ c.finish ∉ c.openTrace := by
  constructor
  · rintro ⟨t, ht, h⟩
    exact ht.1.ne' (hc ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ h)
  · rintro ⟨t, ht, h⟩
    exact ht.2.ne (hc ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ h)

/-- The order of the visits of the translated arc to its own fresh shore. -/
theorem moved_order {B : Curve} {s : Side} (hB : ArcOK e s B) (hs : (B.map (translate (pos e s))).Simple) {t p x y : ℝ}
    (ht : t ∈ unitInterval) (hp : p ∈ unitInterval) (hpt : p < t) (h1 : (B.map (translate (pos e s))).run t = realPt x)
    (h2 : (B.map (translate (pos e s))).run p = realPt y) (hx : s.sign * pos e s < s.sign * x) (hy : s.sign * pos e s < s.sign * y) :
    s.sign * y < s.sign * x := by
  obtain ⟨φ, hφ⟩ : ∃ φ, N17_3Fin.Clocked (B.map (translate (pos e s))) (translate (pos e s) ∘ B.run) φ :=
    N17_3Fin.clocked_fun ((N5_2.continuous_translate _).comp (N17_2Window.continuous_run _)).continuousOn
  obtain ⟨u, hu, rfl⟩ := hφ.surj ht
  obtain ⟨v, hv, rfl⟩ := hφ.surj hp
  have huv : v ≤ u := by
    by_contra hn
    push Not at hn
    exact absurd (hφ.mono hu hv hn.le) (not_le.2 hpt)
  have hun : ∀ z : ℝ, translate (pos e s) (realPt (z - pos e s)) = realPt z := fun z => by
    rw [N7_3Fin.translate_realPt, sub_add_cancel]
  have k1 : B.run u = realPt (x - pos e s) := N27_3Fin.translate_inj _ (((hφ.run u hu).symm.trans h1).trans (hun x).symm)
  have k2 : B.run v = realPt (y - pos e s) := N27_3Fin.translate_inj _ (((hφ.run v hv).symm.trans h2).trans (hun y).symm)
  have rx : x - pos e s ∈ s.ray := by show 0 < s.sign * _; rw [mul_sub]; linarith
  have ry : y - pos e s ∈ s.ray := by show 0 < s.sign * _; rw [mul_sub]; linarith
  have h3 := hB.inc s v hv u hu huv _ ry _ rx k2 k1
  rw [N42_1Fin.abs_ray rx, N42_1Fin.abs_ray ry, mul_sub, mul_sub] at h3
  refine lt_of_le_of_ne (by linarith) fun h4 => ?_
  have h5 : x = y := ((sign_ne' s).1 h4).symm
  rw [← h5] at h2
  exact hpt.ne (hs hp ht (h2.trans h1.symm))

/-- **The step `ArcStep`.** -/
theorem arcStep : ArcStep := fun K e hK he => by
  have hlaw := N47_2Fin.Pie.out_law K (wd K e)
  rw [← N47_2Fin.outS_eq] at hlaw
  have h1 := bands_ae hK he
  have h2 := read_ae hK he
  rw [← hlaw.2] at h1 h2
  filter_upwards [ae_of_ae_map hlaw.1 h1, ae_of_ae_map hlaw.1 h2, chd_ae hK he] with g hg hr hc
  obtain ⟨hf, hA⟩ := hg
  rw [N42_3Fin.signedIn_eq, show QuantumZipper.chiC (dual K) = chi (dual K) from rfl, N47_2Fin.ret_out, hc] at hf
  have hf' : frontierOrder (outer K e g .left) (outer K e g .right) ((chd K e g).map exchange) := hf
  have hA' : ∀ s, ft e s ≠ pole → ∃ B, arc K e g s = B.map (translate (pos e s)) ∧ ArcOK e s B := hA
  have hsim : ∀ s, ft e s ≠ pole → (arc K e g s).Simple := fun s hs => by
    obtain ⟨B, h3, h4⟩ := hA' s hs
    rw [h3]; exact (moved_good h4.good _).1
  have hst : ∀ s, (arc K e g s).start = ft e s := fun s => by
    by_cases hs : ft e s = pole
    · unfold arc; rw [ite_eq_right (not_not.2 hs), hs]; exact N42_1Fin.start_const _
    · obtain ⟨B, h3, h4⟩ := hA' s hs
      rw [h3, (moved_good h4.good _).2.1, ft_eq hs]
  have hfi : ∀ s, (arc K e g s).finish = pole := fun s => by
    by_cases hs : ft e s = pole
    · unfold arc; rw [ite_eq_right (not_not.2 hs)]; exact N42_1Fin.finish_const _
    · obtain ⟨B, h3, h4⟩ := hA' s hs
      rw [h3, (moved_good h4.good _).2.2.1]
  have hmi : ∀ s, ft e s ≠ pole → ft e s.opp ≠ pole → ∀ x : ℝ, s.opp.sign * pos e s.opp ≤ s.opp.sign * x → realPt x ∉ (arc K e g s).trace := by
    intro s hs hs' x hx hxA
    obtain ⟨B, h3, h4⟩ := hA' s hs
    rw [h3, (moved_good h4.good _).2.2.2] at hxA
    obtain ⟨z, hz, hzx⟩ := hxA
    have h5 : z = realPt (x - pos e s) := N27_3Fin.translate_inj _ (hzx.trans (by rw [N7_3Fin.translate_realPt, sub_add_cancel]))
    exact h4.miss hs' x hx (h5 ▸ hz)
  have hopen : ∀ s, (arc K e g s).openTrace ⊆ (arc K e g s).trace := fun s => image_mono Ioo_subset_Icc_self
  refine ⟨hf', hst, hfi, fun s hs => ?_, hsim, fun s hs => ?_, fun s hs s' => ?_, fun s hs s' => ?_, hr⟩
  · refine ⟨_, N15_8Fin.start_mem _, _, N15_8Fin.finish_mem _, ?_⟩
    rw [hst, hfi]; exact hs
  · have h3 : (outer K e g s).trace ⊆ closure half := by
      cases s
      · exact hf'.2.2.1.2.2
      · exact hf'.2.2.2.1.2.2
    refine Subset.trans ?_ h3
    unfold outer
    have h5 : (olS e s).finish = (arc K e g s).start := by
      rw [hst]; unfold olS; rw [ft_eq hs]; exact (old_facts (pos_ray he hs)).2.2.1
    rw [N7_3Fin.trace_join h5]
    exact subset_union_right
  · by_cases h3 : s' = s
    · rw [h3, ← hst s]; exact (ends_not (hsim s hs)).1
    · have h4 : s' = s.opp := by cases s <;> cases s' <;> simp_all [Side.opp]
      rw [h4]
      by_cases h5 : ft e s.opp = pole
      · rw [h5, ← hfi s]; exact (ends_not (hsim s hs)).2
      · rw [ft_eq h5]; exact fun h6 => hmi s hs h5 _ le_rfl (hopen s h6)
  · intro t ht x hx hxf p hp y hy hyf
    obtain ⟨f1, f2⟩ := fr_mem he hxf
    obtain ⟨-, f3⟩ := fr_mem he hyf
    by_cases h3 : s' = s
    · subst h3
      obtain ⟨B, h4, h5⟩ := hA' s' hs
      rw [h4] at hx hy
      exact moved_order h5 (h4 ▸ hsim s' hs) ⟨ht.1.le, ht.2.le⟩ ⟨hp.1, hp.2.le.trans ht.2.le⟩ hp.2 hx hy f2 f3
    · have h4 : s' = s.opp := by cases s <;> cases s' <;> simp_all [Side.opp]
      rw [h4] at f1 f2
      exact absurd (show realPt x ∈ (arc K e g s).trace from ⟨t, ⟨ht.1.le, ht.2.le⟩, hx⟩) (hmi s hs f1 x f2.le)

end IGBlueprint.Lib.N63_1Fin
