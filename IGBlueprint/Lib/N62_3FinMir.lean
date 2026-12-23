import IGBlueprint.Lib.N62_3FinChr
import IGBlueprint.Lib.N63_6FinTpj
import IGBlueprint.Lib.N63_7FinTwn

/-!
# Node 62.3: the mirrored arrival

`hydro_flip`: the field in the slit of the mirrored curve is the mirrored field of the slit. `mark_mir` (deterministic): if the second arrival has
the mirrored stem and the mirrored field plus a constant `d`, a mark `n` of the first gives the mark `n'` of the second when the heights match.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N62_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_3Fin (flip flip_apply mir mir_apply int_mir test_ext sigma_H sigma_sigma)
open IGBlueprint.Lib.N59_2Fin (HydroAt hf conf_at)
open IGBlueprint.Lib.N42_1Fin (Conf)

variable {A : Curve}

theorem Hp.conf (h : Hp A) : Conf (hf A) :=
  ⟨(conf_at h.hy).1, (conf_at h.hy).2.2.1, fun _ hw => ((conf_at h.hy).2.1 hw).1⟩

theorem Hp.arg_cont (h : Hp A) : ContinuousOn A.hydroArg H := by
  have h1 : ContinuousOn (fun w => (N29_4Fin.Lf A.halfCut 1 w).im) (QuantumZipper.H \ N29_4Fin.Kf A.halfCut 1) :=
    Complex.continuous_im.comp_continuousOn (N59_2Fin.canon_at h.hy).1.1.continuousOn
  refine ((h1.comp (conf_at h.hy).1.continuousOn (conf_at h.hy).2.mapsTo).neg).congr fun w hw => ?_
  exact congrArg Neg.neg (N59_2Fin.argDeriv_eq_at h.hy ((conf_at h.hy).2.mapsTo hw))

theorem field_eq (A : Curve) (k : ℝ) (g : HField) : A.hydroField k g = pullAdd hWin (hf A) (fun z => -chi k * A.hydroArg z) g := rfl

/-- **The field in the slit of the mirrored curve.** -/
theorem hydro_flip (h : Hp A) (k : ℝ) (g : HField) : (A.map mirror).hydroField k (flip g) = flip (A.hydroField k g) := by
  have h' := mir_hp h
  have c1 : ContinuousOn (fun z => -chi k * A.hydroArg z) H := continuousOn_const.mul h.arg_cont
  have c2 : ContinuousOn (fun z => -chi k * (A.map mirror).hydroArg z) H := continuousOn_const.mul h'.arg_cont
  refine ContinuousLinearMap.ext fun φ => ?_
  have hpush : h.conf.push (mir φ) = mir (h'.conf.push φ) := test_ext fun u => by
    rw [h.conf.push_int, int_mir, int_mir, h'.conf.push_int]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show u (hf A (-star z)) * φ z = u (-star (hf (A.map mirror) z)) * φ z
    by_cases hz : z ∈ H
    · rw [mir_coord h hz]
      congr 2
      rw [star_neg, star_star, neg_neg]
    · rw [show φ z = 0 from φ.zero_on_compl hz, mul_zero, mul_zero]
  refine (h'.conf.pull c2 (flip g) φ).trans (Eq.trans ?_ (flip_apply (A.hydroField k g) φ).symm)
  refine (congrArg (· + _) (flip_apply g _)).trans ((congrArg Neg.neg (h.conf.pull c1 g (mir φ))).trans ?_).symm
  rw [hpush, int_mir, neg_add]
  congr 1
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show -(-chi k * A.hydroArg (-star z) * φ z) = -chi k * (A.map mirror).hydroArg z * φ z
  by_cases hz : z ∈ H
  · rw [mir_arg h hz]; ring
  · rw [show φ z = 0 from φ.zero_on_compl hz, mul_zero, mul_zero, neg_zero]

/-- What is needed of a landed arrival. -/
theorem hp_of {a : Arrival} (hz : a.z ∈ H) (hr : a.landed) (hh : a.stem.halfCut.hydro 1 (a.stem.halfCut.cap 1) a.stem.hydroChart) : Hp a.stem := by
  obtain ⟨h1, h2, h3⟩ := hr
  refine ⟨?_, N63_7Fin.hydro_of hz h1.2.2.1 h2 h3 hh⟩
  rintro _ ⟨s, hs, rfl⟩
  have key : ∀ w ∈ half, w ∈ closure half \ {pole} := fun w hw => by
    refine ⟨subset_closure hw, ?_⟩
    obtain ⟨v, -, rfl⟩ := hw
    exact OnePoint.coe_ne_infty v
  rcases hs.1.eq_or_lt with h4 | h4
  · rw [← h4, show a.stem.run 0 = pt a.z from h1.2.2.1]; exact key _ ⟨a.z, hz, rfl⟩
  rcases hs.2.eq_or_lt with h5 | h5
  · rw [h5, show a.stem.run 1 = realPt a.x from h3]
    exact ⟨N59_2Fin.pt_mem_closure (by simp), OnePoint.coe_ne_infty _⟩
  · exact key _ (h2 ⟨s, ⟨h4, h5⟩, rfl⟩)

theorem neg_lt' (b : ℝ) : BijOn (fun v : ℝ => -v) (Iio (-b)) (Ioi b) :=
  ⟨fun v (hv : v < -b) => by show b < -v; linarith, neg_injective.injOn, fun v (hv : b < v) => ⟨-v, by show -v < -b; linarith, neg_neg v⟩⟩

theorem neg_gt' (b : ℝ) : BijOn (fun v : ℝ => -v) (Ioi (-b)) (Iio b) :=
  ⟨fun v (hv : -b < v) => by show -v < b; linarith, neg_injective.injOn, fun v (hv : v < b) => ⟨-v, by show -b < -v; linarith, neg_neg v⟩⟩

theorem neg_lt (b : ℝ) : BijOn (fun v : ℝ => -v) (Iio b) (Ioi (-b)) := by have := neg_lt' (-b); rwa [neg_neg] at this

theorem neg_gt (b : ℝ) : BijOn (fun v : ℝ => -v) (Ioi b) (Iio (-b)) := by have := neg_gt' (-b); rwa [neg_neg] at this

section Pair

variable {a a' : Arrival} (hz : a.z ∈ H) (hs : a'.stem = a.stem.map mirror)
include hz hs

theorem corners_mir (hr : a.landed) (hx : a'.x = -a.x) {l r : ℝ} (hc : a.atCorners l r) : a'.atCorners (-r) (-l) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  have hp := hp_of hz hr h2
  have hv : ∀ v : ℝ, (value (a'.stem.hydroChart (realPt v))).re = -(value (a.stem.hydroChart (realPt (-v)))).re := fun v => by
    rw [hs, mir_real hp, N44_2Fin.value_mirror]
  refine ⟨neg_lt_neg h1, ?_, ?_, ?_, ?_⟩
  · rw [hs]
    have h6 := (mir_hp hp).hy
    have h7 := h6.hydro
    rw [← h6.ext] at h7
    exact h7
  · ext v
    have h6 := Set.ext_iff.1 h3 (-v)
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at h6 ⊢
    rw [hs, mir_real hp, hx, show realPt (-a.x) = mirror (realPt a.x) from (N43_3Fin.mirror_realPt _).symm,
      N43_3Fin.Mir.mirror_inj.eq_iff, h6]
    constructor
    · rintro (h7 | h7)
      · right; linarith
      · left; linarith
    · rintro (h7 | h7)
      · right; linarith
      · left; linarith
  · rw [hx]
    exact ((neg_gt a.x).comp (h5.comp (neg_lt' r))).congr fun v _ => (hv v).symm
  · rw [hx]
    exact ((neg_lt a.x).comp (h4.comp (neg_gt' l))).congr fun v _ => (hv v).symm

end Pair

theorem corners_unique {a : Arrival} {l r l' r' : ℝ} (h : a.atCorners l r) (h' : a.atCorners l' r') : l = l' ∧ r = r' := by
  have h1 : ({l, r} : Set ℝ) = {l', r'} := h.2.2.1.symm.trans h'.2.2.1
  have h2 := h.1
  have h3 := h'.1
  have a1 : l ∈ ({l', r'} : Set ℝ) := h1 ▸ (.inl rfl)
  have a2 : r ∈ ({l', r'} : Set ℝ) := h1 ▸ (.inr rfl)
  rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
  · exact absurd (a1.trans a2.symm) h2.ne
  · exact ⟨a1, a2⟩
  · have a1 : l = r' := a1
    have a2 : r = l' := a2
    linarith
  · exact absurd ((show l = r' from a1).trans (show r = r' from a2).symm) h2.ne

/-- **The mark of the mirrored arrival.** -/
theorem mark_mir {a a' : Arrival} {d : ℝ} {n n' : ℤ} (hz : a.z ∈ H) (hs : a'.stem = a.stem.map mirror) (hk : a'.k = a.k)
    (hf' : a'.angleField = shift (flip a.angleField) d) (hx : a'.x = -a.x) (hr : a'.regularHit) (hc : a'.c = d - a.c)
    (ha : ∀ s : Side, arriveHeight a.k n' s = d - arriveHeight a.k n s.opp) (hm : a.marked n) : a'.marked n' := by
  obtain ⟨h1, h2, ε, hε, hε', h3⟩ := hm
  have hp := hp_of hz h1.1 h2.2.1
  have h4 := corners_mir hz hs h1.1 hx h2
  have h5 : a'.atCorners a'.corners.1 a'.corners.2 :=
    Classical.epsilon_spec (p := fun p : ℝ × ℝ => a'.atCorners p.1 p.2) ⟨(_, _), h4⟩
  obtain ⟨e1, e2⟩ := corners_unique h5 h4
  have hport : ∀ s : Side, a'.port s = -a.port s.opp := fun s => by
    cases s
    · exact e1
    · exact e2
  have hu : a'.unzipped = shift (flip a.unzipped) d := by
    unfold Arrival.unzipped
    rw [hf', hs, hk, N63_7Fin.hydro_shift (mir_hp hp).hy, hydro_flip hp]
  refine ⟨hr, h5, ε, hε, by rw [e1, e2]; linarith, fun s => ?_⟩
  obtain ⟨b1, b2⟩ := h3 s.opp
  have hsg : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
  dsimp only at b1 b2 ⊢
  rw [hu, hc, hk, ha s, hport]
  constructor
  · rw [show d - a.c = -a.c + d by ring]
    refine N62_8Fin.bv_shift (N63_6Fin.bv_flip (fun x (hx : s.sign * (x - -a.port s.opp) ∈ Ioo 0 ε) => ?_) b1)
    show s.opp.sign * (-x - a.port s.opp) ∈ Ioo 0 ε
    rw [hsg]; convert hx using 1; ring
  · rw [show d - arriveHeight a.k n s.opp = -arriveHeight a.k n s.opp + d by ring]
    refine N62_8Fin.bv_shift (N63_6Fin.bv_flip (fun x (hx : s.sign * (-a.port s.opp - x) ∈ Ioo 0 ε) => ?_) b2)
    show s.opp.sign * (a.port s.opp - -x) ∈ Ioo 0 ε
    rw [hsg]; convert hx using 1; ring

end IGBlueprint.Lib.N62_3Fin
