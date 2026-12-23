import IGBlueprint.Lib.N65_4FinMe3
import IGBlueprint.Lib.N65_3FinArr
import IGBlueprint.Lib.N66_3FinUsdTrf
import IGBlueprint.Lib.N63_6FinCut
import IGBlueprint.Lib.N62_5FinRec
import IGBlueprint.Lib.N64_6FinBir

/-!
# Node 65.4, `MeasStep`: the banks are measurable

`oldOut d s`: the image of the bank `s` behind the joint. It starts at `spot d s` and does not come back (`old_off`); behind each ball round this point it is the
end of the bank of a comparison shortly before the fusion (`old_late`). So it is a limit of measurable curves (`old_meas`). With the new part this gives `measStep_of`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Candidate (represents)
open IGBlueprint.Lib.N64_6Fin (outB)
open IGBlueprint.Lib.N65_3Fin (rest rest_old end_end rest_ends spotOf fits joint_time col)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local notation "I" => unitInterval

variable {d : Fusion}

/-- The image of the bank behind the joint, and its first point. -/
def oldOut (d : Fusion) (s : Side) : Curve := (rest d ((Fusion.side d).orient s)).map (coverOut d.u)
def spot (d : Fusion) (s : Side) : Sph := coverOut d.u (spotOf d ((Fusion.side d).orient s))

/-- The facts used here. -/
structure Facts (d : Fusion) : Prop where
  pos : d.u ∈ H
  glue : glue d
  rooted : Rooted d
  inner : (Fusion.past d).finish ∈ half
  good : N65_2Fin.Good d
  good' : N60_4Fin.Good d
  birth : rMinus d ∉ (oppBank d).trace
  dense : ∀ a < Fusion.time d, ∃ r ∈ Ioo a (Fusion.time d), ∃ c ∈ radialComparisons d.K d.w d.u, represents c d.K d.w d.u d.g r ∧ N60_3Fin.Late d c r

namespace Facts

variable (h : Facts d)
include h

/-- The clock of the image. -/
theorem pic (e : Side) : ∃ φ, N67_1Fin.Pic (coverOut d.u) (rest d e) φ ∧ StrictMonoOn φ (Icc 0 1) := by
  have h0 := (rest_ends h.glue e).2
  refine cover_pic h.pos (fits h.pos h.glue h.rooted e).simple (fun r hr hz => h0 ⟨r, ⟨hr.1.le, hr.2⟩, hz⟩) fun x hx => ?_
  exact (N59_2Fin.continuousAt_coverOut h.pos fun e' => h0 (e' ▸ hx)).continuousWithinAt

theorem plus : coverIn d.u (rPlus d) = (Fusion.past d).finish := by
  obtain ⟨hT, hE, -, hC⟩ := h.glue.2.2.1.1
  rw [← hT.2.1]
  exact ((N7_4Fin.map_facts' (hC.mono (N47_2Fin.trace_closed (N47_2Fin.pre_of_ordered hE.1)))).2.1).symm

theorem spot_eq (s : Side) : spot d s = exchange (if (Fusion.side d).orient s = .right then N65_2Fin.intrinsicMap d (foot d) else (Fusion.past d).finish) := by
  show exchange (coverIn d.u (spotOf d ((Fusion.side d).orient s))) = _
  congr 1
  cases (Fusion.side d).orient s with
  | left => exact h.plus.trans (ite_eq_right (by simp)).symm
  | right =>
    refine Eq.trans ?_ (ite_eq_left rfl).symm
    exact (N65_3Fin.emb h.glue).2.2.2.2.2.2.2.2 (N63_6Fin.toRight_cl _ (frontier_subset_closure (N65_3Fin.foot_front h.glue)))

/-- **The bank behind the joint does not come back below its first point.** -/
theorem off (e : Side) {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) : coverOut d.u ((rest d e).run v) ≠ coverOut d.u (spotOf d e) := fun he => by
  have hf := fits h.pos h.glue h.rooted e
  have hvI : v ∈ I := ⟨hv.1.le, hv.2⟩
  have hne : (rest d e).run v ≠ (rest d e).run 0 := fun e' => hv.1.ne' (hf.simple hvI ⟨le_rfl, zero_le_one⟩ e')
  have hst : (rest d e).run 0 = spotOf d e := hf.start
  cases e with
  | left =>
    obtain ⟨hT, hE, -, hC⟩ := h.glue.2.2.1.1
    have hp := N47_2Fin.pre_of_ordered hE.1
    have hx : (rest d .left).run v ∈ (oldBanks d (Fusion.side d).opp).trace := ⟨v, hvI, rfl⟩
    have hb : (oldBanks d (Fusion.side d).opp).trace ⊆ BankPair.rim (oldBanks d) := by
      cases (Fusion.side d).opp; exacts [subset_union_left, subset_union_right]
    obtain ⟨t, ht, e1⟩ := N47_2Fin.rim_trace hp (hb hx)
    have e2 := h.plus
    have e3 : coverIn d.u ((rest d .left).run v) = coverIn d.u (rPlus d) := by
      have := congrArg exchange he
      rwa [show coverOut d.u = exchange ∘ coverIn d.u from rfl, Function.comp_apply, Function.comp_apply, N3_2.exchange_exchange, N3_2.exchange_exchange] at this
    rcases ht.2.eq_or_lt with ht1 | ht1
    · exact hne (by rw [hst, ← e1, ht1]; rfl)
    · have h1 : (old d).run t ∈ (old d).run '' N60_2Fin.birthTimes d := ⟨t, ⟨⟨ht.1, ht1⟩, by rw [e1, e3, e2]⟩, rfl⟩
      rw [hT.2.2.2.2.1] at h1
      exact h.birth (by rw [← show _ = rMinus d from h1, e1]; exact hx)
  | right =>
    obtain ⟨x, hx, h1, h2⟩ := joint_time h.glue hf (N65_3Fin.interiorStep d h.pos h.glue h.inner .right)
    have hs := (N65_2Fin.old_sheets h.good h.good' h.glue.2.2.1.1 h.dense).2 (col d .right) x hx
    rw [← h2] at hs
    exact hne (hs ⟨v, hvI, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (N64_6Fin.out_injective h.pos
      (show toOut d.u (coverDisk d.u _) = toOut d.u (coverDisk d.u _) from he.trans (congrArg (coverOut d.u) hst.symm))))

theorem old_zero (s : Side) : (oldOut d s).run 0 = spot d s := by
  obtain ⟨φ, hφ, -⟩ := h.pic ((Fusion.side d).orient s)
  have h1 := hφ.run 0 ⟨le_rfl, zero_le_one⟩
  rw [hφ.zero] at h1
  exact h1.trans (congrArg _ (rest_ends h.glue _).1)

theorem old_off (s : Side) : ∀ t ∈ Ioc (0 : ℝ) 1, (oldOut d s).run t ≠ spot d s := fun t ht => by
  obtain ⟨φ, hφ, hm⟩ := h.pic ((Fusion.side d).orient s)
  obtain ⟨v, hv, rfl⟩ := hφ.surj (s := 0) (t := 1) le_rfl zero_le_one le_rfl (by rw [hφ.zero, hφ.one]; exact ⟨ht.1.le, ht.2⟩)
  have hv0 : 0 < v := lt_of_le_of_ne hv.1 fun e => ht.1.ne' (by rw [← e, hφ.zero])
  rw [show (oldOut d s).run (φ v) = _ from hφ.run v hv]
  exact h.off _ ⟨hv0, hv.2⟩

/-- **Behind a ball the image is the end of the bank of each late comparison.** -/
theorem old_late (s : Side) {r : ℝ} (hr : 0 < r) : ∃ t₀ < Fusion.time d, ∀ t ∈ Ioo t₀ (Fusion.time d), ∀ c, represents c d.K d.w d.u d.g t →
    N60_3Fin.Late d c t → tailOf (outB d.u (c.banks d.K d.w d.u d.g) s) (spot d s) r = tailOf (oldOut d s) (spot d s) r := by
  set e := (Fusion.side d).orient s with he
  have hce : col d e = s := N65_3Fin.orient_orient _ _
  obtain ⟨φ, hφ, hm⟩ := h.pic e
  have hf := fits h.pos h.glue h.rooted e
  -- a time close to zero
  have h1 : ContinuousWithinAt (fun v => dist ((oldOut d s).run (φ v)) (spot d s)) (Icc 0 1) 0 :=
    (continuous_id.dist continuous_const).comp_continuousOn ((N60_4Fin.run_cont (oldOut d s)).comp_continuousOn hφ.cts) 0 ⟨le_rfl, zero_le_one⟩
  have h2 : ∀ᶠ v in 𝓝[Icc 0 1] (0 : ℝ), dist ((oldOut d s).run (φ v)) (spot d s) < r := by
    refine h1.eventually_lt continuousWithinAt_const ?_
    show dist ((oldOut d s).run (φ 0)) (spot d s) < r
    rw [hφ.zero, h.old_zero s, dist_self]; exact hr
  have h3 : ∀ᶠ v in 𝓝[>] (0 : ℝ), dist ((oldOut d s).run (φ v)) (spot d s) < r ∧ v ∈ Ioo (0 : ℝ) 1 :=
    (h2.filter_mono (by rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one (α := ℝ))]; exact nhdsWithin_mono _ Ioc_subset_Icc_self)).and
      (Ioo_mem_nhdsGT one_pos)
  obtain ⟨v, hv, hv1⟩ := h3.exists
  have hvI : v ∈ I := Ioo_subset_Icc_self hv1
  obtain ⟨τ, hτ, e1⟩ := rest_old h.glue e
  obtain ⟨x, hx, e2⟩ := end_end (oldBanks d (col d e)) hτ hv1 (by
    rw [← e1]; exact fun e' => hv1.2.ne (hf.simple hvI ⟨zero_le_one, le_rfl⟩ e'))
  obtain ⟨t₀, ht₀, h4⟩ := late_out h.good h.good' h.glue.2.2.1.1 (col d e) hx
  refine ⟨t₀, ht₀, fun t ht c hrep hL => ?_⟩
  obtain ⟨p, hp, e3⟩ := h4 t ht c hrep hL
  have e4 := hφ.part v 1 hvI.1 hvI.2 le_rfl
  rw [hφ.one, e1, e2, e3, hce] at e4
  rw [hce] at e1
  rw [← e1] at e4
  exact (tail_eq (hφ.mem hvI) hp e4 hv).symm

end Facts

/-! ### The random part -/

theorem tail_aem {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {c : Ω → Curve} {q : Ω → Sph} (hc : AEMeasurable c P) (hq : AEMeasurable q P) (r : ℝ) :
    AEMeasurable (fun ω => tailOf (c ω) (q ω) r) P := by
  have h1 := (tail_meas r).comp_aemeasurable (hc.prodMk hq)
  exact h1

/-- **A limit of ends.** -/
theorem ends_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {O : ℕ → Ω → Curve} {T : Ω → Curve} {q : Ω → Sph} (hO : ∀ n, AEMeasurable (O n) P)
    (hq : AEMeasurable q P) (h : ∀ᵐ ω ∂P, (∀ r > 0, ∀ᶠ n in atTop, tailOf (O n ω) (q ω) r = tailOf (T ω) (q ω) r) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, (T ω).run t ≠ q ω) : AEMeasurable T P := by
  have key : ∀ m : ℕ, AEMeasurable (fun ω => tailOf (T ω) (q ω) (1 / ((m : ℝ) + 1))) P := fun m => by
    refine N49_5Fin.lim_meas (c := fun n ω => tailOf (O n ω) (q ω) (1 / ((m : ℝ) + 1))) (fun n => tail_aem (hO n) hq _) ?_
    filter_upwards [h] with ω h1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1.1 (1 / ((m : ℝ) + 1)) (by positivity)] with n hn
    have h5 : ∀ C : Curve, C.fd C = 0 := fun C => dist_self C
    rw [hn]; exact (h5 _).symm
  refine N49_5Fin.lim_meas key ?_
  filter_upwards [h] with ω h1
  exact tail_lim h1.2

variable {K : ℝ} {w : Word} {u : ℂ}

theorem facts_ae (hi : N66_3Fin.Inp) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, Facts (fusedAt K w g u) ∧
    ∀ c ∈ radialComparisons K w u, ∀ t < Fusion.time (fusedAt K w g u), represents c K w u g t → N60_3Fin.Late (fusedAt K w g u) c t := by
  filter_upwards [hi.h645 K w u hK hw hu, N65_3Fin.rootStep hi.h35 hi.h57 K w u hK hw hu, hi.fact_ae hK hw hu, N64_6Fin.birth_ae hi.h35 hi.h47 hi.h645 hK hw hu,
    N60_4Fin.good_ae hi.h35 hi.h47 (L := ∅) hK hw hu countable_empty (fun c hc => absurd hc (notMem_empty c)), N65_2Fin.good_ae hi.h35 hK hw hu,
    (N60_1Fin.family_ae hi.h47 hK hw hu).1.2.2] with g g1 g2 g3 g4 g5 g6 g7
  refine ⟨⟨hu, g1, g2, g3.2.1.inner, g3.2.1, g3.2.2, g4, fun a ha => ?_⟩, fun c hc => g5.2 c (Or.inr hc)⟩
  obtain ⟨b, hb, hb'⟩ := exists_between ha
  obtain ⟨v, hv, c, hc, hrep⟩ := g7 a b hb (g6.1 b hb')
  exact ⟨v, ⟨hv.1, hv.2.trans hb'⟩, c, hc, hrep, g5.2 c (Or.inr hc) v (hv.2.trans hb') hrep⟩

/-- The first point of the old part is measurable. -/
theorem spot_meas (hi : N66_3Fin.Inp) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (s : Side) :
    AEMeasurable (fun g => spot (fusedAt K w g u) s) (w.field K) := by
  have h1 := N64_6Fin.foot_meas hi.h35 hi.h57 (N64_4Fin.nullStep hi.h35 (N64_4Fin.rootLift_of hi.h57) hi.h63) hK hw hu
  have h2 := N1_1.measurable_finish.comp_aemeasurable ((N51_1Fin.Tre.pth_of hi.h35 hK hw hu).arc hu)
  have hS := N51_1Fin.side_meas hi.h35 N51_1Fin.codeStep hK hw hu
  have hM : Measurable fun p : Side × Sph × Sph => exchange (if p.1.orient s = .right then p.2.1 else p.2.2) :=
    measurable_from_prod_countable_right fun σ => N17_2Rev.continuous_exchange.measurable.comp (by
      by_cases hσ : σ.orient s = .right
      · simp only [hσ, ite_true]; exact measurable_fst
      · simp only [hσ, ite_false]; exact measurable_snd)
  refine (hM.comp_aemeasurable (hS.prodMk (h1.prodMk h2))).congr ((facts_ae hi hK hw hu).mono fun g h => ?_)
  exact (h.1.spot_eq s).symm

/-- The comparison `c` is the path at a time shortly before the fusion. -/
def Soon (K : ℝ) (w : Word) (u : ℂ) (c : Candidate) (n : ℕ) : Set HField :=
  ⋃ p : ℚ × ℚ, if (p.1 : ℝ).toNNReal < (p.2 : ℝ).toNNReal then Reach K w u c (p.1 : ℝ).toNNReal (p.2 : ℝ).toNNReal ∩
    {g | (Fusion.time (fusedAt K w g u) : ℝ) < ((p.1 : ℝ).toNNReal : ℝ) + 1 / ((n : ℝ) + 1) ∧ (p.2 : ℝ).toNNReal < Fusion.time (fusedAt K w g u)} else ∅

theorem soon_meas (hi : N66_3Fin.Inp) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {c : Candidate} (hc : c.valid K w) (n : ℕ) :
    NullMeasurableSet (Soon K w u c n) (w.field K) := by
  have hT : AEMeasurable (fun g => Fusion.time (fusedAt K w g u)) (w.field K) := (N51_1Fin.Tre.pth_of hi.h35 hK hw hu).mT
  refine NullMeasurableSet.iUnion fun p => ?_
  split_ifs with h
  · have h1 : NullMeasurableSet {g | (Fusion.time (fusedAt K w g u) : ℝ) < ((p.1 : ℝ).toNNReal : ℝ) + 1 / ((n : ℝ) + 1)} (w.field K) :=
      nullMeasurableSet_lt (measurable_subtype_coe.comp_aemeasurable hT) aemeasurable_const
    have h2 : NullMeasurableSet {g | (p.2 : ℝ).toNNReal < Fusion.time (fusedAt K w g u)} (w.field K) := nullMeasurableSet_lt aemeasurable_const hT
    exact (reach_meas hi.h35 hi.h47 hK hw hu hc h).inter (h1.inter h2)
  · exact MeasurableSet.empty.nullMeasurableSet

theorem soon_time {c : Candidate} {n : ℕ} {g : HField} (h : g ∈ Soon K w u c n) : ∃ t < Fusion.time (fusedAt K w g u),
    (Fusion.time (fusedAt K w g u) : ℝ) < t + 1 / ((n : ℝ) + 1) ∧ represents c K w u g t := by
  obtain ⟨p, hp⟩ := mem_iUnion.1 h
  split_ifs at hp with h1
  · obtain ⟨⟨t, ht, hr⟩, h2, h3⟩ := hp
    exact ⟨t, ht.2.trans_lt h3, h2.trans_le (by gcongr; exact ht.1), hr⟩
  · exact absurd hp (notMem_empty g)

theorem soon_of {c : Candidate} {n : ℕ} {g : HField} {t : ℝ≥0} (h0 : 0 < t) (h1 : t < Fusion.time (fusedAt K w g u))
    (h2 : (Fusion.time (fusedAt K w g u) : ℝ) < t + 1 / ((n : ℝ) + 1)) (h : represents c K w u g t) : g ∈ Soon K w u c n := by
  obtain ⟨a, a1, a2⟩ := exists_rat_btwn (show max 0 ((Fusion.time (fusedAt K w g u) : ℝ) - 1 / ((n : ℝ) + 1)) < t from max_lt h0 (by linarith))
  obtain ⟨b, b1, b2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h1)
  have ha0 : (0 : ℝ) ≤ a := (le_max_left _ _).trans a1.le
  have hb0 : (0 : ℝ) ≤ b := t.2.trans b1.le
  refine mem_iUnion.2 ⟨(a, b), ?_⟩
  have e1 : (((a : ℝ)).toNNReal : ℝ) = a := Real.coe_toNNReal _ ha0
  have e2 : (((b : ℝ)).toNNReal : ℝ) = b := Real.coe_toNNReal _ hb0
  rw [ite_eq_left (NNReal.coe_lt_coe.1 (by rw [e1, e2]; exact a2.trans b1))]
  refine ⟨⟨t, ⟨NNReal.coe_le_coe.1 (by rw [e1]; exact a2.le), NNReal.coe_le_coe.1 (by rw [e2]; exact b1.le)⟩, h⟩, ?_, NNReal.coe_lt_coe.1 (by rw [e2]; exact b2)⟩
  rw [e1]; linarith [(le_max_right _ _).trans_lt a1]

/-- **The image of the bank behind the joint is measurable.** -/
theorem old_meas (hi : N66_3Fin.Inp) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (s : Side) :
    AEMeasurable (fun g => oldOut (fusedAt K w g u) s) (w.field K) := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hfam := (N60_1Fin.family_ae hi.h47 hK hw hu).1
  have hF := facts_ae hi hK hw hu
  have hsoon : ∀ᵐ g ∂w.field K, ∀ n, ∃ c ∈ radialComparisons K w u, g ∈ Soon K w u c n := by
    filter_upwards [hF] with g ⟨h, _⟩ n
    have hT : 0 < Fusion.time (fusedAt K w g u) := h.good.time
    obtain ⟨a, a1, a2⟩ := exists_between (show max 0 ((Fusion.time (fusedAt K w g u) : ℝ) - 1 / ((n : ℝ) + 1)) < Fusion.time (fusedAt K w g u) from
      max_lt hT (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                    linarith))
    have ha0 : 0 ≤ a := (le_max_left _ _).trans a1.le
    obtain ⟨t, ht, c, hc, hr, -⟩ := h.dense ⟨a, ha0⟩ (NNReal.coe_lt_coe.1 a2)
    have h1 : a < t := NNReal.coe_lt_coe.2 ht.1
    exact ⟨c, hc, soon_of (pos_of_gt ht.1) ht.2 (by linarith [(le_max_right _ _).trans_lt a1]) hr⟩
  have hne : (radialComparisons K w u).Nonempty := by
    obtain ⟨g, hg⟩ := hsoon.exists
    obtain ⟨c, hc, -⟩ := hg 0
    exact ⟨c, hc⟩
  obtain ⟨e, he⟩ := hfam.1.exists_eq_range hne
  have hed : ∀ i, e i ∈ radialComparisons K w u := fun i => he ▸ mem_range_self i
  have hq := spot_meas hi hK hw hu s
  obtain ⟨O, hOd⟩ : ∃ O : ℕ → HField → Curve, ∀ n g, O n g = outB u ((e (sInf {i | g ∈ Soon K w u (e i) n})).banks K w u g) s := ⟨_, fun _ _ => rfl⟩
  have hO : ∀ n, AEMeasurable (O n) (w.field K) := fun n => by
    rw [show O n = _ from funext (hOd n)]
    refine pick_meas (S := fun i => Soon K w u (e i) n) (f := fun i g => outB u ((e i).banks K w u g) s) (fun i => soon_meas hi hK hw hu (hfam.2.1 _ (hed i)) n)
      (fun i => ((data_meas hi.h35 hi.h47 hK hw hu (hfam.2.1 _ (hed i))).2 s).mono_measure (Measure.restrict_mono_set _ fun g hg => ?_)) ?_
    · obtain ⟨t, -, -, hr⟩ := soon_time hg
      exact hr.1
    · filter_upwards [hsoon] with g hg
      obtain ⟨c, hc, h1⟩ := hg n
      obtain ⟨i, rfl⟩ : c ∈ range e := he ▸ hc
      exact ⟨i, h1⟩
  refine ends_meas hO hq ?_
  filter_upwards [hF, hsoon] with g ⟨h, hL⟩ hg
  refine ⟨fun r hr => ?_, h.old_off s⟩
  obtain ⟨t₀, ht₀, h1⟩ := h.old_late s hr
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (sub_pos.2 (NNReal.coe_lt_coe.2 ht₀))
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have h2 : g ∈ Soon K w u (e (sInf {i | g ∈ Soon K w u (e i) n})) n := by
    obtain ⟨c, hc, h1⟩ := hg n
    obtain ⟨i, rfl⟩ : c ∈ range e := he ▸ hc
    exact Nat.sInf_mem (s := {i | g ∈ Soon K w u (e i) n}) ⟨i, h1⟩
  obtain ⟨t, t1, t2, t3⟩ := soon_time h2
  have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₀ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  rw [hOd n g]
  exact h1 t ⟨NNReal.coe_lt_coe.1 (by linarith), t1⟩ _ t3 (hL _ (hed _) t t1 t3)

/-- **The banks are measurable.** -/
theorem measStep_of (hi : N66_3Fin.Inp) : MeasStep := fun K w u hK hw hu s => by
  refine (N62_5Fin.join_meas (new_meas hi.h35 hi.h57 hi.h645 hK hw hu s) (old_meas hi hK hw hu s)).congr ?_
  filter_upwards [facts_ae hi hK hw hu] with g ⟨h, _⟩
  set d := fusedAt K w g u
  have hf := fits h.pos h.glue h.rooted ((Fusion.side d).orient s)
  have hab := hf.fin.trans hf.start.symm
  have hc := out_joined h.pos h.glue h.rooted s
  rw [joined_eq, N7_3Fin.trace_join hab] at hc
  show ((newPart d _).map (coverOut d.u)).join ((rest d _).map (coverOut d.u)) = (joined d s).map (coverOut d.u)
  rw [joined_eq]
  exact (N63_6Fin.map_joinK ((N37_3.isCompact_trace _).union (N37_3.isCompact_trace _)) hab subset_union_left subset_union_right hc).symm

end IGBlueprint.Lib.N65_4Fin
