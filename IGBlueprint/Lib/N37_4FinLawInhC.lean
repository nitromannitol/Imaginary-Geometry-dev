import IGBlueprint.Lib.N37_4FinLawInhB
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N11_1RepRec
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N42_1FinSkel
import IGBlueprint.Lib.N37_3MushE

/-!
# Node 37.4, inherited data: initial parts

`join_prefix`: a join with a longer second part is longer. `edge_prefix`: the path up to the exit of a cap is an initial part of the path up
to the exit of a larger cap. `initial_of_nests`: along an exhausting sequence of nests all caps are obtained.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib.N1_1J IGBlueprint.Lib.N11_1FinFin
local notation "𝕀" => unitInterval

/-! ### Joins -/

/-- The clock which is the identity on the first half and `φ` on the second one. -/
def halfClock (φ : ℝ → ℝ) (t : ℝ) : ℝ := if t ≤ 1 / 2 then t else (1 + φ (2 * t - 1)) / 2

theorem two_mem {t : ℝ} (ht : t ∈ 𝕀) (h : ¬ t ≤ 1 / 2) : 2 * t - 1 ∈ 𝕀 := ⟨by linarith [not_le.1 h], by linarith [ht.2]⟩

theorem halfClock_spec {φ : ℝ → ℝ} (h0 : φ 0 = 0) (hm : MonotoneOn φ 𝕀) (hc : ContinuousOn φ 𝕀) :
    halfClock φ 0 = 0 ∧ halfClock φ 1 = (1 + φ 1) / 2 ∧ MonotoneOn (halfClock φ) 𝕀 ∧ ContinuousOn (halfClock φ) 𝕀 := by
  have h00 : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  refine ⟨by unfold halfClock; norm_num, by unfold halfClock; norm_num, fun x hx y hy hxy => ?_, ?_⟩
  · unfold halfClock
    by_cases h1 : x ≤ 1 / 2 <;> by_cases h2 : y ≤ 1 / 2
    · rw [ite_eq_left h1, ite_eq_left h2]; exact hxy
    · rw [ite_eq_left h1, ite_eq_right h2]
      have := hm h00 (two_mem hy h2) (two_mem hy h2).1
      rw [h0] at this; linarith
    · exact absurd (hxy.trans h2) h1
    · rw [ite_eq_right h1, ite_eq_right h2]
      have := hm (two_mem hx h1) (two_mem hy h2) (by linarith)
      linarith
  · refine ContinuousOn.congr (f := fun t => min t (1 / 2) + φ (max (2 * t - 1) 0) / 2) ?_ fun t ht => ?_
    · refine (by fun_prop : Continuous fun t : ℝ => min t (1 / 2)).continuousOn.add ((hc.comp (by fun_prop) fun t ht => ?_).div_const _)
      exact ⟨le_max_right _ _, max_le (by linarith [ht.2]) zero_le_one⟩
    · unfold halfClock
      by_cases h1 : t ≤ 1 / 2
      · beta_reduce; rw [ite_eq_left h1, min_eq_left h1, max_eq_right (by linarith), h0]; simp
      · have h2 := not_le.1 h1
        beta_reduce; rw [ite_eq_right h1, min_eq_right h2.le, max_eq_left (by linarith)]; ring

/-- **A longer second part gives a longer join.** -/
theorem join_prefix {a b b' : Curve} (hab : a.finish = b.start) (hb : b'.Prefix b) : (a.join b').Prefix (a.join b) := by
  obtain ⟨s, hs, rfl⟩ := hb
  set G : ℝ → Sph := fun x => b.run (s * x) with hG
  have hGc : ContinuousOn G 𝕀 := upTo_cont hs.1 ((N5_2Fin.continuousOn_run b).mono (Icc_subset_Icc_right hs.2))
  have e1 : b.part 0 s = Curve.ofFun G := N5_2.ofFun_congr fun x _ => by simp [hG]
  rw [e1]
  obtain ⟨φ, h1, h2, h3, h4, h5, -, h6⟩ := clock_exists hGc
  have hst : (Curve.ofFun G).start = b.start := by
    have h7 := h6 0 ⟨le_rfl, zero_le_one⟩
    rw [h4] at h7
    refine h7.trans ?_
    show b.run (s * 0) = b.run 0
    rw [mul_zero]
  have hJ := continuous_joinF hab
  have hJ' := continuous_joinF (hab.trans hst.symm)
  have eJ : a.join b = Curve.ofFun (joinF a b) := rfl
  have eJ' : a.join (Curve.ofFun G) = Curve.ofFun (joinF a (Curve.ofFun G)) := rfl
  let k : ℝ → Sph := fun t => if t ≤ 1 / 2 then a.run (2 * t) else b.run (s * (2 * t - 1))
  have hI : Icc (0 : ℝ) 1 = 𝕀 := rfl
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  obtain ⟨c1, c2, c3, c4⟩ := halfClock_spec h4 h1 h2
  have k1 : upTo k 1 = upTo (joinF a (Curve.ofFun G)) 1 := by
    refine upTo_clock h01 c1 (by rw [c2, h5]; norm_num) c3 c4 hJ'.continuousOn fun x hx => ?_
    unfold halfClock joinF
    by_cases hx2 : x ≤ 1 / 2
    · simp only [k, ite_eq_left hx2]
    · have h8 := (h3 (two_mem hx hx2)).1
      have h9 := h6 _ (two_mem hx hx2)
      simp only [k, ite_eq_right hx2]
      by_cases h10 : (1 + φ (2 * x - 1)) / 2 ≤ 1 / 2
      · have h11 : φ (2 * x - 1) = 0 := le_antisymm (by linarith) h8
        rw [ite_eq_left h10, h11]
        rw [h11] at h9
        have h12 : a.run (2 * ((1 + 0) / 2)) = (Curve.ofFun G).run 0 := by
          norm_num
          exact hab.trans hst.symm
        rw [h12, h9]
      · rw [ite_eq_right h10, show 2 * ((1 + φ (2 * x - 1)) / 2) - 1 = φ (2 * x - 1) by ring, h9]
  obtain ⟨d1, d2, d3, d4⟩ := halfClock_spec (φ := fun x => s * x) (by simp) (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy hs.1)
    (by fun_prop)
  have k2 : upTo k 1 = upTo (joinF a b) ((1 + s) / 2) := by
    refine upTo_clock h01 d1 (by rw [d2]; ring) d3 d4 hJ.continuousOn fun x hx => ?_
    unfold halfClock joinF
    by_cases hx2 : x ≤ 1 / 2
    · simp only [k, ite_eq_left hx2]
    · have h8 : 0 ≤ s * (2 * x - 1) := mul_nonneg hs.1 (two_mem hx hx2).1
      simp only [k, ite_eq_right hx2]
      by_cases h10 : (1 + s * (2 * x - 1)) / 2 ≤ 1 / 2
      · have h11 : s * (2 * x - 1) = 0 := le_antisymm (by linarith) h8
        rw [ite_eq_left h10, h11]
        norm_num
        exact hab.symm
      · rw [ite_eq_right h10, show 2 * ((1 + s * (2 * x - 1)) / 2) - 1 = s * (2 * x - 1) by ring]
  rw [eJ, eJ', ← upTo_one (joinF a (Curve.ofFun G)), ← k1, k2]
  exact (prefix_iff hJ.continuousOn).2 ⟨_, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩

/-! ### Exits from two caps -/

/-- The path of a stage on the clock of its real times. -/
def stagePath (b : Stage) (x : ℝ) : Sph := pt (b.η x.toNNReal)

theorem segment_upTo (b : Stage) (t : ℝ≥0) : b.segment t = upTo (stagePath b) t := rfl

theorem prefix_same (a : Curve) : a.Prefix a := ⟨1, ⟨zero_le_one, le_rfl⟩, by
  refine Eq.trans (N5_2.ofFun_congr fun x _ => ?_) (N42_1Fin.ofFun_run a)
  simp⟩

theorem upTo_prefix {F : ℝ → Sph} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hF : ContinuousOn F (Icc 0 t)) : (upTo F s).Prefix (upTo F t) := by
  rcases (hs.trans hst).eq_or_lt with h | h
  · have : s = t := le_antisymm hst (h ▸ hs)
    rw [this]; exact prefix_same _
  · refine (prefix_iff (upTo_cont h.le hF)).2 ⟨s / t, ⟨div_nonneg hs h.le, (div_le_one h).2 hst⟩, ?_⟩
    refine N5_2.ofFun_congr fun x _ => ?_
    show F (s * x) = F (t * (s / t * x))
    congr 1
    field_simp

section Exit

variable {d : RootData} {b : Stage} (hb : d.trace b)
include hb

/-- The path is continuous up to each time of its life. -/
theorem stage_cont {T : ℝ≥0} (hT : (T : ℝ≥0∞) < b.life) :
    ∃ η : ℝ≥0 → ℂ, Continuous η ∧ (∀ t ≤ T, η t = b.η t) ∧ (∀ t, 0 ≤ (η t).im) ∧ ∀ t, η t ∈ d.region := by
  have h := (hb.2.2.2.2.1 T hT).1
  refine ⟨b.η ∘ min T, ?_, fun t ht => by simp [min_eq_right ht], fun t => ?_, fun t => ?_⟩
  · have h1 : ContinuousOn (b.η ∘ min T) {t | (t : ℝ≥0∞) ≤ (T : ℝ≥0∞)} := h.1.2.1
    have h2 : (b.η ∘ min T) = (b.η ∘ min T) ∘ fun t => min T t := by funext t; simp
    rw [h2]
    exact h1.comp_continuous (by fun_prop) fun t => ENNReal.coe_le_coe.2 (min_le_left T t)
  · have h1 := h.2.1 (min T t) (ENNReal.coe_le_coe.2 (min_le_left T t))
    have h2 : (RootData.stopped b T).η (min T t) = b.η (min T t) := by
      show b.η (min T (min T t)) = _
      rw [min_eq_right (min_le_left T t)]
    rwa [h2] at h1
  · exact (hb.2.2.2.2.1 _ (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left T t)) hT)).2.2

/-- The exit time of a cap. -/
theorem exit_facts {B : Cap} (hB : B.valid) (hBI : B.flat ⊆ d.I) :
    ((RootData.exit b B : ℝ≥0) : ℝ≥0∞) < b.life ∧ pt (b.η (RootData.exit b B)) ∈ B.edge.trace := by
  have hT : IsClosed B.edge.trace := (N37_3.isCompact_trace _).isClosed
  obtain ⟨t, htL, hthit⟩ := hb.2.2.2.2.2 B hB hBI
  obtain ⟨η, h1, h2, -, -⟩ := stage_cont hb htL
  set S := {s : ℝ≥0 | pt (b.η s) ∈ B.edge.trace} with hSdef
  have hle : sInf S ≤ t := csInf_le (OrderBot.bddBelow S) hthit
  have hK : IsClosed ({s : ℝ≥0 | pt (η s) ∈ B.edge.trace} ∩ Iic t) :=
    (hT.preimage ((OnePoint.continuous_coe (X := ℂ)).comp h1)).inter isClosed_Iic
  have e : {s : ℝ≥0 | pt (η s) ∈ B.edge.trace} ∩ Iic t = S ∩ Iic t := by
    ext s
    refine and_congr_left fun hs => ?_
    show pt (η s) ∈ B.edge.trace ↔ pt (b.η s) ∈ B.edge.trace
    rw [h2 s hs]
  rw [e] at hK
  have hmt : t ∈ S ∩ Iic t := ⟨hthit, le_refl t⟩
  have hne : (S ∩ Iic t).Nonempty := ⟨t, hmt⟩
  have h3 := hK.csInf_mem hne (OrderBot.bddBelow _)
  have h4 : sInf (S ∩ Iic t) = sInf S := by
    refine le_antisymm (le_csInf ⟨t, hthit⟩ fun s hs => ?_) (csInf_le_csInf (OrderBot.bddBelow _) hne inter_subset_left)
    rcases le_total s t with hst | hst
    · exact csInf_le (OrderBot.bddBelow _) ⟨hs, hst⟩
    · exact (csInf_le (OrderBot.bddBelow (S ∩ Iic t)) hmt).trans hst
  rw [h4] at h3
  exact ⟨lt_of_le_of_lt (ENNReal.coe_le_coe.2 hle) htL, h3.1⟩

/-- **The path leaves a smaller cap first.** -/
theorem exit_mono {A B : Cap} (hA : A.valid) (hB : B.valid) (hBI : B.flat ⊆ d.I) (hAB : A.within B) :
    RootData.exit b A ≤ RootData.exit b B := by
  obtain ⟨h1, h2⟩ := exit_facts hb hB hBI
  obtain ⟨η, h3, h4, h5, -⟩ := stage_cont hb h1
  have h6 : pt (η (RootData.exit b B)) ∉ closure (onSphere A.inside) := by
    rw [h4 _ le_rfl]
    exact fun h => disjoint_left.1 hAB.2.2.2 h h2
  obtain ⟨t, ht, h7⟩ := N37_3Ed.hits_edge_before hA h3 (by rw [h4 0 bot_le]; exact hb.2.1) (fun t _ => h5 t) h6
  rw [h4 t ht.le] at h7
  exact (csInf_le (OrderBot.bddBelow {s | pt (b.η s) ∈ A.edge.trace}) h7).trans ht.le

theorem stagePath_cont {T : ℝ≥0} (hT : (T : ℝ≥0∞) < b.life) : ContinuousOn (stagePath b) (Icc 0 (T : ℝ)) := by
  obtain ⟨η, h1, h2, -, -⟩ := stage_cont hb hT
  refine ContinuousOn.congr (f := fun x : ℝ => pt (η x.toNNReal))
    ((OnePoint.continuous_coe (X := ℂ)).comp (h1.comp continuous_real_toNNReal)).continuousOn fun x hx => ?_
  show pt (b.η x.toNNReal) = pt (η x.toNNReal)
  rw [h2 _ (Real.toNNReal_le_iff_le_coe.2 hx.2)]

/-- **The path up to the exit of a cap is an initial part of the path up to the exit of a larger cap.** -/
theorem edge_prefix {A B : Cap} (hA : A.valid) (hB : B.valid) (hBI : B.flat ⊆ d.I) (hAB : A.within B) :
    (d.edge b A).Prefix (d.edge b B) :=
  upTo_prefix (F := stagePath b) (RootData.exit b A).2 (NNReal.coe_le_coe.2 (exit_mono hb hA hB hBI hAB))
    (stagePath_cont hb (exit_facts hb hB hBI).1)

theorem edge_region {B : Cap} (hB : B.valid) (hBI : B.flat ⊆ d.I) :
    (d.edge b B).start = pt 0 ∧ (d.edge b B).trace ⊆ half ∪ realPt '' d.I := by
  have h1 := (exit_facts hb hB hBI).1
  have hc := stagePath_cont hb h1
  obtain ⟨η, h2, h3, -, h4⟩ := stage_cont hb h1
  constructor
  · refine (N4_3Rep.start_ofFun (upTo_cont (RootData.exit b B).2 hc)).trans ?_
    show pt (b.η _) = pt 0
    rw [mul_zero, Real.toNNReal_zero, hb.2.1]
  · intro q hq
    have hq' : q ∈ stagePath b '' Icc 0 ((RootData.exit b B : ℝ≥0) : ℝ) := (trace_upTo (RootData.exit b B).2 hc) ▸ hq
    obtain ⟨x, hx, rfl⟩ := hq'
    have h5 := h4 x.toNNReal
    rw [h3 _ (Real.toNNReal_le_iff_le_coe.2 hx.2)] at h5
    rcases h5 with h5 | ⟨y, hy, h5⟩
    · exact Or.inl ⟨_, h5, rfl⟩
    · exact Or.inr ⟨y, hy, congrArg pt h5⟩

/-- **From an exhausting sequence of nests to all caps.** -/
theorem initial_of_nests {f : SphereMap} (hf : ContinuousOn f (half ∪ realPt '' d.I)) {a : Curve} (ha : a.finish = f (pt 0))
    {R : Response} (E : N37_3Ed.Exhaust d.I) (h : ∀ j, a.join ((d.edge b (E.N j).inner).map f) ∈ R.initial) (B : Cap) (hB : B.valid)
    (hBI : B.flat ⊆ d.I) : a.join ((d.edge b B).map f) ∈ R.initial := by
  obtain ⟨j, hj⟩ := E.dom B hB hBI
  have hv := (E.valid j).1
  have hfl : (E.N j).inner.flat ⊆ d.I := N37_3Ed.inner_flat_subset (E.valid j) (E.flat j)
  obtain ⟨h1, h2⟩ := edge_region hb hv hfl
  obtain ⟨i, hi⟩ := h j
  refine ⟨i, StrongMarkov.prefix_trans (join_prefix ?_ (N11_1Rep.prefix_map (edge_prefix hb hB hv hfl hj) (hf.mono h2))) hi⟩
  have h3 : (((d.edge b (E.N j).inner)).map f).start = f (d.edge b (E.N j).inner).start := by
    have hK : IsCompact (d.edge b (E.N j).inner).trace := N37_3.isCompact_trace _
    rw [N17_2Chart.map_eq hK subset_rfl (hf.mono h2), N4_3Rep.start_ofRaw, N17_2Chart.comp_apply]
    exact congrArg f (N17_2Chart.run_coe _ 0).symm
  rw [h3, h1, ha]

end Exit

end IGBlueprint.Lib.N37_4Fin
