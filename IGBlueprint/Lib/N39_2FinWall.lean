import IGBlueprint.Lib.N39_2FinWallD
import IGBlueprint.Lib.N39_2FinProp
import IGBlueprint.Lib.N30_5FinCodEv
import IGBlueprint.Lib.N29_12Fin

/-!
# Node 39.2: a ray from outside does not enter a good pocket

`wallStep : WallStep`. The heights of the two paths differ from the height of the ray by `(π ∓ b) χ`. Modulo the period the ray
may only cross path `0` from the left and path `1` from the right, so it can leave a walled pocket and it cannot enter.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_11Fin (Dir hd Apart germ_of_eq)
open IGBlueprint.Lib.N25_1Fin (Rg)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

theorem flow2 : flowing 2 := ⟨by norm_num, by norm_num⟩

theorem chi2_pos : 0 < chi 2 := chi_pos' flow2

theorem lam_two : lam 2 = π * chi 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  show π / Real.sqrt 2 = π * (2 / Real.sqrt 2 - Real.sqrt 2 / 2)
  field_simp
  nlinarith

section Front

variable {p : Seed} {U : Window} {z : ℂ} {γ : Ray} {T : ℝ}

/-- The front of a ray is the prefix of one of its levels. -/
theorem front_level (hg : Rg p (around U z) γ) (hf : Fine (around U z) γ) (hT : T ∈ Alive (around U z) γ) :
    ∃ a : PlaneRay, a.geometricTo T ∧ Ray.front U z γ T = (a.prefixTo T).map (translate z) ∧
      ∀ s ≤ T, posAt (around U z) γ s = a.η s := by
  have hi : T ≤ Ray.endTime (around U z) γ (sInf {n | T ≤ Ray.endTime (around U z) γ n}) :=
    N30_1SelectedCut.selected_level_live hT
  set i := sInf {n | T ≤ Ray.endTime (around U z) γ n}
  refine ⟨(γ i).absolute T, ?_, rfl, fun s hs => ?_⟩
  · have h1 := (hg.adm i).geometricTo_le hi
    exact (N22_1Fin.SamePast.absolute (γ i) T).geometricTo h1
  · rw [(hf.walks.read (hs.trans hi)).2]
    show _ = (γ i).η (min T s)
    rw [min_eq_right hs]

theorem map_tr_inj {c c' : Curve} (h : c.map (translate z) = c'.map (translate z)) : c = c' := by
  have h1 := congrArg (fun d : Curve => d.map (translate (-z))) h
  simp only [map_tr_tr, add_neg_cancel, tr_zero, N1_1.map_id] at h1
  exact h1

/-- A ray whose front is the prefix of a plane ray has the positions of this plane ray. -/
theorem front_pos (hg : Rg p (around U z) γ) (hf : Fine (around U z) γ) (hT : T ∈ Alive (around U z) γ)
    {e : PlaneRay} (he : Nice e) (h : Ray.front U z γ T = (e.prefixTo T).map (translate z)) :
    ∀ s ≤ T, posAt (around U z) γ s = e.η s := by
  obtain ⟨a, h1, h2, h3⟩ := front_level hg hf hT
  intro s hs
  rw [h3 s hs]
  exact (N26_1Fin.match_time h1 (he.full.can.2 T).1 (map_tr_inj (h2.symm.trans h)) hs).2

end Front

theorem apart_ang {θ b : ℝ} (hb : b ∈ Ioo 0 (π / 2)) (i : Fin 2) : Apart (ang θ b i) θ := by
  intro n hn
  have hπ := Real.pi_pos
  have h1 : (-1 : ℝ) < n ∧ (n : ℝ) < 0 := by
    unfold ang at hn
    constructor
    · by_contra h
      have : (n : ℝ) * (2 * π) ≤ -1 * (2 * π) := mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity)
      split_ifs at hn <;> linarith [hb.1, hb.2]
    · by_contra h
      have : 0 ≤ (n : ℝ) * (2 * π) := mul_nonneg (not_lt.1 h) (by positivity)
      split_ifs at hn <;> linarith [hb.1, hb.2]
  have h2 : (-1 : ℤ) < n := by exact_mod_cast h1.1
  have h3 : n < 0 := by exact_mod_cast h1.2
  omega

theorem dir_ang {θ b : ℝ} (hb : b ∈ Ioo 0 (π / 2)) (i : Fin 2) : Dir 2 (hd 2 (ang θ b i) θ) (sd' i) := by
  have hπ := Real.pi_pos
  have hc := chi2_pos
  fin_cases i
  · refine ⟨0, ?_⟩
    have e : (sd' 0).sign * (hd 2 (ang θ b 0) θ + ((0 : ℤ) : ℝ) * period 2) = -((π - b) * chi 2) := by
      show (-1 : ℝ) * ((θ + π + -b - θ) * chi 2 + ((0 : ℤ) : ℝ) * period 2) = _
      push_cast; ring
    show (sd' 0).sign * (hd 2 (ang θ b 0) θ + ((0 : ℤ) : ℝ) * period 2) ∈ _
    rw [e]
    constructor
    · nlinarith [mul_pos hb.1 hc]
    · nlinarith [mul_pos (show 0 < π - b by linarith [hb.2]) hc]
  · refine ⟨-1, ?_⟩
    have e : (sd' 1).sign * (hd 2 (ang θ b 1) θ + ((-1 : ℤ) : ℝ) * period 2) = -((π - b) * chi 2) := by
      show (1 : ℝ) * ((θ + π + b - θ) * chi 2 + ((-1 : ℤ) : ℝ) * (2 * π * chi 2)) = _
      push_cast; ring
    show (sd' 1).sign * (hd 2 (ang θ b 1) θ + ((-1 : ℤ) : ℝ) * period 2) ∈ _
    rw [e]
    constructor
    · nlinarith [mul_pos hb.1 hc]
    · nlinarith [mul_pos (show 0 < π - b by linarith [hb.2]) hc]

theorem union_of {T : ℝ} {z : ℂ} {e : Fin 2 → PlaneRay} {Y : Fork}
    (he : ∀ i, Nice (e i) ∧ Y i = ((e i).prefixTo T).map (translate z)) :
    IsClosed Y.union ∧ ∀ v ∈ Y.union, v = z ∨ ∃ i, ∃ s ≤ T, v = pos (e i) z s := by
  have h1 : ∀ i, (Y i).finiteTrace = insert z (pos (e i) z '' Iic T) := fun i => by
    rw [(he i).2]; exact trace_front ((he i).1.full.can.2 T).1 z
  have h2 : ∀ i, IsClosed (Y i).finiteTrace := fun i => by
    rw [(he i).2, finiteTrace_tr, N26_1Fin.finiteTrace_prefix ((he i).1.full.can.2 T).1]
    exact ((N26_3Fin.compact_trace (he i).1.full.st T).image (by fun_prop)).isClosed
  refine ⟨(h2 0).union (h2 1), ?_⟩
  rintro v (hv | hv)
  · change v ∈ (Y 0).finiteTrace at hv
    rw [h1 0] at hv
    rcases hv with rfl | ⟨s, hs, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨0, s, hs, rfl⟩
  · change v ∈ (Y 1).finiteTrace at hv
    rw [h1 1] at hv
    rcases hv with rfl | ⟨s, hs, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨1, s, hs, rfl⟩

/-- **Step 2: a ray from outside does not enter a good pocket.** -/
theorem wallStep : WallStep := by
  intro θ b T hb U m hm z hz Ω _ P h γ hS w a ha
  obtain ⟨hk, hfit, hP, hlaw, hrs⟩ := hS
  obtain ⟨hU, hUt, hUc, hmh⟩ := hm
  rw [show (Background.proper U m).law = gffLaw U m from ite_eq_right hUt] at hlaw
  have hpair : ∀ i : Fin 2, ∀ᵐ x ∂P, _ := fun i => proper_tn (P := P) (h := h)
    (γ := fun x => (![γ x i, a x] : Fin 2 → Ray)) N29_12Fin.frozen27_5 N28_2Proof.n28_2 flow2 (by norm_num) lam_two
    ![z, w] ![ang θ b i, θ] (apart_ang hb i) hU hUt hUc hmh hlaw fun j => by
      fin_cases j
      · exact hrs i
      · exact ha.2.2
  filter_upwards [ae_all_iff.2 hpair] with x hx hal hgood hwc
  obtain ⟨-, e, he, hW⟩ := hgood
  obtain ⟨hY, hYx⟩ := union_of he
  set Y := uf U T z (γ x)
  have hB : Rg (sd 2) (around U w) (a x) ∧ Fine (around U w) (a x) := (hx 0).1 1
  have hA : ∀ i, Rg (sd 2) (around U z) (γ x i) ∧ Fine (around U z) (γ x i) := fun i => (hx i).1 0
  have hpos : ∀ i, ∀ s ≤ T, posAt (around U z) (γ x i) s = (e i).η s := fun i =>
    front_pos (hA i).1 (hA i).2 (hal i) (he i).1 (he i).2
  set y : ℝ → ℂ := (Passage.fromRay U w (a x) (sd 2) θ 0).pos with hy
  have hyp : ∀ t ∈ Alive (around U w) (a x), y t = posAt (around U w) (a x) t + w := fun t ht => hB.2.pos_eq ht
  have key := wall_det (D := fun i => hd 2 (ang θ b i) θ) (A := Alive (around U w) (a x)) (y := y) (w := w)
    (fun i => ((he i).1.ridge z).cont) hY hYx hW (isOpen_alive hB.2.walks) (fun t ht => low_alive ht)
    (fun t ht => locArc_of ((hB.2.isPath (p := sd 2) (θ := θ) (j := 0)).arc t ht)) ?_ hwc (dir_ang hb) ?_
  · refine disjoint_left.2 fun v hv hvQ => ?_
    rcases (N30_5FinCod.mem_range hB.1).1 hv with rfl | ⟨u, n, hu, rfl⟩
    · exact hwc (subset_closure hvQ)
    · have hua : u ∈ Alive (around U w) (a x) := ⟨n, hu⟩
      refine key u hua ?_
      rw [hyp u hua, (hB.2.walks.read hu).2]; exact hvQ
  · have h1 : Tendsto (fun t => ((a x) 0).η t + w) atBot (𝓝 (0 + w)) := (hB.1.adm 0).tendsto.add_const w
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_le_atBot (Ray.endTime (around U w) (a x) 0)] with t ht
    rw [hyp t ⟨0, ht⟩, (hB.2.walks.read ht).2]
  · intro i s hs t ht hst
    have hsA : s ∈ Alive (around U z) (γ x i) := low_alive (hal i) hs.le
    have e1 : ∀ r ≤ T, (Passage.fromRay U z (γ x i) (sd 2) (ang θ b i) 0).pos r = pos (e i) z r := fun r hr => by
      rw [(hA i).2.pos_eq (low_alive (hal i) hr), hpos i r hr]; rfl
    have h1 := (hx i).2 s hsA t ht ((e1 s hs.le).trans hst)
    exact Tn.germ (germ_of_eq (eventually_of_mem (Iio_mem_nhds hs) fun r hr => e1 r (le_of_lt hr)))
      (Germ.refl _ _) h1

end IGBlueprint.Lib.N39_2Fin
