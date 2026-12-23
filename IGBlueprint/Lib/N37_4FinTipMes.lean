import IGBlueprint.Lib.N37_4FinTipSam
import IGBlueprint.Lib.N37_4FinGrpMst

/-!
# Node 37.4: the record at a free tip is measurable

`measurable_free`: the curves with a free tip form a measurable set. `aem_bt`: the part of the second ray from the opening of a face up to a
fixed time. `null_ev`, `aem_tt`, `aem_ft`: the event of a stop at a free tip, its time and the record up to it are measurable for each law
of good rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive encR decR)
open IGBlueprint.Lib.N30_4FinCod (cη measurable_cη cη_apply)

/-! ### Free tips -/

local notation "𝕀" => unitInterval

theorem closed_coin {K : Set (𝕀 × 𝕀)} (hK : IsClosed K) : IsClosed {f : C(𝕀, Sph) | ∃ z ∈ K, f z.1 = f z.2} := by
  have h1 : IsClosed {z : (𝕀 × 𝕀) × C(𝕀, Sph) | z.1 ∈ K ∧ z.2 z.1.1 = z.2 z.1.2} :=
    (hK.preimage continuous_fst).inter (isClosed_eq (by fun_prop) (by fun_prop))
  have h2 := isClosedMap_snd_of_compactSpace _ h1
  convert h2 using 1
  ext f
  constructor
  · rintro ⟨z, hz, he⟩; exact ⟨(z, f), ⟨hz, he⟩, rfl⟩
  · rintro ⟨⟨z, f'⟩, ⟨hz, he⟩, rfl⟩; exact ⟨z, hz, he⟩

theorem run_mk (c : Curve) (t : 𝕀) : c.run t = c.rep t := N1_2.run_eq_rep c t

/-- The end is visited before the time `1 - 1/(n+2)`. -/
def Kn (n : ℕ) : Set (𝕀 × 𝕀) := {z | (z.1 : ℝ) ≤ 1 - 1 / (n + 2) ∧ z.2 = 1}

/-- Two times after `1 - 1/(n+2)` at distance at least `1/(m+1)`. -/
def Dn (n m : ℕ) : Set (𝕀 × 𝕀) := {z | 1 - 1 / ((n : ℝ) + 2) ≤ z.1 ∧ (z.1 : ℝ) + 1 / (m + 1) ≤ z.2}

theorem free_iff (C : Window) (c : Curve) : atFreeTip C c ↔
    c.run 1 ∈ onSphere C ∧ (∀ n, ¬ ∃ z ∈ Kn n, c.rep z.1 = c.rep z.2) ∧ ∃ n, ∀ m, ¬ ∃ z ∈ Dn n m, c.rep z.1 = c.rep z.2 := by
  have key : ∀ n : ℕ, (1 : ℝ) - 1 / (n + 2) ∈ Ioo (0 : ℝ) 1 := fun n => by
    have h1 : (0 : ℝ) < n + 2 := by positivity
    have h2 : (1 : ℝ) / (n + 2) < 1 := by rw [div_lt_one h1]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact ⟨by linarith, by linarith [div_pos one_pos h1]⟩
  have small : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, (1 : ℝ) / (n + 1) < ε := fun ε h => exists_nat_one_div_lt h
  have small2 : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, (1 : ℝ) / (n + 2) < ε := fun ε h => by
    obtain ⟨n, hn⟩ := small ε h
    exact ⟨n, (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hn⟩
  constructor
  · rintro ⟨-, h1, h2, t, ht, hinj⟩
    refine ⟨h1, ?_, ?_⟩
    · rintro n ⟨⟨x, y⟩, ⟨hx, rfl⟩, he⟩
      have : (x : ℝ) ∈ c.times c.finish := ⟨x.2, by rw [run_mk]; exact he.trans (run_mk c 1).symm⟩
      rw [h2, mem_singleton_iff] at this
      have h3 := (key n).2
      change (x : ℝ) ≤ _ at hx
      linarith
    · obtain ⟨n, hn⟩ := small2 (1 - t) (by linarith [ht.2])
      refine ⟨n, ?_⟩
      rintro m ⟨⟨x, y⟩, ⟨hx, hxy⟩, he⟩
      change 1 - 1 / ((n : ℝ) + 2) ≤ x at hx
      change (x : ℝ) + 1 / (m + 1) ≤ y at hxy
      have hm : (0 : ℝ) < 1 / (m + 1) := by positivity
      have := hinj (show (x : ℝ) ∈ Icc t 1 from ⟨by linarith, x.2.2⟩) (show (y : ℝ) ∈ Icc t 1 from ⟨by linarith, y.2.2⟩)
        (by rw [run_mk, run_mk]; exact he)
      linarith
  · rintro ⟨h1, h2, n, h3⟩
    have hinj : InjOn c.run (Icc (1 - 1 / ((n : ℝ) + 2)) 1) := by
      have key2 : ∀ x ∈ Icc (1 - 1 / ((n : ℝ) + 2)) 1, ∀ y ∈ Icc (1 - 1 / ((n : ℝ) + 2)) 1, c.run x = c.run y → ¬ x < y := by
        intro x hx y hy he hlt
        obtain ⟨m, hm⟩ := small (y - x) (by linarith)
        have h0 := (key n).1.le
        refine h3 m ⟨(⟨x, h0.trans hx.1, hx.2⟩, ⟨y, h0.trans hy.1, hy.2⟩), ⟨hx.1, by show x + _ ≤ y; linarith⟩, ?_⟩
        rw [← run_mk, ← run_mk]; exact he
      intro x hx y hy he
      exact le_antisymm (not_lt.1 (key2 y hy x hx he.symm)) (not_lt.1 (key2 x hx y hy he))
    refine ⟨?_, h1, ?_, _, key n, hinj⟩
    · have hk := key n
      refine ⟨_, ⟨_, ⟨hk.1.le, hk.2.le⟩, rfl⟩, _, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, fun he => hk.2.ne ?_⟩
      exact hinj ⟨le_rfl, hk.2.le⟩ ⟨hk.2.le, le_rfl⟩ he
    · refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 ⟨⟨zero_le_one, le_rfl⟩, rfl⟩)
      by_contra hne
      have hlt : x < 1 := lt_of_le_of_ne hx.1.2 hne
      obtain ⟨k, hk⟩ := small2 (1 - x) (by linarith)
      refine h2 k ⟨(⟨x, hx.1⟩, 1), ⟨by show x ≤ _; linarith, rfl⟩, ?_⟩
      rw [← run_mk, ← run_mk]; exact hx.2

/-- **The curves with a free tip in `C`.** -/
theorem measurable_free (C : Window) : MeasurableSet {c : Curve | atFreeTip C c} := by
  have hr := CurveRepMeasurable.measurable_rep
  have h0 : MeasurableSet {c : Curve | c.run 1 ∈ onSphere C} :=
    N1_1.measurable_run 1 (OnePoint.isOpenEmbedding_coe.isOpenMap _ C.isOpen).measurableSet
  have h1 : ∀ n, MeasurableSet {c : Curve | ∃ z ∈ Kn n, c.rep z.1 = c.rep z.2} := fun n =>
    hr (closed_coin (show IsClosed ({z : 𝕀 × 𝕀 | (z.1 : ℝ) ≤ 1 - 1 / (n + 2)} ∩ {z | z.2 = 1}) from
      (isClosed_le (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const))).measurableSet
  have h2 : ∀ n m, MeasurableSet {c : Curve | ∃ z ∈ Dn n m, c.rep z.1 = c.rep z.2} := fun n m =>
    hr (closed_coin (show IsClosed ({z : 𝕀 × 𝕀 | 1 - 1 / ((n : ℝ) + 2) ≤ z.1} ∩ {z | (z.1 : ℝ) + 1 / (m + 1) ≤ z.2}) from
      (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))).measurableSet
  have e : {c : Curve | atFreeTip C c} = {c | c.run 1 ∈ onSphere C} ∩ ((⋂ n, {c : Curve | ∃ z ∈ Kn n, c.rep z.1 = c.rep z.2}ᶜ) ∩
      ⋃ n, ⋂ m, {c : Curve | ∃ z ∈ Dn n m, c.rep z.1 = c.rep z.2}ᶜ) := by
    ext c
    rw [mem_ofPred_eq, free_iff]
    simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_compl_iff, mem_ofPred_eq]
  rw [e]
  exact h0.inter ((MeasurableSet.iInter fun n => (h1 n).compl).inter (MeasurableSet.iUnion fun n => MeasurableSet.iInter fun m => (h2 n m).compl))

/-! ### The part up to a fixed time -/

namespace Cod

variable (U C : Window)

/-- The function of the part up to the time `v`. -/
def cutT (v : ℝ) (w : Pth) (u : ℝ) : Sph :=
  if BddBelow (live U (points C) w) then pt (w (stg U v w) (min v (sInf (live U (points C) w) + (v - sInf (live U (points C) w)) * u)))
  else if u ≤ 0 then pt 0 else pt (w (stg U v w) (min v (v + Real.log u)))

variable {U C}

theorem measurable_cutT (v u : ℝ) : Measurable fun w => cutT U C v w u := by
  have h := hm_live_open (U := U) C.isOpen
  have hv : Measurable fun _ : Pth => v := measurable_const
  refine Measurable.ite h.bddBelow (measurable_val (measurable_stg hv) (hv.min (h.inf.add ((hv.sub h.inf).mul_const u)))) ?_
  by_cases hu : u ≤ 0
  · simp only [ite_eq_left hu]; exact measurable_const
  · simp only [ite_eq_right hu]; exact measurable_val (measurable_stg hv) (hv.min (hv.add_const _))

variable {q : Ray} {w : Pth} (h : Fine U q) (hw : ∀ n, (q n).η = w n)
include h hw

theorem cutT_cont (v : ℝ) : ContinuousOn (cutT U C v w) (Icc 0 1) := by
  by_cases hb : BddBelow (live U (points C) w)
  · have e : cutT U C v w = fun u => pt (w (stg U v w) (min v (sInf (live U (points C) w) + (v - sInf (live U (points C) w)) * u))) :=
      funext fun u => ite_eq_left hb
    rw [e]
    exact (OnePoint.continuous_coe.comp ((w _).continuous.comp (by fun_prop))).continuousOn
  · have e : cutT U C v w = fun u => if u ≤ 0 then pt 0 else pt (w (stg U v w) (min v (v + Real.log u))) := funext fun u => ite_eq_right hb
    rw [e]
    refine fun_cont (w _).continuous ?_ _
    rw [← hw]; exact (h.walks.geo _).1

/-- **The part up to a time, from the paths of the stages.** -/
theorem bt_eq (v : ℝ) : Bt U C q v = Curve.ofFun (cutT U C v w) := by
  obtain ⟨h1, h2, -, -⟩ := facts (C := C) h hw
  have hη : ∀ s, (Ray.atClock U q v).η s = w (stg U v w) (min v s) := fun s => by
    show (q (sInf {n | v ≤ Ray.endTime U q n})).η (min v s) = _
    simp only [end_eq hw]
    rw [hw]; rfl
  show Ray.betweenCuts U q (entry U q C) v = _
  by_cases hb : BddBelow (live U (points C) w)
  · have e : entry U q C = some (sInf (live U (points C) w)) := by unfold entry; rw [ite_eq_left (h1.2 hb), h2]
    rw [e]
    show (Ray.atClock U q v).portion (sInf (live U (points C) w)) v = _
    unfold PlaneRay.portion
    congr 1
    funext u
    rw [hη]
    exact (ite_eq_left hb).symm
  · have e : entry U q C = none := ite_eq_right (mt h1.1 hb)
    rw [e]
    show ((Ray.atClock (around U 0) q v).prefixTo v).map (translate 0) = _
    rw [map_zero, N25_6Fin.around_zero]
    unfold PlaneRay.prefixTo
    congr 1
    funext u
    rw [hη]
    exact (ite_eq_right hb).symm

end Cod

variable {p : Seed} {U C : Window} {S : PrefixStop} {J : Measure (MaxPair U)}

/-- The paths of the stages of the second ray. -/
def wOf (y : MaxPair U) : ℕ → C(ℝ, ℂ) := fun n => cη (y.1 n)

theorem measurable_wOf : Measurable (wOf : MaxPair U → ℕ → C(ℝ, ℂ)) :=
  measurable_pi_iff.2 fun n => measurable_cη.comp ((measurable_pi_apply n).comp measurable_fst)

theorem wOf_eq {y : MaxPair U} (h : TGd U y.1) (n : ℕ) : (y.1 n).η = wOf y n := funext fun t => (cη_apply (h.good n) t).symm

variable (hG : ∀ᵐ y ∂J, TGd U y.1)
include hG

theorem aem_bt (v : ℝ) : AEMeasurable (fun y : MaxPair U => Bt U C y.1 v) J := by
  refine (aem_ofFun (F := fun y : MaxPair U => Cod.cutT U C v (wOf y)) (fun u => (Cod.measurable_cutT v u).comp measurable_wOf)
    (hG.mono fun y hy => Cod.cutT_cont hy.fine (wOf_eq hy) v)).congr ?_
  exact hG.mono fun y hy => (Cod.bt_eq hy.fine (wOf_eq hy) v).symm

/-- The stop is seen at a fixed time. -/
theorem null_seen (hS : S.Valid) (u : ℝ) : NullMeasurableSet {y : MaxPair U | Seen U C S y.1 u} J := by
  have hB := aem_bt (C := C) hG u
  have h1 : NullMeasurableSet {y : MaxPair U | u ∈ Alive U y.1} J := by
    refine (MeasurableSet.iUnion fun n => measurableSet_le (measurable_const (a := u)) ((Cod.measurable_tm (U := U) n).comp measurable_wOf)).nullMeasurableSet.congr ?_
    exact hG.mono fun y hy => propext (mem_iUnion.trans (Cod.alive_iff (wOf_eq hy)).symm)
  have h2 : NullMeasurableSet {y : MaxPair U | ∃ w ∈ Ray.inFace U y.1 C, w < u} J := by
    refine (measurable_wOf ((Cod.hm_live_open (U := U) C.isOpen).lt (r := fun _ => u) measurable_const)).nullMeasurableSet.congr ?_
    exact hG.mono fun y hy => propext (by
      show (∃ t ∈ Cod.live U (points C) (wOf y), t < u) ↔ ∃ w ∈ Ray.inFace U y.1 C, w < u
      rw [Cod.inFace_eq hy.fine (wOf_eq hy)])
  have h3 : NullMeasurableSet {y : MaxPair U | Bt U C y.1 u ∈ S.hits} J := hB.nullMeasurableSet_preimage hS.1
  have h4 : NullMeasurableSet {y : MaxPair U | S.cut (Bt U C y.1 u) = Bt U C y.1 u} J :=
    hB.nullMeasurableSet_preimage (measurableSet_eq_fun hS.2.1 measurable_id)
  have h5 : NullMeasurableSet {y : MaxPair U | atFreeTip C (S.cut (Bt U C y.1 u))} J :=
    hB.nullMeasurableSet_preimage (hS.2.1 (measurable_free C))
  exact h1.inter (h2.inter (h3.inter (h4.compl.inter h5)))

theorem null_ev_lt (hS : S.Valid) (t : ℝ) : NullMeasurableSet {y : MaxPair U | Ev U C S y.1 ∧ Tt U C S y.1 < t} J := by
  have h1 : NullMeasurableSet (⋃ u : {u : ℚ // (u : ℝ) < t}, {y : MaxPair U | Seen U C S y.1 u}) J :=
    NullMeasurableSet.iUnion fun u => null_seen hG hS _
  refine h1.congr (hG.mono fun y hy => propext ?_)
  show (y ∈ ⋃ u : {u : ℚ // (u : ℝ) < t}, {y : MaxPair U | Seen U C S y.1 u}) ↔ _
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨u, hu⟩, h⟩
    obtain ⟨T, hT, hTt⟩ := (hit_rat hy.fine hS t).2 ⟨u, hu, h⟩
    exact ⟨⟨T, hT⟩, by rw [Tt_eq hy.fine hS hT]; exact hTt⟩
  · rintro ⟨h, ht⟩
    obtain ⟨u, hu, h'⟩ := (hit_rat hy.fine hS t).1 ⟨_, Tt_hit hy.fine hS h, ht⟩
    exact ⟨⟨u, hu⟩, h'⟩

/-- **The event of a stop at a free tip is measurable.** -/
theorem null_ev (hS : S.Valid) : NullMeasurableSet {y : MaxPair U | Ev U C S y.1} J := by
  refine (NullMeasurableSet.iUnion fun n : ℕ => null_ev_lt (C := C) hG hS n).congr (ae_of_all _ fun y => propext ?_)
  show (y ∈ ⋃ n : ℕ, {y : MaxPair U | Ev U C S y.1 ∧ Tt U C S y.1 < n}) ↔ _
  rw [mem_iUnion]
  exact ⟨fun ⟨n, h⟩ => h.1, fun h => (exists_nat_gt (Tt U C S y.1)).imp fun n hn => ⟨h, hn⟩⟩

/-- **The time of the stop is measurable.** -/
theorem aem_tt (hS : S.Valid) : AEMeasurable (fun y : MaxPair U => Tt U C S y.1) J := by
  refine NullMeasurable.aemeasurable (measurable_of_Iio (δ := NullMeasurableSpace (MaxPair U) J) fun t => ?_)
  show NullMeasurableSet {y : MaxPair U | Tt U C S y.1 < t} J
  have e : {y : MaxPair U | Tt U C S y.1 < t} = {y | Ev U C S y.1 ∧ Tt U C S y.1 < t} ∪ ({y | Ev U C S y.1}ᶜ ∩ {_y | (0 : ℝ) < t}) := by
    ext y
    by_cases h : Ev U C S y.1
    · simp [h]
    · have : Tt U C S y.1 = 0 := by
        have : {T | THit U C S y.1 T} = ∅ := eq_empty_of_forall_notMem fun T hT => h ⟨T, hT⟩
        unfold Tt; rw [this, Real.sInf_empty]
      simp [h, this]
  rw [e]
  exact (null_ev_lt hG hS t).union ((null_ev hG hS).compl.inter (MeasurableSet.const _).nullMeasurableSet)

/-- **The record of the ray up to a random time is measurable.** -/
theorem aem_sample {τ : MaxPair U → ℝ} (hτ : AEMeasurable τ J) : AEMeasurable (fun y : MaxPair U => encR ((RayCut.cut (τ y)).sample y.1)) J := by
  have h3 : AEMeasurable (fun y : MaxPair U => N30_2FinG.enM U (fun _ : Fin 2 => 0) (fun _ => y.1, (⟨0, .cut (τ y), false⟩ : Request 2))) J :=
    (N30_2FinG.measurable_enM U _).comp_aemeasurable
      ((measurable_pi_iff.2 fun _ => measurable_fst).aemeasurable.prodMk
        ((N30_3FinAdv.measurable_mk false).comp_aemeasurable ((aemeasurable_const (b := (0 : Fin 2))).prodMk (N25_1Fin.measurable_cutOf.comp_aemeasurable hτ))))
  refine N28_2Fin.measurable_encR.comp_aemeasurable (((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable h3).congr ?_)
  filter_upwards [hG] with y hy
  show (N30_2FinG.enM U _ _).2.2.1 = _
  rw [N30_2FinG.enM_eq (fun i k => hy.good k)]
  rfl

/-- **The record up to the stop is measurable.** -/
theorem aem_ft (hS : S.Valid) : AEMeasurable (Ft U C S) J := by
  have h1 : AEMeasurable (fun y : MaxPair U => ((true, Tt U C S y.1, encR ((RayCut.cut (Tt U C S y.1)).sample y.1)) : Bool × ℝ × N28_2Fin.RayStd)) J :=
    aemeasurable_const.prodMk ((aem_tt hG hS).prodMk (aem_sample hG (aem_tt hG hS)))
  obtain ⟨E, hE, hEe⟩ := null_ev (C := C) hG hS
  refine ⟨fun y => if y ∈ E then h1.mk _ y else (false, 0, default), Measurable.ite hE h1.measurable_mk measurable_const, ?_⟩
  filter_upwards [hEe, h1.ae_eq_mk] with y hy hm
  have : Ev U C S y.1 ↔ y ∈ E := Iff.of_eq hy
  unfold Ft
  by_cases h : y ∈ E
  · rw [ite_eq_left h, ite_eq_left (this.2 h)]; exact hm
  · rw [ite_eq_right h, ite_eq_right (mt this.1 h)]

end IGBlueprint.Lib.N37_4Fin
