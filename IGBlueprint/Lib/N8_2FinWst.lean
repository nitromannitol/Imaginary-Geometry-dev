import IGBlueprint.Lib.N8_2FinHgt
import IGBlueprint.Lib.N8_1FinWeak
import IGBlueprint.Lib.N8_1FinFit

/-!
# Node 8.2: values near the start of the last piece, as functions of the marks

`vst β d (p, q, y)`: the wall with bottom zero and the steps `2` at `p`, `β` at `p + q` and `d i` at
`p + y i`. After the first connector its pass is at the word `cw k β p q (y, d)`. `Fv`: the values of
the pass, extended by zero; they are lower semicontinuous in `(p, q, y)` (`lsc_Fv`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (valid_iff val_eq)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {u : Wall}

/-- A pass is regular for continuous payoffs. -/
theorem gd_cont (hk : ordinary k) (hD : Dbl k s u) {Φ : Curve → ℝ≥0∞} (hΦ : Continuous Φ) (n : ℕ) :
    gd k s Φ (fun _ => True) (fun _ => True) n (ini k s u) := by
  have := hD.prob
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hC := chain_of_fresh (s := s) hk hD.smp hD.up (fun _ => rfl) (fun _ => rfl)
    (measurable_id (α := Unit))
  have g1 : AEMeasurable (fun h => Φ (upPass k s u h).arc) ((passWord k s u).field k) :=
    (hΦ.measurable.comp measurable_fst).comp_aemeasurable hD.meas
  have e0 : ∀ N, Chain.run k s (fun _ : HField => id ()) (fun n h => st ((upPass k s u h).cursor n))
      (fun n h => ((upPass k s u h).cursor n).done = true)
      (fun n h => ((upPass k s u h).cursor n).past) (fun _ => Φ) 0 N =
      fun h => if ((upPass k s u h).cursor N).done = true then Φ (upPass k s u h).arc
        else 0 := by
    intro N
    funext h
    unfold Chain.run
    by_cases hd : ((upPass k s u h).cursor N).done = true
    · rw [ite_eq_left hd, ite_eq_left hd]
      beta_reduce
      rw [cursor_end hd]
      rfl
    · rw [ite_eq_right hd, ite_eq_right hd]
      rfl
  have hm0 : AEMeasurable (fun h => if ((upPass k s u h).cursor (0 + n)).done = true then
      Φ (upPass k s u h).arc else 0) ((passWord k s u).field k) :=
    (g1.indicator₀ (hC.dm (0 + n))).congr (.of_forall fun h => ind_ite _ _ h)
  rw [← e0] at hm0
  have h3 := hC.good hD.smp hk (G := fun _ _ => True) (I := fun _ _ => True)
    (fun n => .of_forall fun _ _ => trivial) (fun n => .of_forall fun _ _ => trivial) hm0
  obtain ⟨h, h4⟩ := h3.exists
  exact h4 Bool.false_ne_true

theorem pay_const {Φ : Curve → ℝ≥0∞} (hΦ : Continuous Φ) {us : ℕ → Wall} {u : Wall} :
    Pay k s us u (fun _ => Φ) Φ (fun _ _ => True) fun _ => True := by
  intro ns _ X x c hC hX hx _ hEx _ _
  have hw := ends_walk hEx
  exact (hΦ.tendsto _).comp (arcOf_tendsto hC (fun j => (hX j).trav) hx.trav
    (tendsto_const_nhds (x := c)) (fun _ => hw) hw)

/-- Values are continuous along moving walls for a continuous payoff. -/
theorem val_ini_tendsto (hk : ordinary k) (HD : ∀ u : Wall, u.valid → Dbl k s u) {Φ : Curve → ℝ≥0∞}
    (hΦ : Continuous Φ) {M : ℝ≥0∞} (hM : M ≠ ⊤) (hb : ∀ c, Φ c ≤ M) (n : ℕ) {us : ℕ → Wall} {u : Wall}
    (h : Mov u us) (hv : ∀ j, (us j).valid) :
    Tendsto (fun j => val k s Φ n (ini k s (us j))) atTop (𝓝 (val k s Φ n (ini k s u))) :=
  val_lim hk (aeFit hk s) hM n (pay_const hΦ) (fun _ => hb) (cv_ini h) (fun j => inv_ini (hv j))
    (inv_ini h.1) (fun j => gd_cont hk (HD _ (hv j)) hΦ n) (gd_cont hk (HD _ h.1) hΦ n)

variable {m : ℕ}

/-- The marks at `y` with the weights `d`. -/
def mk (d y : Fin m → ℝ) : Marks := List.ofFn fun i => (y i, d i)

theorem mem_mk {d y : Fin m → ℝ} {a : ℝ × ℝ} : a ∈ mk d y ↔ ∃ i, (y i, d i) = a := by
  unfold mk
  rw [List.mem_ofFn]

theorem mk_pairwise {d y : Fin m → ℝ} (h : StrictMono y) : (mk d y).Pairwise fun a b => a.1 < b.1 := by
  unfold mk
  rw [List.pairwise_ofFn]
  exact fun i j hij => h hij

theorem mk_map (d y : Fin m → ℝ) (f : ℝ → ℝ) : (mk d y).map (fun a => (f a.1, a.2)) = mk d fun i => f (y i) := by
  unfold mk
  rw [List.map_ofFn]
  rfl

theorem mk_sum (d y : Fin m → ℝ) (r : ℝ) : ((mk d y).map fun a => if a.1 ≤ r then a.2 else 0).sum =
    ∑ i, if y i ≤ r then d i else 0 := by
  unfold mk
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

/-- The wall of the marks `(p, q, y)`. -/
def vst (β : ℝ) (d : Fin m → ℝ) (x : ℝ × ℝ × (Fin m → ℝ)) : Wall :=
  ⟨0, (x.1, 2) :: (x.1 + x.2.1, β) :: mk d fun i => x.1 + x.2.2 i⟩

/-- The positions in strict order. -/
def Pos (m : ℕ) : Set (ℝ × ℝ × (Fin m → ℝ)) :=
  {x | 0 < x.1 ∧ 0 < x.2.1 ∧ (∀ i, x.2.1 < x.2.2 i) ∧ ∀ i j, i < j → x.2.2 i < x.2.2 j}

theorem isOpen_pos : IsOpen (Pos m) := by
  have e : Pos m = {x | 0 < x.1} ∩ {x | 0 < x.2.1} ∩ (⋂ i, {x | x.2.1 < x.2.2 i}) ∩
      ⋂ i, ⋂ j, {x | i < j → x.2.2 i < x.2.2 j} := by
    ext x
    simp only [Pos, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    tauto
  rw [e]
  refine (((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const (by fun_prop))).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop))).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
  by_cases h : i < j
  · simp only [h, forall_const]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  · simp only [h, IsEmpty.forall_iff, setOf_true]
    exact isOpen_univ

variable {β : ℝ} {d : Fin m → ℝ} {x : ℝ × ℝ × (Fin m → ℝ)}

theorem vst_valid (h : x ∈ Pos m) : (vst β d x).valid := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (valid_iff _).2 ⟨?_, fun a ha => ?_⟩
  · refine List.pairwise_cons.2 ⟨fun a ha => ?_, List.pairwise_cons.2 ⟨fun a ha => ?_, ?_⟩⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · show x.1 < x.1 + x.2.1; linarith
      · obtain ⟨i, rfl⟩ := mem_mk.1 ha
        show x.1 < x.1 + x.2.2 i; linarith [h3 i]
    · obtain ⟨i, rfl⟩ := mem_mk.1 ha
      show x.1 + x.2.1 < x.1 + x.2.2 i; linarith [h3 i]
    · exact mk_pairwise fun i j hij => add_lt_add_right (h4 i j hij) _
  · rcases List.mem_cons.1 ha with rfl | ha
    · exact h1
    rcases List.mem_cons.1 ha with rfl | ha
    · show 0 < x.1 + x.2.1; linarith
    · obtain ⟨i, rfl⟩ := mem_mk.1 ha
      show 0 < x.1 + x.2.2 i; linarith [h3 i]

theorem vst_mov (h : x ∈ Pos m) {xs : ℕ → ℝ × ℝ × (Fin m → ℝ)} (hx : Tendsto xs atTop (𝓝 x)) :
    Mov (vst β d x) fun j => vst β d (xs j) := by
  refine ⟨vst_valid h, ?_, fun i => ?_⟩
  · filter_upwards [hx.eventually (isOpen_pos.mem_nhds h)] with j hj
    refine ⟨vst_valid hj, rfl, ?_⟩
    simp only [vst, List.map_cons, mk, List.map_ofFn, Function.comp_def]
  · have h1 : Tendsto (fun j => (xs j).1) atTop (𝓝 x.1) := (continuous_fst.tendsto x).comp hx
    have h2 : Tendsto (fun j => (xs j).2.1) atTop (𝓝 x.2.1) :=
      ((continuous_fst.comp continuous_snd).tendsto x).comp hx
    rcases i with _ | _ | i
    · exact h1
    · exact h1.add h2
    · simp only [vst, List.getD_cons_succ, mk]
      by_cases hi : i < m
      · simp only [List.getD_eq_getElem _ _ (by simpa using hi : i < (List.ofFn _).length), List.getElem_ofFn]
        refine h1.add ?_
        have h3 : Continuous fun x : ℝ × ℝ × (Fin m → ℝ) => x.2.2 ⟨i, hi⟩ := by fun_prop
        exact (h3.tendsto x).comp hx
      · simp only [List.getD_eq_default _ _ (by simpa using hi : (List.ofFn _).length ≤ i)]
        exact tendsto_const_nhds

/-- The word of the pass along `vst` after the first connector. -/
theorem vst_root (hk : ordinary k) (hβ : -2 < β) (hd : ∀ i, d i ≠ 0) (h : x ∈ Pos m) :
    Rel k .right ((passWord k .right (vst β d x)).atNewRoot k x.1) (cw k β x.1 x.2.1 (mk d x.2.2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := id h
  refine root_rel hk (vst_valid h) hβ h1 h2.le (mk_pairwise fun i j hij => h4 i j hij) (fun a ha => ?_)
    (fun r hr hrp => ?_) fun y hy => ?_
  · obtain ⟨i, rfl⟩ := mem_mk.1 ha
    exact ⟨h3 i, hd i⟩
  · rw [val_eq]
    show 0 + _ = _
    rw [zero_add]
    refine sum_none fun a ha => ?_
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hrp
    rcases List.mem_cons.1 ha with rfl | ha
    · show r < x.1 + x.2.1; linarith
    · obtain ⟨i, rfl⟩ := mem_mk.1 ha
      show r < x.1 + x.2.2 i; linarith [h3 i]
  · rw [val_eq]
    simp only [vst, List.map_cons, List.sum_cons, mk_sum]
    rw [ite_eq_left (by linarith : x.1 ≤ y + x.1), zero_add]
    congr 2
    · exact if_congr ⟨fun h => by linarith, fun h => by linarith⟩ rfl rfl
    · exact Finset.sum_congr rfl fun i _ => if_congr ⟨fun h => by linarith, fun h => by linarith⟩ rfl rfl

/-- The values of the pass along `vst`, extended by zero. -/
def Fv (k β : ℝ) (d : Fin m → ℝ) (Φ : Curve → ℝ≥0∞) (n : ℕ) (x : ℝ × ℝ × (Fin m → ℝ)) : ℝ≥0∞ :=
  if x ∈ Pos m then val k .right Φ n (ini k .right (vst β d x)) else 0

theorem lsc_Fv (hk : ordinary k) (HD : ∀ u : Wall, u.valid → Dbl k .right u) {Φ : Curve → ℝ≥0∞}
    (hΦ : Continuous Φ) {M : ℝ≥0∞} (hM : M ≠ ⊤) (hb : ∀ c, Φ c ≤ M) (n : ℕ) :
    LowerSemicontinuous (Fv k β d Φ n) := by
  intro x a ha
  by_cases hx : x ∈ Pos m
  · have h1 : Tendsto (Fv k β d Φ n) (𝓝 x) (𝓝 (Fv k β d Φ n x)) := by
      refine tendsto_of_seq_tendsto fun xs hxs => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hxs.eventually (isOpen_pos.mem_nhds hx))
      have hxs' : Tendsto (fun j => xs (j + N)) atTop (𝓝 x) := hxs.comp (tendsto_add_atTop_nat N)
      refine (tendsto_add_atTop_iff_nat N).1 ?_
      have h2 := val_ini_tendsto hk HD hΦ hM hb n (vst_mov (β := β) (d := d) hx hxs') fun j =>
        vst_valid (hN _ (Nat.le_add_left _ _))
      have e : ∀ {z}, z ∈ Pos m → Fv k β d Φ n z = val k .right Φ n (ini k .right (vst β d z)) :=
        fun hz => ite_eq_left hz
      rw [e hx]
      refine h2.congr fun j => ?_
      exact (e (hN _ (Nat.le_add_left _ _))).symm
    exact h1.eventually (lt_mem_nhds ha)
  · have e : Fv k β d Φ n x = 0 := ite_eq_right hx
    rw [e] at ha
    exact absurd ha not_lt_zero

theorem Fv_le (hk : ordinary k) {Φ : Curve → ℝ≥0∞} {M : ℝ≥0∞} (hb : ∀ c, Φ c ≤ M) (n : ℕ)
    (x : ℝ × ℝ × (Fin m → ℝ)) : Fv k β d Φ n x ≤ M := by
  unfold Fv
  split_ifs
  exacts [val_le hk hb _ _, zero_le]

end IGBlueprint.Lib.N8_2Fin
