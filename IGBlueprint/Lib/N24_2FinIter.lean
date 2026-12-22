import IGBlueprint.Lib.N24_2FinCut
import IGBlueprint.Lib.N2_3Graph

/-!
# Node 24.2: the field determines the path

`ae_step`: along a rational time `s`, the code of the past and the recharted field determine the next
short piece of the path, by one function outside a null set. `path_eq`: two good paths for which all
these readings hold and which carry the same field agree. `recovers_of_core`: hence a law with the
property `Core` is carried by the graph of a Borel function of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N35_2Fin (Cls Good)

variable {q μ b C ε α σ : ℝ} {a : CircleWord} {r r' : Radial} {δ : ℝ≥0}
  {L : CircleWord → Measure DiskPair} {P : Measure DiskPair}

/-- The graph clause of node 24.1. -/
def GraphClause : Prop := ∀ (q b C : ℝ) (o : Opening), 0 < q → o.valid →
  ∀ J, DiskSurvival q b C o.a J → o.graph q b C J

/-- **One step of the reading.** -/
theorem ae_step (h24 : GraphClause) (hq : 0 < q) (hL : DiskKernels q b C L) (hε : 0 < ε)
    (ha : Cls a ε a) (hP : Core q (b/Real.sqrt q) a (L a) P) (s : ℚ≥0) (hδ : (δ : ℝ) < 1 / 65536) :
    ∃ g : RadialCode × DiskField → RadialCode, ∀ᵐ x ∂P,
      g (cod s x.1, (Rm (a.strength q) (chi q) b s x).2) =
        Xi (cod δ (Rm (a.strength q) (chi q) b s x).1) := by
  have := hP.prob
  obtain ⟨κ, hκm, hκ⟩ := exists_kappa (Q := P) (a.strength q) (chi q) b s
  have hXm : Measurable fun x : DiskPair => Xi (cod δ x.1) :=
    measurable_Xi.comp ((measurable_cod δ).comp measurable_fst)
  have hK : ProbKernelOn (univ : Set RadialCode) fun z => κ z :=
    ⟨⟨fun z => κ z, κ.measurable, fun _ _ => rfl⟩, fun z _ => inferInstance⟩
  obtain ⟨g, hg, hge⟩ := N2_3Graph.exists_uniform_graph (Θ := RadialCode) (R := DiskPair)
    (Y := DiskField) (Z := RadialCode) hK (F := fun _ x => x.2) (G := fun _ x => Xi (cod δ x.1))
    (measurable_snd.comp measurable_snd) (hXm.comp measurable_snd)
  refine ⟨g, ?_⟩
  have h1 : ∀ᵐ z ∂P.map (fun x => cod s x.1), ∀ᵐ x ∂κ z, g (z, x.2) = Xi (cod δ x.1) := by
    filter_upwards [kappa_surv hq hL hε ha hP s hκ] with z hz
    exact hge z (mem_univ _) (read_first h24 hq hε hz.1 hz.2 hδ)
  have hS : MeasurableSet {p : RadialCode × DiskPair | g (p.1, p.2.2) = Xi (cod δ p.2.1)} :=
    measurableSet_eq_fun (hg.comp (measurable_fst.prodMk measurable_snd.snd)) (hXm.comp measurable_snd)
  have h2 : ∀ᵐ p ∂(P.map fun x => cod s x.1) ⊗ₘ κ, g (p.1, p.2.2) = Xi (cod δ p.2.1) :=
    (Measure.ae_compProd_iff hS).2 h1
  rw [← hκ.map_eq] at h2
  exact ae_of_ae_map (hκ.mF.prodMk hκ.mG) h2

/-! ### Uniform continuity -/

/-- The step sizes. -/
def st (n : ℕ) : ℚ≥0 := (1 / 2) ^ (n + 17)

theorem st_cast (n : ℕ) : ((st n : ℝ≥0) : ℝ) = (1 / 2) ^ (n + 17) := by
  simp [st]

theorem st_small (n : ℕ) : ((st n : ℝ≥0) : ℝ) < 1 / 65536 := by
  rw [st_cast]
  calc ((1 : ℝ) / 2) ^ (n + 17) ≤ (1 / 2) ^ 17 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ < 1 / 65536 := by norm_num

theorem st_pos (n : ℕ) : 0 < (st n : ℝ≥0) := by
  have : (0 : ℝ) < ((st n : ℝ≥0) : ℝ) := by rw [st_cast]; positivity
  exact_mod_cast this

theorem tendsto_st : Tendsto (fun n => ((st n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
  simp only [st_cast]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 17)

/-- Small oscillation on all short intervals before `T`. -/
theorem small_osc {W : Angle} (hW : Continuous W) (T : ℝ≥0) :
    ∀ᶠ n in atTop, ∀ s ≤ T, ∀ u ≤ (st n : ℝ≥0), |W (s + u) - W s| ≤ 1 / 128 := by
  have hu := isCompact_Icc (a := (0 : ℝ≥0)) (b := T + 1) |>.uniformContinuousOn_of_continuous hW.continuousOn
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.1 hu (1 / 128) (by norm_num)
  filter_upwards [tendsto_st.eventually (gt_mem_nhds hη)] with n hn s hs u hun
  have hu1 : u ≤ 1 := by
    have h1 : ((st n : ℝ≥0) : ℝ) ≤ 1 := (st_small n).le.trans (by norm_num)
    exact hun.trans (by exact_mod_cast h1)
  have h2 := h (s + u) ⟨zero_le, add_le_add hs hu1⟩ s ⟨zero_le, hs.trans (le_add_of_nonneg_right zero_le)⟩ (by
    rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg u.coe_nonneg]
    exact lt_of_le_of_lt (NNReal.coe_le_coe.2 hun) hn)
  rw [Real.dist_eq] at h2
  exact h2.le

/-! ### The two paths -/

theorem cod_zero {r r' : Radial} (h : Rg q μ a ε a r) (h' : Rg q μ a ε a r') : cod 0 r = cod 0 r' := by
  have e := h.start.trans h'.start.symm
  refine cod_congr h.gp.cset h.gp.life h'.gp.cset h'.gp.life (fun u hu => ?_) fun u hu i => ?_
  · rw [nonpos_iff_eq_zero.1 hu]; exact congrArg CircleWord.w e
  · rw [nonpos_iff_eq_zero.1 hu]
    by_cases hi : i < a.data.length
    · have h1 := congrArg CircleWord.data e
      have h2 := List.ofFn_injective h1
      exact congrArg Prod.fst (congrFun h2 ⟨i, hi⟩)
    · rw [h.good.zero i (not_lt.1 hi), h'.good.zero i (not_lt.1 hi)]

/-- The readings hold along the path `r` with the field `k`. -/
def Reads (α σ b : ℝ) (g : ℚ≥0 → ℕ → RadialCode × DiskField → RadialCode) (r : Radial) (k : DiskField) : Prop :=
  ∀ s n, g s n (cod s r, r.rechart α σ b s k) = Xi (cod (st n) (r.rest s))

theorem cod_grid {g : ℚ≥0 → ℕ → RadialCode × DiskField → RadialCode} {k : DiskField}
    (h : Rg q μ a ε a r) (h' : Rg q μ a ε a r') (hr : Reads α σ b g r k) (hr' : Reads α σ b g r' k)
    {T : ℝ≥0} {n : ℕ} (ho : ∀ s ≤ T, ∀ u ≤ (st n : ℝ≥0), |r.W (s + u) - r.W s| ≤ 1 / 128)
    (ho' : ∀ s ≤ T, ∀ u ≤ (st n : ℝ≥0), |r'.W (s + u) - r'.W s| ≤ 1 / 128) (m : ℕ) :
    ((m * st n : ℚ≥0) : ℝ≥0) ≤ T + st n → cod ((m * st n : ℚ≥0) : ℝ≥0) r = cod ((m * st n : ℚ≥0) : ℝ≥0) r' := by
  induction m with
  | zero => intro _; simpa using cod_zero h h'
  | succ m ih =>
    intro hm
    set s : ℚ≥0 := m * st n with hs
    have hsum : (((m + 1 : ℕ) * st n : ℚ≥0) : ℝ≥0) = (s : ℝ≥0) + (st n : ℝ≥0) := by
      rw [hs]; push_cast; ring
    rw [hsum] at hm ⊢
    have hsT : (s : ℝ≥0) ≤ T := le_of_add_le_add_right hm
    have e := ih (hsT.trans (le_add_of_nonneg_right zero_le))
    have hinv : r.inv s = r'.inv s := by
      rw [← inv_stp le_rfl r, ← inv_stp le_rfl r', ← decode_cod h.gp.cset h.gp.life,
        ← decode_cod h'.gp.cset h'.gp.life, e]
    have h1 := hr s n
    have h2 := hr' s n
    rw [← e, ← rechart_congr hinv, h1] at h2
    have hm1 : cod (st n) (r.rest s) ∈ Osc :=
      (osc_cod (rest_mem_Cset h.gp.cset s) (rest_life h.gp.life s) _).2 fun u hu => by
        have := ho s hsT u hu
        show |r.W (s + u) - r.W (s + 0)| ≤ _
        rwa [add_zero]
    have hm2 : cod (st n) (r'.rest s) ∈ Osc :=
      (osc_cod (rest_mem_Cset h'.gp.cset s) (rest_life h'.gp.life s) _).2 fun u hu => by
        have := ho' s hsT u hu
        show |r'.W (s + u) - r'.W (s + 0)| ≤ _
        rwa [add_zero]
    rw [Xi, Xi, ite_eq_left hm1, ite_eq_left hm2] at h2
    rw [← glue_cod h.gp.cset h.gp.life, ← glue_cod h'.gp.cset h'.gp.life, e, h2]

/-- **The same field gives the same path.** -/
theorem path_eq {g : ℚ≥0 → ℕ → RadialCode × DiskField → RadialCode} {k : DiskField}
    (h : Rg q μ a ε a r) (h' : Rg q μ a ε a r') (hr : Reads α σ b g r k) (hr' : Reads α σ b g r' k) :
    r = r' := by
  have key : ∀ u : ℝ≥0, r.W u = r'.W u ∧ ∀ i, r.V i u = r'.V i u := by
    intro u
    obtain ⟨n, ho, ho'⟩ := ((small_osc h.gp.cset.1 u).and (small_osc h'.gp.cset.1 u)).exists
    have hst := st_pos n
    set m := ⌈u / (st n : ℝ≥0)⌉₊ with hm
    have h1 : u ≤ ((m * st n : ℚ≥0) : ℝ≥0) := by
      push_cast
      rw [← div_le_iff₀ hst]; exact Nat.le_ceil _
    have h2 : ((m * st n : ℚ≥0) : ℝ≥0) ≤ u + st n := by
      push_cast
      have h3 : (m : ℝ≥0) ≤ u / (st n : ℝ≥0) + 1 := (Nat.ceil_lt_add_one zero_le).le
      calc (m : ℝ≥0) * st n ≤ (u / (st n : ℝ≥0) + 1) * st n := by gcongr
        _ = u + st n := by rw [add_mul, div_mul_cancel₀ _ hst.ne', one_mul]
    have e := cod_grid h h' hr hr' ho ho' m h2
    have e2 : stp ((m * st n : ℚ≥0) : ℝ≥0) r = stp ((m * st n : ℚ≥0) : ℝ≥0) r' := by
      rw [← decode_cod h.gp.cset h.gp.life, ← decode_cod h'.gp.cset h'.gp.life, e]
    refine ⟨?_, fun i => ?_⟩
    · rw [← stp_W h1 r, ← stp_W h1 r', e2]
    · rw [← stp_V h1 r, ← stp_V h1 r', e2]
  obtain ⟨W, V, l⟩ := r
  obtain ⟨W', V', l'⟩ := r'
  have hl : l = l' := h.gp.life.trans h'.gp.life.symm
  have hW : W = W' := funext fun u => (key u).1
  have hV : V = V' := funext fun i => funext fun u => (key u).2 i
  rw [hW, hV, hl]

/-- **A law with the property `Core` is carried by the graph of a function of the field.** -/
theorem recovers_of_core (h24 : GraphClause) (hq : 0 < q) (hL : DiskKernels q b C L) (ha : a.legal)
    (hP : Core q (b/Real.sqrt q) a (L a) P) :
    ∃ f : DiskField → Radial, Measurable f ∧ ∀ᵐ x ∂P, x.1 = f x.2 := by
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls ha
  have := hP.prob
  choose g hg using fun (s : ℚ≥0) (n : ℕ) => ae_step h24 hq hL hε hcl hP s (st_small n)
  have hR : ∀ᵐ x ∂P, Rg q (b / Real.sqrt q) a ε a x.1 :=
    ae_pair hP.fst (ae_rg (μ := b / Real.sqrt q) hq hε hcl)
  have hall : ∀ᵐ x ∂P, Reads (a.strength q) (chi q) b g x.1 x.2 := by
    have h1 : ∀ᵐ x ∂P, ∀ s n, g s n (cod s x.1, (Rm (a.strength q) (chi q) b s x).2) =
        Xi (cod (st n) (Rm (a.strength q) (chi q) b s x).1) :=
      ae_all_iff.2 fun s => ae_all_iff.2 fun n => hg s n
    filter_upwards [h1, hR] with x h1 h2 s n
    have h3 := h1 s n
    rwa [Rm_eq _ _ _ _ h2.gp.cset] at h3
  exact N26_1Fin.inj_factor (P := P) (stdAe_pair (hR.mono fun x hx => hx.gp.cset)) (F := Prod.snd)
    measurable_snd.aemeasurable (G := Prod.fst) measurable_fst.aemeasurable (c := encodeRadial)
    (d := decodeRadial) measurable_encodeRadial measurable_decodeRadial
    (hR.mono fun x hx => decodeRadial_encode hx.gp.cset)
    (E := {x | Rg q (b / Real.sqrt q) a ε a x.1 ∧ Reads (a.strength q) (chi q) b g x.1 x.2})
    (by filter_upwards [hR, hall] with x h1 h2; exact ⟨h1, h2⟩) (by
      rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ hxy
      exact path_eq h1 h3 h2 (by rw [show x.2 = y.2 from hxy]; exact h4))

end IGBlueprint.Lib.N24_2Fin
