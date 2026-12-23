import IGBlueprint.Lib.N72_0FinJrm
import IGBlueprint.Lib.N61_3FinDsc
import IGBlueprint.Lib.N35_4FinRad

/-!
# Node 72.0, JoinStep: the null set at all times

`fib_wish`: a legal word with the right total weight and `kap`, whose marks never meet the driver, does not charge the null set, after a turn to the start 0.
`late_wish`: the same for the later path at a time `T`, when the marks do not meet the driver from `T` on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Ltc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N21_2Fin
open InteractingSLE.Sec2.Assembly (PCode enc)
open IGBlueprint.Lib.N21_1Pair (RadialCode)
open IGBlueprint.Lib.N72_0Fin.Loj (nrm meas_nrm kap kap_tw kap_cut total_cut Inner gap0)
open IGBlueprint.Lib.N40_2Rep (tw turnA measurable_turnA)
open IGBlueprint.Lib.N36_2Fin.Rad (rot meas_rot)

variable {K : ℝ} {p : Seed}

/-- The code of the turned path and of the turned field. -/
def cdn (O : Window) (K τ w : ℝ) (y : DiskPair) : PCode × Fld O := (enc fun t => y.1.W t - w, restrictField O (nrm K τ (y.2, w)))

/-- The value of `kap` for one mark. -/
def kp (K : ℝ) (p : Seed) : ℝ := (p.exteriorSeed K).C + (p.exteriorSeed K).P + (p.exteriorSeed K).ρ * (2 * π) / (2 * √K)

theorem kap_one (v : ℝ) : kap K ((p.exteriorSeed K).C + (p.exteriorSeed K).P) (CircleWord.reciprocal 0 v (p.exteriorSeed K).ρ) = kp K p := by
  unfold kap kp
  congr 2
  refine (Fin.sum_univ_one _).trans ?_
  show (p.exteriorSeed K).ρ * (2 * π * ((1 : ℤ) : ℝ)) = _
  rw [Int.cast_one, mul_one]

theorem inner_tw {u : CircleWord} {c : ℝ} {r : Radial} (h : Inner u r) : Inner (tw c u) (turnA u.data.length c r) := by
  intro i t
  have e : (turnA u.data.length c r).gap (tw c u) i t = r.gap u (N40_2Rep.ix c u i) t := by
    show (turnA u.data.length c r).V i.val t + (tw c u).offset i - (r.W t + c) = r.V i.val t + u.offset _ - r.W t
    rw [N40_2Rep.turnA_V (i.2.trans_eq (N40_2Rep.len_tw c u)), N40_2Rep.offset_tw]; ring
  rw [e]; exact h _ _

/-- **A legal word whose marks do not meet the driver.** -/
theorem fib_wish (hK : 0 < K) (hρ : -2 < (p.exteriorSeed K).ρ) {O : Window} {ρ : ℝ} (hρ1 : ρ < 1) (hOρ : ∀ z ∈ points O, ‖z‖ < ρ) {N : Set (PCode × Fld O)}
    (hN : ∀ α β : ℚ, (0 : ℝ) ≤ α → (α : ℝ) < β → (β : ℝ) ≤ fullTurn → ∃ v : ℝ, -v ∈ Ioo (α : ℝ) β ∧
        ∀ᵐ y ∂diskK K p.b ((p.exteriorSeed K).C + (p.exteriorSeed K).P) (CircleWord.reciprocal 0 v (p.exteriorSeed K).ρ), (enc y.1.W, restrictField O y.2) ∉ N)
    {u : CircleWord} (hu : u.legal) {C : ℝ} (ht : u.total = (p.exteriorSeed K).ρ) (hk : kap K C u = kp K p) (hg : ∃ i j, u.gap i < u.gap j) :
    ∀ᵐ y ∂diskK K p.b C u, Inner u y.1 → cdn O K u.total u.w y ∉ N := by
  obtain ⟨i, j, hij⟩ := hg
  have hne : Nonempty u.Idx := ⟨i⟩
  obtain ⟨i₁, h₁⟩ := Finite.exists_min u.gap
  obtain ⟨i₂, h₂⟩ := Finite.exists_max u.gap
  have h12 : u.gap i₁ < u.gap i₂ := (h₁ i).trans_lt (hij.trans_le (h₂ j))
  have hr1 := (hu.1.2 i₁).1
  have hr2 := (hu.1.2 i₂).2
  obtain ⟨α, hα1, hα2⟩ := exists_rat_btwn (show 2 * π - u.gap i₂ < 2 * π - u.gap i₁ by linarith)
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn hα2
  obtain ⟨v, hv, hQ⟩ := hN α β (by linarith) hβ1 (by unfold fullTurn; linarith)
  have hlg : (CircleWord.reciprocal 0 v (p.exteriorSeed K).ρ).legal := N28_2P3.one_legal hρ ⟨by linarith [hv.1, hv.2], by linarith [hv.1, hv.2]⟩
  have hu' : (tw (-u.w) u).legal := N61_3Fin.legal_tw hu _
  let e := N40_2Rep.ix (-u.w) u
  have key := Loj.join_core (a := tw (-u.w) u) (a' := CircleWord.reciprocal 0 v (p.exteriorSeed K).ρ) (C := C) (C' := (p.exteriorSeed K).C + (p.exteriorSeed K).P) hK p.b hu' hlg
    (by show u.w + -u.w = 0; ring) (by rw [N40_2Rep.total_tw, Vis.one_total, ht]) (by rw [kap_tw, hk, kap_one]) (i₁ := e.symm i₁) (i₂ := e.symm i₂)
    (fun k => by rw [N40_2Rep.gap_tw, N40_2Rep.gap_tw]; simpa [e] using h₁ _) (fun k => by rw [N40_2Rep.gap_tw, N40_2Rep.gap_tw]; simpa [e] using h₂ _)
    (fun k => by
      have hk0 : (CircleWord.reciprocal 0 v (p.exteriorSeed K).ρ).gap k = v + 2 * π := by
        have : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        subst this
        show v + 2 * π * ((1 : ℤ) : ℝ) - 0 = _
        rw [Int.cast_one]; ring
      rw [hk0, N40_2Rep.gap_tw, N40_2Rep.gap_tw]
      have e1 : N40_2Rep.ix (-u.w) u (e.symm i₁) = i₁ := e.apply_symm_apply i₁
      have e2 : N40_2Rep.ix (-u.w) u (e.symm i₂) = i₂ := e.apply_symm_apply i₂
      rw [e1, e2]
      constructor <;> linarith [hv.1, hv.2])
    hρ1 hOρ (Q := fun W ψ => (enc W, ψ) ∉ N) hQ
  have hL := N35_2Fin.diskK_spec K p.b C hK
  have hf := ae_pair (hL.2 _ hu'.1).1.1 (N35_4FinRad.ae_fine (μ := p.b / √K) hK hu' (by rw [N40_2Rep.total_tw, ht]; exact hρ))
  have key2 : ∀ᵐ x ∂diskK K p.b C (tw (-u.w) u), Inner (tw (-u.w) u) x.1 → (enc x.1.W, restrictField O x.2) ∉ N := by
    filter_upwards [key, hf] with x x1 x2 x3 using x1 x3 x2.lim
  rw [Vis.ker_tw hK hu.1 (not_killed_of_legal hu)] at key2
  have hm : Measurable fun x : DiskPair => (turnA u.data.length (-u.w) x.1, rot (- -u.w) (-(-u.w * (1 + u.total / 2) / Real.sqrt K)) x.2) :=
    ((measurable_turnA _ _).comp measurable_fst).prodMk ((meas_rot _ _).comp measurable_snd)
  filter_upwards [ae_of_ae_map hm.aemeasurable key2] with y y1 y2
  have y3 := y1 (inner_tw y2)
  have e3 : rot (- -u.w) (-(-u.w * (1 + u.total / 2) / Real.sqrt K)) y.2 = nrm K u.total (y.2, u.w) := by
    unfold Loj.nrm
    rw [neg_neg, show -(-u.w * (1 + u.total / 2) / √K) = u.w * ((1 + u.total / 2) / √K) by ring]
  rw [e3] at y3
  exact y3

/-- The marks stay away from the driver, read on rational times. -/
def Aw (a : CircleWord) (r : Radial) : Prop := ∀ (i : a.Idx) (M : ℕ), ∃ k : ℕ, ∀ t : ℚ≥0, (t : ℝ≥0) ≤ M → r.gap a i t ∈ Icc (1 / ((k : ℝ) + 1)) (2 * π - 1 / ((k : ℝ) + 1))

theorem gap_meas (a : CircleWord) (i : a.Idx) (t : ℝ≥0) : Measurable fun r : Radial => r.gap a i t :=
  ((LbFin.measurable_V_apply i.val t).add_const _).sub (LbFin.measurable_W_apply t)

theorem aw_meas (a : CircleWord) : MeasurableSet {r | Aw a r} := by
  have : {r | Aw a r} = ⋂ (i : a.Idx) (M : ℕ), ⋃ k : ℕ, ⋂ (t : ℚ≥0) (_ : (t : ℝ≥0) ≤ M), {r : Radial | r.gap a i t ∈ Icc (1 / ((k : ℝ) + 1)) (2 * π - 1 / ((k : ℝ) + 1))} := by
    ext r; simp only [mem_iInter, mem_iUnion]; rfl
  rw [this]
  exact .iInter fun i => .iInter fun M => .iUnion fun k => .iInter fun t => .iInter fun _ => (gap_meas a i _) measurableSet_Icc

theorem gap_cont {a : CircleWord} {r : Radial} (h : r ∈ N21_3.Cset) (i : a.Idx) : Continuous (r.gap a i) := ((h.2 i).add continuous_const).sub h.1

theorem inner_of_aw {a : CircleWord} {r : Radial} (h : r ∈ N21_3.Cset) (hA : Aw a r) : Inner a r := by
  intro i t
  obtain ⟨M, hM⟩ := exists_nat_gt t
  obtain ⟨k, hk⟩ := hA i M
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have h1 : IsClosed {s : ℝ≥0 | r.gap a i s ∈ Icc (1 / ((k : ℝ) + 1)) (2 * π - 1 / ((k : ℝ) + 1))} := isClosed_Icc.preimage (gap_cont h i)
  have h2 : t ∈ closure (Iio (M : ℝ≥0) ∩ range ((↑) : ℚ≥0 → ℝ≥0)) := by
    have hd : Dense (range ((↑) : ℚ≥0 → ℝ≥0)) := dense_nnrat
    exact hd.open_subset_closure_inter isOpen_Iio hM
  have h3 := (h1.closure_subset_iff (s := Iio (M : ℝ≥0) ∩ range ((↑) : ℚ≥0 → ℝ≥0))).2 (by rintro _ ⟨h4, s, rfl⟩; exact hk s (le_of_lt h4)) h2
  exact ⟨hpos.trans_le h3.1, h3.2.trans_lt (by linarith)⟩

theorem aw_of_inner {a : CircleWord} {r : Radial} (h : r ∈ N21_3.Cset) (hI : Inner a r) : Aw a r := by
  intro i M
  have hc : IsCompact (r.gap a i '' Icc 0 (M : ℝ≥0)) := isCompact_Icc.image (gap_cont h i)
  have hne : (r.gap a i '' Icc 0 (M : ℝ≥0)).Nonempty := ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le)⟩
  obtain ⟨x, ⟨s, -, hs⟩, hx⟩ := hc.exists_isLeast hne
  obtain ⟨y, ⟨s', -, hs'⟩, hy⟩ := hc.exists_isGreatest hne
  have h1 : 0 < x := hs ▸ (hI i s).1
  have h2 : y < 2 * π := hs' ▸ (hI i s').2
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min h1 (sub_pos.2 h2))
  refine ⟨k, fun t ht => ⟨?_, ?_⟩⟩
  · exact (hk.trans_le (min_le_left _ _)).le.trans (hx ⟨t, ⟨zero_le, ht⟩, rfl⟩)
  · have := hy ⟨(t : ℝ≥0), ⟨zero_le, ht⟩, rfl⟩
    linarith [hk.trans_le (min_le_right _ _)]

theorem gap_atCut (r y : Radial) (a : CircleWord) (T : ℝ≥0) (i : (r.atCut a T).Idx) : y.gap (r.atCut a T) i = y.gap a (i.cast (N33_1Fin.cut_len r a T)) := by
  have h : (r.atCut a T).offset i = a.offset (i.cast (N33_1Fin.cut_len r a T)) := by
    unfold CircleWord.offset CircleWord.turns; rw [N33_1Fin.cut_get]; rfl
  funext t; show y.V i.val t + _ - _ = y.V i.val t + _ - _
  rw [h]

theorem two_gaps (r : Radial) (a : CircleWord) (T : ℝ≥0) : (∃ i j, (r.atCut a T).gap i < (r.atCut a T).gap j) ↔ ∃ i j, r.gap a i T < r.gap a j T := by
  constructor
  · rintro ⟨i, j, h⟩
    rw [N33_1Fin.cut_gap, N33_1Fin.cut_gap] at h
    exact ⟨_, _, h⟩
  · rintro ⟨i, j, h⟩
    exact ⟨i.cast (N33_1Fin.cut_len _ a T).symm, j.cast (N33_1Fin.cut_len _ a T).symm, by rw [N33_1Fin.cut_gap, N33_1Fin.cut_gap]; exact h⟩

/-- **The later path at the time `T`.** -/
theorem late_wish (hp : p.sector K) (hρ : -2 < (p.exteriorSeed K).ρ) {O : Window} {ρ : ℝ} (hρ1 : ρ < 1) (hOρ : ∀ z ∈ points O, ‖z‖ < ρ) (hOD : O ≤ dWin) {N : Set (PCode × Fld O)}
    (hNm : MeasurableSet N) (hN : ∀ α β : ℚ, (0 : ℝ) ≤ α → (α : ℝ) < β → (β : ℝ) ≤ fullTurn → ∃ v : ℝ, -v ∈ Ioo (α : ℝ) β ∧
        ∀ᵐ y ∂diskK K p.b ((p.exteriorSeed K).C + (p.exteriorSeed K).P) (CircleWord.reciprocal 0 v (p.exteriorSeed K).ρ), (enc y.1.W, restrictField O y.2) ∉ N)
    {a : CircleWord} (ha : a.legal) {C : ℝ} (ht : a.total = (p.exteriorSeed K).ρ) (hk : kap K C a = kp K p) (T : ℝ≥0) :
    ∀ᵐ x ∂diskK K p.b C a, (∃ i j, x.1.gap a i T < x.1.gap a j T) → (∀ i, ∀ t ≥ T, x.1.gap a i t ∈ Ioo 0 (2 * π)) →
      cdn O K a.total (x.1.W T) (Lt K p a T x) ∉ N := by
  have hK : 0 < K := by linarith [hp.1]
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls ha
  have hL := N35_2Fin.diskK_spec K p.b C hK
  obtain ⟨K₀, hK₀, hKe⟩ := exists_fibre hL.1
  set P := diskK K p.b C a with hP
  have hpr : IsProbabilityMeasure P := hL.1.2 a ha.1
  have hR : ∀ᵐ x ∂P, Rg K (p.b / √K) a ε a x.1 := ae_pair (hL.2 a ha.1).1.1 (ae_rg (μ := p.b / √K) hK hε hcl)
  have hG := (givenL_disk hL ha.1 hKe (hR.mono fun _ h => h.gp) T).given
  have hmw : Measurable fun z : RadialCode => (wd a T z).w := RMk.measurable_cw.comp (measurable_wd a T)
  let m : RadialCode × DiskPair → PCode × Fld O := fun z => cdn O K a.total (wd a T z.1).w z.2
  have hm : Measurable m := by
    refine (OneStrong.measurable_enc.comp (Measurable.of_eval fun t => ?_)).prodMk ((N25_2.measurable_restrictField hOD).comp
      ((meas_nrm K a.total).comp (measurable_snd.snd.prodMk (hmw.comp measurable_fst))))
    exact ((LbFin.measurable_W_apply t).comp measurable_snd.fst).sub (hmw.comp measurable_fst)
  let S : Set (RadialCode × DiskPair) := {z | (∃ i j, (wd a T z.1).gap i < (wd a T z.1).gap j) → Aw a z.2.1 → m z ∉ N}
  have hD : MeasurableSet {z : RadialCode | ∃ i j, (wd a T z).gap i < (wd a T z).gap j} := by
    have : {z : RadialCode | ∃ i j, (wd a T z).gap i < (wd a T z).gap j} =
        ⋃ (i : a.Idx) (j : a.Idx), {z | (N21_1Pair.decodeRadial z).gap a i T < (N21_1Pair.decodeRadial z).gap a j T} := by
      ext z
      simp only [mem_iUnion]
      exact two_gaps (N21_1Pair.decodeRadial z) a T
    rw [this]
    exact .iUnion fun i => .iUnion fun j => measurableSet_lt ((gap_meas a i T).comp N21_1Pair.measurable_decodeRadial) ((gap_meas a j T).comp N21_1Pair.measurable_decodeRadial)
  have hS : MeasurableSet S := by
    have : S = (Prod.fst ⁻¹' {z : RadialCode | ∃ i j, (wd a T z).gap i < (wd a T z).gap j})ᶜ ∪ (((fun z : RadialCode × DiskPair => z.2.1) ⁻¹' {r | Aw a r})ᶜ ∪ m ⁻¹' Nᶜ) := by
      ext z
      show (_ → _ → _) ↔ (¬_ ∨ (¬_ ∨ _))
      rw [← imp_iff_not_or, ← imp_iff_not_or]; rfl
    rw [this]
    exact (measurable_fst hD).compl.union ((measurable_snd.fst (aw_meas a)).compl.union (hm hNm.compl))
  have h1 := N40_2Rep.ae_given hG hS (by
    filter_upwards [hR] with x hx
    have e1 : wd a T (cod T x.1) = x.1.atCut a T := wd_cod hx.gp.cset hx.gp.life _ _
    show ∀ᵐ y ∂K₀ (wd a T (cod T x.1)), (cod T x.1, y) ∈ S
    rw [e1, hKe _ (hx.gp.atCut_ordered T)]
    by_cases hg : ∃ i j, (x.1.atCut a T).gap i < (x.1.atCut a T).gap j
    swap
    · refine ae_of_all _ fun y h => absurd ?_ hg
      change ∃ i j, (wd a T (cod T x.1)).gap i < (wd a T (cod T x.1)).gap j at h
      rwa [e1] at h
    have hu : (x.1.atCut a T).legal := legal_of_cls hε (hx.good.cut T)
    have h2 := fib_wish (p := p) hK hρ hρ1 hOρ hN hu (C := C) ((total_cut _ _ _).trans ht) ((kap_cut _ _ _).trans hk) hg
    have h3 := rg_ae (p := p) (C := C) hp hu
    filter_upwards [h2, h3] with y y1 y2 _ y4
    show cdn O K a.total (wd a T (cod T x.1)).w y ∉ N
    rw [e1, ← total_cut x.1 a T]
    exact y1 fun i t => by rw [gap_atCut]; exact inner_of_aw y2.1 y4 _ t)
  filter_upwards [h1, hR] with x x1 x2 x3 x4
  have e1 : wd a T (cod T x.1) = x.1.atCut a T := wd_cod x2.gp.cset x2.gp.life _ _
  have x5 : (∃ i j, (wd a T (cod T x.1)).gap i < (wd a T (cod T x.1)).gap j) → Aw a (Lt K p a T x).1 → cdn O K a.total (wd a T (cod T x.1)).w (Lt K p a T x) ∉ N := x1
  rw [e1] at x5
  refine x5 ((two_gaps _ _ _).2 x3) ?_
  · refine aw_of_inner (Rm_cset _ _ _ _ _) fun i t => ?_
    rw [Lt, Rm_eq _ _ _ _ x2.gp.cset]
    exact x4 i (T + t) le_self_add

end IGBlueprint.Lib.N72_0Fin.Ltc
