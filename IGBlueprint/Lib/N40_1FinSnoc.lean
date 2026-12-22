import IGBlueprint.Lib.N40_1FinPre

/-!
# Node 40.1: one more cut after a prefix

`Pre.key`: the pathwise facts at the next cut. `Pre.cutFresh`: the law of the field after the cut, given the
full observation. `exists_pre`, `ae_rg`: every prefix, and the regularity of all strands of a program.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin

variable {k : ℝ} {b : Steps} {x₀ : ℝ} {u : List Switch} {ρ : Side → List ℝ} {ℓ : ℝ}

theorem run_snoc (c : SwitchState) (k : ℝ) (u : List Switch) (i : Switch) :
    c.run k (u ++ [i]) = (c.run k u).step k i := by rw [run_append]; rfl

theorem mem_snoc {i : Switch} {ω : HField} :
    ω ∈ AV k b x₀ (u ++ [i]) ↔ ω ∈ AV k b x₀ u ∧ (ct k b x₀ u ω).available k i :=
  al_append.trans (and_congr_right fun _ => al_single)

theorem ct_snoc {i : Switch} {ω : HField} (ha : (ct k b x₀ u ω).available k i) :
    ct k b x₀ (u ++ [i]) ω = cut (ct k b x₀ u ω) k i := by
  unfold ct
  rw [run_snoc]
  exact step_cut ha

/-- The word of the next strand. -/
def nv (δ : ℝ) (ρ : Side → List ℝ) (r : Obs) : Word := wd δ ρ r.1

/-- The full observation at the next cut. -/
def R1 (k : ℝ) (b : Steps) (x₀ : ℝ) (u : List Switch) (δ : ℝ) (ρ : Side → List ℝ) (R : HField → Obs)
    (i : Switch) (ω : HField) : Obs × (Stage × Bool) :=
  rcd k (nv δ ρ) (fun r a => i.2 r.2 a) (R ω, shift (ct k b x₀ u ω).h (i.1 * chi k))

/-- The parameter of the next turn. -/
def dn (k ℓ θ : ℝ) : ℝ := (θ - ℓ) * chi k / lam k

/-- The marks after a cut. -/
def cx (k : ℝ) (c : SwitchState) (i : Switch) : Mks :=
  ps ((c.strand k i.1).reword (c.turn k i.1) (tm c k i))

/-- The map after a cut. -/
def cG (k : ℝ) (c : SwitchState) (i : Switch) (G : ℂ → ℂ) : ℂ → ℂ :=
  G ∘ (c.strand k i.1).unzip (tm c k i)

/-- The additive term after a cut. -/
def cA (k : ℝ) (c : SwitchState) (i : Switch) (A : ℂ → ℝ) (z : ℂ) : ℝ :=
  A ((c.strand k i.1).unzip (tm c k i) z) + ad k (c.strand k i.1) (tm c k i) z

/-- **The pathwise facts at the next cut.** -/
theorem Pre.key {R : HField → Obs} {G : HField → ℂ → ℂ} {A : HField → ℂ → ℝ}
    (h : Pre k b x₀ u ρ ℓ R G A) (hk : flowing k) (hb : b.valid) (i : Switch) :
    ∀ᵐ ω ∂b.law, ω ∈ AV k b x₀ u →
      (((nv (dn k ℓ i.1) ρ (R ω)).ready ∧ (R1 k b x₀ u (dn k ℓ i.1) ρ R i ω).2 ∈ Ev) ↔
        (ct k b x₀ u ω).available k i) ∧
      ((ct k b x₀ u ω).available k i →
        Reg ((ct k b x₀ u ω).turn k i.1) ((ct k b x₀ u ω).strand k i.1) ∧
        0 < ((ct k b x₀ u ω).strand k i.1).life ∧
        (R1 k b x₀ u (dn k ℓ i.1) ρ R i ω).2.1 =
          RootData.stopped ((ct k b x₀ u ω).strand k i.1) (tm (ct k b x₀ u ω) k i) ∧
        (R1 k b x₀ u (dn k ℓ i.1) ρ R i ω).2.1.life < ⊤ ∧
        nxt k (nv (dn k ℓ i.1) ρ) (fun r a => i.2 r.2 a) (R ω, shift (ct k b x₀ u ω).h (i.1 * chi k)) =
          shift (cut (ct k b x₀ u ω) k i).h (i.1 * chi k) ∧
        Rep k (sh (dn k ℓ i.1) ρ) ω (cut (ct k b x₀ u ω) k i) (cx k (ct k b x₀ u ω) i)
          (cG k (ct k b x₀ u ω) i (G ω)) (cA k (ct k b x₀ u ω) i (A ω)) ∧
        (ct k b x₀ u ω).record = (R ω).2 ∧
        cx k (ct k b x₀ u ω) i = ps (nwd (nv (dn k ℓ i.1) ρ) (R1 k b x₀ u (dn k ℓ i.1) ρ R i ω)) ∧
        (∀ δ', (wd δ' (sh (dn k ℓ i.1) ρ) (cx k (ct k b x₀ u ω) i)).ordered) ∧
          ∀ s, ∀ j : Fin (sh (dn k ℓ i.1) ρ s).length, cx k (ct k b x₀ u ω) i s j ≠ 0) := by
  set δ := dn k ℓ i.1 with hδ
  set c := ct k b x₀ u with hc
  set v : Obs → Word := nv δ ρ with hv
  set g : HField → HField := fun ω => shift (c ω).h (i.1 * chi k) with hg
  set T : Obs → Stage → ℝ≥0∞ := fun r a => i.2 r.2 a with hTd
  filter_upwards [h.rep, h.good hk hb i.1] with ω h1 h2 hω
  obtain ⟨r1, r2, r3⟩ := h1 hω
  have e1 : dl k (c ω) i.1 = δ := by unfold dl; rw [r3]; rfl
  have e2 : (c ω).turn k i.1 = v (R ω) := by rw [r1.turn i.1, e1]; rfl
  have e3 : (c ω).strand k i.1 = smp k v (R ω, g ω) := by rw [r1.strand i.1, e1]; rfl
  have e4 : (c ω).runs k i.1 ↔ (v (R ω)).ready := by
    rw [← e2]; exact ⟨fun h3 => h3.2, fun h3 => ⟨r1.dn, h3⟩⟩
  have e5 : T (R ω) ((c ω).strand k i.1) = i.2 (c ω).record ((c ω).strand k i.1) := by rw [r2]
  have e6 : (R1 k b x₀ u δ ρ R i ω).2 = recT (T (R ω)) ((c ω).strand k i.1) := by rw [e3]; rfl
  have hgood : (v (R ω)).ready → Reg (v (R ω)) ((c ω).strand k i.1) ∧ 0 < ((c ω).strand k i.1).life :=
    fun h3 => by
      have h4 := h2 hω (e4.2 h3)
      rw [e2] at h4
      exact ⟨h4.reg, h4.pos⟩
  refine ⟨⟨fun h3 => ?_, fun h3 => ?_⟩, fun ha => ?_⟩
  · obtain ⟨g1, g2⟩ := hgood h3.1
    have h4 := h3.2
    rw [e6, mem_Ev g1 g2, e5] at h4
    exact ⟨e4.2 h3.1, h4⟩
  · have h4 := e4.1 h3.1
    obtain ⟨g1, g2⟩ := hgood h4
    refine ⟨h4, ?_⟩
    rw [e6, mem_Ev g1 g2, e5]
    exact h3.2
  · have h4 := e4.1 ha.1
    obtain ⟨g1, g2⟩ := hgood h4
    have hlt : T (R ω) ((c ω).strand k i.1) < ((c ω).strand k i.1).life := by rw [e5]; exact ha.2.2.1
    have htm : (T (R ω) ((c ω).strand k i.1)).toNNReal = tm (c ω) k i := by rw [e5]; rfl
    obtain ⟨d1, d2, d3⟩ := recT_cut g1 g2 hlt
    rw [htm] at d1 d2
    have g1' : Reg ((c ω).turn k i.1) ((c ω).strand k i.1) := by rw [e2]; exact g1
    have e7 : cx k (c ω) i = ps (nwd v (R1 k b x₀ u δ ρ R i ω)) := by
      show _ = ps (nextW (v (R ω)) (R1 k b x₀ u δ ρ R i ω).2.1)
      rw [e6, d2, ← e2]; rfl
    have m := marks_tip (δ := δ) (ρ := ρ) (x := (R ω).1) g1 h4.1 (tm_lt ha) (im_tm ha)
    refine ⟨g1', g2, by rw [e6]; exact d1, by rw [e6]; exact d3, ?_, ?_, r2, e7, ?_⟩
    · show (fixS (smp k v (R ω, g ω))).active k (g ω)
        (min (T (R ω) (smp k v (R ω, g ω))) (smp k v (R ω, g ω)).life).toNNReal = _
      rw [← e3, fixS_reg g1 g2, min_eq_left hlt.le, htm]
      exact active_shift g1 (tm_lt ha).le _ _
    · have h5 := r1.cut ha g1'
      rw [e1] at h5
      exact h5
    · unfold cx
      rw [e2]
      exact ⟨fun δ' => (m δ').1, (m 0).2⟩

/-- **The law after the cut**, given the full observation. -/
theorem Pre.cutFresh {R : HField → Obs} {G : HField → ℂ → ℂ} {A : HField → ℂ → ℝ}
    (h : Pre k b x₀ u ρ ℓ R G A) (hk : flowing k) (hb : b.valid) {i : Switch} (hi : OwnTest.valid i.2) :
    NullMeasurableSet (AV k b x₀ (u ++ [i])) b.law ∧
    Fresh (b.law.restrict (AV k b x₀ (u ++ [i]))) k (R1 k b x₀ u (dn k ℓ i.1) ρ R i)
      (nwd (nv (dn k ℓ i.1) ρ)) (fun ω => shift (cut (ct k b x₀ u ω) k i).h (i.1 * chi k)) := by
  have := prob_b hk.1 hb
  have key := h.key hk hb i
  set δ := dn k ℓ i.1 with hδ
  set c := ct k b x₀ u with hc
  set v : Obs → Word := nv δ ρ with hv
  set g : HField → HField := fun ω => shift (c ω).h (i.1 * chi k) with hg
  set T : Obs → Stage → ℝ≥0∞ := fun r a => i.2 r.2 a with hTd
  have f1 : Fresh (b.law.restrict (AV k b x₀ u)) k R v g := h.first hk hb i.1
  have hA1 := measurableSet_ready_wd δ ρ
  have hn1 := f1.mR.nullMeasurable hA1
  have f2 := f1.restrict hA1
  have hT : Measurable (Function.uncurry T) :=
    hi.1.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hTo : ∀ r, OwnT (T r) := fun r =>
    ⟨hi.1.comp (measurable_const.prodMk measurable_id), fun a b t => hi.2 r.2 a b t⟩
  have f3 := f2.step hk (ae_restrict_mem₀ hn1) hT hTo
  set Q1 : HField → Obs × (Stage × Bool) := R1 k b x₀ u δ ρ R i with hR1
  have hR1m : AEMeasurable Q1 (b.law.restrict (AV k b x₀ u)) :=
    (measurable_rcd f1.mv hT).comp_aemeasurable (f1.mR.prodMk f1.mg)
  have hA2 : MeasurableSet {p : Obs × (Stage × Bool) | p.2 ∈ Ev} := measurable_snd measurableSet_Ev
  have hA3 : MeasurableSet {p : Obs × (Stage × Bool) | p.2.1.life < ⊤} :=
    (PathMeasurable.measurable_life.comp (measurable_fst.comp measurable_snd)) measurableSet_Iio
  have f5 := f3.restrict hA2
  have hset : (Q1 ⁻¹' {p | p.2 ∈ Ev} ∩ ({ω | (Q1 ω).2.1.life < ⊤} ∩ (R ⁻¹' {r | (wd δ ρ r.1).ready} ∩
      AV k b x₀ u)) : Set HField) =ᵐ[b.law] AV k b x₀ (u ++ [i]) := by
    filter_upwards [key] with ω h1
    refine propext ⟨fun h2 => ?_, fun h2 => ?_⟩
    · exact mem_snoc.2 ⟨h2.2.2.2, (h1 h2.2.2.2).1.1 ⟨h2.2.2.1, h2.1⟩⟩
    · obtain ⟨h3, h4⟩ := mem_snoc.1 h2
      have h5 := (h1 h3).1.2 h4
      exact ⟨h5.2, ((h1 h3).2 h4).2.2.2.1, h5.1, h3⟩
  have hn2 : NullMeasurableSet (R ⁻¹' {r | (wd δ ρ r.1).ready} ∩ AV k b x₀ u) b.law :=
    (nullMeasurableSet_restrict h.ms).1 hn1
  have hm2 : NullMeasurableSet {ω | (Q1 ω).2.1.life < ⊤}
      (b.law.restrict (R ⁻¹' {r | (wd δ ρ r.1).ready} ∩ AV k b x₀ u)) :=
    (hR1m.mono_set inter_subset_right).nullMeasurable hA3
  have hn3 := (nullMeasurableSet_restrict hn2).1 hm2
  have hm3 : NullMeasurableSet (Q1 ⁻¹' {p | p.2 ∈ Ev}) (b.law.restrict ({ω | (Q1 ω).2.1.life < ⊤} ∩
      (R ⁻¹' {r | (wd δ ρ r.1).ready} ∩ AV k b x₀ u))) :=
    (hR1m.mono_set (inter_subset_right.trans inter_subset_right)).nullMeasurable hA2
  have hn4 := (nullMeasurableSet_restrict hn3).1 hm3
  have hms : NullMeasurableSet (AV k b x₀ (u ++ [i])) b.law := hn4.congr hset
  refine ⟨hms, ?_⟩
  change Fresh (((( b.law.restrict (AV k b x₀ u)).restrict (R ⁻¹' {r | (wd δ ρ r.1).ready})).restrict
    {ω | (Q1 ω).2.1.life < ⊤}).restrict (Q1 ⁻¹' {p | p.2 ∈ Ev})) k Q1 _ _ at f5
  rw [Measure.restrict_restrict₀ hn1, Measure.restrict_restrict₀ hm2,
    Measure.restrict_restrict₀ hm3] at f5
  refine (f5.congr_set hset).congr ((ae_restrict_iff'₀ hms).2 ?_)
  filter_upwards [key] with ω h1 hω
  obtain ⟨h3, h4⟩ := mem_snoc.1 hω
  exact ((h1 h3).2 h4).2.2.2.2.1

/-- **The induction step.** -/
theorem Pre.snoc {R : HField → Obs} {G : HField → ℂ → ℂ} {A : HField → ℂ → ℝ}
    (h : Pre k b x₀ u ρ ℓ R G A) (hk : flowing k) (hb : b.valid) {i : Switch} (hi : OwnTest.valid i.2) :
    ∃ R' G' A', Pre k b x₀ (u ++ [i]) (sh (dn k ℓ i.1) ρ) i.1 R' G' A' := by
  have := prob_b hk.1 hb
  obtain ⟨hms, f⟩ := h.cutFresh hk hb hi
  have key := h.key hk hb i
  let ψ : Obs × (Stage × Bool) → Obs := fun p => (ps (nwd (nv (dn k ℓ i.1) ρ) p), p.1.2 ++ [(i.1, p.2.1)])
  have hψ : Measurable ψ := by
    refine (measurable_ps.comp (measurable_nwd ((measurable_wd _ _).comp measurable_fst))).prodMk
      (measurable_append (measurable_snd.comp measurable_fst) (measurable_cons ?_ measurable_const))
    exact measurable_const.prodMk (measurable_fst.comp measurable_snd)
  have f5 := f.comp hψ (v' := fun r => wo (sh (dn k ℓ i.1) ρ) r.1) ((measurable_wo _).comp measurable_fst)
    (ae_of_all _ fun ω => wo_reword _ _ _ _ _)
  refine ⟨fun ω => ψ (R1 k b x₀ u (dn k ℓ i.1) ρ R i ω), fun ω => cG k (ct k b x₀ u ω) i (G ω),
    fun ω => cA k (ct k b x₀ u ω) i (A ω), hms, ?_, ?_, fun _ => ?_⟩
  · filter_upwards [key] with ω h1 hω
    obtain ⟨h3, h4⟩ := mem_snoc.1 hω
    obtain ⟨-, -, a3, -, -, a6, a7, a8, -⟩ := (h1 h3).2 h4
    rw [ct_snoc h4]
    refine ⟨by rw [← show cx k (ct k b x₀ u ω) i = (ψ (R1 k b x₀ u (dn k ℓ i.1) ρ R i ω)).1 from a8]; exact a6,
      ?_, rfl⟩
    show (ct k b x₀ u ω).record ++ _ = (R ω).2 ++ [(i.1, (R1 k b x₀ u (dn k ℓ i.1) ρ R i ω).2.1)]
    rw [a7, a3]
  · refine f5.congr ((ae_restrict_iff'₀ hms).2 (ae_of_all _ fun ω hω => ?_))
    show _ = shift (ct k b x₀ (u ++ [i]) ω).h (i.1 * chi k)
    rw [ct_snoc (mem_snoc.1 hω).2]
  · filter_upwards [key] with ω h1 hω
    obtain ⟨h3, h4⟩ := mem_snoc.1 hω
    obtain ⟨-, -, -, -, -, -, -, a8, a9⟩ := (h1 h3).2 h4
    rw [← show cx k (ct k b x₀ u ω) i = (ψ (R1 k b x₀ u (dn k ℓ i.1) ρ R i ω)).1 from a8]
    exact a9

/-- **Every prefix of valid switches.** -/
theorem exists_pre (hk : flowing k) (hb : b.valid) (x₀ : ℝ) (u : List Switch)
    (hu : ∀ i ∈ u, OwnTest.valid i.2) : ∃ ρ ℓ R G A, Pre k b x₀ u ρ ℓ R G A := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨_, _, _, _, _, pre_nil hk hb⟩
  | append_singleton u i ih =>
    obtain ⟨ρ, ℓ, R, G, A, h⟩ := ih fun j hj => hu j (List.mem_append_left _ hj)
    obtain ⟨R', G', A', h'⟩ := h.snoc hk hb (hu i (by simp))
    exact ⟨_, _, R', G', A', h'⟩

/-- The strands of a program of valid switches are almost surely regular. -/
theorem ae_rg (hk : flowing k) (hb : b.valid) (x₀ : ℝ) (p : List Switch)
    (hp : ∀ i ∈ p, OwnTest.valid i.2) : ∀ᵐ ω ∂b.law, Rg k (SwitchState.start k b x₀ ω) p := by
  have h1 : ∀ u ∈ {u | ∃ i v, p = u ++ i :: v}, ∀ᵐ ω ∂b.law, ∀ i v, p = u ++ i :: v →
      ω ∈ AV k b x₀ u → (ct k b x₀ u ω).runs k i.1 →
        Reg ((ct k b x₀ u ω).turn k i.1) ((ct k b x₀ u ω).strand k i.1) ∧
          0 < ((ct k b x₀ u ω).strand k i.1).life := by
    rintro u ⟨i, v, rfl⟩
    obtain ⟨ρ, ℓ, R, G, A, h⟩ := exists_pre hk hb x₀ u fun j hj => hp j (List.mem_append_left _ hj)
    filter_upwards [h.good hk hb i.1] with ω h2 j w he hω hr
    have h3 : i = j := by
      have := List.append_cancel_left he
      exact (List.cons.inj this).1
    subst h3
    exact ⟨(h2 hω hr).reg, (h2 hω hr).pos⟩
  have hc : {u | ∃ i v, p = u ++ i :: v}.Countable := by
    refine (List.finite_toSet p.inits).countable.mono ?_
    rintro u ⟨i, v, rfl⟩
    exact (List.mem_inits _ _).2 ⟨_, rfl⟩
  filter_upwards [(ae_ball_iff hc).2 h1] with ω h2 u i v he hu hr
  exact h2 u ⟨i, v, he⟩ i v he hu hr

end IGBlueprint.Lib.N40_1Fin
