import IGBlueprint.Lib.N29_2ClosedB

/-!
# Nodes 29.1 and 29.2 from 27.5 and 28.2: the order of the lifts

The declarations of the named modules, word for word, with the proved versions of 21.2, 21.3, 22.1,
23.1, 24.1, 24.4 and 28.3 (`N24_5Closed`, `N28_4FinRkA` to `RkE`) in place of the frozen ones, and
with the exact frozen 27.5 and 28.2 as hypotheses where they are used.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N29_2Closed

/-! From `N29_1SublinearOrdering`. -/

section

open IGBlueprint.Lib.N29_1
open Set Filter Topology MeasureTheory
open IGBlueprint N29_2

/-- The actual sampled deck lines have closed-side comparisons when their canonical
pair is stationary modulo sublinear relative deck changes. -/
theorem ae_closed_sides_of_canonical_sublinear (h27 : N28_4Fin.Frozen27_5) (h28 : N28_4Fin.Frozen28_2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ)
    (ha : 0 ≤ θ 0) (hb : θ 0 < θ 1) (hc : θ 1 < p.r/p.σ)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (L : WPField p.r → ℝ → ℂ) (hLm : ∀ t : ℝ, Measurable fun y => L y t)
    (hprop : ∀ y, (F y).generated → (∀ t, (F y).η t ≠ 0) → ProperLine (F y).tipLog → ProperLine (L y))
    (hread : ∀ H : PlaneField, let y := reduceField p.r H
      let e := F y
      let m := ⌊H (unitTest ⊤) / p.r⌋
      e.generated → (∀ t, e.η t ≠ 0) → ∀ i : ℤ, (e.addIndex i).aligned p H →
        deck i ∘ e.tipLog = deck m ∘ L y)
    (R : ℕ → WPField p.r → ℤ) (hRm : ∀ n, Measurable (R n))
    (htrans : let d := (θ 1-θ 0)*p.σ
      let G := fun y : WPField p.r => deck (angleOffset p d y) ∘ L (y.raise d)
      ∀ n : ℕ, ∀ᵐ y ∂wpField p.r, ∃ w : ℂ, ∃ a b : ℤ, R n y = a-b ∧
        (∀ t, L ((dyadicField p)^[n] y) t = deck a (L y (t+n*Real.log 2)+w)) ∧
        (∀ t, G ((dyadicField p)^[n] y) t = deck b (G y (t+n*Real.log 2)+w)))
    (hsub : SublinearInProbability (wpField p.r) (fun n y => (R n y : ℝ))) :
    ∀ᵐ x ∂P, ∀ i j : ℤ,
      range (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos ⊆ closure (upSet (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos) ∨
      range (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos ⊆ closure (downSet (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos) := by
  let d := (θ 1-θ 0)*p.σ
  let H := fun x => moveField ⊤ 0 (θ 0*p.σ) (h x)
  let Y := fun x => reduceField p.r (H x)
  let G := fun y : WPField p.r => deck (angleOffset p d y) ∘ L (y.raise d)
  let A := fun i x => Passage.logLine ⊤ (γ x 0) p (θ 0) i
  let B := fun j x => Passage.logLine ⊤ (γ x 1) p (θ 1) j
  let f := fun (i : ℤ) y => deck i ∘ L y
  let b := fun (j : ℤ) y => deck j ∘ G y
  have hY : HasLawOn P Y (wpField p.r) := RaySample.hasLaw_reduced hp (hg.2.2.2.1 0)
  have hreg : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e ∧ Continuous e.tipLog :=
    ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => he.1).and ((N28_4Fin.Rk.ae_logProps hp hq).and (N28_4Fin.Rk.ae_continuous_tipLog hp hq))
  have hr := N21_2.seed_r_pos hp
  have hwp : IsWPField (wpField p.r) := Classical.epsilon_spec (N21_2.existsUnique_isWPField_seed hp).exists
  haveI := hwp.1
  have hL : ∀ᵐ y ∂wpField p.r, ProperLine (L y) := by
    filter_upwards [ae_planeVersion_of_property hp hF hreg] with y hy
    exact hprop y hy.1 hy.2.1.ne ⟨hy.2.2,injective_tipLog hy.2.1 hy.2.2,
      tendsto_re_tipLog_atBot hy.2.1,tendsto_re_tipLog_atTop hy.2.1⟩
  have hLr : ∀ᵐ y ∂wpField p.r, ProperLine (L (y.raise d)) := by
    apply ae_of_ae_map (measurable_modField_raise hr d).aemeasurable (p := fun y => ProperLine (L y))
    rwa [wpField_map_raise hp d]
  have hfc (i : ℤ) : ∀ᵐ y ∂wpField p.r, ProperLine (f i y) := hL.mono fun y hy => properLine_deck hy i
  have hbc (j : ℤ) : ∀ᵐ y ∂wpField p.r, ProperLine (b j y) := hLr.mono fun y hy =>
    properLine_deck (properLine_deck hy _) _
  have hfcm (i : ℤ) (t : ℝ) : Measurable fun y => f i y t := (hLm t).add measurable_const
  have hGm (t : ℝ) : Measurable fun y => G y t := by
    have hk := (measurable_of_countable (fun j : ℤ => (j : ℂ))).comp (measurable_angleOffset hp d)
    exact ((hLm t).comp (measurable_modField_raise hr d)).add ((hk.const_mul _).mul_const _)
  have hbcm (j : ℤ) (t : ℝ) : Measurable fun y => b j y t := (hGm t).add measurable_const
  have hline := N28_4Fin.Rk.ae_isLine' hp hq hg
  have hno := ae_no_shared_and_no_runAlong h27 h28 hp hq hg hF hInv ha hb hc
  have hR := N28_4Fin.Rk.ae_localRule_all_contacts h27 h28 hp hq hg
  have hsample := ae_canonical_pair_readout hp hg hF L hread (hreg.mono fun _ h => ⟨h.1,h.2.1⟩)
  have hread' : ∀ᵐ x ∂P, ∃ w : ℂ, (∀ i t, (A i x).pos t = f i (Y x) t+w) ∧
      (∀ j t, (B j x).pos t = b j (Y x) t+w) := by
    filter_upwards [hsample] with x hx
    let m := ⌊H x (unitTest ⊤) / p.r⌋
    change (A 0 x).pos = deck m ∘ L (Y x) ∧ (B 0 x).pos = deck m ∘ G (Y x) ∧ _ at hx
    refine ⟨(fullTurn : ℂ)*m*Complex.I,fun i t => ?_,fun j t => ?_⟩
    · have he : (A i x).pos = deck i ∘ (A 0 x).pos := by
        funext t; simp [A,Passage.logLine,Function.comp_def,deck]
      rw [he,hx.1]
      simp [f,Function.comp_def,deck]
      ring
    · have he : (B j x).pos = deck j ∘ (B 0 x).pos := by
        funext t; simp [B,Passage.logLine,Function.comp_def,deck]
      rw [he,hx.2.1]
      simp [b,Function.comp_def,deck]
      ring
  have hD : MeasurePreserving (dyadicField p) (wpField p.r) (wpField p.r) :=
    ⟨N24_5.measurable_inChart_scale hr two_ne_zero _,wpField_map_dyadic hp hInv⟩
  have hinput (i j : ℤ) : (∀ᵐ y ∂wpField p.r, ∀ u v, u < v → ¬ b j y '' Icc u v ⊆ range (f i y)) ∧
      (∀ᵐ y ∂wpField p.r, ∃ e : Side, ∀ u v, u < v →
        b j y u ∈ e.opp.select (upSet (f i y)) (downSet (f i y)) →
        b j y v ∈ e.select (upSet (f i y)) (downSet (f i y)) → False) := by
    have hAi : ∀ᵐ x ∂P, ProperLine (A i x).pos := hline.mono fun x hx => properLine_of_isLine (hx 0 (θ 0) i)
    have hBj : ∀ᵐ x ∂P, Continuous (B j x).pos := hline.mono fun x hx => (hx 1 (θ 1) j).2.1
    have hoff (x : Ω) : (B j x).offset-(A i x).offset = (-θ 1*p.σ-j*p.r)-(-θ 0*p.σ-i*p.r) := rfl
    have hnin : ∀ᵐ x ∂P, ∀ s t, ¬ ((A i x).project 0).sameIn ((B j x).project 0) s t := by
      filter_upwards [hno,hline] with x hx hl s t hsm
      obtain ⟨u,hu,v,hv,hus,hvt,he⟩ := hsm
      apply hx.1
      apply (sharedAny_project_decks i j).1
      -- The frozen pieces are unchanged by projection's time domain.
      refine ⟨u,hu,s,?_,v,hv,t,?_,hus,hvt.ne,he⟩
      · change s ∈ (Passage.logLine ⊤ (γ x 0) p (θ 0) i).I; rw [(hl 0 (θ 0) i).1]; trivial
      · change t ∈ (Passage.logLine ⊤ (γ x 1) p (θ 1) j).I; rw [(hl 1 (θ 1) j).1]; trivial
    have hdir := ae_uniform_switch_direction hAi hBj (Eventually.of_forall hoff)
      (hR.mono fun _ hx s t => hx i j s t) hnin
    have htr : ∀ᵐ x ∂P, ∃ w : ℂ, (∀ t, (A i x).pos t = f i (Y x) t+w) ∧
        (∀ t, (B j x).pos t = b j (Y x) t+w) := hread'.mono fun _ ⟨w,ha,hb⟩ => ⟨w,ha i,hb j⟩
    obtain ⟨harc,hdir'⟩ := ae_stationary_inputs_of_observations hY (fun q => hfcm i q) (fun q => hbcm j q)
      (hfc i) ((hbc j).mono fun _ hy => hy.cont) hAi hBj htr (hno.mono fun _ hx => hx.2 i j) hdir
    refine ⟨harc,?_⟩
    rcases hdir' with hrev|hfor
    · filter_upwards [hfc i,hbc j,harc,hrev] with y hf' hb' ha' hrev'
      refine ⟨.left,no_reverse_visits hf' hb'.cont ha' .left ?_⟩
      intro t hsw
      exact hrev' t (mem_range_of_switch hf' hb'.cont (Or.inr ⟨rfl,rfl⟩) hsw) hsw
    · filter_upwards [hfc i,hbc j,harc,hfor] with y hf' hb' ha' hfor'
      refine ⟨.right,no_reverse_visits hf' hb'.cont ha' .right ?_⟩
      intro t hsw
      exact hfor' t (mem_range_of_switch hf' hb'.cont (Or.inl ⟨rfl,rfl⟩) hsw) hsw
  have hclosed (i j : ℤ) : ∀ᵐ y ∂wpField p.r,
      range (b j y) ⊆ closure (upSet (f i y)) ∨ range (b j y) ⊆ closure (downSet (f i y)) := by
    have htrans' : ∀ n : ℕ, ∀ᵐ y ∂wpField p.r, ∃ w : ℂ, ∃ a b' : ℤ, R n y = a-b' ∧
      (∀ t, L ((dyadicField p)^[n] y) t = deck a (L y (t+n*Real.log 2)+w)) ∧
      (∀ t, b j ((dyadicField p)^[n] y) t = deck b' (b j y (t+n*Real.log 2)+w)) := by
      intro n
      filter_upwards [htrans n] with y ⟨w,a,b',hr,hl,hg⟩
      refine ⟨w,a,b',hr,hl,fun t => ?_⟩
      change deck j (G ((dyadicField p)^[n] y) t) = deck b' (deck j (G y (t+n*Real.log 2))+w)
      have hg' : G ((dyadicField p)^[n] y) t = deck b' (G y (t+n*Real.log 2)+w) := hg t
      rw [hg']
      unfold deck
      ring
    have h := ae_all_decks_closed_sides_of_sublinear hD (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      hL ((hbc j).mono fun _ h => h.cont) hLm (hbcm j)
      (ae_all_iff.2 fun i => (hinput i j).1) (ae_all_iff.2 fun i => (hinput i j).2)
      R hRm htrans' hsub
    exact h.mono fun y hy => hy i
  have hclosedY : ∀ᵐ x ∂P, ∀ i j : ℤ,
      range (b j (Y x)) ⊆ closure (upSet (f i (Y x))) ∨ range (b j (Y x)) ⊆ closure (downSet (f i (Y x))) := by
    apply ae_of_ae_map hY.1 (p := fun y => ∀ i j : ℤ, range (b j y) ⊆ closure (upSet (f i y)) ∨
      range (b j y) ⊆ closure (downSet (f i y)))
    rw [hY.2]
    exact ae_all_iff.2 fun i => ae_all_iff.2 fun j => hclosed i j
  have hfY : ∀ᵐ x ∂P, ∀ i : ℤ, ProperLine (f i (Y x)) := by
    apply ae_of_ae_map hY.1 (p := fun y => ∀ i : ℤ, ProperLine (f i y))
    rw [hY.2]
    exact ae_all_iff.2 hfc
  filter_upwards [hclosedY,hfY,hread',hline] with x hx hf' ⟨w,ha',hb'⟩ hl
  intro i j
  have hfr : range (A i x).pos = (fun z => z+w) '' range (f i (Y x)) := by
    rw [← range_comp]; exact congrArg range (funext (ha' i))
  exact closedSide_translate (hf' i) (properLine_of_isLine (hl 0 (θ 0) i)) hfr (hb' j) (hx i j)

end


/-! From `N29_1X`. -/

section

open IGBlueprint.Lib.N29_1
open Set Filter Topology MeasureTheory

/-- **The betweenness clause of node 29.1 from one-sidedness.** -/
theorem ae_between_of_sides {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld (Background.plane p.r).U}
    {γ : Ω → Fin 2 → Ray} (hp : p.good) (hq : p.q < 4)
    (hg : RayFamily (Background.plane p.r) p P z θ h γ)
    (hside : ∀ᵐ x ∂P, ∀ j i : ℤ,
      range (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos ⊆
          closure (upSet (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos) ∨
        range (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos ⊆
          closure (downSet (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos)) :
    ∀ᵐ x ∂P, ∀ j : ℤ, ∃ i : ℤ,
      range (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos ⊆
        closure (upSet (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos) ∩
          closure (downSet (Passage.logLine ⊤ (γ x 0) p (θ 0) (i + 1)).pos) := by
  filter_upwards [N28_4Fin.Rk.ae_isLine' hp hq hg, N28_4Fin.Rk.ae_sample_shift hp hg (N28_4Fin.Rk.ae_logProps hp hq), hside]
    with x hL hS hs
  intro j
  obtain ⟨e, he, k, hk⟩ := hS 0
  set F : ℤ → ℝ → ℂ := fun i => (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos with hF
  have hFi : ∀ i, F i = deck (k + i) ∘ e.tipLog := fun i => by
    simp only [hF, hk]
    exact logLine_pos he.toTipProps k i ⊤ rfl p (θ 0)
  have htr : ∀ i t, F i t = F 0 t + ((fullTurn * i : ℝ) : ℂ) * Complex.I := by
    intro i t
    rw [hFi, hFi]
    simp only [Function.comp, deck]
    push_cast
    ring
  exact exists_between (fun i => properLine_of_isLine (hL 0 (θ 0) i))
    (by unfold fullTurn; positivity) htr ⟨_, 0, rfl⟩ (hs j)

end


/-! From `N29_1SublinearOrdering`. -/

section

open IGBlueprint.Lib.N29_1
open Set Filter Topology MeasureTheory
open IGBlueprint N29_2

/-- The ordering result on low-level passages, using the whole-plane version,
joint dyadic law, and sublinear raw-driver normalization. -/
theorem ae_ordering_of_sublinear (h27 : N28_4Fin.Frozen27_5) (h28 : N28_4Fin.Frozen28_2) {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ)
    (ha : 0 ≤ θ 0) (hb : θ 0 < θ 1) (hc : θ 1 < p.r/p.σ) :
    ∀ᵐ x ∂P,
      let a := Passage.logLine ⊤ (γ x 0) p (θ 0)
      let b := Passage.logLine ⊤ (γ x 1) p (θ 1)
      let A := (a 0).project 0
      let B := (b 0).project 0
      A.crossPairs B = ∅ ∧ ¬ A.sharedAny B ∧
      (∀ i j, IsLine (a i) ∧ IsLine (b j) ∧ (a i).crossPairs (b j) = ∅) ∧
      ∀ j, ∃ i, range (b j).pos ⊆ closure (upSet (a i).pos) ∩ closure (downSet (a (i+1)).pos) := by
  obtain ⟨F,hF⟩ := exists_planeVersion_of_good h27 h28 hp hq
  have hInv := (N24_5.Closed.n24_4 p hp).1
  obtain ⟨J,L,hJ,hshape,hLm,hprop,hread⟩ := exists_canonical_line_reader_with_index hp hF.1
  have hreg : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e :=
    ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => he.1).and (N28_4Fin.Rk.ae_logProps hp hq)
  have hgen : ∀ᵐ y ∂wpField p.r, (F y).generated ∧ ∀ t, (F y).η t ≠ 0 :=
    (ae_planeVersion_of_property hp hF hreg).mono fun _ hy => ⟨hy.1,hy.2.ne⟩
  obtain ⟨R,hRm,htrans,hsub⟩ := canonical_sublinear_covariance hp ((θ 1-θ 0)*p.σ)
    hF hInv J hJ L hgen hshape
  have hs := ae_closed_sides_of_canonical_sublinear h27 h28 hp hq hg ha hb hc hF hInv L hLm hprop hread R hRm htrans hsub
  have hshared := (ae_no_shared_and_no_runAlong h27 h28 hp hq hg hF hInv ha hb hc).mono fun _ hx => hx.1
  have hbetween := ae_between_of_sides hp hq hg (hs.mono fun _ hs j i => hs i j)
  filter_upwards [hshared,hs,hbetween,N28_4Fin.Rk.ae_isLine' hp hq hg] with x hshr hs hbetween hl
  have hl' (i j : ℤ) : IsLine (Passage.logLine ⊤ (γ x 0) p (θ 0) i) ∧
      IsLine (Passage.logLine ⊤ (γ x 1) p (θ 1) j) := ⟨hl 0 (θ 0) i,hl 1 (θ 1) j⟩
  refine ⟨no_projected_crossPairs_of_closed_sides hl' hs,hshr,?_,hbetween⟩
  intro i j
  refine ⟨(hl' i j).1,(hl' i j).2,eq_empty_iff_forall_notMem.2 ?_⟩
  rintro ⟨s,t⟩ ⟨e,he⟩
  exact no_lifted_cross_of_closed_side (properLine_of_isLine (hl' i j).1) (hl' i j).2.2.1 (hs i j) he

end

end IGBlueprint.Lib.N29_2Closed
