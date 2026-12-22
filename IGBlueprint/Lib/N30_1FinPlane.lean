import IGBlueprint.Lib.N30_1FinRule
import IGBlueprint.Lib.N29_2Closed
import IGBlueprint.Lib.N29_11FinPlane
import IGBlueprint.Lib.N28_1Fin
import IGBlueprint.Lib.N29_8PropCoup
import IGBlueprint.Lib.N28_4FinNode

/-!
# Node 30.1: the rays of a survey in the plane

`rp F z θ h`: the ray of angle `θ` from `z` read from the plane field. `ae_conic`: two directions at one
seed (29.1). `ae_pairs`: almost surely all pairs of rays of a survey have the pair rule, from the
frozen 27.5 and 28.2 and the deterministic goals. `ae_mode`: the two kinds of rays (23.1, 28.1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N30_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

variable {p : Seed} {F : WPField p.r → PlaneRay} {x y : ℝ → ℂ}

/-- The ray of angle `θ` from `z`, read from the field. -/
def rp (F : WPField p.r → PlaneRay) (z : ℂ) (θ : ℝ) (h : PlaneField) : PlaneRay :=
  F (nf p.r z (θ * p.σ) h)

theorem ae_rp (hp : p.good) (hF : PlaneVersion p F) (z : ℂ) (θ : ℝ) {Q : PlaneRay → Prop}
    (hQ : ∀ᵐ e ∂p.rayLaw, Q e) : ∀ᵐ h ∂plaw p, Q (rp F z θ h) :=
  ae_read hp hF z (θ * p.σ) (Q := fun y => Q y.1) (Rk.ae_entrance_fst hp hQ)

theorem ae_rp_nice (hp : p.good) (hq : p.q < 4) (hF : PlaneVersion p F) (z : ℂ) (θ : ℝ) :
    ∀ᵐ h ∂plaw p, Nice (rp F z θ h) :=
  ae_read hp hF z (θ * p.σ) (Q := fun y => Nice y.1) (ae_nice hp hq)

/-- **The two kinds of rays.** -/
theorem ae_mode (hp : p.good) (hq : p.q < 4) : ∀ᵐ e ∂p.rayLaw, Mode p e := by
  rcases le_or_gt (avoid p.q) p.ρ with h | h
  · filter_upwards [N23_1.ae_simple_lift_of_avoid hp hq h] with e he
    exact ⟨fun _ => he.2.1, fun h' => absurd h (not_le.2 h')⟩
  · obtain ⟨⟨Z, -, hZ⟩, -⟩ := N28_1Fin.n28_1_of p hp hq h
    filter_upwards [hZ] with e he
    refine ⟨fun h' => absurd h (not_lt.2 h'), fun _ S => ?_⟩
    obtain ⟨n, hn⟩ := (he.2.eventually (eventually_le_atBot S)).exists
    obtain ⟨-, u, -, hu, -⟩ := he.1 n
    exact ⟨u, _, hu.1, hn, hu⟩

/-- A sample over a plane field is a lift of the ray read from the field. -/
theorem sample_read (hF : PlaneVersion p F) {z : ℂ} {θ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → PlaneField} {γ : Ω → Ray} (hs : RaySample (.plane p.r) p P z θ h γ) :
    ∀ᵐ x ∂P, ∃ j : ℤ, γ x = ((rp F z θ (h x)).addIndex j).sequence := by
  obtain ⟨-, -, hs⟩ := hs
  simp only [show (Background.plane p.r).U = ⊤ from rfl, ite_true] at hs
  obtain ⟨e, he, hal⟩ := hs
  have h1 : ∀ᵐ x ∂P, F (nf p.r z (θ * p.σ) (h x)) = e x := by
    refine ae_of_ae_map (p := fun y : PlanePair p => F y.2 = y.1) he.1 ?_
    rw [he.2]; exact hF.2
  filter_upwards [h1, hal] with x x1 ⟨i, _, x4⟩
  exact ⟨i, by rw [x4]; unfold rp; rw [x1]⟩

/-! ### Two directions at one seed -/

theorem neg_neg' (x : ℝ → ℂ) : neg (neg x) = x := by funext r; simp [neg]

theorem co_contact {s t : ℝ} (h : Co x y s t) : x s = y t := by
  obtain ⟨u, hu, σ, rfl, hσ⟩ := h
  exact (hσ.pos s ⟨le_rfl, hu.le⟩).symm

/-- A reversed common arc, seen from the other path. -/
theorem co_flip {s t : ℝ} (h : Co y (neg x) t (-s)) : ∃ s' t', Co x (neg y) s' (-t') := by
  obtain ⟨u, hu, σ, -, hσ⟩ := h
  have h1 := fol_neg hσ
  rw [neg_neg'] at h1
  have h2 : Co (neg y) x (-u) (-σ u) := ⟨-t, neg_lt_neg hu, _, by simp, h1⟩
  exact ⟨-σ u, u, h2.symm⟩

/-- **Two directions at one seed** do not cross and have no common arcs. -/
theorem ae_conic (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2) (hp : p.good) (hq : p.q < 4)
    (hF : PlaneVersion p F) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < p.r / p.σ) :
    ∀ᵐ h ∂plaw p, ∀ s t, ¬ Co (pos (rp F 0 a h) 0) (pos (rp F 0 b h) 0) s t ∧
      ¬ Co (pos (rp F 0 a h) 0) (neg (pos (rp F 0 b h) 0)) s (-t) ∧
      ¬ XP (pos (rp F 0 a h) 0) (pos (rp F 0 b h) 0) s t := by
  obtain ⟨S, hSm, hS, -⟩ := exists_sample hp hF 0 a
  obtain ⟨T, hTm, hT, -⟩ := exists_sample hp hF 0 b
  have hP := isProb_plaw hp
  have hγ : Measurable fun h : PlaneField => (![S h, T h] : Fin 2 → Ray) :=
    measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact hSm
      · exact hTm
  have hg : conicPair p (plaw p) ![a, b] id fun h => ![S h, T h] :=
    ⟨N29_8Prop.planeFits hp, hP, ⟨aemeasurable_id, Measure.map_id⟩, fun i => by
      fin_cases i
      · exact hS
      · exact hT, indep_graph measurable_id hγ⟩
  have h1 := N29_2Closed.n29_1_of @h27 h28 p (plaw p) ![a, b] id (fun h => ![S h, T h]) hp hq hg
    ha hab hb
  filter_upwards [h1, sample_read hF hS, sample_read hF hT, ae_rp_nice hp hq hF 0 a,
    ae_rp_nice hp hq hF 0 b] with h h2 ⟨i, hi⟩ ⟨j, hj⟩ hx hy
  obtain ⟨h3, h4, -⟩ := h2
  have eA : (Passage.logLine ⊤ (S h) p a 0).project 0 = Passage.fromRay ⊤ 0 (S h) p a 0 := by
    unfold Passage.fromRay; rw [N25_1Fin.around_top rfl]
  have eB : (Passage.logLine ⊤ (T h) p b 0).project 0 = Passage.fromRay ⊤ 0 (T h) p b 0 := by
    unfold Passage.fromRay; rw [N25_1Fin.around_top rfl]
  have h3' : (Passage.fromRay ⊤ 0 (S h) p a 0).crossPairs (Passage.fromRay ⊤ 0 (T h) p b 0) = ∅ := by
    rw [← eA, ← eB]; exact h3
  have h4' : ¬ (Passage.fromRay ⊤ 0 (S h) p a 0).sharedAny (Passage.fromRay ⊤ 0 (T h) p b 0) := by
    rw [← eA, ← eB]; exact h4
  have hi' : S h = ((rp F 0 a h).addIndex i).sequence := hi
  have hj' : T h = ((rp F 0 b h).addIndex j).sequence := hj
  rw [hi', hj'] at h3' h4'
  set A := Passage.fromRay ⊤ 0 ((rp F 0 a h).addIndex i).sequence p a 0
  set B := Passage.fromRay ⊤ 0 ((rp F 0 b h).addIndex j).sequence p b 0
  have e1 : A.pos = pos (rp F 0 a h) 0 := funext fun r => hx.pos_eq r
  have e2 : B.pos = pos (rp F 0 b h) 0 := funext fun r => hy.pos_eq r
  have d1 : ∀ r, r ∈ A.I := fun r => by rw [show A.I = univ from hx.dom]; trivial
  have d2 : ∀ r, r ∈ B.I := fun r => by rw [show B.I = univ from hy.dom]; trivial
  intro s t
  refine ⟨fun hc => h4' ?_, fun hc => h4' ?_, fun hc => ?_⟩
  · obtain ⟨u, -, v, -, hu, hv, he⟩ := hc.arcs ((hx.ridge 0).arc s) ((hy.ridge 0).arc t)
      univ_mem univ_mem
    refine ⟨s, d1 s, u, d1 u, t, d2 t, v, d2 v, hu, hv.ne, ?_⟩
    rw [piece_arc, piece_arc, e1, e2]; exact he
  · obtain ⟨u, -, v, -, hu, hv, he⟩ := hc.arcs ((hx.ridge 0).arc s) ((hy.ridge 0).arc t).neg
      univ_mem univ_mem
    refine ⟨s, d1 s, u, d1 u, t, d2 t, -v, d2 _, hu, by linarith, ?_⟩
    rw [piece_arc, piece_arc, e1, e2, he, arc_back, neg_neg', neg_neg]
  · obtain ⟨h0, e, f, hf, hsw⟩ := hc
    have hf' : f.straight A s := by rw [← e1] at hf; exact hf
    have hsw' : f.switched e B t := by rw [← e2] at hsw; exact hsw
    have h5 : (s, t) ∈ A.crossPairs B :=
      ⟨e, ⟨hx.isPath.arc s (d1 s), hy.isPath.arc t (d2 t), by rw [e1, e2]; exact h0⟩, f, hf', hsw'⟩
    rw [h3'] at h5
    exact absurd h5 (notMem_empty _)

/-! ### All pairs -/

/-- The deterministic goals which are used for pairs of rays. -/
structure Rules : Prop where
  self : GoalSelf
  cr : GoalCR
  nr : GoalNR
  swap : GoalSwap

theorem ae_pair_flow (R : Rules) (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2) {k : ℝ} (hk : flowing k)
    {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (z w : ℂ) (θ φ : ℝ) :
    ∀ᵐ h ∂plaw (sd k), PairRule (pos (rp F z θ h) z) (pos (rp F w φ h) w) := by
  have h29 : Frozen29_2 := N29_2Closed.n29_2_of @h27 h28
  have hG := (graph28_3 h27 h28 hk).1
  have few := ae_few h27 h28 h29 hk hF φ θ w z
  by_cases ha : Apart θ φ
  · filter_upwards [few, ae_nr h27 h28 hk hF ha z w, ae_ray hk hF θ z, ae_ray hk hF φ w]
      with h h1 h2 h3 h4
    refine R.nr _ _ z w (h3.ridge z) (h4.ridge w) (fun s t hc => ?_) (fun s t hc => ?_) h1
    · exact (h2 s t (co_contact hc)).out hc
    · exact (h2 s t ((co_contact hc).trans (congrArg _ (neg_neg t)))).rev hc
  · unfold Apart at ha
    push Not at ha
    obtain ⟨n, hn⟩ := ha
    obtain rfl : φ = θ + n * (2 * π) := by linarith
    filter_upwards [few, ae_contact h27 h28 hk hG hF θ z w, ae_ray hk hF θ z, ae_ray hk hF θ w]
      with h h1 h2 h3 h4
    have e : pos (rp F w (θ + n * (2 * π)) h) w = ln F θ w h := ln_turn hk n w h
    rw [ln_turn hk] at h1
    rw [e]
    exact R.cr _ _ z w (h3.ridge z) (h4.ridge w) (fun s t hst => (h2 s t hst).1) h1

/-- **All pairs of rays of a survey in the plane have the pair rule.** -/
theorem ae_pairs (R : Rules) (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2) {n : ℕ} (d : Survey n)
    (hp : d.p.good) (hq : d.p.q < 4) (ho : d.ordinary ∨ d.conical) {F : WPField d.p.r → PlaneRay}
    (hF : PlaneVersion d.p F) : ∀ᵐ h ∂plaw d.p, ∀ i j,
      PairRule (pos (rp F (d.z i) (d.θ i) h) (d.z i)) (pos (rp F (d.z j) (d.θ j) h) (d.z j)) := by
  obtain ⟨b, p, z, θ⟩ := d
  dsimp only at *
  rw [ae_all_iff]; intro i
  rw [ae_all_iff]; intro j
  rcases ho with ho | ⟨hz, a, b, ha, hab, hb, hr⟩
  · obtain ⟨k, rfl⟩ : ∃ k, p = sd k := ⟨p.q, ho⟩
    exact ae_pair_flow R h27 h28 ⟨hp.1, hq⟩ hF _ _ _ _
  · dsimp only at hz hr hb
    rw [hz i, hz j]
    have hi : θ i ∈ ({a, b} : Set ℝ) := hr (mem_range_self i)
    have hj : θ j ∈ ({a, b} : Set ℝ) := hr (mem_range_self j)
    have hsame : ∀ φ, ∀ᵐ h ∂plaw p, PairRule (pos (rp F 0 φ h) 0) (pos (rp F 0 φ h) 0) := fun φ =>
      (ae_rp_nice hp hq hF 0 φ).mono fun h hh => R.self _ 0 hh
    have hc := ae_conic h27 h28 hp hq hF ha hab hb
    have hboth : ∀ᵐ h ∂plaw p, PairRule (pos (rp F 0 a h) 0) (pos (rp F 0 b h) 0) ∧
        PairRule (pos (rp F 0 b h) 0) (pos (rp F 0 a h) 0) := by
      filter_upwards [hc, ae_rp_nice hp hq hF 0 a, ae_rp_nice hp hq hF 0 b] with h h1 h2 h3
      have h4 := R.swap _ _ 0 0 (h2.ridge 0) (h3.ridge 0) (fun s t => (h1 s t).1)
        (fun s t => (h1 s t).2.1) fun s t => (h1 s t).2.2
      refine ⟨R.nr _ _ 0 0 (h2.ridge 0) (h3.ridge 0) (fun s t => (h1 s t).1)
        (fun s t => (h1 s t).2.1) fun q hq => absurd hq (h4 _ _),
        R.nr _ _ 0 0 (h3.ridge 0) (h2.ridge 0) (fun s t hh => (h1 t s).1 hh.symm)
          (fun s t hh => ?_) fun q hq => absurd hq (h1 _ _).2.2⟩
      obtain ⟨s', t', h5⟩ := co_flip hh
      exact (h1 s' t').2.1 h5
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · rw [hi, hj]; exact hsame a
    · rw [hi, show θ j = b from hj]; exact hboth.mono fun _ h => h.1
    · rw [show θ i = b from hi, hj]; exact hboth.mono fun _ h => h.2
    · rw [show θ i = b from hi, show θ j = b from hj]; exact hsame b

end IGBlueprint.Lib.N30_1Fin
